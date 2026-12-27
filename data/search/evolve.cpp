// Evolve reusable Rule 461 H gates. The fast fitness treats an input
// shifted by four ticks as the corresponding shifted one-shot response.
// Independently replay both actual unary histories in gates.py, together
// with all other inputs and the spacing proof, before trusting a result.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using W = uint64_t;
int pop(W v) { return __builtin_popcountll(v); }
W bit(int x) { return W(1) << (x + 32); }
uint64_t gen = 12657;
uint32_t rnd(int b) {
  gen ^= gen << 13;
  gen ^= gen >> 7;
  gen ^= gen << 17;
  return ((gen >> 32) * b) >> 32;
}
// A finite set of discrepancies relative to the flashing plane.
struct S {
  W r[64] = {};
  void add(int x, int y) { r[32 + y] |= bit(x); }
  bool operator==(const S &b) const {
    for (int i = 0; i < 64; i++)
      if (r[i] != b.r[i])
        return false;
    return true;
  }
  S move(int x, int y) const {
    S b;
    for (int i = max(0, -y); i < min(64, 64 - y); i++)
      b.r[i + y] = (x >= 0 ? r[i] << x : r[i] >> -x);
    return b;
  }
  S reflect(int d) const {
    S b;
    for (int i = 0; i < 64; i++)
      for (W q = r[i]; q; q &= q - 1) {
        int x = __builtin_ctzll(q) - 32, y = i - 32;
        if (d & 1)
          swap(x, y);
        if (d & 2)
          x = -x;
        if (d & 4)
          y = -y;
        b.add(x, y);
      }
    return b;
  }
  int count() const {
    int n = 0;
    for (W q : r)
      n += pop(q);
    return n;
  }
  void print() const {
    for (int i = 0; i < 64; i++)
      for (W q = r[i]; q; q &= q - 1)
        printf(" %d,%d", __builtin_ctzll(q) - 32, i - 32);
  }
  S center() const {
    int x = 63, u = 0, y = 63, v = 0;
    for (int i = 0; i < 64; i++)
      if (W q = r[i]) {
        x = min(x, __builtin_ctzll(q));
        u = max(u, 63 - __builtin_clzll(q));
        y = min(y, i);
        v = max(v, i);
      }
    return move(32 - (x + u) / 2, 32 - (y + v) / 2);
  }
  uint64_t hash() const {
    uint64_t s = 17;
    for (W q : r)
      s = (s + q) * 1122657350027483759ull;
    return s;
  }
};
template <bool odd> W ff(W c, W l, W r, W u, W d) {
  W lr = l & r, ud = u & d, so = l | r, ve = u | d;
  if (odd)
    return (lr & ud) | (c & ((lr & ~ve) | (ud & ~so))) | ((l ^ r) & (u ^ d)) |
           (~c & so & ve);
  return (c & (lr | ud)) | (~c & ((l ^ r ^ u ^ d) | (lr & ud)));
}
template <bool odd> bool tick(S &a, int &lo, int &hi) {
  if (lo < 2 || hi > 61)
    return false;
  W up = 0, limits = 0;
  int m = 64, M = -1;
  for (int i = lo - 1; i <= hi + 1; i++) {
    W c = a.r[i], w = ff<odd>(c, c << 1, c >> 1, up, a.r[i + 1]);
    up = c;
    a.r[i] = w;
    limits |= w;
    if (w) {
      m = min(m, i);
      M = i;
    }
  }
  lo = m;
  hi = M;
  return !(limits & (bit(-32) | bit(31))) && hi >= lo;
}
bool run(S &a, int t, int n = 29) {
  int lo = 32 - n, hi = 32 + n;
  while (t > 0) {
    if (!tick<false>(a, lo, hi) || !tick<true>(a, lo, hi))
      return false;
    t -= 2;
  }
  return true;
}
S D, G, H, A, P;
void init() {
  // Exhaust the 32 local neighbourhoods on both background phases.
  for (int phase = 0; phase < 2; phase++)
    for (int word = 0; word < 32; word++) {
      auto cell = [&](int i) { return (word >> i & 1) ^ phase; };
      int l = cell(1), r = cell(2), u = cell(3), d = cell(4), h = l + r,
          v = u + d;
      int index = 6 * cell(0) + h + v + (h + v > 2 || (h + v == 2 && h != v));
      int c = word & 1;
      l ^= phase;
      r ^= phase;
      u ^= phase;
      d ^= phase;
      auto got = phase ? ff<true>(c, l, r, u, d) : ff<false>(c, l, r, u, d);
      if ((got & 1) != ((461 >> index & 1) ^ (1 - phase)))
        abort();
    }

  for (auto [x, y] : vector<pair<int, int>>{{0, 3},
                                            {1, 2},
                                            {1, 4},
                                            {2, 1},
                                            {2, 3},
                                            {3, 0},
                                            {3, 2},
                                            {3, 4},
                                            {4, 1},
                                            {4, 3}})
    D.add(x, y);
  for (auto [x, y] : vector<pair<int, int>>{
           {0, 1}, {1, 0}, {1, 2}, {2, 1}, {2, 3}, {3, 2}, {3, 4}})
    H.add(x, y);
  G = H;
  G.add(4, 3);
  G.add(5, 4);
  for (auto [x, y] :
       vector<pair<int, int>>{{1, 0}, {2, 0}, {0, 1}, {3, 1}, {1, 2}})
    P.add(x, y);
  A = P;
  A.add(1, 1);
  S test = D;
  if (!run(test, 4) || !(test == D)) {
    printf("D ");
    test.print();
    puts("");
    exit(1);
  }
  for (S a : {G, H, A, P}) {
    auto b = a;
    if (!run(b, 2) || !(b == a.move(1, 1))) {
      a.print();
      printf(" ->");
      b.print();
      puts("");
      exit(1);
    }
  }
}
int id(S a) {
  static const array<S, 8> dict = {
      G.center(), G.reflect(1).center(), H.center(), H.reflect(1).center(),
      A.center(), A.reflect(1).center(), P.center(), P.reflect(1).center()};
  a = a.center();
  for (int i = 0; i < 8; i++)
    if (a == dict[i])
      return i;
  return 8;
}
struct Member {
  S a;
  int score;
};
unordered_set<uint64_t> seen;
vector<Member> pool;
int cycles = 0;

int calls, found, unary;
int best[32] = {};
struct Trial {
  S in, out;
  int code;
};
int effect(S const &a, S const &p, S &b) {
  ++calls;
  b = a;
  for (int i = 0; i < 64; i++)
    b.r[i] |= p.r[i];
  if (!run(b, 48))
    return -1;
  for (int i = 0; i < 64; i++) {
    b.r[i] ^= a.r[i];
    if (b.r[i] & (bit(5) - 1))
      return -1;
  }
  int n = b.count();
  if (n == 0)
    return 0;
  if (n != 7)
    return -1;
  for (int i : {0, 4}) {
    int j = id(b.reflect(i));
    if (j == 2 || j == 3)
      return 1 + i + j - 2;
  }
  return -1;
}
int evaluate(const S &a) {
  vector<Trial> channels[2];
  int score = 0;
  for (int d = 0; d < 2; d++)
    for (int ch = 0; ch < 2; ch++)
      for (int y = -10; y <= 10; y++)
        for (int k = 0; k < 2; k++) {
          S p = H.reflect(ch)
                    .center()
                    .move(-12 + k, -12 + y + k)
                    .reflect(d * 4),
            b;
          int c = effect(a, p, b);
          if (c < 0)
            continue;
          // Retain turns, absorptions and straight paths near the active zone.
          const bool plain = c > 0 && (b == p.move(24, d ? -24 : 24));
          if (plain && abs(y) > 5)
            continue;
          channels[d].push_back({p, b, c});
          score += plain ? 0 : (c ? 5 : 1);
          unary++;
        }
  // A second arrival is the challenge. Retain only nontrivial truth tables.
  for (auto &u : channels[0])
    for (auto &v : channels[1]) {
      if (u.code && v.code && !(u.out == v.out))
        continue;
      for (int dt : {0, -2, 2}) {
        S b, p = u.in, r = v.in.move(dt, -dt);
        if (v.code && u.code && dt)
          continue;
        for (int i = 0; i < 64; i++)
          p.r[i] |= r.r[i];
        if (p.count() != 14)
          continue;
        int c = effect(a, p, b);
        if (c < 0)
          continue;
        int key = 0;
        if (u.code && v.code) {
          if (!c)
            key = 1; // XOR
          if (c && b == u.out)
            key = 2; // OR
        } else if (u.code || v.code) {
          if (!c)
            key = 3; // Veto
        } else if (c)
          key = 4; // AND
        if (!key)
          continue;
        S out = u.code ? u.out : (v.code ? v.out.move(dt, -dt) : b);
        found++;
        score += 20;
        int cost = a.count();
        if (!best[key] || cost < best[key]) {
          best[key] = cost;
          printf("gate %d cost %d calls %d codes %d %d %d C", key, cost, calls,
                 u.code, v.code, c);
          a.print();
          printf(" A");
          u.in.print();
          printf(" B");
          r.print();
          printf(" O");
          out.print();
          puts("");
          fflush(stdout);
        }
      }
    }
  return score;
}
// Relax for up to six periods and admit distinct quiet cycles only.
void add(S a) {
  S b = a;
  for (int i = 0; i < 6; i++) {
    if (!run(b, 4) || b.count() > 70)
      return;
    if (a == b) {
      a = a.center();
      int count = a.count();
      if (count < 3 || count > 55)
        return;
      for (int j = 0; j < 64; j++)
        if (a.r[j] && (j < 24 || j > 40 || a.r[j] & (bit(-8) - bit(9))))
          return;
      if (!seen.insert(a.hash()).second)
        return;
      int score = evaluate(a);
      pool.push_back({a, score});
      cycles++;
      return;
    }
    a = b;
  }
}
int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: evolve generations\n");
    return 1;
  }
  init();
  add(D);
  gen = 53247;
  // The parent pool has at most 80 entries. Ageing penalizes old scores.
  // Mutations favour a checkerboard parity, with off-parity flips allowed.
  for (int iteration = 0; iteration < atoi(argv[1]); iteration++) {
    int k = pool.size();
    for (int j = 0; j < 140; j++) {
      int l = rnd(k);
      if (rnd(3))
        l = min(l, int(rnd(k)));
      auto a = pool[l].a.reflect(rnd(8));
      if (!rnd(2))
        run(a, 2);
      int parity = rnd(2), rad = 2 + rnd(6), x = int(rnd(2 * rad + 1)) - rad,
          y = int(rnd(2 * rad + 1)) - rad;
      int m = 1 + rnd(7);
      for (int u = 0; u < m; u++) {
        int i = x + int(rnd(5)) - 2, h = y + int(rnd(5)) - 2;
        if (rnd(5))
          i += ((i + h) ^ parity) & 1;
        a.r[32 + h] ^= bit(i);
      }
      add(a);
    }
    for (auto &m : pool)
      m.score -= int(4 + rnd(40));
    stable_sort(pool.begin(), pool.end(),
                [](auto &a, auto &b) { return a.score > b.score; });
    if (pool.size() > 80)
      pool.resize(80);
    if (iteration % 20 == 0 || iteration + 1 == atoi(argv[1])) {
      printf("g %d cycles %d calls %d unary %d matches %d best %d\n", iteration,
             cycles, calls, unary, found, pool[0].score);
      fflush(stdout);
    }
  }
}
