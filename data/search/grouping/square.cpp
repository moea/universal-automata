// The mesh automaton on square blocks, every cell in every step, 64 cells of a row at a time.
// All cells of a row execute the same command, so a row is a bit vector. Neighbours are those of
// the plane (a torus of bx by by blocks). This is written from the description in README.md,
// independently of mesh_automaton.py.
//   c++ -std=c++17 -O3 -march=native square.cpp -o square
//   ./square q k s R bx by seed
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;
typedef vector<uint64_t> Bits;
struct Cmd { int op, a, b, c; };
enum { NOP, LDST, LDR, SHD, SHU, LATS, LATN, LOAD, CLRT, CLRK, UPD, RST, TAG, HCE, VCE };
static int lg(long n) { int b = 0; while ((1L << b) < n) b++; return b; }
int main(int argc, char** argv) {
  if (argc < 8) return 2;
  int q = atoi(argv[1]), k = atoi(argv[2]), s = atoi(argv[3]), R = atoi(argv[4]), bx = atoi(argv[5]), by = atoi(argv[6]);
  mt19937 rng(atoi(argv[7]));
  long W = (long)s * s;
  int tau = max(lg(W), lg(R)), al = lg(R * W), kq = tau + 5 * k, kk = kq + al;
  if (W % R) { puts("R must divide W"); return 2; }
  int H = W / R; long Y = (long)R * H, q5 = 1; for (int i = 0; i < 5; i++) q5 *= q;
  if (kk + 5 * k > H || R % s || R % 2 || W % 2 || R / 2 * W < q5 || 6 * H + 2 > Y || q > (1 << k)) { printf("no room: H=%d need %d\n", H, kk + 5 * k); return 2; }
  long n = bx * W, m = by * Y; int w = (n + 63) / 64;
  vector<int> f(q5); for (auto& v : f) v = rng() % q;
  int ny = by * R / 2; vector<vector<int>> C(ny, vector<int>(n)), N = C;
  for (auto& r : C) for (auto& v : r) v = rng() % q;
  if (atoi(argv[7]) % 2) for (auto& r : C) for (auto& v : r) if (rng() % 50) v = 0;   // mostly equal keys
  for (int y = 0; y < ny; y++) for (long x = 0; x < n; x++)
    N[y][x] = f[C[y][x] + q * (C[y][(x + n - 1) % n] + q * (C[y][(x + 1) % n] + q * (C[(y + ny - 1) % ny][x] + q * (long)C[(y + 1) % ny][x])))];
  auto set = [&](Bits& b, long x) { b[x >> 6] |= 1ULL << (x & 63); };
  Bits zero(w, 0), odd = zero, fst = zero, lst = zero, full = zero;
  for (long x = 0; x < n; x++) { set(full, x); if (x % W % 2) set(odd, x); if (x % W == 0) set(fst, x); if (x % W == W - 1) set(lst, x); }
  // stationary bits of one block row, by row
  vector<Bits> T[3], ad(Y, zero), tk(Y, zero), tv(Y, zero);
  for (auto& t : T) t.assign(Y, zero);
  for (long y = 0; y < Y; y++) for (long x = 0; x < n; x++) {
    long X = x % W, r = y / H, i = y % H;
    long d[3] = { X / s * s + (X % s + r % s) % s, (X / s + r % s) % s * s + X % s, r / s * s + (r % s + X % s) % s };
    if (i < tau) for (int j = 0; j < 3; j++) if (d[j] >> (tau - 1 - i) & 1) set(T[j][y], x);
    long rank = r * W + (r % 2 ? W - 1 - X : X), id = r / 2 * W + X; bool e = r % 2 && id < q5;
    if (i >= kq && i < kk && rank >> (al - 1 - (i - kq)) & 1) set(ad[y], x);
    if (e && i >= tau && i < kq) { long v = id; for (int g = 0; g < (i - tau) / k; g++) v /= q; if (v % q >> ((i - tau) % k) & 1) set(tk[y], x); }
    if (e && i >= kk && i < kk + 5 * k && f[id] >> ((i - kk) % k) & 1) set(tv[y], x);
  }
  // the program
  vector<Cmd> P; auto put = [&](int op, int a = 0, int b = 0, int c = 0) { P.push_back({op, a, b, c}); };
  auto rep = [&](long t, int op) { while (t-- > 0) put(op); };
  auto hs = [&](int sn, int orf) { for (long j = 0; j < W + 2; j++) put(HCE, j % 2, sn, orf); };
  auto vs = [&](int orf) { for (int j = 0; j < R + 2; j++) { put(LDR); rep(H, SHD); rep(2 * H, SHU); put(VCE, j % 2, orf); } };
  auto pr = [&](int j) { put(TAG, j); hs(0, 0); put(CLRT); };
  auto sort = [&] { vs(0); pr(0); vs(0); pr(1); vs(0); hs(0, 0); put(TAG, 2); vs(0); put(CLRT); hs(0, 0); pr(1); vs(0);
    for (int i = 0; i < 3; i++) { hs(1, 0); vs(0); } hs(1, 0); };
  auto sh = [&] { put(LDST); rep(2 * H, SHD); rep(4 * H, SHU); };
  sh(); put(LATS); rep(Y - (6 * H + 2), NOP); sh(); put(LATN); put(LOAD); sort();
  hs(1, 1); vs(1); hs(1, 1); vs(1); put(CLRK); sort(); put(LDR); put(LDR); rep(2 * (kk - tau), SHU); put(UPD); put(RST);
  long B = (P.size() + Y - 1) / Y, steps = (B + 1) * Y; P.resize(B * Y, Cmd{NOP, 0, 0, 0});
  typedef vector<Bits> Plane; Plane st(m, zero);
  auto code = [&](const vector<vector<int>>& c) { Plane p(m, zero); for (long y = 0; y < m; y++) { int i = y % H, r = y / H; if (r % 2 == 0 && i >= tau && i < kq) for (long x = 0; x < n; x++) if (c[r / 2][x] >> ((i - tau) % k) & 1) set(p[y], x); } return p; };
  st = code(C);
  Plane rec(m, zero), D = rec, E = rec, U = rec, lt = rec, gt = rec, ck = rec, r2 = rec, D2 = rec, E2 = rec, U2 = rec, l2 = rec, g2 = rec, c2 = rec, s2 = rec;
  auto west = [&](const Bits& a, Bits& o) { uint64_t c = a[(n - 1) >> 6] >> ((n - 1) & 63) & 1; for (int i = 0; i < w; i++) { uint64_t t = a[i]; o[i] = (t << 1 | c) & full[i]; c = t >> 63; } };
  auto east = [&](const Bits& a, Bits& o) { for (int i = 0; i < w; i++) o[i] = a[i] >> 1 | (i + 1 < w ? a[i + 1] << 63 : 0); if (a[0] & 1) set(o, n - 1); };
  Bits wb = zero, eb = zero;
  for (long t = 0; t < steps; t++) {
    for (long y = 0; y < m; y++) {
      long l = y % Y, i = l % H, r = l / H, u = (y + m - 1) % m, d = (y + 1) % m;
      r2[y] = rec[y]; D2[y] = D[y]; E2[y] = E[y]; U2[y] = U[y]; l2[y] = lt[y]; g2[y] = gt[y]; c2[y] = ck[y]; s2[y] = st[y];
      if (t < l || t - l >= B * Y) continue;
      Cmd a = P[t - l]; bool Q = r % 2 == 0, fT = i < tau, fK = i >= tau && i < kq, cm = i < kk; int sg = fK ? (i - tau) / k : 9;
      switch (a.op) {
        case LDST: D2[y] = U2[y] = st[y]; break;
        case LDR: D2[y] = U2[y] = rec[y]; break;
        case SHD: D2[y] = E[u]; E2[y] = D[y]; break;
        case SHU: U2[y] = U[d]; break;
        case LATS: if (Q && sg == 4) r2[y] = U[y]; break;
        case LATN: if (Q && sg == 3) r2[y] = D[y]; break;
        case LOAD: if (fT) r2[y] = zero; else if (fK) { if (!Q) r2[y] = tk[l]; else if (sg == 0) r2[y] = st[y]; else if (sg == 1) west(st[y], r2[y]); else if (sg == 2) east(st[y], r2[y]); } else r2[y] = cm ? ad[l] : tv[l]; break;
        case CLRT: if (fT) r2[y] = zero; break;
        case CLRK: if (fK) r2[y] = zero; break;
        case TAG: if (fT) r2[y] = T[a.a][l]; break;
        case UPD: if (Q && fK) s2[y] = U[y]; break;
        case RST: r2[y] = D2[y] = E2[y] = U2[y] = l2[y] = g2[y] = c2[y] = zero; break;
        case HCE: case VCE: {
          bool h = a.op == HCE; int orf = h ? a.c : a.b; if (h) { west(rec[y], wb); east(rec[y], eb); }
          bool up = (r % 2 == a.a) && r != R - 1, lo = (r % 2 != a.a) && r != 0;
          for (int z = 0; z < w; z++) {
            uint64_t me = rec[y][z], L = h ? (a.a ? odd[z] : ~odd[z]) & ~lst[z] : (up ? ~0ULL : 0), act = h ? L | ((a.a ? ~odd[z] : odd[z]) & ~fst[z]) : (up || lo ? ~0ULL : 0);
            uint64_t first = h && a.b && r % 2 ? ~L : L, o = h ? (L & eb[z]) | (~L & wb[z]) : up ? U[y][z] : D[y][z];
            uint64_t A = (first & me) | (~first & o), Bb = (first & o) | (~first & me);
            uint64_t li = i ? lt[u][z] : 0, gi = i ? gt[u][z] : 0, ci = i ? ck[u][z] : ~0ULL, c = cm ? ~0ULL : 0;
            uint64_t ln = li | (~gi & c & ~A & Bb), gn = gi | (~li & c & A & ~Bb), cn = fT || fK ? ci & ~(A ^ Bb) : ci;
            uint64_t sel = (gn & o) | (~gn & me), mg = orf && !cm ? cn : 0; sel = (mg & (me | o)) | (~mg & sel);
            r2[y][z] = ((act & sel) | (~act & me)) & full[z]; l2[y][z] = ln & full[z]; g2[y][z] = gn & full[z]; c2[y][z] = cn & full[z];
          } } break;
        default: break;
      }
    }
    swap(rec, r2); swap(D, D2); swap(E, E2); swap(U, U2); swap(lt, l2); swap(gt, g2); swap(ck, c2); swap(st, s2);
  }
  bool good = st == code(N), clean = true; for (Plane* p : {&rec, &D, &E, &U, &lt, &gt, &ck}) for (auto& b : *p) if (b != zero) clean = false;
  printf("q=%d k=%d block %ldx%ld slots of %d rows, torus %dx%d, seed %s: group %ldx%d, %zu commands, %ld steps (%ld W), successor %s, registers clear %s\n",
         q, k, W, Y, H, bx, by, argv[7], W, R / 2, P.size(), steps, steps / Y, good ? "correct" : "WRONG", clean ? "yes" : "NO");
  return !(good && clean);
}
