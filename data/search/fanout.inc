// Reuse the bit-packed simulator and quadrature tests from evolve.cpp.
// Compile after prepending evolve.cpp up to but excluding struct Member.
struct Lineage {
  S board;
  int merit;
};
vector<Lineage> parents;
unordered_set<W> history;
int best[3][16], loads, crossings, exact, multi, forms;
S J;
constexpr int T = 56;
int impact(S const &bg, S const &shot, int kind) {
  crossings++;
  S x = bg;
  for (int i = 0; i < 64; i++)
    x.r[i] |= shot.r[i];
  if (!run(x, T))
    return 0;
  // Score separated, moving components in distinct quadrants.
  // Increase fitness for clean H/J/G-size matches, penalize residual errors.
  int dirs[4] = {}, outside = 0, error = 0;
  S residual;
  for (int i = 0; i < 64; i++) {
    W row = x.r[i] ^ bg.r[i];
    if (!row)
      continue;
    W zone = i >= 25 && i <= 39 ? bit(8) - bit(-7) : 0;
    error += pop(row & zone);
    row &= ~zone;
    int d = i >= 32 ? 0 : 2;
    dirs[d] += pop(row >> 32);
    dirs[d + 1] += pop(row << 32);
    residual.r[i] = row;
    outside += pop(row);
  }
  if (error > 35 || outside > 65 || outside < 7)
    return 0;
  int n = 0;
  for (int d : dirs)
    n += d >= 5;
  if (n < 2)
    return !error && outside >= 7 ? 1 : 0;
  multi++;
  int units = 0, quality = 0, mask = 0, rem = error, desired = 0;
  for (int j = 0; j < 4; j++) {
    if (dirs[j] < 5) {
      rem += dirs[j];
      continue;
    }
    S part;
    W cols = j & 1 ? bit(0) - 1 : -(bit(0));
    int at = j & 2 ? 0 : 32;
    for (int i = at; i < at + 32; i++)
      part.r[i] = residual.r[i] & cols;
    S test = part;
    if (!run(test, 2) || !(test == part.move(j & 1 ? -1 : 1, j & 2 ? -1 : 1))) {
      rem += dirs[j];
      continue;
    }
    units++;
    mask |= 1 << j;
    int delta = dirs[j] - 7;
    desired += delta == 0 || delta == 4 || delta == 2;
  }
  if (units < 2)
    return units && rem < 6 ? 2 : 0;
  forms++;
  quality = 210 + (mask & 8 ? 0 : 110) + desired * 20 - 5 * rem;
  if (!rem)
    exact++;
  if (!best[kind][mask] || rem + 1 < best[kind][mask]) {
    best[kind][mask] = rem + 1;
    printf("candidate %d kind %d mask %d error %d q %d %d %d %d C", crossings,
           kind, mask, rem, dirs[0], dirs[1], dirs[2], dirs[3]);
    bg.print();
    printf(" A");
    shot.print();
    printf(" X");
    x.print();
    puts("");
    fflush(stdout);
  }
  return max(4, quality);
}
void retain(S b) {
  for (int i = 0; i < 6; i++) {
    S a = b;
    if (!run(b, 4) || b.count() > 105)
      return;
    if (a == b) {
      a = a.center();
      if (a.count() < 5 || a.count() > 82)
        return;
      for (int k = 0; k < 64; k++)
        if (a.r[k] && (k < 23 || k > 41 || a.r[k] & (bit(-9) - bit(10))))
          return;
      if (!history.insert(a.hash()).second)
        return;
      loads++;
      int rank = 0, total = 0;
      for (int kind = 0; kind < 3; kind++) {
        // reflected oscillator plus reflected track are equivalent to the
        // original pair
        S seed = (kind == 0 ? H : (kind == 1 ? J : G)).center();
        for (int dy = -12; dy <= 12; dy++)
          for (int ph = 0; ph < 2; ph++) {
            int yy = -14 + dy / 2 + ph, xx = yy - dy;
            int q = impact(a, seed.move(xx, yy), kind);
            rank = max(rank, q);
            total += q > 0;
          }
      }
      parents.push_back({a, rank + total / 2});
      return;
    }
  }
}
int main(int argc, char **argv) {
  if (argc < 2)
    return 2;
  init();
  gen = 49132;
  J = G;
  J.add(4, 5);
  J.add(5, 6);
  S free = J;
  if (!run(free, 2) || !(free == J.move(1, 1)))
    abort();
  S test = D.center();
  // Original six-cell-to-two-G fork as a detector control, using a later start
  // for T=56.
  S control = A.move(-17, -25);
  puts("positive control");
  if (impact(test, control, 2) < 50) {
    puts("control failed");
    return 1;
  }
  puts("search");
  exact = 0;
  forms = 0;
  multi = 0;
  crossings = 0;
  for (auto &m : best)
    for (int &v : m)
      v = 0;
  retain(D);
  for (int it = 0; it < atoi(argv[1]); it++) {
    int k = parents.size();
    for (int i = 0; i < 155; i++) {
      int l = rnd(k);
      if (rnd(4))
        l = min(l, int(rnd(k)));
      if (rnd(2))
        l = min(l, int(rnd(k)));
      S z = parents[l].board.reflect(rnd(8));
      if (!rnd(2))
        run(z, 2);
      int parity = rnd(2), x = int(rnd(15)) - 7, y = int(rnd(15)) - 7;
      int n = 1 + rnd(7);
      if (!rnd(10)) {
        S e = D.center().reflect(rnd(8)).move(x, y);
        for (int j = 0; j < 64; j++)
          z.r[j] |= e.r[j];
      } else
        for (int a = 0; a < n; a++) {
          int u = x + int(rnd(7)) - 3, v = y + int(rnd(7)) - 3;
          if (rnd(5))
            u += ((u + v) ^ parity) & 1;
          z.r[v + 32] ^= bit(u);
        }
      retain(z);
    }
    for (auto &m : parents) {
      m.merit -= int(rnd(8));
    }
    stable_sort(parents.begin(), parents.end(),
                [](auto &a, auto &b) { return a.merit > b.merit; });
    if (parents.size() > 96)
      parents.resize(96);
    if (it % 30 == 0 || it + 1 == atoi(argv[1])) {
      printf("iter %d osc %d trials %d raw %d paired %d perfect %d top %d\n",
             it, loads, crossings, multi, forms, exact, parents[0].merit);
      fflush(stdout);
    }
  }
}
