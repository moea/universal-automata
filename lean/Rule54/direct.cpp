// A direct simulation of all collisions of the layout, independent of the Lean proofs.
//
// It builds each of the 32,052 cases of Tables A.1 and A.3 of the supplement
// (28,314 in rows 1 to 6 and 8 to 14, and 3,738 in row 7, including the
// subtractions that the supplement treats by translation), evolves the whole row
// with the local rule, 64 cells at a time, and checks
//   * that the last row is the one that the table asserts;
//   * that the ten cells S_10 of the word of 304 cells occur at no step of any
//     case, except in the two encounters of the terminal for 1 with parameter 18;
//   * that in these two the first 285 cells of the word occur only for the train
//     of 16 particles, once, after 1252 steps, at the first cell of the terminal.
// Nothing is assumed about the collisions and no result is shared between cases.
// While a word is far from the station, one tick is evolved and compared with the
// translated row. Only if they agree are the following ticks skipped, and only as
// long as at least GAP digits of background remain between the two.
//
//   clang++ -O3 -std=c++17 -o direct direct.cpp && ./direct [PART PARTS]
//
// Two processes with the arguments "0 2" and "1 2" share the cases.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using std::string;
using std::vector;
typedef uint64_t Word;

const int GAP = 40;      // digits. The pattern has 31 and grows by two in one tick.
const int S10[] = {0, 4, 21, 108, 109, 112, 115, 119, 122, 123};

string rep(const string& s, int n) { string r; while (n-- > 0) r += s; return r; }
string train(int k) { return rep("11d11ddd", k - 1) + "11d11"; }
string raw(int k) { return "11d" + rep("1", 4 * k - 2); }
string uniform(int k) { return rep("1", 4 * k); }
string record(int j) { return "f8" + rep("7", j) + "e1"; }
string east(const string& w) {
  string r, v = "d" + w + "d";
  for (size_t i = 0; i + 1 < v.size(); i++)
    r += v[i] == 'd' ? (v[i + 1] == 'd' ? 'd' : 'c') : (v[i + 1] == 'd' ? '5' : '4');
  return r;
}
string terminal(int b, int theta) {
  return b ? "c" + rep("7", 2 * theta - 9) + "c7e1f70e1" : "f" + rep("7", 2 * theta - 2) + "e1c7ef";
}
const string COMMAND = "11ddd11d" + rep("1", 4958), RECEIVER = "c38771df" + rep("7", 2473);
const string CANDIDATE = "c7ee1" + record(2);
const string SHORT = terminal(1, 18) + "dd" + train(5);

int digit(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
int cell(const string& w, int i) { return digit(w[i / 4]) >> (3 - i % 4) & 1; }

// The row of digits lo, lo+1, ... with background outside. Bit i of word i/64 is cell i.
struct Row {
  long lo;                      // position of the first digit
  vector<Word> w;
  size_t from, to;              // all other words are background
  int phase;                    // steps modulo four
};
Word background(int phase) {    // 1101 is the word of the digit d, first cell in the lowest bit
  string c = "1101";
  for (int s = 0; s < phase; s++) {
    string n = c;
    for (int i = 0; i < 4; i++)
      n[i] = '0' + ((c[i] - '0') ^ ((c[(i + 3) % 4] - '0') | (c[(i + 1) % 4] - '0')));
    c = n;
  }
  Word r = 0;
  for (int i = 0; i < 64; i++) r |= Word(c[i % 4] - '0') << i;
  return r;
}
Word BG[4];

Row make(const string& digits, long lo, int margin) {
  // margin and length are rounded to words of 16 digits
  long pad = (margin + 31) / 16 * 16;
  Row r{lo - pad, vector<Word>((pad * 2 + digits.size() + 31) / 16, BG[0]), 0, 0, 0};
  for (size_t g = 0; g < digits.size(); g++) {
    size_t p = 4 * (g + pad);
    Word v = digit(digits[g]), m = (v >> 3 & 1) | (v >> 1 & 2) | (v << 1 & 4) | (v << 3 & 8);
    r.w[p / 64] = (r.w[p / 64] & ~(Word(15) << p % 64)) | m << p % 64;
  }
  r.from = pad / 16;
  r.to = (pad + digits.size() + 15) / 16;
  return r;
}
string digits(const Row& r) {   // the words from .. to, as digits
  string s;
  for (size_t i = r.from; i < r.to; i++)
    for (int g = 0; g < 16; g++) {
      int v = r.w[i] >> 4 * g & 15;
      s += "0123456789abcdef"[(v & 1) << 3 | (v & 2) << 1 | (v & 4) >> 1 | v >> 3];
    }
  return s;
}
long start(const Row& r) { return r.lo + 16 * long(r.from); }

void step(Row& r, vector<Word>& buf) {
  size_t a = r.from - 1, b = r.to + 1;
  if (a < 1 || b + 1 > r.w.size()) { puts("margin too small"); exit(1); }
  const Word* w = r.w.data();
  Word* o = buf.data();
  for (size_t i = a; i < b; i++)
    o[i] = w[i] ^ ((w[i] << 1 | w[i - 1] >> 63) | (w[i] >> 1 | w[i + 1] << 63));
  r.phase = (r.phase + 1) % 4;
  Word q = BG[r.phase];
  // Words left of a and right of b are background and are rewritten when needed.
  o[a - 1] = q; o[b] = q;
  r.w.swap(buf);
  while (a < b && r.w[a] == q) a++;
  while (b > a && r.w[b - 1] == q) b--;
  if (a == b) { a = r.from; b = a + 1; }
  r.from = a; r.to = b;
  // two words of background on either side suffice for the next step and the search
  for (int k = 1; k <= 3; k++) {
    if (a >= size_t(k)) r.w[a - k] = q;
    if (b + k - 1 < r.w.size()) r.w[b + k - 1] = q;
  }
}

// The ten cells of SHORT at S10, tested at 64 translates at a time.
Word FLIP[10];                  // all ones where the cell is zero
template <int J> inline Word at(const Word* w) {
  return J % 64 ? w[J / 64] >> J % 64 | w[J / 64 + 1] << (64 - J % 64) % 64 : w[J / 64];
}
bool ten(const Row& r) {
  // The translates that meet the words from .. to begin at most two words farther west.
  const Word *w = r.w.data(), *f = FLIP;
  size_t a = r.from - 2, b = r.to;
  Word any = 0;
  for (size_t i = a; i < b; i++)
    any |= (at<0>(w + i) ^ f[0]) & (at<4>(w + i) ^ f[1]) & (at<112>(w + i) ^ f[5]) &
           (at<115>(w + i) ^ f[6]) & (at<119>(w + i) ^ f[7]) & (at<123>(w + i) ^ f[9]);
  if (!any) return false;       // six of them already fail
  any = 0;
  for (size_t i = a; i < b; i++)
    any |= (at<0>(w + i) ^ f[0]) & (at<4>(w + i) ^ f[1]) & (at<21>(w + i) ^ f[2]) &
           (at<108>(w + i) ^ f[3]) & (at<109>(w + i) ^ f[4]) & (at<112>(w + i) ^ f[5]) &
           (at<115>(w + i) ^ f[6]) & (at<119>(w + i) ^ f[7]) & (at<122>(w + i) ^ f[8]) &
           (at<123>(w + i) ^ f[9]);
  return any != 0;
}
// All positions of the first size cells of SHORT, one by one.
vector<long> places(const Row& r, int size) {
  vector<long> found;
  for (long x = 64 * (long(r.from) - 5); x < 64 * long(r.to); x++) {
    int j = 0;
    while (j < size && int(r.w[(x + j) / 64] >> (x + j) % 64 & 1) == cell(SHORT, j)) j++;
    if (j == size) found.push_back(x + 4 * r.lo);
  }
  return found;
}

string trim(const string& s, long& lo) {
  size_t a = s.find_first_not_of('d');
  if (a == string::npos) { lo = 0; return ""; }
  lo += a;
  return s.substr(a, s.find_last_not_of('d') - a + 1);
}

struct Case { int row; string station, in; long y; string left; long leftAt; string out; long z; long t; };
long occurrences = 0, evolved = 0, skipped = 0;
struct Hit { int size; long s, x; };

string overlay(const string& a, long pa, const string& b, long pb, long& lo) {
  if (a.empty()) { lo = pb; return b; }
  if (b.empty()) { lo = pa; return a; }
  if (pa < pb) { lo = pa; return a + rep("d", pb - pa - a.size()) + b; }
  lo = pb; return b + rep("d", pa - pb - b.size()) + a;
}

// Evolve a case. In the exceptional encounters record the matches of both words.
bool run(const Case& c, bool exceptional, vector<Hit>* hits) {
  long lo, t = 0;
  string now = overlay(c.station, 0, c.in, c.y, lo);
  vector<Word> buf;
  auto evolve = [&](int ticks) {
    Row r = make(now, lo, ticks + 32);
    buf.assign(r.w.size(), 0);
    for (int s = 0; s < 4 * ticks; s++) {
      if (exceptional) {
        for (int size : {285, 304})
          for (long x : places(r, size)) hits->push_back({size, 4 * t + s, x});
      } else if (ten(r)) occurrences++;
      step(r, buf);
    }
    t += ticks; evolved += ticks;
    now = digits(r); lo = start(r);
    now = trim(now, lo);
  };
  now = trim(now, lo);
  while (t < c.t) {
    // The longest run of background separates the row into two parts A and B, or B is empty.
    size_t cut = 0, best = 0, n = 0;
    for (size_t i = 0; i < now.size(); i++) {
      n = now[i] == 'd' ? n + 1 : 0;
      if (n > best) best = n, cut = i + 1;
    }
    bool two = best >= GAP;
    string A = two ? now.substr(0, cut - best) : now, B = two ? now.substr(cut) : "";
    long pa = lo, pb = lo + cut;
    evolve(1);
    // Is this tick rest or translation by one digit on each of the two parts?
    bool free = false;
    for (int da = -1; da <= 1 && !free; da++) for (int db = -1; db <= 1 && !free; db++) {
      if (!two && db) continue;
      long l;
      if (overlay(A, pa + da, B, pb + db, l) != now || l != lo) continue;
      free = true;
      long jump = c.t - t;
      if (two && db < da)       // they approach each other: stop at a distance of GAP digits
        jump = std::min(jump, (pb + db - pa - da - long(A.size()) - GAP) / (da - db));
      if (jump <= 0) continue;
      now = overlay(A, pa + da + jump * da, B, pb + db + jump * db, lo);
      t += jump; skipped += jump;
    }
    if (!free || two) evolve(int(std::min(63L, c.t - t)));
  }
  long want;
  string end = overlay(c.left, c.leftAt, c.out, c.z, want);
  end = trim(end, want);
  return end == now && want == lo;
}

vector<Case> cases() {
  vector<Case> v;
  const long t = 65536;
  for (int j : {2, 18}) {
    string s = record(j); long y = j + 6;
    for (int k = 1; k <= 1250; k++) {
      for (const string& w : {train(k), raw(k), uniform(k)}) v.push_back({1, s, w, y, s, 0, train(k), y + 1 - t, t});
      v.push_back({2, s, east(train(k)), -8L * k - 12, s, 0, east(train(k)), t - 8 * k - 13, t});
    }
    v.push_back({3, s, COMMAND, y, "", 0, raw(1241 + j / 2), y + 1 - t, t});
  }
  for (int k = 5; k < 1241; k++)
    v.push_back({4, RECEIVER, east(train(k)), 1 - 8L * k, "", 0, uniform(1241 - k), 23 + 4 * k - t, t});
  v.push_back({5, RECEIVER, east(train(2)), -15, "", 0, COMMAND, 19 - t, t});
  v.push_back({6, RECEIVER, east(train(1243)), 1 - 8L * 1243, "", 0, east(train(2)), 1 - 8 * 1243 + t, t});
  const char* Q[] = {"c7c3f77777ef", "c71f870eee1", "c71dc77ef"};
  for (int c = 3; c <= 5; c++) for (int k = c + 1; k <= 1250; k++) {
    string s = Q[c - 3]; long y = s.size() + 2, u = c == 5 ? 64 : 32;
    v.push_back({7, s, train(k), y, "", 0, train(k - c), y + 8 * c - u, u});
  }
  for (int b = 0; b < 2; b++) for (int d = 8; d <= 1231; d++) for (int g : {2, 6}) {
    if (!(g == 6 ? d + 1 + 9 * b <= 1231 : b == 1 && d == 1231)) continue;
    long th = g + d, ka = 16 * th + 64, u = 1;
    while (u < 4 * ka) u *= 2;
    string low = b ? train(4) : "1", high = b ? train(4 + d) : "1dddddd" + train(d);
    string phi = rep("1", 4 * th - 2) + (b ? "ddd11" : "dddddddd1d1");
    string psi = b ? rep("1", 4 * th + 38) + "d11" : rep("1", 4 * th - 10) + "ddd" + rep("1", 12) + "d11";
    string e = terminal(b, th), r = record(2 + 16 * b);
    if (!b) {
      v.push_back({8, CANDIDATE, train(1), ka, record(2), 5, low, ka - u + 3, u});
      v.push_back({9, CANDIDATE, train(1 + d), ka, record(2), 5, high, ka - u + 3, u});
    }
    v.push_back({10, e, low, ka, "", 0, east(phi), u - ka - (b ? 34 : 2), u});
    v.push_back({11, e, high, ka, "", 0, east(uniform(g)), u - ka - (b ? 37 : 2), u});
    v.push_back({12, r, east(phi), -ka, "", 0, east(psi), u - ka - (b ? 39 : 0), u});
    v.push_back({13, r, east(uniform(g)), -ka, r, 0, east(train(g)), u - ka - 4 * g + 2, u});
    for (int j : {2, 18})
      v.push_back({14, record(j), east(psi), -ka, record(j), 0, east(train(th + 1 + 9 * b)), u - ka - 4 * th + (b ? -37 : 2), u});
  }
  return v;
}

int main(int argc, char** argv) {
  int part = argc > 2 ? atoi(argv[1]) : 0, parts = argc > 2 ? atoi(argv[2]) : 1;
  for (int p = 0; p < 4; p++) BG[p] = background(p);
  for (int i = 0; i < 10; i++) FLIP[i] = cell(SHORT, S10[i]) ? 0 : ~Word(0);
  vector<Case> all = cases();
  long count = 0, wrong = 0, rows[15] = {}, special = 0;
  for (size_t i = part; i < all.size(); i += parts) {
    const Case& c = all[i];
    bool exceptional = c.station == terminal(1, 18);
    vector<Hit> hits;
    bool ok = run(c, exceptional, &hits);
    if (exceptional) {
      special++;
      bool sixteen = c.in == train(16);
      printf("Terminal for 1 with parameter 18 and the train of %d particles:", sixteen ? 16 : 4);
      for (Hit h : hits) printf(" %d cells after %ld steps at cell %ld.", h.size, h.s, h.x);
      puts(hits.empty() ? " no match." : "");
      ok = ok && hits.size() == (sixteen ? 2 : 0);
      for (Hit h : hits) ok = ok && h.s == 1252 && h.x == 0;
    }
    count++; rows[c.row]++;
    if (!ok) { wrong++; printf("row %d, case %zu: wrong\n", c.row, i); }
  }
  printf("%ld of %zu cases, by row:", count, all.size());
  for (int k = 1; k <= 14; k++) printf(" %ld", rows[k]);
  printf("\n%ld ticks evolved, %ld skipped in flight.\n", evolved, skipped);
  printf("%ld last rows differ from the tables. The ten cells occur at %ld steps of the %ld other cases.\n",
         wrong, occurrences, count - special);
  return wrong || occurrences;
}
