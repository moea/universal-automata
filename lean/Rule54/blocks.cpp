// Exact binary block embeddings of elementary Rule 54 into elementary CAs.
// The least significant bit is the leftmost cell. Positive drift means
// the encoded output begins to the right of the original block boundary.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;

struct ECA {
    int rule;
    std::array<Word, 8> bit;
    explicit ECA(int r) : rule(r) {
        for (int i = 0; i < 8; ++i) bit[i] = -Word((r >> i) & 1);
    }

    Word tick(Word x, int width) const {
        Word l = (x << 1) | (x >> (width - 1));
        Word r = (x >> 1) | (x << (width - 1));
        Word a = (r & bit[1]) | (~r & bit[0]);
        Word b = (r & bit[3]) | (~r & bit[2]);
        Word c = (r & bit[5]) | (~r & bit[4]);
        Word d = (r & bit[7]) | (~r & bit[6]);
        return ((~l & ((~x & a) | (x & b))) | (l & ((~x & c) | (x & d))))
               & ((Word(1) << width) - 1);
    }

    Word run(Word x, int width, int time) const {
        for (int i = 0; i < time; ++i) x = tick(x, width);
        return x;
    }
};

Word readAt(Word x, int width, int drift) {
    int k = (drift % width + width) % width;
    return ((x >> k) | (x << (width - k))) & ((Word(1) << width) - 1);
}

std::string show(Word x, int w) {
    std::string s;
    for (int i = 0; i < w; ++i) s += '0' + ((x >> i) & 1);
    return s;
}

// Independent scalar test on every source word covering the backward
// cone of one entire output block. Never rely on small rings for acceptance.
bool exact(int rule, int w, int t, int drift, Word p, Word q, Word out0, Word out1) {
    int before = (t - drift + w - 1) / w;
    int after = (t + drift + w - 1) / w;
    int length = before + 1 + after;
    for (int input = 0; input < (1 << length); ++input) {
        std::vector<int> row(w * length);
        for (int j = 0; j < length; ++j) {
            Word block = ((input >> j) & 1) ? q : p;
            for (int i = 0; i < w; ++i) row[j*w+i] = (block >> i) & 1;
        }
        for (int k = 1; k <= t; ++k) {
            int left = row[k-1];
            for (int i = k; i < w*length-k; ++i) {
                int triple = 4*left + 2*row[i] + row[i+1];
                left = row[i];
                row[i] = (rule >> triple) & 1;
            }
        }
        int m = (input >> before) & 1;
        int l = (input >> (before-1)) & 1;
        int r = (input >> (before+1)) & 1;
        Word target = (m ^ (l | r)) ? out1 : out0;
        for (int i = 0; i < w; ++i)
            if (row[before*w+drift+i] != int((target >> i) & 1)) return false;
    }
    return true;
}

void search(const ECA &f, int w, int maxTime) {
    // 111 and 000 both map to 000, so the image of the 1-word (q)
    // on a ring fixes the 0-word (p) uniquely, including for shifting codes.
    int count = 1 << w;
    std::vector<int> images(count);
    for (int q = 0; q < count; ++q) images[q] = f.run(q,w,w);
    for (int t = w; t <= maxTime; ++t) {
        for (int q = 0; q < count; ++q) {
            int x = images[q];
            for (int drift = w-t; drift <= t-w; ++drift) {
                int p = readAt(x,w,drift);
                if (p == q || images[p] != x) continue;
                // 001 maps to 111 on a ring of three source cells.
                Word a = p | (Word(p) << w) | (Word(q) << (2*w));
                Word b = q | (Word(q) << w) | (Word(q) << (2*w));
                if (readAt(f.run(a,3*w,t),3*w,drift) != b) continue;
                if (exact(f.rule,w,t,drift,p,q,p,q))
                    std::cout << f.rule << ' ' << w << ' ' << t << ' ' << drift
                              << ' ' << show(p,w) << ' ' << show(q,w) << std::endl;
            }
        }
        if (t < maxTime)
            for (int &x : images) x = f.tick(x,w);
    }
}

// Permit different input and output codes. All pairs are considered.
// Uniform 0 and 1 have the same image. A repeating 001 determines
// the word for 1 in the new code. These constraints hold before drift
// correction, so we can test them just once per pair and delay.
void transitions(const ECA &f, int w) {
    int count = 1 << w;
    std::vector<int> images(count);
    for (int q=0; q<count; ++q) images[q]=f.tick(q,w);
    for (int t=1; t<=3*w; ++t) {
        for (int p=0; p<count; ++p) for (int q=0; q<count; ++q) {
            if (p==q || images[p]!=images[q]) continue;
            Word a=p | (Word(p)<<w) | (Word(q)<<(2*w));
            Word result=f.run(a,3*w,t);
            Word b=result & (count-1);
            if (b==Word(images[p]) || result!=(b | (b<<w) | (b<<(2*w)))) continue;
            // The first and last sensitive offsets in a block can change
            // by at most w-1, widening the possible drift by that amount.
            for (int drift=1-t; drift<=t-1; ++drift) {
                Word out0=readAt(images[p],w,drift), out1=readAt(b,w,drift);
                if (exact(f.rule,w,t,drift,p,q,out0,out1))
                    std::cout << f.rule << ' ' << w << ' ' << t << ' ' << drift
                              << ' ' << show(p,w) << ' ' << show(q,w)
                              << ' ' << show(out0,w) << ' ' << show(out1,w) << '\n';
            }
        }
        for (int &x : images) x = f.tick(x,w);
    }
}

int main(int argc, char **argv) {
    if (argc==2 && std::string(argv[1])=="--phases") {
        std::cout << "rule width ticks drift zero one next_zero next_one\n";
        for (int w=1; w<=8; ++w)
            for (int rule=0; rule<256; ++rule) transitions(ECA(rule),w);
        return 0;
    }
    if (argc!=1) {
        std::cerr << "Usage: blocks [--phases]\n";
        return 2;
    }
    std::cout << "rule width ticks drift zero one\n";
    for (int w = 1; w <= 18; ++w) {
        int last = w <= 10 ? 4*w : w <= 14 ? 2*w : w;
        for (int rule = 0; rule < 256; ++rule) search(ECA(rule), w, last);
        std::cerr << "finished width " << w << ", ticks " << w << ".." << last << '\n';
    }
    return 0;
}
