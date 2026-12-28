// Rule 81 on a cylinder, with one cell toggled per component.
// Input is the 78 original coordinates, as supplied by one_edit.py.
// Coordinates (X,Y) in Naszvadi's orientation. 64 consecutive Y per lane.
// The finite horizontal interval shrinks by one at both ends every step,
// so every observed value is exact on the infinite periodic input.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>

using Row = uint64_t;
constexpr int ticks = 520, target = 132, left = target - ticks, lengthX = 2*ticks+1;
std::array<Row,128> tile{};

template<size_t N>
bool works(int first, int y, const char (&seed)[N], int x2 = -1, int y2 = 0) {
    constexpr int lanes = int(N-1);
    using Column = std::array<Row,lanes>;
    std::array<Column,lengthX> a, b;
    auto *s = a.data(), *out = b.data();
    for(int j = 0; j < lengthX; ++j) {
        const int x = j + left;
        Row m = x < 0 ? 0 : tile[x%128];
        if(x >= first && (x-first)%128 == 0) m ^= Row(1)<<y;
        if(x2>=0 && x >= x2 && (x-x2)%128 == 0) m ^= Row(1)<<y2;
        if(x == 0 || x == 1) m |= Row(7)<<2;
        for(int k = 0; k < lanes; ++k)
            s[j][k] = m | (Row(x==2 && seed[k]=='1')<<3);
    }
    for(int t = 0; t <= ticks; ++t) {
        if(t==4 || t==ticks) {
            for(int k = 0; k < lanes; ++k) {
                const bool u = seed[k]=='1';
                const bool v = seed[(k+1)%lanes]=='1' || seed[(k+lanes-1)%lanes]=='1';
                bool want = t==4 ? u : (u!=v);
                if(((s[(t==4 ? 4 : target)-left][k]>>3)&1)!=want) return false;
            }
        }
        if(t==ticks) break;
        for(int j = t+1; j < lengthX-1-t; ++j) {
            for(int k = 0; k < lanes; ++k) {
                Row c=s[j][k], w=s[j-1][k], e=s[j+1][k];
                Row n=(c<<1) | (s[j][(k+lanes-1)%lanes]>>63);
                Row d=(c>>1) | (s[j][(k+1)%lanes]<<63);
                Row three=((w^e)&n&d) | ((n^d)&w&e);
                out[j][k]=~(w|e|n|d) | (~c&three);
            }
        }
        std::swap(s,out);
    }
    return true;
}

int main() {
    int x,y,n=0;
    while(std::cin>>x>>y) {
        assert(0<=x && x<128 && 0<=y && y<64);
        assert(!(tile[x] & (Row(1)<<y)));
        tile[x]|=Row(1)<<y;
        ++n;
    }
    assert(n==78);
    assert(!works(999,0,"001"));
    assert(works(30,22,"00010111",49,20));
    // x=0..127 edits every original tile, including its cap fragment.
    // x=4..131 instead edits each full block while fixing the initial cap.
    std::array<int,3> counts{};
    for(x=0; x<132; ++x) for(y=0; y<64; ++y) {
        ++counts[0];
        if(!works(x,y,"001")) continue;
        ++counts[1];
        if(!works(x,y,"011")) continue;
        ++counts[2];
        std::cout<<"survivor "<<x<<" "<<y<<"\n";
    }
    std::cout<<"Candidates before and after 001 and 011";
    for(auto c : counts) std::cout<<" "<<c;
    std::cout<<"\n";
    assert(counts[0]==8448 && counts[1]==284 && counts[2]==0);
}
