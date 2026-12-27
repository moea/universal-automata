// Exact search for two-column, two-tick Rule 54 codes of arbitrary
// vertical period. Each row stores two bits for zero, then two for one.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <queue>
#include <vector>

using namespace std;
constexpr int N = 1 << 16;
using Row = array<int, 2>;
struct Rule {
    int table[2][2][2][2][2];
    explicit Rule(int n) {
        for (int i = 0; i < 32; ++i) {
            int m=i>>4, l=i>>3&1, r=i>>2&1, u=i>>1&1, d=i&1;
            int k = l+r+u+d;
            if (k > 2 || (k == 2 && l == r)) ++k;
            table[m][l][r][u][d] = (n >> (6*m+k)) & 1;
        }
    }
    int cell(int m, int l, int r, int u, int d) const {
        return table[m][l][r][u][d];
    }
};

int exchange(int n) {
    const int flipped[] = {11,10,8,9,7,6,5,4,2,3,1,0};
    int v = 0;
    for (int i=0; i<12; ++i) v |= (1-((n>>flipped[i])&1)) << i;
    return v;
}

// The first intermediate column depends only on left and middle,
// the second only on middle and right. Store those four-case tables.
Row first(const Rule &f, int a, int b, int c) {
    Row result{};
    for (int x=0; x<2; ++x) for (int y=0; y<2; ++y) {
        int i=2*x, j=2*y;
        auto bit=[](int v, int k){ return (v>>k)&1; };
        result[0] |= f.cell(bit(b,j),bit(b,i+1),bit(b,j+1),bit(a,j),bit(c,j)) << (i+y);
        result[1] |= f.cell(bit(b,i+1),bit(b,i),bit(b,j),bit(a,i+1),bit(c,i+1)) << (i+y);
    }
    return result;
}

// Check one column of the middle row at time two for all source triples.
bool matches(const Rule &f, int row, int col, int up, Row mid, int down) {
    for (int i=0; i<8; ++i) {
        int x=i>>1, y=i&3;
        int k=col ? y : x;
        int out=f.cell(mid[col]>>k&1, mid[1-col]>>x&1, mid[1-col]>>y&1,
                       up>>k&1, down>>k&1);
        if (out != (row >> (col+2*((54>>i)&1)) & 1)) return false;
    }
    return true;
}

// Vertices are four overlapping rows. A fifth row determines and
// validates the middle row. A useful cycle must distinguish 0 and 1.
struct Graph {
    vector<unsigned> edges = vector<unsigned>(N);
    vector<int> order = vector<int>(N), low = vector<int>(N), stack;
    vector<int> component = vector<int>(N,-1);
    int seq=0;
    static int next(int v, int b) { return ((v<<4)|b)&(N-1); }
    static bool sensitive(int v) { return (v&3) != ((v>>2)&3); }
    int visit(int v) {
        order[v]=low[v]=++seq;
        stack.push_back(v);
        for (unsigned s=edges[v]; s; s&=s-1) {
            int w=next(v,__builtin_ctz(s));
            if (!order[w]) {
                int start=visit(w);
                if (start>=0) return start;
                low[v]=min(low[v],low[w]);
            } else if (component[w]<0) low[v]=min(low[v],order[w]);
        }
        if (order[v]==low[v]) {
            int count=0, start=-1, w;
            do {
                w=stack.back(); stack.pop_back();
                component[w]=v;
                ++count;
                if (sensitive(w)) start=w;
            } while (w!=v);
            if (count>1 || (next(v,v&15)==v && (edges[v]>>(v&15)&1))) return start;
        }
        return -1;
    }
    vector<int> cycle(int start) const {
        queue<int> q;
        vector<int> prev(N,-1);
        q.push(start);
        while (!q.empty()) {
            int v=q.front(); q.pop();
            for (unsigned s=edges[v]; s; s&=s-1) {
                int w=next(v,__builtin_ctz(s));
                if (w==start) {
                    vector<int> path;
                    for (int u=v; u>=0; u=prev[u]) path.push_back(u&15);
                    reverse(path.begin(),path.end());
                    return path;
                }
                if (component[w]==component[start] && prev[w]<0) {
                    q.push(w);
                    prev[w]=v;
                }
            }
        }
        assert(false);
        return {};
    }
};

vector<int> search(int n) {
    Rule f(n);
    Graph g;
    array<Row,4096> data;
    for (int i=0;i<4096;++i) data[i]=first(f,i>>8,i>>4&15,i&15);
    // Cache the admissible down tables for each up and middle table.
    for (int bcd=0;bcd<4096;++bcd) {
        int c=(bcd>>4)&15;
        Row mid=data[bcd];
        // Each column must be able to see the far source through
        // its horizontal neighbour, independently of up and down.
        if ((c&3)!=(c>>2)) {
            if (((c^(c>>2))&1) && (((mid[1]^(mid[1]>>1))&5)!=5)) continue;
            if (((c^(c>>2))&2) && (((mid[0]^(mid[0]>>2))&3)!=3)) continue;
        }
        int cache[2][16];
        for (auto &line : cache) fill(line,line+16,-1);
        for (int a=0;a<16;++a) {
            Row up=data[(a<<8)|(bcd>>4)];
            unsigned allowed=65535;
            for (int j=0;j<2 && allowed;++j) {
                int &ok=cache[j][up[j]];
                if (ok<0) {
                    ok=0;
                    for (int e=0;e<16;++e) {
                        int down=data[((bcd&255)<<4)|e][j];
                        if (matches(f,c,j,up[j],mid,down)) ok|=1<<e;
                    }
                }
                allowed &= ok;
            }
            g.edges[(a<<12)|bcd]=allowed;
        }
    }
    for (int v=0;v<N;++v) if (!g.order[v] && g.edges[v] && Graph::sensitive(v)) {
        int start=g.visit(v);
        if (start>=0) return g.cycle(start);
    }
    return {};
}

int main() {
    for (int n=0;n<4096;++n) if (n<=exchange(n)) {
        auto code=search(n);
        if (code.empty()) continue;
        printf("%d ",n);
        for (int row : code) printf("%x",row);
        puts("");
        fflush(stdout);
    }
}
