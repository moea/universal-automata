// c++ -O3 -std=c++17 data/search/period2.cpp -o /tmp/ca-rows-search
// /tmp/ca-rows-search > /tmp/ca-rows-witnesses.txt
//
// Search all 4096 rules. A row has one letter at each space and time parity.
// Letter a is the current source bit, b the bit to its right, A and B
// their complements. Output words are read downwards, repeated forever.
// They are ordered by (time, x) mod 2 = (0,1), (0,0), (1,1), (1,0).
// Row zero displays a for all odd x at even times. Every vertical period
// is allowed. No bound on period or filtering by existing results.
#include <algorithm>
#include <array>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;

constexpr char alphabet[] = "01aAbB";
using Row = array<int,4>;
int pixel(int letter, int a, int b) {
    int values[] = {0,1,a,1-a,b,1-b};
    return values[letter];
}
int update(int n, int a, int u, int r, int d, int l) {
    int indices[] = {0,1,2+(u==d),4,5};
    return (n >> (6*a + indices[u+r+d+l])) & 1;
}
bool works(int n, int mid, int side, int next, int up, int down) {
    for (int w = 0; w < 16; ++w) {
        int l=w>>3, a=w>>2&1, b=w>>1&1, r=w&1;
        int actual = update(n,pixel(mid,a,b),pixel(up,a,b),pixel(side,b,r),
                            pixel(down,a,b),pixel(side,l,a));
        if (actual != pixel(next,a^(l|b),b^(a|r))) return false;
    }
    return true;
}
vector<Row> search(int n) {
    // In a valid periodic code, (x,t+1) depends on a iff (x+1,t)
    // does. Indeed, dependence on a requires access to the source bit
    // at x-1, available only through the horizontal neighbour of opposite
    // parity. Applying this twice gives equivalence. The same holds for b
    // using x+2. Letter/2 records the dependence (none, a or b).
    bool valid[6][6][6][6][6] = {};
    bool possible[6][6][6] = {};
    for (int m=0;m<6;++m) for (int s=0;s<6;++s) for (int z=0;z<6;++z) {
        if (s/2 != z/2) continue;
        for (int u=0;u<6;++u) for (int d=0;d<6;++d) {
            valid[m][s][z][u][d] = works(n,m,s,z,u,d);
            possible[m][s][z] |= valid[m][s][z][u][d];
        }
    }
    vector<Row> rows;
    for (int a=0;a<6;++a) for (int b=0;b<6;++b)
    for (int c=0;c<6;++c) for (int d=0;d<6;++d) {
        Row m = {a,b,c,d};
        int i=0;
        for (;i<4;++i) if (!possible[m[i]][m[i^1]][m[i^2]]) break;
        if (i==4) rows.push_back(m);
    }
    // The edge (u,m) -> (m,d) means that the middle row works.
    int k = rows.size();
    vector<vector<int>> edges(k*k);
    for (int u=0;u<k;++u) for (int m=0;m<k;++m) for (int d=0;d<k;++d) {
        const Row& r = rows[m];
        int i=0;
        for (;i<4;++i)
            if (!valid[r[i]][r[i^1]][r[i^2]][rows[u][i]][rows[d][i]]) break;
        if (i==4) edges[k*u+m].push_back(k*m+d);
    }
    // A vertical period is a closed walk. Find a shortest one through
    // a vertex displaying a on odd columns in the initial phase.
    vector<Row> best;
    for (int start=0;start<k*k;++start) {
        if (rows[start/k][0]!=2 || edges[start].empty()) continue;
        vector<int> parent(k*k,-2);
        parent[start]=-1;
        queue<int> q;
        q.push(start);
        bool done=false;
        while (!q.empty() && !done) {
            int v=q.front(); q.pop();
            for (int w:edges[v]) {
                if (w==start) {
                    vector<Row> path;
                    for (int j=v;j!=-1;j=parent[j]) path.push_back(rows[j/k]);
                    reverse(path.begin(),path.end());
                    if (best.empty() || path.size()<best.size()) best=path;
                    done=true;
                    break;
                }
                if (parent[w]==-2) {parent[w]=v; q.push(w);}
            }
        }
    }
    return best;
}
int main() {
    for (int n=0;n<4096;++n) {
        auto code=search(n);
        if (code.empty()) continue;
        cout<<n;
        for (int i=0;i<4;++i) {
            cout<<' ';
            for (auto row:code) cout<<alphabet[row[i]];
        }
        cout<<'\n';
    }
}
