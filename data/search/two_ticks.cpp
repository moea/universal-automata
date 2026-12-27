// Compile with c++ -O3 -std=c++17 data/search/two_ticks.cpp -o search
// Run ./search to try all exchange classes. Columns 2i and 2i+1 encode
// one source bit at time 2t. The first column may depend on (i+t)%2,
// the second is a fixed spacer. Neither the vertical period nor the
// contents of these columns is specified. Output gives one witness as
// the four data words (odd 0, odd 1, even 0, even 1) and spacer.
#include <algorithm>
#include <array>
#include <cstdio>
#include <queue>
#include <vector>
using namespace std;

int exchange(int n) {
    int to[] = {11,10,8,9,7,6,5,4,2,3,1,0}, v=0;
    for (int i=0;i<12;i++) v |= (1-(n>>to[i]&1))<<i;
    return v;
}

int entry(int m,int l,int r,int vertical) {
    int k=l+r+vertical;
    return 6*m+k+(k>2 || (k==2 && l==r));
}
int bit(int u,int i) { return (u>>i)&1; }

// A row records 17 bits. At the first tick data depends only on phase
// p and middle bit m. The intermediate spacer depends on p,m,r.
struct Row {
    unsigned bits;
    unsigned allow[3]={}; // for each of the 17 positions, allowed vertical sums
    int data(int p,int m) const { return bit(bits,2*p+m); }
    int spacer() const { return bit(bits,4); }
    int mid(int p,int m) const { return bit(bits,5+2*p+m); }
    int bridge(int p,int m,int r) const { return bit(bits,9+4*p+2*m+r); }
    bool readable() const { return data(1,0)!=data(1,1); }

    bool prepare(int n) {
        // Require all combinations giving this same vertical pair to work.
        array<int,17> possible;
        possible.fill(7);
        auto require=[&](int i,int m,int l,int r,int target) {
            for (int k=0;k<3;k++)
                if (bit(n,entry(m,l,r,k))!=target) possible[i]&=~(1<<k);
            return possible[i]!=0;
        };
        for (int p=0;p<2;p++) for (int m=0;m<2;m++) {
            if (!require(2*p+m,data(p,m),spacer(),spacer(),mid(p,m))) return false;
            for (int r=0;r<2;r++) {
                if (!require(4,spacer(),data(p,m),data(1-p,r),bridge(p,m,r))) return false;
                if (!require(9+4*p+2*m+r,bridge(p,m,r),mid(p,m),mid(1-p,r),spacer())) return false;
                for (int l=0;l<2;l++) {
                    int next=data(1-p,m^(l|r));
                    if (!require(5+2*p+m,mid(p,m),bridge(1-p,l,m),bridge(p,m,r),next))
                        return false;
                }
            }
        }
        for (int i=0;i<17;i++) for (int k=0;k<3;k++) allow[k] |= bit(possible[i],k)<<i;
        return true;
    }
};

vector<Row> choices(int n) {
    vector<Row> rows;
    for (int a=0;a<32;a++) {
        // Guess the number of live spacer neighbours above and below.
        // It fixes every value of the intermediate spacer.
        vector<unsigned> seen;
        for (int k=0;k<3;k++) {
            Row w{unsigned(a)};
            for (int p=0;p<2;p++) for (int m=0;m<2;m++) for (int r=0;r<2;r++) {
                int j=entry(w.spacer(),w.data(p,m),w.data(1-p,r),k);
                w.bits |= bit(n,j)<<(9+4*p+2*m+r);
            }
            if (find(seen.begin(),seen.end(),w.bits)!=seen.end()) continue;
            seen.push_back(w.bits);
            for (unsigned g=0;g<16;g++) {
                Row row{w.bits|(g<<5)};
                if (row.prepare(n)) rows.push_back(row);
            }
        }
    }
    return rows;
}

// Given the upper row, the centre row fixes or frees each bit of the
// lower row independently. Scan the surviving row labels for matches.
struct Constraint {
    unsigned need, may;
    Constraint(const Row &c,unsigned u) {
        need=~((c.allow[0]&~u)|(c.allow[1]&u))&((1<<17)-1);
        may=(c.allow[1]&~u)|(c.allow[2]&u);
    }
    bool feasible() const { return !(need&~may); }
    bool matches(unsigned d) const { return !(d&~may) && !(~d&need); }
};

void search(int n) {
    vector<Row> rows=choices(n);
    for (;;) {
        if (none_of(rows.begin(),rows.end(),[](auto &r){return r.readable();})) return;
        vector<Row> kept;
        for (auto &c:rows) for (auto &u:rows) {
            Constraint cond(c,u.bits);
            if (!cond.feasible()) continue;
            if (any_of(rows.begin(),rows.end(),[&](auto &d){return cond.matches(d.bits);})) {
                kept.push_back(c);
                break;
            }
        }
        if (kept.size()==rows.size()) break;
        rows.swap(kept);
    }
    int z=rows.size();
    vector<vector<int>> edges(z*z);
    for (int i=0;i<z;i++) for (int j=0;j<z;j++) {
        Constraint cond(rows[j],rows[i].bits);
        if (!cond.feasible()) continue;
        for (int k=0;k<z;k++) if (cond.matches(rows[k].bits))
            edges[i*z+j].push_back(j*z+k);
    }
    // A vertical period is exactly a cycle through a readable row.
    for (int start=0;start<z*z;start++) {
        if (edges[start].empty() || !rows[start/z].readable()) continue;
        vector<int> parent(z*z,-2);
        parent[start]=-1;
        queue<int> q;
        q.push(start);
        while (!q.empty()) {
            int p=q.front();
            q.pop();
            for (int v:edges[p]) {
                if (v==start) {
                    vector<int> path;
                    for (int j=p;j!=-1;j=parent[j]) path.push_back(j/z);
                    reverse(path.begin(),path.end());
                    printf("%d",n);
                    for (int index:{2,3,0,1,4}) {
                        printf(" ");
                        for (int j:path) printf("%d",bit(rows[j].bits,index));
                    }
                    puts("");
                    return;
                }
                if (parent[v]==-2) {
                    parent[v]=p;
                    q.push(v);
                }
            }
        }
    }
}

int main() {
    for (int n=0;n<4096;n++) if (n<=exchange(n)) search(n);
}
