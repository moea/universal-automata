// All direct encodings of Rule 54 with one column per source site, one host
// step per generation and at most two column types, for every vertical period.
//
//   c++ -O3 -std=c++17 column_codes.cpp -o column_codes
//   ./column_codes 0 4096
//
// The state at (i,Y) in generation k may be any function of the source triple
// at i that depends on Y, on i mod 2 and on k mod 2. A line is described by
// four such functions, for (i,k) = (0,0), (1,0), (0,1) and (1,1) modulo two,
// each a word of eight bits indexed by 4l+2m+r. The program first lists the
// lines that can be the middle one of three lines for which one host step
// gives one generation, together with the numbers of live vertical neighbours
// that each of the 32 entries admits. Encodings are the closed walks in the
// graph whose vertices are pairs of adjacent lines. A rule is printed if one
// closed walk passes, for each of the four functions, a line in which it is the
// source bit of the column or the complement. A message is written if this
// holds for some of the four functions only. Output: the smaller rule number of the class in Wolfram's
// numbering, the number of lines and the number that remain after pruning.
// About one minute for all rules. Ranges may be run side by side.
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <cstring>
using namespace std;
typedef unsigned U;
int entry(int c,int l,int r,int v){int k=l+r+v; static const int B[6]={0,2,6,3,7,8}, Sv[6]={1,4,9,5,10,11};
  int j; if(k==0)j=0; else if(k==1)j=1; else if(k==2) j=(l==r)?3:2; else if(k==3)j=4; else j=5; return c?Sv[j]:B[j];}
int f54(int l,int m,int r){return m^(l|r);}
int dual(int n){static const int to[12]={11,8,10,5,7,3,9,4,1,6,2,0};int v=0;for(int i=0;i<12;i++)v|=(1-((n>>to[i])&1))<<i;return v;}
struct T{unsigned char z,A[3];};
int main(int argc,char**argv){
  int lo=atoi(argv[1]),hi=atoi(argv[2]);
  int ent[2][2][2][3]; for(int c=0;c<2;c++)for(int l=0;l<2;l++)for(int r=0;r<2;r++)for(int v=0;v<3;v++)ent[c][l][r][v]=entry(c,l,r,v);
  int li[8][2],ri[8][2],nt[8][2][2];
  for(int t=0;t<8;t++){int l=t>>2,c=t>>1&1,r=t&1;for(int L=0;L<2;L++)li[t][L]=4*L+2*l+c;for(int R=0;R<2;R++)ri[t][R]=4*c+2*r+R;
    for(int L=0;L<2;L++)for(int R=0;R<2;R++)nt[t][L][R]=4*f54(L,l,c)+2*f54(l,c,r)+f54(c,r,R);}
  static vector<T> tab[65536]; size_t maxR=0;
  for(int n=lo;n<hi;n++){ if(n>dual(n))continue;
    int out[2][2][2]; for(int c=0;c<2;c++)for(int l=0;l<2;l++)for(int r=0;r<2;r++){out[c][l][r]=0;for(int v=0;v<3;v++)out[c][l][r]|=((n>>ent[c][l][r][v])&1)<<v;}
    for(int ms=0;ms<65536;ms++){tab[ms].clear();int m=ms>>8,s=ms&255;
      int M[8][3],V[8][3];bool F[8][3];bool good=true;
      for(int t=0;t<8&&good;t++){bool any=false;for(int v=0;v<3;v++){int mk=0,vl=0;bool f=true;
          for(int L=0;L<2&&f;L++)for(int R=0;R<2;R++){int o=out[m>>t&1][s>>li[t][L]&1][s>>ri[t][R]&1]>>v&1;int b=nt[t][L][R];
            if(mk>>b&1){if((vl>>b&1)!=o){f=false;break;}}else{mk|=1<<b;vl|=o<<b;}}
          F[t][v]=f;M[t][v]=mk;V[t][v]=vl;any|=f;}
        good=any;}
      if(!good)continue;
      // z is determined on reachable next triples; 54 is surjective on triples so all bits get set
      struct St{int t,mk,vl;};vector<St> st;st.push_back({0,0,0});bool seen[256]={};
      while(!st.empty()){St x=st.back();st.pop_back();if(x.t==8){if(x.mk!=255)abort();seen[x.vl]=true;continue;}
        for(int v=0;v<3;v++)if(F[x.t][v]){if((x.mk&M[x.t][v])&(x.vl^V[x.t][v]))continue;st.push_back({x.t+1,x.mk|M[x.t][v],x.vl|V[x.t][v]});}}
      for(int z=0;z<256;z++)if(seen[z]){T q;q.z=z;for(int v=0;v<3;v++){q.A[v]=0;for(int t=0;t<8;t++)if(F[t][v]&&!((z^V[t][v])&M[t][v]))q.A[v]|=1<<t;}tab[ms].push_back(q);}
    }
    auto find=[&](int m,int s,int z)->const T*{for(auto&q:tab[m<<8|s])if(q.z==z)return &q;return nullptr;};
    // row state: a=(even i, k even) b=(odd, k even) c=(even, k odd) d=(odd,k odd)
    struct R{U b,al[3];int read;}; vector<R> rows;
    for(int a=0;a<256;a++)for(int b=0;b<256;b++){auto&X=tab[a<<8|b];auto&Y=tab[b<<8|a];if(X.empty()||Y.empty())continue;
      for(auto&x:X)for(auto&y:Y){int c=x.z,d=y.z;auto*p=find(c,d,a);if(!p)continue;auto*q=find(d,c,b);if(!q)continue;
        R r;r.b=(U)a<<24|(U)b<<16|(U)c<<8|d;for(int v=0;v<3;v++)r.al[v]=(U)x.A[v]<<24|(U)y.A[v]<<16|(U)p->A[v]<<8|q->A[v];
        r.read=0;int k=0;for(int e:{a,b,c,d})r.read|=(e==0xCC||e==0x33)<<k++;rows.push_back(r);}}
    size_t r0=rows.size();maxR=max(maxR,r0);
    auto cons=[&](const R&c,U u,U&need,U&may){need=~((c.al[0]&~u)|(c.al[1]&u));may=(c.al[1]&~u)|(c.al[2]&u);};
    for(;;){int any=0;for(auto&r:rows)any|=r.read;if(!any){rows.clear();break;}
      vector<R> kept;for(auto&c:rows){bool g=false;for(auto&u:rows){U need,may;cons(c,u.b,need,may);if(need&~may)continue;
        for(auto&d:rows)if(!(need&~d.b)&&!(d.b&~may)){g=true;break;}if(g)break;}if(g)kept.push_back(c);}
      if(kept.size()==rows.size())break;rows.swap(kept);}
    if(rows.empty())continue;
    size_t z=rows.size();
    if(z>8000){fprintf(stderr,"rule %d too many rows %zu\n",n,z);continue;}
    size_t N=z*z;vector<int> ord(N,0),low(N,0);vector<char> on(N,0);vector<int> stk;int seq=0;
    vector<vector<int>> succ(N);
    auto gen=[&](size_t v){vector<int> e;U need,may;cons(rows[v%z],rows[v/z].b,need,may);if(need&~may)return e;
      for(size_t k=0;k<z;k++)if(!(need&~rows[k].b)&&!(rows[k].b&~may))e.push_back((v%z)*z+k);return e;};
    bool found=false,partial=false;struct Fr{size_t v;size_t i;};
    for(size_t s=0;s<N&&!found;s++){if(ord[s])continue;vector<Fr> cs;cs.push_back({s,0});ord[s]=low[s]=++seq;stk.push_back(s);on[s]=1;succ[s]=gen(s);
      while(!cs.empty()&&!found){size_t v=cs.back().v;if(cs.back().i<succ[v].size()){int w=succ[v][cs.back().i++];
          if(!ord[w]){ord[w]=low[w]=++seq;stk.push_back(w);on[w]=1;succ[w]=gen(w);cs.push_back({(size_t)w,0});}
          else if(on[w])low[v]=min(low[v],ord[w]);}
        else{ if(low[v]==ord[v]){size_t cnt=0;int rd=0;int w;do{w=stk.back();stk.pop_back();on[w]=0;cnt++;rd|=rows[w%z].read;}while((size_t)w!=v);
            bool self=false;for(int e:succ[v])self|=(size_t)e==v; if(rd&&(cnt>1||self)){if(rd==15)found=true;else partial=true;}}
          cs.pop_back();if(!cs.empty())low[cs.back().v]=min(low[cs.back().v],low[v]);}}}
    if(partial&&!found)fprintf(stderr,"rule %d: closed walks exist, but none shows the source bit in every column and phase\n",n);
    if(found){printf("%d %zu %zu\n",n,r0,z);fflush(stdout);}
  }
  fprintf(stderr,"range %d-%d max rows %zu\n",lo,hi,maxR);
}
