// Verify the Rule 453 or 461 tiles independently from the route search.
// Input: M G, then a count and x y pairs, first gate, then pass.
// Compile with c++ -O3 -std=c++17 data/replay461.cpp -o replay
// Run ./replay 453 < data/tiles/453.txt. Without an argument use 461.
//
// Assembly argument. Give each receiver its catalysts and its two
// INCOMING messages, even though the messages at time -32 are still
// located inside the adjacent senders. Each trajectory is an exact
// sparse evolution on the infinite blinking plane. Outside the update
// halo no cell can deviate from that plane. At every tick two distinct
// trajectories are separated by more than two in Manhattan distance.
// Their union therefore evolves as the disjoint union of their updates.
//
// In local coordinates east enters the north input of the neighbour
// rotated counterclockwise, and south enters west after a clockwise turn.
// The connector equalities identify this union at the endpoints with
// the square-block layouts of two successive full street configurations.
// The 2-by-2 grouping gives simulation side 4M and time G.
// We also verify that the two cells straddling each seam only see
// a free crossing of H or the quiet toggling plane. Thus the argument
// provides films for BlinkTiles even without enumerating 128 runs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Point=pair<int,int>;
using Shape=set<Point>;
const Shape H={{0,1},{1,0},{1,2},{2,1},{2,3},{3,2},{3,4}};

void require(bool p,string msg){if(!p)throw runtime_error(msg);}
Point cw(Point p){return {-p.second,p.first};}
Shape rotate(Shape p,int r){
    while(r-->0){
        Shape q;
        for(auto v:p)q.insert(cw(v));
        p=std::move(q);
    }
    return p;
}
Shape plusAt(const Shape &p,int dx,int dy){
    Shape q;
    for(auto [x,y]:p)q.emplace(x+dx,y+dy);
    return q;
}
Shape combine(Shape p,const Shape &q){
    for(auto a:q)require(p.insert(a).second,"overlap in endpoint picture");
    return p;
}
// Centre, west, north, east, south. A set bit is a deviation from the
// globally toggling plane. No references to any quiet catalyst frames.
bool local(int rule,int z,int parity){
    if(parity)z^=31;
    int v=z>>1;
    int count=__builtin_popcount(v);
    int code=(count<2?count:count>2?count+1:((v==5||v==10)?3:2));
    return ((rule>>(6*(z&1)+code))&1)^(1-parity);
}
struct Box{
    int M,L,O;
    vector<uint8_t> marked;
    vector<int> touched,q;
    bool lut[2][32];
    Box(int m,int rule):M(m),L(4*M+7),O(2*M+3),marked(size_t(L)*L){
        for(int t=0;t<2;t++)for(int z=0;z<32;z++){
            lut[t][z]=local(rule,z,t);
            int v=z>>1;
            require(lut[t][z]==local(rule,(z&1)|(((2*v+v/8)&15)<<1),t),"rotation check");
        }
        require(!lut[0][0]&&!lut[1][0],"background");
    }
    vector<int> encode(const Shape &p){
        vector<int> r;
        for(auto [x,y]:p){
            require(max(abs(x),abs(y))<2*M,"coordinate outside safety bound");
            r.push_back((y+O)*L+x+O);
        }
        sort(r.begin(),r.end());
        return r;
    }
    void tick(vector<int>&p,int t){
        auto add=[&](int i,int bit){
            if(!marked[i])touched.push_back(i);
            marked[i]|=bit;
        };
        for(int i:p){
            add(i,1);add(i+1,2);add(i+L,4);add(i-1,8);add(i-L,16);
        }
        for(int i:touched){
            if(lut[t&1][marked[i]])q.push_back(i);
            marked[i]=0;
        }
        p.swap(q);q.clear();touched.clear();
    }
};
struct Extent{
    int w=0,n=0,e=0,s=0,diag=0;
    void observe(const vector<int>&p,const Box&b,vector<int>&edge){
        edge.clear();
        for(int z:p){
            int x=z%b.L-b.O,y=z/b.L-b.O;
            if(max(abs(x),abs(y))>=b.M-1)edge.push_back(z);
            w=max(w,-x);n=max(n,-y);e=max(e,x);s=max(s,y);
            diag=max(diag,abs(x)+abs(y));
        }
        if(diag>2*b.M-2)throw runtime_error("support outside diamond");
    }
};

int main(int argc,char **argv){
 try{
    require(argc==1 || (argc==2 && (string(argv[1])=="453" || string(argv[1])=="461")),
            "usage: replay [453|461] < tile-file");
    const int rule = argc==1 ? 461 : stoi(argv[1]);
    int M,G;
    require(bool(cin>>M>>G)&&M>=32&&M<=4096&&G>0&&G<=1000000&&G%4==0,"M G");
    Shape cat[2],west,north,east,south;
    for(auto &p:cat){
        int n;require(bool(cin>>n)&&n>=0&&n<=4*M*M,"count");
        while(n--){
            int x,y;require(bool(cin>>x>>y)&&x>-M&&x<M&&y>-M&&y<M,"catalyst coordinate");
            require(p.emplace(x,y).second,"duplicate cell");
        }
    }
    string extra;require(!(cin>>extra),"trailing data");
    for(auto [x,y]:H){
        west.emplace(-M-16+y,16-x);
        north.emplace(-16+y,-M-16+x);
        east.emplace(M-16+x,16-y);
        south.emplace(-16+x,M-16+y);
    }
    // Clockwise turns for (x%2,y%2) = 00,01,10,11, respectively.
    auto orientation=[](int x,int y){return (y-x+2*x*y+4)%4;};
    for(int i=0;i<2;i++)for(int j=0;j<2;j++){
        int r=orientation(i,j);
        int dx=j?-2*M:2*M,dy=i?-2*M:2*M;
        int hr=orientation(1-i,j),vr=orientation(i,1-j);
        require(rotate(i==j?east:south,r)==
            plusAt(rotate(i==j?north:west,hr),dx,0),"row connector");
        require(rotate(i==j?south:east,r)==
            plusAt(rotate(i==j?west:north,vr),0,dy),"column connector");
    }
    Box box(M,rule);
    vector<Extent> env(G+1);
    for(int r=0;r<4;r++){
        set<Shape> pictures;
        for(int k=0;k<2;k++)for(int h=0;h<2;h++)for(int v=0;v<2;v++){
            auto p=cat[k];
            if(h)p=combine(p,east);
            if(v)p=combine(p,south);
            for(auto [x,y]:p)require(max(abs(x),abs(y))<M,"picture crosses edge");
            pictures.insert(rotate(p,r));
        }
        require(pictures.size()==8,"non-injective pictures");
    }
    for(auto &c:cat){
        auto p=box.encode(c);
        for(int t=0;t<4;t++)box.tick(p,t);
        sort(p.begin(),p.end());
        require(p==box.encode(c),"catalyst period does not divide four");
    }
    // In the first 64 ticks prescribe the two free incident pulses.
    // Retain coordinates in or beyond a boundary row or column.
    vector<array<vector<int>,2>> tube(65);
    for(int j=0;j<2;j++){
        auto p=box.encode(j?north:west);
        for(int t=0;t<=64;t++){
            Extent probe;
            probe.observe(p,box,tube[t][j]);
            for(int id:tube[t][j]){
                int x=id%box.L-box.O,y=id/box.L-box.O;
                require(j?(y<=1-M&&abs(x)<M/2):(x<=1-M&&abs(y)<M/2),"free flight left lane");
            }
            if(t<64)box.tick(p,t);
        }
        require(tube[64][j].empty(),"free pulse failed to enter receiver");
    }
    for(int k=0;k<2;k++)for(int b=0;b<=1;b++)for(int a=0;a<=1;a++){
        auto initial=cat[k],goal=cat[k];
        if(b)initial=combine(initial,west);
        if(a)initial=combine(initial,north);
        if(!k&&b&&!a)goal=combine(goal,east);
        if(k?a:(b&&!a))goal=combine(goal,south);
        auto p=box.encode(initial);
        vector<int> edge,expected;
        for(int t=0;t<=G;t++){
            env[t].observe(p,box,edge);
            expected.clear();
            if(t<64){
                if(b)expected=tube[t][0];
                if(a)expected.insert(expected.end(),tube[t][1].begin(),tube[t][1].end());
            }
            if(!edge.empty()||!expected.empty()){
                sort(edge.begin(),edge.end());
                sort(expected.begin(),expected.end());
                require(edge==expected,"noncanonical boundary at t="+to_string(t-32));
            }
            if(t<G)box.tick(p,t);
        }
        sort(p.begin(),p.end());
        require(p==box.encode(goal),string(k?"pass":"gate")+" incorrect output B="+to_string(b)+" A="+to_string(a));
    }
    // Every axial pair is some rotation of E against N, or S against
    // W. All other centre pairs are at least 4M apart in taxicab
    // distance. Bounding each field by its maximum radius suffices.
    int axial=2*M,diagonal=4*M;
    for(int t=0;t<=G;t++){
        auto z=env[t];
        axial=min(axial,2*M-max(z.e+z.n,z.s+z.w));
        diagonal=min(diagonal,4*M-2*z.diag);
        require(axial>2&&diagonal>2,"separation failed at t="+to_string(t-32));
    }
    cout<<"PASS M="<<M<<" G="<<G<<" gate/pass cells "<<cat[0].size()<<"/"<<cat[1].size()
        <<" axial gap >= "<<axial<<" diagonal gap >= "<<diagonal<<"\n";
 }catch(const exception&e){cerr<<"FAIL: "<<e.what()<<"\n";return 1;}
}
