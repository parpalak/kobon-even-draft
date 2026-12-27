// Enumerates the seam components of Section 4.4 of EXCESS-TWO-RU.md and of
// Sections 4 and 5 of EXCESS-THREE-RU.md.
// Usage: maps Q R, with (Q,R) = (8,10), (4,6), (6,8), (10,12) or (6,6).
// Output: one rotation system per line. A vertex is written as its cyclic word
// of half-edges (D double, S single, U unused or ray) followed by the partner
// of each half-edge: 6*vertex+position, -1 for a free S, -2 for a ray.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

constexpr int N=78, H=N*6;
int Q,R,defect;
long long graphs,colors,complete,printed;
struct Graph {
    int n=0, cost=0, four=0;
    // Slots 6v,...,6v+degree-1 are cyclically ordered.
    short link[H]{};
    char degree[N]{};
    int next(int a,int dir=1) const {
        int d=degree[a/6];
        return a-a%6+(a%6+dir+d)%d;
    }
    int vertex(int d){
        assert(n<N);
        int base=6*n;
        degree[n++]=d;
        fill(link+base,link+base+6,-1);
        cost+=3;
        four+=d==4;
        return base;
    }
    void join(int a,int b){
        assert(link[a]==-1 && link[b]==-1);
        link[a]=b; link[b]=a;
        --cost;
    }
    // Root an oriented traversal at a nonempty slot. A first visit writes
    // the whole cyclic word from the incoming edge. A revisit specifies
    // the vertex and its exact return slot.
    void visit(int first,string &s,int *origin) const {
        int v=first/6;
        if(origin[v]>=0){
            s+=char(1); s+=char(origin[v]/6); s+=char(origin[v]/6/256);
            s+=char((first%6+degree[v]-origin[v]%6)%degree[v]);
            return;
        }
        s+=char(0); s+=char(degree[v]);
        origin[v]=6*int(s.size())+first%6;
        int a=first;
        do {
            if(link[a]<0)s+=char(255);
            else visit(link[a],s,origin);
            a=next(a);
        }while(a!=first);
    }
    string key(int root) const {
        int origin[N];
        fill(origin,origin+n,-1);
        string s;
        visit(root,s,origin);
        return s;
    }
};
// Ordinary stars have six positions, the possible TTTT has four.
// Grow by fans on a boundary path of 0,1,2 edges (Section 4.4).
vector<vector<Graph>> parts(16);
void generate(int maxcost,int maxstars){
    vector<Graph> level;
    for(int d:{4,6}){
        Graph g;
        g.vertex(d);
        level.push_back(g);
    }
    while(!level.empty()){
        vector<Graph> following;
        unordered_set<string> seen;
        for(auto &g:level){
            parts[g.cost].push_back(g);
            for(int v=0;v<g.n;v++)for(int x=6*v;x<6*v+g.degree[v];x++){
                if(g.link[x]>=0)continue;
                for(int d:{4,6}){
                    int nf=g.four+(d==4);
                    if(nf>1 || g.n+1-nf>maxstars)continue;
                    Graph t=g;
                    int start=t.vertex(d),a=x;
                    for(int len=1;len<=3;len++){
                        if(t.link[a]>=0)break;
                        if(len==3 && a/6==v)break;
                        t.join(start+len-1,a);
                        if(t.cost+nf<=maxcost){
                            // Minimum rooted encoding. Restrict to roots with
                            // minimum positive graph degree to save time.
                            int lo=7;
                            string best;
                            for(int i=0;i<t.n;i++){
                                int arity=0;
                                for(int j=0;j<t.degree[i];j++)arity+=t.link[6*i+j]>=0;
                                if(arity>lo)continue;
                                if(arity<lo){lo=arity;best.clear();}
                                for(int j=0;j<t.degree[i];j++)if(t.link[6*i+j]>=0){
                                    string k=t.key(6*i+j);
                                    if(best.empty() || k<best)best=move(k);
                                }
                            }
                            if(seen.insert(best).second)following.push_back(t);
                        }
                        int b=g.link[g.next(a,-1)];
                        if(b<0)break;
                        a=g.next(b,-1);
                    }
                }
            }
        }
        level.swap(following);
    }
}

struct Word { string ports; int singles,unused,isolated; };
vector<Word> choices[2][64];
void words(){
    for(int d:{4,6})for(int bits=1;bits<(1<<d);bits++){
        if(d==4 && bits!=15)continue;
        auto T=[=](int i){return (bits>>((i+d)%d))&1;};
        Word w{};
        for(int i=0;i<d;i++){
            int t=T(i-1)+T(i);
            w.ports+="USD"[t];
            w.singles+=t==1;
            w.unused+=t==0;
            w.isolated+=T(i) && !T(i-1) && !T(i+1);
        }
        if(w.singles==d || w.unused+2*w.isolated>defect)continue;
        for(int mask=0;mask<(1<<d);mask++){
            bool ok=true;
            for(int j=0;j<d;j++){
                bool here=mask>>j&1;
                if(here && w.ports[j]!='D')ok=false;
                int k=(j+1)%d;
                if(w.ports[j]=='D' && w.ports[k]=='D' && !here && !(mask>>k&1))ok=false;
            }
            if(!mask)for(int offset=1;offset<d;offset++)
                if(w.ports.substr(offset)+w.ports.substr(0,offset)<w.ports)ok=false;
            if(ok)choices[d==6][mask].push_back(w);
        }
    }
}

struct Map:Graph {
    char port[H]{};
    int core;
    int attach(const string &s){
        assert(n<N);
        int a=6*n;
        degree[n++]=4;
        fill(link+a,link+a+6,-1);
        copy(s.begin(),s.end(),port+a);
        return a;
    }
    // Two consecutive D at v force an edge between their far endpoints.
    bool close(int a){
        int b=next(a);
        if(port[a]!='D'||port[b]!='D')return true;
        int x=next(link[a],-1),y=next(link[b],1);
        if(port[x]!=port[y])return false;
        if(link[x]<0 && link[y]<0 && port[x]=='S')join(x,y);
        return link[x]==y;
    }
    void output(int rays,int holes);
    void unused(vector<int> free,int pairs,int rays,int holes){
        if(pairs==0){
            for(int a:free)link[a]=-2;
            output(rays,holes);
            for(int a:free)link[a]=-1;
            return;
        }
        if(int(free.size())<2*pairs)return;
        int a=free.back();free.pop_back();
        link[a]=-2;
        unused(free,pairs,rays,holes);
        link[a]=-1;
        for(int i=0;i<int(free.size());i++){
            int b=free[i];
            if(a/6==b/6)continue;
            link[a]=b;link[b]=a;
            swap(free[i],free.back());free.pop_back();
            unused(free,pairs-1,rays,holes);
            free.push_back(b);swap(free[i],free.back());
            link[a]=link[b]=-1;
        }
    }
    // Once D are paired, finish the zero-D vertices and the U matching.
    void finish(int u,int rest){
        int m3=0,edges=0;
        Map m=*this;
        for(int i=0;i<n;i++)for(int a=6*i;a<6*i+degree[i];a++){
            if(port[a]!='D')continue;
            ++edges;
            if(!m.close(a))return;
            if(port[next(a)]=='D' && port[next(link[a],-1)]=='D')++m3;
        }
        if(m3%3)return;
        for(int turns=0;turns<=rest;turns++)for(int all=0;all+turns<=rest;all++){
            int h=edges/2+u-n-turns-all+1-m3/3;
            if(h<0 || 3*h+all+turns>rest)continue;
            Map z=m;
            for(int i=0;i<turns;i++)z.attach("UUSS");
            for(int i=0;i<all;i++)z.attach("UUUU");
            vector<int> free;
            for(int i=0;i<z.n;i++)for(int a=6*i;a<6*i+z.degree[i];a++)
                if(z.port[a]=='U')free.push_back(a);
            int rays=int(free.size())-2*u;
            if(rays>=2 && rays<=R)z.unused(free,u,rays,h);
        }
    }
    // side(a,s) is -1 at a free S, -2 if the simple corner must be S,
    // otherwise the other D at that simple vertex is known.
    int side(int a,int s) const {
        int b=next(a,s);
        if(port[b]=='S')return -1;
        assert(link[b]>=0);
        int c=next(link[b],s);
        return port[c]=='S' ? -2 : c;
    }
    void partition(vector<int> &loose,int u,int rest){
        int a=-1;
        for(int b:loose)if(link[b]<0){a=b;break;}
        if(a<0){finish(u,rest);return;}
        int l=side(a,-1),r=side(a,1);
        if(l>=0 && r>=0)return;
        if(l<0 && r<0){
            int v=attach("DSUS");
            link[a]=v;link[v]=a;
            partition(loose,u,rest);
            link[a]=-1;--n;
        }
        for(int s:{-1,1}){
            int want=s<0?l:r;
            if(want==-2 || (s<0?r:l)>=0)continue;
            for(int b:loose){
                if(a/6==b/6 || link[b]>=0)continue;
                if(want>=0 ? b!=want : side(b,-s)!=-1)continue;
                if(side(b,s)>=0)continue;
                int v=attach("DDSS");
                int i=v+(s==1),j=v+(s==-1);
                link[a]=i;link[i]=a;link[b]=j;link[j]=b;
                partition(loose,u,rest);
                link[a]=link[b]=-1;--n;
            }
        }
    }
};

void Map::output(int rays,int holes){
    ++complete;
    // C must already be connected before adding the S edges.
    bool reach[N]={true};
    vector<int> todo={0};
    while(!todo.empty()){
        int v=todo.back();todo.pop_back();
        for(int a=6*v;a<6*v+degree[v];a++){
            if(port[a]=='S' || link[a]<0)continue;
            int w=link[a]/6;
            if(!reach[w]){reach[w]=true;todo.push_back(w);}
        }
    }
    if(count(reach,reach+n,true)!=n)return;
    int label[H],first=-1,total=0;
    fill(label,label+6*n,-1);
    for(int v=0;v<n;v++)for(int a=6*v;a<6*v+degree[v];a++){
        if(link[a]==-2)first=a;
        if(link[a]>=0 || label[a]>=0)continue;
        int b=a;
        while(b>=0){
            if(label[b]>=0)return;
            int j=next(b,degree[b/6]/2);
            label[b]=label[j]=total;
            b=link[j];
        }
        ++total;
    }
    if(total<R || total>R+defect-3*holes)return;
    int seen[16]={};
    for(int v=0;v<n;v++){
        int mask=0;
        for(int j=0;j<degree[v]/2;j++){
            int a=label[6*v+j];
            if(a<0 || (mask&(1<<a)) || (mask&seen[a]))return;
            mask|=1<<a;
        }
        for(int j=0;j<degree[v]/2;j++)seen[label[6*v+j]]|=mask;
    }
    // Check the rim and even gaps before exporting the rotation system.
    int x=first,out=0,gap=0;
    int rim[32];
    do{
        if(link[x]<0){
            rim[out++]=x;
            if(link[x]==-2){
                if(gap%2)return;
                gap=0;
            }else ++gap;
        }else x=link[x];
        x=next(x);
    }while(x!=first);
    if(out!=2*total || gap%2)return;
    if(defect==1){
        // At most one join. Any tip of a D-S-S triangle needs a
        // pair of lines not already crossing at a vertex of C.
        int forbidden[16]={};
        copy(seen,seen+total,forbidden);
        for(int i=0;i<n;i++)for(int a=6*i;a<6*i+degree[i];a++){
            if(port[a]!='D')continue;
            int l=next(a),r=next(link[a],-1);
            if(port[l]!='S'||port[r]!='S')continue;
            int u=label[l],v=label[r];
            if(u==v || (seen[u]&(1<<v)))return;
            forbidden[u]|=1<<v; forbidden[v]|=1<<u;
        }
        auto possible=[&](int skip,int other){
            int u=skip<0?-1:label[rim[skip]],v=skip<0?-1:label[rim[other]];
            if(skip>=0 && ((forbidden[u]&(1<<v)) || (seen[u]&forbidden[v]) || (seen[v]&forbidden[u])))return false;
            for(int start=0;start<out;start++)if(link[rim[start]]==-2){
                int mask=0,r=0,len=0;
                for(int j=start;j<out+start && len<R;j++){
                    int k=j%out;
                    if(k==skip || k==other)continue;
                    int b=rim[k],id=label[b]==v?u:label[b];
                    if(mask&(1<<id))break;
                    mask|=1<<id;
                    ++len;
                    if(link[b]==-2){
                        ++r;
                        if(len==R && r==rays)return true;
                    }
                }
            }
            return false;
        };
        bool ok=possible(-1,-1);
        if(!ok && total>R)
            for(int i=0;i<out && !ok;i++)if(link[rim[i]]==-1)
                for(int j=i+1;j<out && link[rim[j]]==-1;j++)
                    if(possible(i,j)){ok=true;break;}
        if(!ok)return;
    }
    // Encode the whole rotation system from one ray. Record the
    // entry slot of each newly reached vertex and all cyclic offsets.
    static set<string> emitted;
    int order[N],rank[N],used=1;
    fill(rank,rank+n,-1);
    order[0]=first;rank[first/6]=0;
    string signature;
    for(int i=0;i<used;i++){
        int a=order[i];
        signature+=char(degree[a/6]);
        do{
            signature+=port[a];
            int b=link[a];
            if(b<0)signature+=char(100-b);
            else{
                int &r=rank[b/6];
                if(r<0){r=used;order[used++]=b;}
                signature+=char(r);
                signature+=char((b-order[r]+degree[b/6])%degree[b/6]);
            }
            a=next(a);
        }while(a!=order[i]);
    }
    assert(used==n);
    if(!emitted.insert(signature).second)return;
    ++printed;
    for(int v=0;v<n;v++){
        if(v)cout<<' ';
        cout.write(port+6*v,degree[v]);
        for(int j=0;j<degree[v];j++)cout<<','<<link[6*v+j];
    }
    cout<<'\n';
}

const vector<Word>* options[N];
int lastmin[N+1],lastmax[N+1];
// Check the triangle on either side of every fully coloured core edge.
// A core edge at one corner forces the third vertex to belong to the
// core. A loose D leads outside the core.
bool consistent(const Map &g,int v){
    for(int a=6*v;a<6*v+g.degree[v];a++){
        int b=g.link[a];
        if(b<0 || b/6>=v)continue;
        for(int s:{1,-1}){
            int l=g.next(a,s),r=g.next(b,-s);
            if(g.link[l]>=0 && g.port[r]=='D' && g.link[r]<0)return false;
            if(g.link[r]>=0 && g.port[l]=='D' && g.link[l]<0)return false;
            if(g.link[l]>=0 && g.link[r]>=0 &&
               g.link[l]/6!=g.link[r]/6)return false;
        }
    }
    return true;
}
void assign_words(Map &g,int v,int singles,int Z,int left,int u){
    if(left<0 || Z<0 || singles<lastmin[v] || singles>lastmax[v])return;
    if(v==g.core){
        if(Z)return;
        ++colors;
        vector<int> loose;
        for(int i=0;i<v;i++)for(int a=6*i;a<6*i+g.degree[i];a++)
            if(g.port[a]=='D' && g.link[a]<0)loose.push_back(a);
        g.partition(loose,u,left);
        return;
    }
    for(auto &w:*options[v]){
        if(w.singles>singles || w.unused>Z || w.isolated>left)continue;
        copy(w.ports.begin(),w.ports.end(),g.port+6*v);
        if(consistent(g,v))
            assign_words(g,v+1,singles-w.singles,Z-w.unused,left-w.isolated,u);
    }
}

void color(const Graph &base,int F,int u){
    Map g;
    static_cast<Graph&>(g)=base;
    g.core=g.n;
    ++graphs;
    lastmin[g.n]=lastmax[g.n]=0;
    for(int v=g.n-1;v>=0;v--){
        int mask=0;
        for(int i=0;i<g.degree[v];i++)
            if(g.link[6*v+i]>=0)mask|=1<<i;
        if(g.degree[v]==4 && mask!=15)return;
        options[v]=&choices[g.degree[v]==6][mask];
        if(options[v]->empty())return;
        int lo=6,hi=0;
        for(auto &w:*options[v]){lo=min(lo,w.singles);hi=max(hi,w.singles);}
        lastmin[v]=lastmin[v+1]+lo;
        lastmax[v]=lastmax[v+1]+hi;
    }
    for(int Z=F%2;Z<=F;Z+=2){
        int p=Q-2*u-F;
        assign_words(g,0,2*p+F-Z,Z,defect-(F+Z)/2-g.four,u);
    }
}

void forest(const Graph &g,int budget,int lower,int u,int F){
    if(budget==0){color(g,F,u);return;}
    for(int c=lower;c<=budget;c++)for(auto &piece:parts[c]){
        if(piece.four+g.four>1 || piece.n+g.n>27)continue;
        if(piece.four && piece.n<5)continue;
        if(c+piece.four>budget)continue;
        Graph t=g;
        for(int v=0;v<piece.n;v++){
            int a=t.vertex(piece.degree[v]);
            for(int j=0;j<piece.degree[v];j++){
                int b=piece.link[6*v+j];
                if(b>=0)t.link[a+j]=b+6*g.n;
            }
        }
        forest(t,budget-c-piece.four,c,u,F);
    }
}

int main(int argc,char**argv){
    if(argc!=3)return 1;
    Q=stoi(argv[1]);R=stoi(argv[2]);defect=Q+3-R;
    assert((defect==1 && Q>=4 && Q<=10 && !(Q%2)) || (Q==R && Q==6));
    words();
    generate(3*Q/2,(R+defect)*(R+defect-1)/6);
    for(int u=0;2*u<=Q;u++)for(int F=0;F<=2*defect && 2*u+F<=Q;F++)
        forest(Graph{},3*Q/2-3*u-F,3,u,F);
    cerr<<Q<<","<<R<<" graphs="<<graphs<<" colors="<<colors
        <<" complete="<<complete<<" printed="<<printed<<endl;
}
