// All systems of rows with a given seam skeleton: the search of Section 4 of CLASSIFICATION-RU.md.
//
//   rows n K < skeleton
//
// n <= 32 even, multiplicities 2 and 3, no triple vertices off the seam, K = required number of triangles.
// Input: the number of nontrivial components, for each of them Q, |R| and the number of rays; for each line the
// components of its right and left ray, -1 for a short corner; then known vertices at the ends of rows, first of all
// both rows of every short corner, one per line:
//   x e y z t   the next vertex on row x from its end e (0 right, 1 left) lies on x, y, z (z = -1: simple), word t.
// Output: one line per leaf, "partners:word" along every row from left to right, rows separated by ";".
// The last line is "end NODES LEAVES". There are no limits: without this line the search is not finished.
//
// Directions along a row: 0 right, 1 left. Half-edges of a vertex on lines g0<..<gk-1 are numbered clockwise,
// first the right ones of gk-1,..,g0, then the left ones of gk-1,..,g0. Sector i lies between half-edges i and i+1.
// A word is a bit mask of sectors, 1 = bounded triangle (T).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef uint32_t Set;                                      // set of lines
constexpr int MAXN=32, MAXV=MAXN*(MAXN-1)/2;               // every vertex uses at least one pair of lines
constexpr int MAXO=4*(MAXN-1)+16*((MAXN-1)*(MAXN-2)/2);    // two sectors of a new vertex are known
#define FOR(i,s) for(Set rest_##i=(s),i;rest_##i&&((i=__builtin_ctz(rest_##i)),true);rest_##i&=rest_##i-1)
static inline int size(Set s){return __builtin_popcount(s);}
static void require(bool ok,const char*what){if(!ok){fprintf(stderr,"rows: %s\n",what);exit(1);}}

int n,K,W;                                                 // W = n(n-2)-3K
Set ALL;
int windows,Q[MAXN],R[MAXN],raysOf[MAXN],owner[MAXN][2];   // components with windows
Set covered[MAXN];                                         // the set R_C
long long nodes,leaves;

struct Vertex{
  int k,g[3];
  int half(int x,int d)const{int j=0;while(g[j]!=x)j++;return d*k+k-1-j;}
  void line(int h,int&x,int&d)const{d=h/k;x=g[k-1-h%k];}
  int partner(int x)const{return g[0]==x?g[1]:g[0];}
  // the sector on side s of half-edge h of direction d, and the half-edge across it; sides are those of the line
  int sector(int h,int d,int s)const{return (d==0)==(s==1)?h:(h+2*k-1)%(2*k);}
  int across(int h,int d,int s)const{return (d==0)==(s==1)?(h+1)%(2*k):(h+2*k-1)%(2*k);}
};
static Vertex vertex(int a,int b,int c){
  Vertex v;v.k=c<0?2:3;v.g[0]=a;v.g[1]=b;v.g[2]=c<0?MAXN:c;sort(v.g,v.g+3);return v;}

struct Word{int kind[6];bool seam;int cost,defect;} words[4][64]; // kind: 0 unused or ray, 1 single, 2 double
static void tabulate(){
  for(int k=2;k<=3;k++)for(int t=0;t<1<<2*k;t++){
    Word&w=words[k][t];int m=2*k,count[3]={},isolated=0;
    for(int h=0;h<m;h++){int a=t>>h&1,b=t>>(h+m-1)%m&1,c=t>>(h+1)%m&1;
      count[w.kind[h]=a+b]++;isolated+=a&&!b&&!c;}
    w.seam=count[1]<m;
    w.cost=k==3?count[0]+2*isolated:count[2];              // Z+2I for a triple vertex, D for a simple one
    w.defect=k==3?w.cost:(count[0]==4||count[2]==4)+(count[0]==2);}}

struct Option{int8_t y,z;uint8_t t;};

struct State{
  Set before[MAXN][MAXN],after[MAXN][MAXN];                // on row x: partners strictly before / after y
  int8_t third[MAXN][MAXN];                                // x, y and third[x][y] meet in one vertex
  int8_t next[MAXN][MAXN][2];                              // neighbour of y on row x in direction d
  bool made[MAXN][MAXN];uint8_t type[MAXN][MAXN];          // the vertex of x and y is placed, its word
  Set rest[MAXN];int8_t front[MAXN][2],ray[MAXN][2];       // partners not taken from the ends; last taken; first taken
  Set unused[MAXN][2];                                     // unused half-edges and rays
  int cost,U2,T;                                           // sum over vertices; ends of unused segments; sectors T
  int count;struct{int8_t k,g[3];uint8_t t;int8_t w;}seam[MAXV]; // seam vertices, w = component or -1
  int open,maxCharge,maxDefect;                            // components not closed and their largest reserves
  bool closed[MAXN];int8_t charge[MAXN],defect[MAXN],cap[MAXN];Set lines[MAXN];

  void init(){
    memset(this,0,sizeof *this);
    for(auto a:{(void*)third,(void*)front,(void*)ray})memset(a,-1,a==(void*)third?sizeof third:sizeof front);
    memset(next,-1,sizeof next);
    for(int x=0;x<n;x++)rest[x]=ALL&~(1u<<x);}
  Vertex at(int x,int y)const{return vertex(x,y,third[x][y]);}
  bool same(int x,int y,int z)const{return y==z||third[x][y]==z;}

  // ---- consequences of order, incidence and adjacency (4.3) ----
  bool less(int x,int y,int z){                            // y before z on row x
    if(after[x][y]>>z&1)return true;
    if(y==z||before[x][y]>>z&1||third[x][y]==z)return false;
    after[x][y]|=1u<<z;before[x][z]|=1u<<y;
    bool up=y<z;                                           // three lines meet in one of two orders on all three rows
    int lo=min(x,z),hi=max(x,z);if(!(up?less(y,lo,hi):less(y,hi,lo)))return false;
    lo=min(x,y);hi=max(x,y);if(!(up?less(z,lo,hi):less(z,hi,lo)))return false;
    if(third[x][y]>=0&&!less(x,third[x][y],z))return false;
    if(third[x][z]>=0&&!less(x,y,third[x][z]))return false;
    FOR(u,before[x][y]&~before[x][z])if(!less(x,u,z))return false;
    FOR(v,after[x][z]&~after[x][y])if(!less(x,y,v))return false;
    int q=next[x][z][1];if(q>=0&&made[x][q]&&!same(x,q,y)&&!less(x,y,q))return false;
    q=next[x][y][0];if(q>=0&&made[x][q]&&!same(x,q,z)&&!less(x,q,z))return false;
    return true;}
  bool join(int a,int b,int c){                            // a, b, c meet in one vertex
    if(third[a][b]==c)return true;
    int t[3]={a,b,c};
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j&&(third[t[i]][t[j]]>=0||made[t[i]][t[j]]))return false;
    for(int i=0;i<3;i++){int x=t[i],y=t[(i+1)%3],z=t[(i+2)%3];if((after[x][y]|before[x][y])>>z&1)return false;}
    for(int i=0;i<3;i++){int x=t[i],y=t[(i+1)%3],z=t[(i+2)%3];third[x][y]=z;third[x][z]=y;}
    for(int i=0;i<3;i++)for(int f=1;f<3;f++){int x=t[i],y=t[(i+f)%3],z=t[(i+3-f)%3];
      FOR(r,before[x][y])if(!less(x,r,z))return false;
      FOR(r,after[x][y])if(!less(x,z,r))return false;
      if(next[x][y][0]>=0&&!adjacent(x,z,next[x][y][0]))return false;
      if(next[x][y][1]>=0&&!adjacent(x,next[x][y][1],z))return false;}
    return true;}
  bool nothingBetween(int x,int y,int z){
    if(made[x][y])FOR(r,before[x][z])if(!same(x,y,r)&&!less(x,r,y))return false;
    if(made[x][z])FOR(r,after[x][y])if(!same(x,z,r)&&!less(x,z,r))return false;
    return true;}
  bool adjacent(int x,int y,int z){                        // z is the vertex next to the right of y on row x
    if(same(x,y,z))return false;
    int q=next[x][y][0];if(q>=0&&!same(x,q,z)&&!join(x,q,z))return false;
    q=next[x][z][1];if(q>=0&&!same(x,q,y)&&!join(x,q,y))return false;
    if(next[x][y][0]>=0&&next[x][z][1]>=0)return true;
    if(next[x][y][0]<0)next[x][y][0]=z;
    if(next[x][z][1]<0)next[x][z][1]=y;
    if(!less(x,y,z))return false;
    if(third[x][y]>=0&&!adjacent(x,third[x][y],z))return false;
    if(third[x][z]>=0&&!adjacent(x,y,third[x][z]))return false;
    return nothingBetween(x,y,z)&&segment(x,y,z);}
  bool segment(int x,int y,int z){                         // both faces along the segment yz of row x
    if(!made[x][y]||!made[x][z])return true;
    Vertex v=at(x,y),w=at(x,z);int hv=v.half(x,0),hw=w.half(x,1);
    for(int s=0;s<2;s++){
      int t=type[x][y]>>v.sector(hv,0,s)&1;
      if(t!=(type[x][z]>>w.sector(hw,1,s)&1))return false;
      int a,da,c,dc;v.line(v.across(hv,0,s),a,da);w.line(w.across(hw,1,s),c,dc);
      if(t){                                               // a triangle: its sides are segments of a and c
        if(a==c)return false;
        if(!(da?adjacent(a,c,x):adjacent(a,x,c)))return false;
        if(!(dc?adjacent(c,a,x):adjacent(c,x,a)))return false;
      }else if(a!=c){int q=next[a][x][da];if(q>=0&&same(a,q,c)&&made[a][c])return false;}}
    return true;}

  // ---- placing vertices ----
  bool isRay(int x,int y,int d)const{return !words[at(x,y).k][type[x][y]].kind[at(x,y).half(x,d)];}
  bool create(int x,int y,int z,int t){
    if(z>=0?!join(x,y,z):third[x][y]>=0)return false;
    Vertex v=vertex(x,y,z);const Word&w=words[v.k][t];
    for(int i=0;i<v.k;i++)for(int j=0;j<v.k;j++)if(i!=j){made[v.g[i]][v.g[j]]=true;type[v.g[i]][v.g[j]]=t;}
    T+=size(t);cost+=w.cost;
    if(w.seam){auto&q=seam[count++];q.k=v.k;q.t=t;for(int i=0;i<3;i++)q.g[i]=v.g[i];}
    for(int h=0;h<2*v.k;h++)if(!w.kind[h]){int l,d;v.line(h,l,d);unused[l][d]|=1u<<v.partner(l);}
    for(int i=0;i<v.k;i++)for(int j=0;j<v.k;j++)if(i!=j){int l=v.g[i],p=v.g[j];
      int q=next[l][p][0];if(q>=0&&(!nothingBetween(l,p,q)||!segment(l,p,q)))return false;
      q=next[l][p][1];if(q>=0&&(!nothingBetween(l,q,p)||!segment(l,q,p)))return false;}
    return true;}
  bool put(int x,int y,int z,int t){                       // create the vertex or compare it with the existing one
    return made[x][y]?third[x][y]==z&&type[x][y]==t:create(x,y,z,t);}
  bool link(int x,int y,int d,int z){return d?adjacent(x,z,y):adjacent(x,y,z);} // z follows y in direction d
  bool takeEnd(int x,int e,int y,int z,int t){             // the next vertex of row x from its end e
    if(!(rest[x]>>y&1)||(z>=0&&!(rest[x]>>z&1)))return false;
    if(!put(x,y,z,t))return false;
    rest[x]&=~(1u<<y);if(z>=0)rest[x]&=~(1u<<z);
    int f=front[x][e],o=front[x][!e];front[x][e]=y;
    if(f<0){ray[x][e]=y;if(!isRay(x,y,e))return false;}
    else if(!link(x,f,!e,y))return false;
    FOR(r,rest[x])if(!(e?less(x,y,r):less(x,r,y)))return false;
    if(!rest[x]){
      if(o<0){front[x][!e]=ray[x][!e]=y;if(!isRay(x,y,!e))return false;}
      else if(!link(x,y,!e,o))return false;}
    return true;}
  bool takeNext(int x,int f,int d,int y,int z,int t){return put(x,y,z,t)&&link(x,f,d,y);} // the neighbour of vertex xf

  // ---- budgets (4.5) ----
  bool components(){
    static int id[MAXN][MAXN],parent[MAXV],balance[MAXV],pending[MAXV],w[MAXV],ch[MAXV],de[MAXV],rays[MAXV];static Set L[MAXV];
    auto root=[&](int a){while(parent[a]!=a)a=parent[a]=parent[parent[a]];return a;};
    auto get=[&](int i){Vertex v;v.k=seam[i].k;for(int j=0;j<3;j++)v.g[j]=seam[i].g[j];return v;};
    for(int i=0;i<count;i++){
      parent[i]=i;w[i]=-1;balance[i]=pending[i]=ch[i]=de[i]=rays[i]=0;L[i]=0;
      for(int a=0;a<seam[i].k;a++)for(int b=0;b<seam[i].k;b++)if(a!=b)id[seam[i].g[a]][seam[i].g[b]]=i;}
    for(int i=0;i<count;i++){Vertex v=get(i);const Word&q=words[v.k][seam[i].t];
      for(int h=0;h<2*v.k;h++)if(q.kind[h]!=1){int x,d;v.line(h,x,d);int z=next[x][v.partner(x)][d];
        if(z>=0&&made[x][z])parent[root(i)]=root(id[x][z]);}}
    for(int i=0;i<count;i++){Vertex v=get(i);const Word&q=words[v.k][seam[i].t];int r=root(i);
      ch[r]+=q.cost;de[r]+=q.defect;if(v.k==3)balance[r]+=6;
      for(int j=0;j<v.k;j++)L[r]|=1u<<v.g[j];
      for(int h=0;h<2*v.k;h++)if(q.kind[h]!=1){int x,d;v.line(h,x,d);int y=v.partner(x);
        if(ray[x][d]>=0&&same(x,ray[x][d],y)){             // a ray: its owner is known, -2 stands for a short corner
          int o=owner[x][d]<0?-2:owner[x][d];rays[r]++;
          if(w[r]!=-1&&w[r]!=o)return false;
          w[r]=o;continue;}
        if(!q.kind[h]&&ray[x][d]>=0)ch[r]++;               // an end of an unused segment
        balance[r]+=q.kind[h]?-1:1;
        int z=next[x][y][d];if(z<0||!made[x][z])pending[r]++;}}
    int c[MAXN]={},f[MAXN]={},freeCharge=0,freeDefect=0;Set freeLines=0;bool freeVertices=false;
    for(int i=0;i<windows;i++){closed[i]=false;lines[i]=covered[i];}
    for(int i=0;i<count;i++)if(parent[i]==i){
      if(w[i]==-2)continue;
      if(w[i]==-1){if(!pending[i])return false;freeVertices=true;freeCharge+=ch[i];freeDefect+=de[i];freeLines|=L[i];continue;}
      c[w[i]]+=ch[i];f[w[i]]+=de[i];lines[w[i]]|=L[i];
      if(!pending[i]){if(rays[i]!=raysOf[w[i]]||balance[i]!=Q[w[i]])return false;closed[w[i]]=true;}}
    int last=-1;open=0;for(int i=0;i<windows;i++)if(!closed[i]){open++;last=i;}
    if(freeVertices&&!open)return false;
    if(open==1){c[last]+=freeCharge;f[last]+=freeDefect;lines[last]|=freeLines;}
    maxCharge=maxDefect=-1;
    for(int i=0;i<windows;i++){int D=3-R[i]+Q[i];          // (3.7) of part A
      charge[i]=closed[i]?-1:Q[i]-c[i];defect[i]=D-f[i];cap[i]=R[i]+D-f[i];
      if(c[i]>Q[i]||f[i]>D||size(lines[i])>cap[i])return false;
      if(!closed[i]){maxCharge=max<int>(maxCharge,charge[i]);maxDefect=max<int>(maxDefect,defect[i]);}}
    for(int i=0;i<count;i++)seam[i].w=max(w[root(i)],-1);
    return true;}
  int component(const Vertex&v)const{
    for(int i=0;i<count;i++)if(seam[i].g[0]==v.g[0]&&seam[i].g[1]==v.g[1]&&seam[i].k==v.k&&(v.k==2||seam[i].g[2]==v.g[2]))return seam[i].w;
    return -1;}
  bool budget(){
    if(!components())return false;
    U2=0;for(int x=0;x<n;x++)U2+=2*max(0,max(size(unused[x][0]),size(unused[x][1]))-1);
    return cost+U2<=2*W;}

  // ---- the list of a request (4.4) ----
  bool side(int a,int da,int x,int c)const{                // can c be next after x on row a in direction da
    if(a==c)return false;
    int q=next[a][x][da];if(q>=0&&!same(a,q,c)&&(made[a][q]||made[a][c]))return false;
    q=next[a][c][!da];if(q>=0&&!same(a,q,x)&&(made[a][q]||made[a][x]))return false;
    if((da?after[a][x]:before[a][x])>>c&1)return false;
    return !((da?before[a][x]:after[a][x])&(da?after[a][c]:before[a][c]));}
  // The next vertex on row x in direction d: after vertex xf, or from the end !d if inside is false.
  // w: the component this vertex must belong to if it is a seam vertex, -1 if unknown. Stops counting at limit.
  int options(int x,int d,int f,bool inside,int w,Option*o,int limit)const{
    int found=0,want[2]={0,0},a[2]={-1,-1},da[2]={0,0},known=-1;
    if(f>=0){Vertex v=at(x,f);int h=v.half(x,d);known=next[x][f][d];
      for(int s=0;s<2;s++){want[s]=type[x][f]>>v.sector(h,d,s)&1;v.line(v.across(h,d,s),a[s],da[s]);}}
    const auto&back=d?after:before,&ahead=d?before:after;
    Set S=inside?ALL&~(1u<<x|1u<<f|back[x][f]):rest[x],M=0;
    if(inside&&third[x][f]>=0)S&=~(1u<<third[x][f]);
    FOR(y,S){
      if(inside?back[x][y]&ahead[x][f]:back[x][y]&S)continue;
      int q=next[x][y][!d];if(q>=0&&(f<0||(!same(x,q,f)&&made[x][q])))continue;
      M|=1u<<y;}
    bool one=w>=0||open==1;int own=w;if(own<0&&open==1)for(own=0;closed[own];)own++;
    int c=w>=0?charge[w]:maxCharge,e=w>=0?defect[w]:maxDefect;
    struct List{int size=-1;uint8_t t[64];int8_t need[64];};List lists[2][3];
    auto types=[&](int k,int rank)->const List&{           // words that fit the two known sectors and the budgets
      List&L=lists[k-2][rank];if(L.size>=0)return L;
      L.size=0;Vertex v;v.k=k;for(int i=0;i<3;i++)v.g[i]=i<k?i:MAXN;
      int h=v.half(rank,!d),s0=v.sector(h,!d,0),s1=v.sector(h,!d,1);
      for(int t=0;t<1<<2*k;t++)if((t>>s0&1)==want[0]&&(t>>s1&1)==want[1]){
        const Word&q=words[k][t];int need=-1;
        if(k==3&&!q.seam)continue;                         // no triple vertices off the seam
        if(q.seam){if(q.cost>c||q.defect>e)continue;need=q.defect;}
        if(cost+U2+q.cost>2*W)continue;
        L.t[L.size]=t;L.need[L.size++]=need;}
      return L;};
    auto offer=[&](int y,int z){
      if(known>=0&&known!=y&&known!=z)return;
      bool isNew=!made[x][y];Vertex v=vertex(x,y,z);
      int h=v.half(x,!d);const List*L=0;
      if(isNew){L=&types(v.k,(x>y)+(z>=0&&x>z));if(!L->size)return;}
      else for(int s=0;s<2;s++)if((type[x][y]>>v.sector(h,!d,s)&1)!=want[s])return;
      for(int s=0;s<2;s++)if(want[s]){int b,db;v.line(v.across(h,!d,s),b,db);
        if(!side(a[s],da[s],x,b)||!side(b,db,x,a[s]))return;}
      auto add=[&](int t){if(found<limit)o[found]={(int8_t)y,(int8_t)z,(uint8_t)t};found++;};
      if(!isNew){add(type[x][y]);return;}
      Set l=0;for(int i=0;i<v.k;i++)l|=1u<<v.g[i];
      int left=one?cap[own]-size(lines[own]|l):MAXN;      // reserve of lines of the only possible component
      for(int i=0;i<L->size;i++)if(L->need[i]<0||L->need[i]<=left)add(L->t[i]);};
    FOR(y,M){
      if(found>=limit)return found;
      int z=third[x][y];
      if(z>=0||made[x][y]){if(z<0||(z>(int)y&&M>>z&1))offer(y,z);continue;}
      offer(y,-1);
      if(!types(3,0).size&&!types(3,1).size&&!types(3,2).size)continue;
      FOR(u,M&~((2u<<y)-1)){if(found>=limit)return found;
        if(made[x][u]||third[x][u]>=0||third[y][u]>=0||made[y][u]||(after[x][y]|before[x][y])>>u&1)continue;
        offer(y,u);}}
    return found;}
  void print()const{
    for(int x=0;x<n;x++){int y=ray[x][1];
      for(bool first=true;y>=0;y=next[x][y][0],first=false){int z=third[x][y];
        if(!first)putchar(' ');
        if(z<0)printf("%d",y);else printf("%d,%d",min(y,z),max(y,z));
        printf(":%d",type[x][y]);}
      putchar(';');}
    puts("");}
};

// A request: the next vertex on row x in direction d, from the end of the row or after vertex xf.
struct Request{int x,d,f;bool inside,seam;int w;vector<Option> options;};
static bool apply(State&s,const Request&r,const Option&o){
  return (r.inside?s.takeNext(r.x,r.f,r.d,o.y,o.z,o.t):s.takeEnd(r.x,!r.d,o.y,o.z,o.t))&&s.budget();}

// Requests with their lists. False if a list is empty. If a list has one option, stops there: forced = its index.
// While the seam is open, requests off the seam are only tested for zero or one option, unless full is set.
static bool requests(const State&s,vector<Request>&B,int&forced,bool full){
  static Option buffer[MAXO];B.clear();forced=-1;
  auto ask=[&](int x,int d,int f,bool inside,bool seam,int w){
    bool brief=s.open&&!seam&&!full;int c=s.options(x,d,f,inside,seam?w:-1,buffer,brief?2:MAXO);
    if(!c)return false;
    if(brief&&c>1)return true;
    if(c==1)forced=B.size();
    B.push_back({x,d,f,inside,seam,w,vector<Option>(buffer,buffer+c)});return true;};
  for(int x=0;x<n;x++)if(s.rest[x])for(int d=0;d<2;d++){
    int f=s.front[x][!d],w=-1;bool seam=false;
    if(s.open){if(f<0){w=owner[x][!d];seam=w>=0;}
      else{Vertex v=s.at(x,f);seam=words[v.k][s.type[x][f]].kind[v.half(x,d)]!=1;if(seam)w=s.component(v);}}
    if(!ask(x,d,f,false,seam,w))return false;
    if(forced>=0)return true;}
  if(s.open)for(int i=0;i<s.count;i++){Vertex v;v.k=s.seam[i].k;for(int j=0;j<3;j++)v.g[j]=s.seam[i].g[j];
    for(int h=0;h<2*v.k;h++){int kind=words[v.k][s.seam[i].t].kind[h];if(kind==1)continue;
      int x,d;v.line(h,x,d);int f=v.partner(x);
      if(!kind&&(s.ray[x][d]<0||s.same(x,s.ray[x][d],f)))continue; // maybe a ray
      int z=s.next[x][f][d];if(z>=0&&s.made[x][z])continue;
      if(!ask(x,d,f,true,true,s.seam[i].w))return false;
      if(forced>=0)return true;}}
  return true;}

// The other double half-edges of a vertex reached along a double segment must have far ends.
static bool farEnds(const State&s,const Request&r,const Option&o){
  if(!s.open||!r.seam||r.w<0)return true;
  Vertex v=vertex(r.x,o.y,o.z);const int*kind=words[v.k][o.t].kind;int back=v.half(r.x,!r.d);
  if(kind[back]!=2)return true;
  int w=s.component(v);Option any;
  for(int h=0;h<2*v.k;h++)if(h!=back&&kind[h]==2){int x,d;v.line(h,x,d);int f=v.partner(x),z=s.next[x][f][d];
    if(!(z>=0&&s.made[x][z])&&!s.options(x,d,f,true,w,&any,1))return false;}
  return true;}

static vector<State*> pool;
struct Copy{State*s;Copy(const State&a){if(pool.empty())s=new State;else{s=pool.back();pool.pop_back();}*s=a;}~Copy(){pool.push_back(s);}};

static void search(const State&start){
  nodes++;
  Copy current(start),trial(start);State&s=*current.s,&t=*trial.s;vector<Request> B;int forced;
  for(;;){
    if(!requests(s,B,forced,false))return;
    if(B.empty()&&s.open&&!requests(s,B,forced,true))return;
    if(B.empty()){if(s.T>=3*K){leaves++;s.print();}return;}
    if(forced>=0){if(!apply(s,B[forced],B[forced].options[0]))return;continue;}
    if(!s.open){                                           // test both options of short lists
      bool dead=false,moved=false;
      for(auto&r:B)if(r.options.size()==2){
        vector<Option> live;for(auto&o:r.options){t=s;if(apply(t,r,o))live.push_back(o);}
        if(live.size()==2)continue;
        dead=live.empty()||!apply(s,r,live[0]);moved=true;break;}
      if(dead)return;
      if(moved)continue;}
    const Request*best=0;bool seam=false;for(auto&r:B)seam|=r.seam;
    for(auto&r:B)if((r.seam||!seam)&&(!best||r.options.size()<best->options.size()))best=&r;
    for(auto&o:best->options){t=s;if(apply(t,*best,o)&&farEnds(t,*best,o))search(t);}
    return;}}

int main(int argc,char**argv){
  require(argc==3,"usage: rows n K < skeleton");n=atoi(argv[1]);K=atoi(argv[2]);
  require(n>=8&&n<=MAXN&&n%2==0,"n must be even, 8..32");
  ALL=n==32?~0u:(1u<<n)-1;W=n*(n-2)-3*K;tabulate();
  require(scanf("%d",&windows)==1&&windows>0&&windows<=n,"number of components");
  for(int w=0;w<windows;w++)require(scanf("%d%d%d",Q+w,R+w,raysOf+w)==3&&Q[w]>0&&Q[w]<=100,"component");
  for(int x=0;x<n;x++)require(scanf("%d%d",&owner[x][0],&owner[x][1])==2,"owner");
  for(int w=0;w<windows;w++){                              // line j separates the ends 0..n-1 into k<j and k>j
    for(int j=0;j<n;j++){int c=0;for(int k=0;k<n;k++)c+=k>j?owner[k][1]==w:k<j?owner[k][0]==w:0;
      if(owner[j][0]==w||owner[j][1]==w||c%2)covered[w]|=1u<<j;}
    require(size(covered[w])==R[w],"the set R does not agree with the rays");}
  static State s;s.init();int x,e,y,z,t,got;bool ok=true;
  while((got=scanf("%d%d%d%d%d",&x,&e,&y,&z,&t))==5)ok=ok&&(!s.rest[x]||s.takeEnd(x,e,y,z,t));
  require(got==EOF,"known vertices");
  if(ok&&s.budget())search(s);
  printf("end %lld %lld\n",nodes,leaves);
}
