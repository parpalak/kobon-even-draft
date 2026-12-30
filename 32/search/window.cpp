// All possible initial parts of the rows of a component with |R| = Q+2: the sweep of Section 5 of CLASSIFICATION-RU.md.
//
//   window n Q RAYS [PART PARTS]
//
// The component has a window of r = Q+2 consecutive ends 0..r-1. RAYS is a bit mask of its rays, the other ends of the
// window form short corners of consecutive ends, and the far ends of lines 2i, 2i+1 form short corners too.
// Output: one filling per line, vertices "lines:word" in the order of the sweep, without the corners of the window.
// A line that is not covered (at most one) is called r. Words are those of rows.cpp, lines are directed from the window.
// The last line is "end NODES FILLINGS". With PART the tree is divided at depth 6, part 0 has everything above.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;

// The face between two neighbouring wires. N: number of its vertices between the first one and the front, FREE if
// there are two or more or the face began outside. T: the side already swept: NONE, or double, single with both ends
// in C, other.
enum Gap:int8_t{N0,N1,FREE,T_NONE,T_DOUBLE,T_INNER,T_OUTER};
enum Row:int8_t{BEFORE,INSIDE,BREAK,DONE};                 // no vertex of C yet; last vertex in C; will return; will not
enum Broken:int8_t{NO,PROMISED,OPEN,CLOSED};               // the only possible break of a row; PROMISED: must still begin
constexpr int M=18,NOFRAG=31;
struct State{
  int8_t m,line[M],hidden[M],frag[M];Gap gap[M+1];Row row[M]; // gap[i] is below wire i
  int8_t charge,defect,balance;Broken broken;};
struct Vertex{int k,g[3],t;};

int n,Q,r,part=0,parts=1;long long nodes,fillings,branch;vector<Vertex> done;
static bool isT(int g){return g>=T_NONE;}
static bool ready(int g){return g>T_NONE;}
static bool farCorner(int a,int b){return a/2==b/2&&max(a,b)<r;}

static void sweep(const State&s,int depth);

static void finish(const State&s,int depth){               // C is complete
  int defect=s.defect;
  if(s.balance!=Q||s.broken==PROMISED||s.broken==OPEN)return;
  for(int i=0;i<s.m;i++)if(s.row[i]!=INSIDE&&s.row[i]!=DONE)return;
  for(int i=1;i<s.m;i++)if(ready(s.gap[i])){               // the next vertex of both wires is their common one
    if(s.line[i-1]>s.line[i]||farCorner(s.line[i-1],s.line[i]))return;
    defect+=s.gap[i]==T_INNER;}
  if(defect>1||(part&&depth<=6))return;                    // found above the division: counted in part 0
  fillings++;
  for(auto&v:done){for(int j=0;j<v.k;j++)printf("%s%d",j?",":"",v.g[j]);printf(":%d ",v.t);}
  puts("");}

// A vertex on k wires from a upwards. With enter the upper line is the foreign one, wires above it are dropped.
static void place(const State&s,int a,int k,bool enter,int depth){
  int b=a+k-1,x[3];
  for(int j=0;j<k;j++)x[j]=enter&&j==k-1?r:s.line[a+j];
  for(int j=0;j<k;j++)for(int l=j+1;l<k;l++)if(x[j]>x[l]||farCorner(x[j],x[l]))return;
  auto old=[&](int j){return !(enter&&j==k-1);};           // is the wire a+j already in the front
  int below=s.gap[a],above=enter?FREE:s.gap[b+1],inner[2]={0,0};
  for(int j=0;j+1<k;j++)inner[j]=s.gap[a+1+j];
  if(enter){                                               // (5.3): a new triangle over a double half-edge
    if(b>=s.m||inner[k-2]!=T_NONE||!isT(s.gap[b-1]))return;
    for(int j=b;j<s.m;j++){if(s.row[j]!=INSIDE&&s.row[j]!=DONE)return;
      if(s.row[j]==INSIDE&&isT(s.gap[j])==isT(s.gap[j+1]))return;}
  }else{
    bool fresh=false;for(int j=a;j<=b;j++)fresh|=!s.hidden[j];
    if(!fresh)return;                                      // it should have been swept earlier
    for(int j=0;j+1<k;j++)if(inner[j]==N0||inner[j]==N1||inner[j]==T_NONE)return;}
  auto left=[&](int j){return j<0?isT(below):j>=k-1?isT(above):isT(inner[j]);};
  int lk[3];for(int j=0;j<k;j++)lk[j]=left(j-1)+left(j);   // kinds of left half-edges: 0 unused, 1 single, 2 double
  for(int rt=0;rt<1<<(k-1);rt++){
    auto right=[&](int j){return j<0?isT(below):j>=k-1?isT(above):bool(rt>>j&1);};
    int rk[3],word=rt|isT(above)<<(k-1)|isT(below)<<(2*k-1),count[3]={},isolated=0,rightU=0,rightD=0;
    for(int j=0;j+1<k;j++)word|=left(j)<<(2*k-2-j);
    for(int j=0;j<k;j++){rk[j]=right(j-1)+right(j);count[lk[j]]++;count[rk[j]]++;rightU+=rk[j]==0;rightD+=rk[j]==2;}
    for(int h=0;h<2*k;h++)isolated+=(word>>h&1)&&!(word>>(h+1)%(2*k)&1)&&!(word>>(h+2*k-1)%(2*k)&1);
    bool inC=count[1]<2*k;if(!inC&&k==3)continue;          // no triple vertices off the seam
    if(enter&&!inC)continue;
    int charge=s.charge,defect=s.defect+enter,balance=s.balance;
    if(inC){
      charge+=2*rightU+(k==3?count[0]+2*isolated:count[2]);
      defect+=k==3?count[0]+2*isolated:(count[0]==4||count[2]==4)+(count[0]==2);
      balance+=2*rightU-2*rightD+6*(k==3);
      if(charge>Q)continue;
      bool bad=false;for(int j=0;j<k;j++)bad|=old(j)&&s.row[a+j]==DONE;
      if(bad)continue;}
    int side[3];for(int j=0;j<k;j++)
      side[j]=lk[j]==2?T_DOUBLE:inC&&old(j)&&s.row[a+j]==INSIDE&&lk[j]==1?T_INNER:T_OUTER;
    for(int j=0;j+1<k;j++)if(left(j)){                     // closed triangles: an inner side needs two double ones
      int c=0,d=0;for(int z:{side[j],side[j+1],enter&&j==k-2?int(T_OUTER):inner[j]}){c+=z==T_INNER;d+=z==T_DOUBLE;}
      if(c&&d<2)defect+=c;}
    auto passed=[](int g,int sd){return g==N0?int(N1):g==T_NONE?sd:isT(g)?-1:int(FREE);};
    int nb=passed(below,side[0]),na=enter?int(FREE):passed(above,side[k-1]);
    if(defect>1||nb<0||na<0)continue;
    bool cycle=false;if(inC)for(int j=0;j+1<k;j++)         // an N-face inside a cycle of C
      cycle|=!left(j)&&lk[j]!=1&&lk[j+1]!=1&&old(j+1)&&s.frag[a+j]==s.frag[a+j+1];
    if(cycle)continue;

    State t=s;
    if(enter)t.m=b+1;
    t.charge=charge;t.balance=balance;
    t.gap[a]=Gap(nb);t.gap[b+1]=Gap(na);for(int j=0;j+1<k;j++)t.gap[a+1+j]=rt>>j&1?T_NONE:N0;
    for(int j=0;j<k;j++){t.line[b-j]=x[j];t.hidden[a+j]=0;}
    for(int j=0;j<a;j++)t.hidden[j]=1;
    done.push_back({k,{x[0],x[1],k==3?x[2]:0},word});
    if(inC){
      int f=NOFRAG;for(int j=0;j<k;j++)if(lk[j]!=1)f=min<int>(f,s.frag[a+j]); // fragments of C joined by the vertex
      if(f==NOFRAG)for(f=0;count_if(s.frag,s.frag+s.m,[&](int z){return z==f;});)f++;
      for(int j=0;j<k;j++)if(lk[j]!=1)for(int z=0;z<t.m;z++)if(t.frag[z]==s.frag[a+j])t.frag[z]=f;
      bool open=false,alive=false;
      for(int j=0;j<k;j++){t.frag[a+j]=rk[j]==1?NOFRAG:f;t.row[a+j]=INSIDE;if(old(j)&&s.row[a+j]==BREAK)t.broken=CLOSED;}
      for(int z=0;z<t.m;z++){open|=t.frag[z]!=NOFRAG;alive|=t.frag[z]==f;}
      t.defect=defect;
      if(alive)sweep(t,depth+1);else if(!open)finish(t,depth+1);
    }else{
      for(int j=0;j<k;j++)t.frag[a+j]=NOFRAG;
      Row p[2]={s.row[a],s.row[b]};bool free=p[0]==BEFORE&&p[1]==BEFORE;
      for(int g=-1;g<2;g++){                               // which of the two rows is in the break after the vertex
        if(g<0?p[0]==BREAK||p[1]==BREAK||(p[0]==BEFORE)!=(p[1]==BEFORE):p[1-g]==BREAK||(p[g]!=BREAK&&p[g]!=INSIDE))continue;
        if(g>=0&&p[g]==INSIDE&&s.broken>PROMISED)continue; // the second break
        bool use=!free;if(use&&(s.broken==CLOSED||(s.broken==NO&&defect)))continue;
        State q=t;q.defect=use?1:defect;
        if(use)q.broken=g>=0||s.broken==OPEN?OPEN:PROMISED;
        for(int j=0;j<2;j++)q.row[b-j]=p[j]==BEFORE?BEFORE:j==g?BREAK:DONE;
        sweep(q,depth+1);}}
    done.pop_back();}}

static void sweep(const State&s,int depth){
  if(parts>1&&depth==6&&branch++%parts!=part)return;
  nodes+=!part||depth>=6;                                  // nodes above the division are counted once
  for(int i=1;i<s.m;i++)if(ready(s.gap[i])&&s.line[i-1]>s.line[i])return; // the next vertex of both wires closes it
  for(int i=0;i+1<s.m;i++)for(int k=2;k<=3&&i+k<=s.m;k++)place(s,i,k,false,depth);
  if(!s.defect)for(int i=0;i+1<s.m;i++)for(int k=2;k<=3&&i+k<=s.m;k++)place(s,i,k,true,depth);}

int main(int c,char**v){
  auto require=[](bool ok,const char*what){if(!ok){fprintf(stderr,"window: %s\n",what);exit(1);}};
  require(c==4||c==6,"usage: window n Q RAYS [PART PARTS]");
  n=atoi(v[1]);Q=atoi(v[2]);r=Q+2;long rays=strtol(v[3],0,0);if(c==6){part=atoi(v[4]);parts=atoi(v[5]);}
  require(Q>=2&&Q<=14&&Q%2==0&&n>r+1,"Q must be even, 2..14, and n > Q+3");
  require(rays>0&&rays&1&&rays>>(r-1)==1,"the first and the last end must be rays");
  State s;memset(&s,0,sizeof s);s.m=r;int f=0;for(auto&g:s.gap)g=FREE;
  for(int i=0;i<r;i++){s.line[i]=i;s.row[i]=BEFORE;s.frag[i]=rays>>i&1?f++:NOFRAG;}
  for(int i=0;i<r;i++)if(!(rays>>i&1)){require(!(rays>>(i+1)&1),"unpaired corner");
    swap(s.line[i],s.line[i+1]);s.gap[i+1]=T_NONE;i++;}
  sweep(s,0);
  printf("end %lld %lld\n",nodes,fillings);}
