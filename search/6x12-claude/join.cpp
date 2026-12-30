// Join left and right ends of closed 6x12 tours with equal columns and equal rows.
// The list ends.bin must be the complete one: the program stops if its length, number of entries or fingerprint is wrong.
// ./join ends.bin PARTS FROM TO FOLDER     jobs FROM..TO-1 of PARTS, one result file per job (finished jobs are skipped)
// ./join ends.bin control FILE             control: find the given closed tours again, with their own line sums
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 M; typedef uint64_t U;
struct B{unsigned char a[30];};
static bool adj(int a,int b){int x=abs(a/6-b/6),y=abs(a%6-b%6);return x*y==2;}
static U att[72],COL[12],ROW[6],CL[2]; static M FULL;
static inline int ctz(M x){U l=(U)x;return l?__builtin_ctzll(l):64+__builtin_ctzll((U)(x>>64));}
static inline int nx(int k){return k==72?1:k+1;} static inline int pv(int k){return k==1?72:k-1;}
static inline M rotl(M x){return ((x<<1)&FULL)|((x>>72&1)<<1);} static inline M rotr(M x){return ((x>>1)&FULL&~(M)1)|((x>>1&1)<<72);}
struct Grp{M m;bool wrap;vector<B> v;};
static vector<Grp> G;
static bool wrapped(const B&b){int p1=-1,p72=-1;for(int i=0;i<30;i++){if(b.a[i]==1)p1=i;if(b.a[i]==72)p72=i;}
    return p1>=0&&p72>=0&&adj(p1,p72)&&(p1<18||p72<18);}
// both 1 and 72 in columns 4,5 only: the move is not incident to columns 1-3, so "not wrapped"
struct S{
    int target[6]; int ct[12]={219,219,219,219,219,219,219,219,219,219,219,219}; long long pairs=0,boards=0,rowsok=0,nodes=0,found=0; string res;
    int pos[73],val[72],col[12],row[6]; bitset<1024> poss[7][7]; // [even][odd]
    void dfs(U empty,M miss,M fr){
        nodes++;
        int fk=0;U fc=0;
        for(int c=3;c<9;c++){U h=empty&COL[c];int s=col[c];if(!h){if(s)return;continue;}
            int n=__builtin_popcountll(h);if(s<n*(n+1)/2||s>n*(145-n)/2)return;if(n==1&&!fk){fk=s;fc=h;}}
        for(int r=0;r<6;r++){U h=empty&ROW[r];int s=row[r];if(!h){if(s)return;continue;}
            int n=__builtin_popcountll(h);if(s<n*(n+1)/2||s>n*(145-n)/2)return;if(n==1&&!fk){fk=s;fc=h;}}
        if(!empty){found++;for(int r=0;r<6;r++)for(int c=0;c<12;c++)res+=to_string(val[c*6+r])+(c<11?' ':'\n');res+='\n';return;}
        int k;U mv;
        if(fk){k=fk;if(k>72||!(miss>>k&1))return;mv=fc&CL[k&1];if(pos[pv(k)]>=0)mv&=att[pos[pv(k)]];if(pos[nx(k)]>=0)mv&=att[pos[nx(k)]];if(!mv)return;}
        else{int best=99;k=0;mv=0;for(M f=fr;f;f&=f-1){int x=ctz(f);U m=empty;if(pos[pv(x)]>=0)m&=att[pos[pv(x)]];if(pos[nx(x)]>=0)m&=att[pos[nx(x)]];
            if(!m)return;int n=__builtin_popcountll(m);if(n<best){best=n;k=x;mv=m;}}}
        M bit=(M)1<<k,mi=miss&~bit,f2=(fr|((M)1<<pv(k))|((M)1<<nx(k)))&mi;
        for(;mv;mv&=mv-1){int v=18+__builtin_ctzll(mv);col[v/6]-=k;row[v%6]-=k;pos[k]=v;val[v]=k;dfs(empty&~((U)1<<(v-18)),mi,f2);pos[k]=-1;col[v/6]+=k;row[v%6]+=k;}
    }
    struct E{const B*b;int s[6],e[6],o[6];};
    vector<E> LE,RE;
    // necessary conditions for columns 4,5 of one end, given the labels still missing
    void prep(const vector<B>&v,M miss,vector<E>&out,bool right){
        out.clear();
        for(auto&b:v){
            bool ok=true;
            for(int c=3;c<5&&ok;c++){int s=ct[right?11-c:c],e=3,o=3;int h=-1;for(int r=0;r<6;r++){int k=b.a[c*6+r];if(k){s-=k;(k&1?o:e)--;}else h=c*6+r;}
                if(s<0||s>1023||!poss[e][o][s]){ok=false;break;}
                if(e+o==1){ // the cell must fit its known neighbours on this side
                    for(int i=0;i<30;i++)if(b.a[i]&&(nx(b.a[i])==s||pv(b.a[i])==s)&&!adj(i,h)){ok=false;break;}}
            }
            if(!ok)continue;
            // every missing label next to a label of this end needs a free cell here or in columns 6,7
            int p[73];memset(p,-1,sizeof p);U emp=((U)1<<36)-1;for(int i=0;i<30;i++)if(b.a[i]){p[b.a[i]]=i;if(i>=18)emp&=~((U)1<<(i-18));}
            for(int i=0;i<30&&ok;i++)if(b.a[i])for(int k:{nx(b.a[i]),pv(b.a[i])})if(miss>>k&1){U m=emp;if(p[pv(k)]>=0)m&=att[p[pv(k)]];if(p[nx(k)]>=0)m&=att[p[nx(k)]];if(!m){ok=false;break;}}
            if(!ok)continue;
            E x;x.b=&b;for(int r=0;r<6;r++){x.s[r]=0;x.e[r]=x.o[r]=0;for(int c=0;c<5;c++){int k=b.a[c*6+r];if(k){x.s[r]+=k;(k&1?x.o:x.e)[r]++;}}}
            out.push_back(x);
        }
    }
    void pair(const Grp&A,const Grp&Bq){
        pairs++;M miss=FULL&~(A.m|Bq.m);
        for(auto&x:poss)for(auto&y:x)y.reset();
        poss[0][0][0]=1;for(M m=miss;m;m&=m-1){int k=ctz(m);if(k&1){for(int e=0;e<7;e++)for(int o=6;o;o--)poss[e][o]|=poss[e][o-1]<<k;}else for(int e=6;e;e--)for(int o=0;o<7;o++)poss[e][o]|=poss[e-1][o]<<k;}
        prep(A.v,miss,LE,false);if(LE.empty())return;prep(Bq.v,miss,RE,true);if(RE.empty())return;
        boards+=(long long)LE.size()*RE.size();
        M u=A.m|Bq.m,fr=(rotl(u)|rotr(u))&miss;
        for(auto&l:LE)for(auto&r:RE){
            bool ok=true;for(int i=0;i<6;i++){int s=target[i]-l.s[i]-r.s[5-i],e=6-l.e[i]-r.e[5-i],o=6-l.o[i]-r.o[5-i];if(s<0||s>1023||!poss[e][o][s]){ok=false;break;}row[i]=s;}
            if(!ok)continue;rowsok++;
            memset(pos,-1,sizeof pos);U emp=((U)1<<36)-1;for(int c=0;c<12;c++)col[c]=ct[c];
            for(int i=0;i<30;i++){int k=l.b->a[i];if(k){pos[k]=i;val[i]=k;col[i/6]-=k;if(i>=18)emp&=~((U)1<<(i-18));}
                k=r.b->a[i];if(k){int v=71-i;pos[k]=v;val[v]=k;col[v/6]-=k;if(v<54)emp&=~((U)1<<(v-18));}}
            dfs(emp,miss,fr);
        }
    }
};
static M rev(M m){M r=0;for(int k=1;k<=72;k++)if(m>>k&1)r|=(M)1<<(73-k);return r;}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
static const long long ENDS=16937582; static const U FINGER=9185790988255861889ull;   // the complete list, see README.md
static const char*USAGE="usage: join ends.bin PARTS FROM TO FOLDER   (0 <= FROM < TO <= PARTS)\n       join ends.bin control FILE\n";
int main(int n,char**a){
    long long X[3]={0,0,0};bool control=n==4&&string(a[2])=="control";
    if(!control&&!(n==6&&readInt(a[2],1,1000000,X[0])&&readInt(a[4],1,X[0],X[2])&&readInt(a[3],0,X[2]-1,X[1]))){fputs(USAGE,stderr);return 2;}
    FULL=(((M)1<<73)-1)&~(M)1;
    for(int i=18;i<54;i++){U b=(U)1<<(i-18);COL[i/6]|=b;ROW[i%6]|=b;CL[((i/6+i%6)&1)?0:1]|=b;for(int j=0;j<72;j++)if(adj(i,j))att[j]|=b;}
    long long total=0;U finger=14695981039346656037ull;   // to recognise the list again
    map<pair<bool,M>,int> id;{ifstream f(a[1],ios::binary);if(!f){fprintf(stderr,"cannot open %s\n",a[1]);return 1;}B b;while(f.read((char*)&b,30)){total++;for(int k:b.a)finger=(finger^k)*1099511628211ull;M m=0;for(int k:b.a)if(k)m|=(M)1<<k;auto key=make_pair(wrapped(b),m);auto it=id.find(key);if(it==id.end()){it=id.emplace(key,G.size()).first;G.push_back({m,key.first,{}});}G[it->second].v.push_back(b);}
        if(f.bad()||f.gcount()||total!=ENDS||finger!=FINGER){fprintf(stderr,"%s is not the complete list of ends: %lld entries, fingerprint %llu\n",a[1],total,(unsigned long long)finger);return 1;}}
    // sort: not wrapped first
    stable_sort(G.begin(),G.end(),[](const Grp&x,const Grp&y){return x.wrap<y.wrap;});
    int n0=0;long long b0=0,b1=0;for(auto&g:G){if(!g.wrap){n0++;b0+=g.v.size();}else b1+=g.v.size();}
    map<pair<bool,M>,int> ix;for(int i=0;i<(int)G.size();i++)ix[{G[i].wrap,G[i].m}]=i;
    vector<int> rv(G.size());for(int i=0;i<(int)G.size();i++){auto it=ix.find({G[i].wrap,rev(G[i].m)});if(it==ix.end()||G[it->second].v.size()!=G[i].v.size()){puts("list not closed under reversal");return 1;}rv[i]=it->second;}
    fprintf(stderr,"groups %d without the closing move, %d with; boards %lld %lld\n",n0,(int)G.size()-n0,b0,b1);
    if(control){
        ifstream f(a[3]);if(!f){fprintf(stderr,"cannot open %s\n",a[3]);return 1;}vector<int> t(72);int ok=0,tot=0;
        while(1){bool e=false;for(int i=0;i<72;i++)if(!(f>>t[i])){e=true;break;}if(e)break;tot++;
            S s;B L{},R{};int c[72];for(int r=0;r<6;r++){s.target[r]=0;for(int x=0;x<12;x++){c[x*6+r]=t[r*12+x];s.target[r]+=t[r*12+x];}}
            for(int x=0;x<12;x++){s.ct[x]=0;for(int r=0;r<6;r++)s.ct[x]+=t[r*12+x];}int ps[73];for(int i=0;i<72;i++)ps[c[i]]=i;
            auto mk=[&](B&b,bool right){for(int i=0;i<18;i++){int v=right?71-i:i;for(int k:{c[v],nx(c[v]),pv(c[v])}){int w=ps[k];b.a[right?71-w:w]=k;}}};
            mk(L,false);mk(R,true);bool sw=wrapped(R);
            auto fd=[&](B&b)->Grp*{M m=0;for(int k:b.a)if(k)m|=(M)1<<k;auto it=ix.find({wrapped(b),m});if(it==ix.end())return 0;for(auto&x:G[it->second].v)if(!memcmp(x.a,b.a,30))return &G[it->second];return 0;};
            Grp*x=fd(L),*y=fd(R);if(!x||!y){puts("end block MISSING");continue;}
            (void)sw;s.pair(*x,*y);string w;for(int r=0;r<6;r++)for(int x=0;x<12;x++)w+=to_string(t[r*12+x])+(x<11?' ':'\n');
            bool g=s.res.find(w)!=string::npos;ok+=g;if(!g)puts("tour NOT found by the join");}
        printf("control: %d of %d tours found again\n",ok,tot);return 0;}
    int parts=X[0],from=X[1],to=X[2];string dir=a[5];
    // finished jobs are kept only if they come from the same list and the same number of parts
    {string tag=to_string(parts)+" parts, "+to_string(total)+" ends, fingerprint "+to_string(finger),old;
     ifstream f(dir+"/input.txt");if(getline(f,old)){if(old!=tag){fprintf(stderr,"%s holds jobs from another input\n",dir.c_str());return 1;}}
     else{for(int p=0;p<parts;p++)if(ifstream(dir+"/"+to_string(p)+".done")){fprintf(stderr,"%s holds jobs of unknown origin, start with an empty folder\n",dir.c_str());return 1;}
      ofstream o(dir+"/input.txt");o<<tag<<"\n";o.close();if(!o){perror("jobs folder");return 1;}}}
    #pragma omp parallel for schedule(dynamic,1)
    for(int p=from;p<to;p++){string fn=dir+"/"+to_string(p)+".done";if(ifstream(fn))continue;
        S s;for(int&x:s.target)x=438;
        for(int i=p;i<(int)G.size();i+=parts){M cl=G[i].m|rotl(G[i].m)|rotr(G[i].m);int ri=rv[i];
            int lim=min(i,n0);  // right end never holds the closing move
            for(int j=0;j<lim;j++)if(!(cl&G[j].m)){
                // reversal + reflection maps the unordered pair {i,j} to {rv i, rv j}
                int x=ri,y=rv[j];if(x<y)swap(x,y);if(make_pair(x,y)<make_pair(i,j))continue;
                s.pair(G[i],G[j]);}}
        ofstream o(fn+".tmp");o<<s.pairs<<' '<<s.boards<<' '<<s.rowsok<<' '<<s.nodes<<' '<<s.found<<"\n"<<s.res;o.close();if(!o||rename((fn+".tmp").c_str(),fn.c_str())){perror("write");exit(1);}}
}
