#include <bits/stdc++.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
using namespace std;
// Tentative undirected paths. The index of a cell is 6*column+row.
int degree[72],edgeTo[72][2],option[72][4],countOpt[72];
int limit=18;
struct Chain {
    int cells[40],size,num[5];
};
Chain paths[24];
long long hist[3][16],legals[3][16];
using Mask=__uint128_t;
int parity(int v){return (v/6+v%6)&1;}
int maxEnds,rankA,cols[12];
long long mat[3][16];
int values[72],dir[12];
long long tried;
using Bits=uint64_t;
Bits attack[72],square[72],colmask[12],color[2];
int where[74],sumcol[12];
long long passed;
int part,parts,period;
bool jump(int a,int b){return abs(a/6-b/6)*abs(a%6-b%6)==2;}
void accept(int ends,int freeCount,Mask used){
    legals[ends][freeCount]++;
    if(++tried%period)return;
    Bits empty=(Bits(1)<<54)-1;
    fill(where,where+74,-1);
    fill(sumcol,sumcol+12,0);

    for(int v=0;v<30;v++)if(degree[v]){
        int k=values[v];where[k]=v;
        empty&=~square[v];sumcol[v/6]+=k;
    }
    for(int i=18;i<30;i++)if(degree[i]==1){
        int k=values[i];
        for(int j:{k-1,k+1})if(where[j]>=0&&!jump(i,where[j]))return;
    }
    for(int c=3;c<=4;c++)if(!(empty&colmask[c])&&sumcol[c]!=219)return;
    
    Mask missing=((Mask(1)<<73)-2)^(used<<1);
    Mask fringe=missing&(used|(used<<2));
    while(fringe){
        int k=(uint64_t)fringe?__builtin_ctzll(fringe):64+__builtin_ctzll(fringe>>64);
        Bits candidates=empty;
        if(where[k-1]>=0)candidates&=attack[where[k-1]];
        if(where[k+1]>=0)candidates&=attack[where[k+1]];
        if(!candidates)return;
        fringe&=fringe-1;
    }
    for(int c=3;c<=4;c++){
        Bits holes=empty&colmask[c];
        int n=__builtin_popcountll(holes),s=219-sumcol[c];
        if(s<n*(n+1)/2||s>n*(145-n)/2)return;
        if(n==1){
            if(!(missing>>s&1) || !(holes&color[s&1]))return;
            if(where[s-1]>=0 && !(attack[where[s-1]]&holes))return;
            if(where[s+1]>=0 && !(attack[where[s+1]]&holes))return;
        }
    }
    ++passed;
    for(int i=0;i<30;i++)cout.put(degree[i]?values[i]:0);
}
void label(int level,int ends,int freeCount,Mask used,long long *rhs){
    if(level<0){
        if(rhs[0]||rhs[1]||rhs[2])return;
        accept(ends,freeCount,used);return;
    }
    int idx=cols[level];Chain &p=paths[idx];
    int lo=1+parity(p.cells[0]),hi=72;
    if(level<rankA){
        long long a=mat[level][idx];
        if(rhs[level]%a)return;
        hi=lo=rhs[level]/a;
        if(lo<1||lo>72||lo%2==parity(p.cells[0]))return;
    }
    int delta=dir[idx]*(p.size-1);
    if(p.cells[0]<limit)lo=hi=dir[idx]==1?1:72;
    for(int k=lo;k<=hi;k+=2){
        int low=min(k,k+delta);
        if(low<1||low+p.size>73)continue;
        Mask occ=((Mask(1)<<p.size)-1)<<(low-1);
        if(occ&used)continue;
        long long rem[3]={};
        for(int i=0;i<rankA;i++)rem[i]=rhs[i]-mat[i][idx]*k;
        for(int j=0;j<p.size;j++)values[p.cells[j]]=k+dir[idx]*j;
        label(level-1,ends,freeCount,used|occ,rem);
    }
}
void solve(int ends,int freeCount,int m){

    // Keep a transformed identity as the last three columns.
    for(int i=0;i<3;i++){
        for(int j=0;j<m;j++){mat[i][j]=paths[j].num[i];cols[j]=j;}
        for(int j=0;j<3;j++)mat[i][m+j]=i==j;
    }
    rankA=0;
    for(int j=0;j<m && rankA<3;j++){
        if(paths[j].cells[0]<limit)continue;
        int r=rankA;
        while(r<3 && !mat[r][j])r++;
        if(r==3)continue;
        if(r!=rankA)swap(mat[r],mat[rankA]);
        swap(cols[j],cols[rankA]);
        for(int i=rankA+1;i<3;i++){
            long long a=mat[rankA][j],b=mat[i][j];
            for(int t=0;t<m+3;t++)mat[i][t]=a*mat[i][t]-b*mat[rankA][t];
        }
        rankA++;
    }
    for(int mask=0;mask<(1<<freeCount);mask++){
        int sums[3]={219,219,219},pos=0;
        for(int j=0;j<m;j++){
            Chain &p=paths[j];
            dir[j]=p.cells[0]<limit?(parity(p.cells[0])?-1:1):((mask>>pos++)&1?1:-1);
            for(int t=0;t<p.size;t++)if(p.cells[t]<limit)sums[p.cells[t]/6]-=dir[j]*t;
        }
        long long rhs[3]={};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)rhs[i]+=mat[i][m+j]*sums[j];
        bool ok=true;
        for(int i=rankA;i<3;i++){
            for(int j=0;j<ends;j++)rhs[i]-=mat[i][j]*(dir[j]==1?1:72);
            if(rhs[i])ok=false;
            rhs[i]=0;
        }
        if(ok)label(m-1,ends,freeCount,0,rhs);
    }
}

void record(int ends){
    bool seen[72]={};
    int m=0,freeCount=0;
    for(int i=0;i<limit+12;i++)if(degree[i]==1&&!seen[i]){
        Chain &p=paths[m++];p={};
        int prev=-1;
        for(int j=i;j>=0;){
            seen[j]=true;
            p.cells[p.size++]=j;
            p.num[j/6]++;
            int next=edgeTo[j][0];
            if(next==prev)next=degree[j]==2?edgeTo[j][1]:-1;
            prev=j;j=next;
        }
        if(i<limit && prev<limit)return;
        if(i>=limit)freeCount++;
    }
    for(int i=0;i<limit;i++)if(!seen[i])return;
    if(ends==2 && parity(paths[0].cells[0])==parity(paths[1].cells[0]))return;
    if(ends==maxEnds && hist[ends][freeCount]++%parts==part)solve(ends,freeCount,m);
}
void generate(int v,int ends){
    if(v==limit){record(ends);return;}
    int need=2-degree[v];
    if(need==0){generate(v+1,ends);return;}
    if(ends<maxEnds && need==1)generate(v+1,ends+1);
    auto link=[&](int w){
        edgeTo[v][degree[v]++]=w;
        edgeTo[w][degree[w]++]=v;
    };
    for(int i=0;i<countOpt[v];i++){
        int w=option[v][i];if(degree[w]==2)continue;
        link(w);
        if(need==1)generate(v+1,ends);
        else{
            if(ends<maxEnds)generate(v+1,ends+1);
            for(int j=0;j<i;j++){
                int u=option[v][j];if(degree[u]==2)continue;
                link(u);generate(v+1,ends);degree[u]--;degree[v]--;
            }
        }
        degree[w]--;degree[v]--;
    }
}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int argc,char**argv){
    long long x[4]={};
    if(argc!=5||!readInt(argv[1],0,2,x[0])||!readInt(argv[3],1,1000000,x[2])||!readInt(argv[2],0,x[2]-1,x[1])||!readInt(argv[4],1,1000000,x[3])){
        cerr<<"usage: prefix ENDS PART PARTS PERIOD   (the full lists: ENDS = 0, 1, 2 with 0 1 1)"<<endl;return 2;
    }
    maxEnds=x[0];
#ifdef _WIN32
    _setmode(_fileno(stdout),_O_BINARY);   // otherwise Windows changes every byte 10 in the list
#endif
    for(int i=0;i<60;i++)for(int j=i+1;j<72;j++)
        if((j/6-i/6)*abs(i%6-j%6)==2)option[i][countOpt[i]++]=j;
    part=x[1];parts=x[2];period=x[3];
    for(int i=18;i<72;i++){
        square[i]=Bits(1)<<(i-18);colmask[i/6]|=square[i];color[1-parity(i)]|=square[i];
        for(int j=0;j<72;j++)if(jump(i,j))attack[j]|=square[i];
    }
    generate(0,0);
    cerr<<"assignments "<<tried<<" passed "<<passed<<" time "<<double(clock())/CLOCKS_PER_SEC<<endl;
    cout.flush();
    if(!cout){cerr<<"write error"<<endl;return 1;}
}
