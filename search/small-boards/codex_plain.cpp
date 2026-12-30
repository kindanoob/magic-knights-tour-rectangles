#include <bits/stdc++.h>
using namespace std;
using Mask=__uint128_t;
int width,N,board[80],leftsum[20],holes[20],col[80],row[80],degree[80],adj[80][8],len[80];
Mask nearMask[80],bit[80];
unsigned long long nodes[80],answers;
int first(Mask m){return (uint64_t)m?__builtin_ctzll(m):64+__builtin_ctzll(m>>64);}
void dfs(int v,int k,Mask unused,Mask tips,int deadline){
    int c=col[v],r=row[v];
    int s=leftsum[c]-k,t=holes[c]-1;
    if(s>t*(N-t+1) || s<t*(k+t+1))return;
    int a=leftsum[r]-k,b=holes[r]-1;
    if(a>b*(N-b+1) || a<b*(k+b+1))return;
    if(k==deadline){
        deadline=N+1;
        for(int i=0;i<width+6;i++)if(i!=c && i!=r && holes[i]){
            int d=leftsum[i]/holes[i]-holes[i]+1;
            if(d<=k)return;
            deadline=min(deadline,d);
        }
    }
    ++nodes[k];
    board[v]=k;
    if(k==N){
        ++answers;
        for(int i=0;i<N;i++)cout<<board[i]<<(i%width==width-1?'\n':' ');
        cout<<endl;
        board[v]=0;return;
    }
    unused^=bit[v];
    tips &= unused;
    Mask choices=unused&nearMask[v];
    if(choices){
        for(int i=0;i<len[v];i++){
            int u=adj[v][i];
            if(--degree[u]==1)tips|=bit[u]&unused;
            if(!degree[u] && k<N-1 && (unused&bit[u]))choices=0;
        }
        if(tips&(tips-1)){
            Mask other=tips&(tips-1);
            if(other&(other-1))choices=0;
            choices&=tips;
        }
        leftsum[c]=s;holes[c]=t;leftsum[r]=a;holes[r]=b;
        int d=min(deadline,min(t?s/t-t+1:999,b?a/b-b+1:999));
        while(choices){
            int u=first(choices);choices&=choices-1;
            dfs(u,k+1,unused,tips,d);
        }
        leftsum[c]+=k;holes[c]++;leftsum[r]+=k;holes[r]++;
        for(int i=0;i<len[v];i++)degree[adj[v][i]]++;
    }
    board[v]=0;
}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int argc,char**argv){
    long long w=0,start=0;
    if(argc!=3||!readInt(argv[1],4,12,w)||w%2||!readInt(argv[2],0,6*w-1,start)){
        cerr<<"usage: codex_plain COLUMNS START (six rows, even number of columns from 4 to 12, 0 <= START < 6 * COLUMNS)"<<endl;return 2;
    }
    width=w; N=width*6;
    for(int i=0;i<N;i++){
        col[i]=i%width;row[i]=width+i/width;bit[i]=Mask(1)<<i;
        for(int j=0;j<N;j++)if(abs(i%width-j%width)*abs(i/width-j/width)==2){
            adj[i][len[i]++]=j; nearMask[i]|=Mask(1)<<j;
        }
        degree[i]=len[i];
    }
    for(int i=0;i<width+6;i++){
        holes[i]=i<width?6:width;leftsum[i]=holes[i]*(N+1)/2;
    }
    dfs(start,1,(Mask(1)<<N)-1,0,N+1);
    cerr<<start<<" answers "<<answers<<" nodes "<<accumulate(nodes,nodes+N+1,0ULL)<<" seconds "<<double(clock())/CLOCKS_PER_SEC<<endl;
}
