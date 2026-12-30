// 4xn magic knight tours <-> pairs of walks P,Q on columns 1..n (steps +-1,+-2), each column visited once at an odd and once at an even time,
// with equal sums of visit times in every column, ends differing by 2, plus the two long-row conditions. Counts tours and prints examples.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n; int8_t w[80]; int ta[40],tb[40]; bool vo[48],vi[48]; long long cnt=0; long long nodes=0;
struct R{u64 h;int AE;int8_t e;int8_t w[64];}; vector<R> v; u64 zk[40][80];
inline int dg_o(int c){return (c>1&&!vi[c-1])+(c>2&&!vi[c-2])+(c<n&&!vi[c+1])+(c+1<n&&!vi[c+2]);}
inline int dg_i(int c){return (c>1&&!vo[c-1])+(c>2&&!vo[c-2])+(c<n&&!vo[c+1])+(c+1<n&&!vo[c+2]);}
void dfs(int t,int c){ nodes++; // at column c, time t just placed
 if(t==2*n){ cnt++; int T=n*(n+1)/2,SE=0,AE=0;u64 h=0;for(int k=1;k<=n;k++){int s=(ta[k]+1)/2+tb[k]/2; if(k%2==0){SE+=s;AE+=(ta[k]+1)/2;} h^=zk[k][s];} if(SE!=T)return; R r;r.h=h;r.AE=AE;r.e=c;memcpy(r.w,w+1,2*n);v.push_back(r);return;}
 bool nxout=(t+1)%2==1; // next is outer?
 // prune: unvisited vertices adjacent only to visited ones
 int low=0; for(int k=max(1,c-6);k<=min(n,c+6);k++){ if(!vo[k]){int d=dg_o(k); bool adj=!nxout?false:(abs(k-c)==1||abs(k-c)==2); if(d+adj==0)return; if(d+adj==1&&!(adj&&false)){ if(d+adj==1) low+= (adj?0:1);} } if(!vi[k]){int d=dg_i(k); bool adj=nxout?false:(abs(k-c)==1||abs(k-c)==2); if(d+adj==0)return; if(d+adj==1) low+=(adj?0:1);} }
 if(low>1)return;
 for(int d:{-2,-1,1,2}){int x=c+d;if(x<1||x>n)continue; if(nxout){if(vo[x])continue;vo[x]=true;ta[x]=t+1;w[t+1]=x;dfs(t+1,x);vo[x]=false;} else {if(vi[x])continue;vi[x]=true;tb[x]=t+1;w[t+1]=x;dfs(t+1,x);vi[x]=false;}}
}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int a,char**g){long long x0=0,x1=0;if((a!=2&&a!=3)||!readInt(g[1],4,30,x0)||x0%2||(a==3&&!readInt(g[2],0,1000000000,x1))){fprintf(stderr,"usage: four_rows COLUMNS [HOW_MANY_TO_PRINT]\nneeds an even number of columns, 4 to 30\n");return 2;}n=x0;int show=x1;mt19937_64 r(5);for(auto&x:zk)for(auto&y:x)y=r();
 for(int s=1;s<=n;s++){vo[s]=true;ta[s]=1;w[1]=s;dfs(1,s);vo[s]=false;}
 sort(v.begin(),v.end(),[](const R&x,const R&y){return x.h<y.h;});int T=n*(n+1)/2;long long pairs=0,semi=0;
 for(size_t i=0;i<v.size();){size_t j=i;while(j<v.size()&&v[j].h==v[i].h)j++;for(size_t p=i;p<j;p++)for(size_t q=i;q<j;q++)if(abs(v[p].e-v[q].e)==2){semi++;if(v[p].AE+v[q].AE==T){pairs++;if(pairs<=show){printf("P");for(int k=0;k<2*n;k++)printf(" %d",v[p].w[k]);printf("\nQ");for(int k=0;k<2*n;k++)printf(" %d",v[q].w[k]);puts("");}}}i=j;}
 printf("n=%d walks=%lld kept=%zu pairs(equal column sums & S_E ok)=%lld magic pairs=%lld nodes=%lld t=%.1f\n",n,cnt,v.size(),semi,pairs,nodes,(double)clock()/CLOCKS_PER_SEC);}
