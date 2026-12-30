// one-ended search over ALL tours (only dead ends are cut, never by sums); then counts the directed tours with equal rows / equal columns / both
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; int m,n,N; u64 nb[64]; int path[64]; long long all=0,ro=0,co=0,bo=0;
void rec(int k,u64 fr){int l=path[k-1]; if(k==N){all++;int R[12]={0},C[12]={0};for(int i=0;i<N;i++){R[path[i]/n]+=i+1;C[path[i]%n]+=i+1;}bool a=true,b=true;for(int i=0;i<m;i++)a&=2*R[i]==n*(N+1);for(int j=0;j<n;j++)b&=2*C[j]==m*(N+1);ro+=a;co+=b;bo+=a&&b;return;}
 u64 av=fr|(1ull<<l);int ones=0;for(u64 f=fr;f;f&=f-1){int c=__builtin_ctzll(f);int d=__builtin_popcountll(nb[c]&av);if(d==0)return;if(d==1&&++ones>1)return;}
 for(u64 x=nb[l]&fr;x;x&=x-1){int c=__builtin_ctzll(x);path[k]=c;rec(k+1,fr&~(1ull<<c));}}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int a,char**g){long long x=0,y=0;if(a!=3||!readInt(g[1],1,12,x)||!readInt(g[2],1,12,y)||x*y>64){fprintf(stderr,"usage: plain ROWS COLUMNS (sides up to 12, at most 64 cells)\n");return 2;}m=x;n=y;N=m*n;for(int i=0;i<N;i++){nb[i]=0;for(int j=0;j<N;j++){int p=abs(i/n-j/n),q=abs(i%n-j%n);if((p==1&&q==2)||(p==2&&q==1))nb[i]|=1ull<<j;}}
 u64 full=N==64?~0ull:(1ull<<N)-1;for(int s=0;s<N;s++){path[0]=s;rec(1,full&~(1ull<<s));}
 printf("%dx%d directed tours %lld, rows equal %lld, columns equal %lld, both %lld  t=%.1f\n",m,n,all,ro,co,bo,(double)clock()/CLOCKS_PER_SEC);}
