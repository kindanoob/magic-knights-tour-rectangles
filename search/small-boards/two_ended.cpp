// Full search for magic knight's tours on an m x n board, building the tour from both ends at once (cells 1,N then 2,N-1, ...).
// Pruning: every line (row or column) must still be able to reach its total with the numbers left in the middle; every free cell needs two possible neighbours.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; int m,n,N; vector<int> nb[80]; int rowOf[80],colOf[80]; u64 nbm[80]; u64 freeM; int dev[40],rem_[40],L; long long nodes=0,sol=0; int part=0,parts=1; double tl=1e18; long long lev[64];
int mx[64][17]; // mx[M][k] = upper bound for the sum (doubled deviations) of k different numbers left when M pairs are left
bool okline(int l,int M){int d=abs(dev[l]);return rem_[l]==0?d==0:d<=mx[M][rem_[l]];}
void put(int c,int d){freeM&=~(1ull<<c);dev[rowOf[c]]+=d;rem_[rowOf[c]]--;dev[colOf[c]]+=d;rem_[colOf[c]]--;}
void unput(int c,int d){freeM|=1ull<<c;dev[rowOf[c]]-=d;rem_[rowOf[c]]++;dev[colOf[c]]-=d;rem_[colOf[c]]++;}
void rec(int k,int a,int b){ // k pairs placed; a = cell with number k, b = cell with number N+1-k
 nodes++;lev[k]++; int M=N/2-k; if(M==0){ if(nbm[a]>>b&1){sol++;} return;}
 u64 heads=(1ull<<a)|(1ull<<b);
 for(u64 f=freeM;f;f&=f-1){int c=__builtin_ctzll(f);if(__builtin_popcountll(nbm[c]&(freeM|heads))<2)return;}
 int d=N-1-2*k; // doubled deviation of the next numbers: k+1 -> -(N-1-2k), N-k -> +(N-1-2k)
 for(u64 x=nbm[a]&freeM;x;x&=x-1){int c=__builtin_ctzll(x);put(c,-d);
  for(u64 y=nbm[b]&freeM;y;y&=y-1){int e=__builtin_ctzll(y);put(e,d);bool ok=okline(rowOf[c],M-1)&&okline(colOf[c],M-1)&&okline(rowOf[e],M-1)&&okline(colOf[e],M-1); if(ok&&k%1==0)for(int l=0;l<L&&ok;l++)ok=okline(l,M-1); if(ok)rec(k+1,c,e);unput(e,d);}
  unput(c,-d);}}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
// Usage: ./two_ended ROWS COLUMNS [PART PARTS [SECONDS [levels]]]
int main(int A,char**g){long long x[4]={0,0,0,1};bool good=(A==3||(A>=5&&A<=7))&&readInt(g[1],1,16,x[0])&&readInt(g[2],1,16,x[1])&&x[0]*x[1]<=64&&x[0]*x[1]%2==0;
 if(good&&A>=5)good=readInt(g[4],1,1000000,x[3])&&readInt(g[3],0,x[3]-1,x[2]);if(good&&A>5){char*e;tl=strtod(g[5],&e);good=*g[5]&&!*e&&tl>0;}
 if(!good){fprintf(stderr,"usage: two_ended ROWS COLUMNS [PART PARTS [SECONDS [levels]]]\nneeds an even number of cells, at most 64, sides up to 16, and 0 <= PART < PARTS\n");return 2;}
 m=x[0];n=x[1];part=x[2];parts=x[3];N=m*n;L=m+n;bool complete=true;
 for(int i=0;i<N;i++){rowOf[i]=i/n;colOf[i]=m+i%n;nbm[i]=0;for(int j=0;j<N;j++){int p=abs(i/n-j/n),q=abs(i%n-j%n);if((p==1&&q==2)||(p==2&&q==1))nbm[i]|=1ull<<j;}}
 for(int M=0;M<=N/2;M++)for(int k=0;k<=16;k++){int s=0;for(int i=0;i<k;i++)s+=max(0,2*(M-i)-1);mx[M][k]=s;}
 freeM=N==64?~0ull:(1ull<<N)-1;for(int i=0;i<m;i++)rem_[i]=n;for(int j=0;j<n;j++)rem_[m+j]=m;
 int job=0; for(int a=0;a<N;a++)for(int b=0;b<N;b++){ if(((a/n+a%n)&1)==((b/n+b%n)&1))continue; // ends have opposite colours
   // symmetry: the smallest image of (a,b) under the 4 symmetries of the rectangle and reversal
   auto im=[&](int c,int s){int r=c/n,q=c%n;if(s&1)r=m-1-r;if(s&2)q=n-1-q;return r*n+q;}; bool mn=true;for(int s=0;s<4;s++){int x=im(a,s),y=im(b,s);if(make_pair(x,y)<make_pair(a,b)||make_pair(y,x)<make_pair(a,b))mn=false;} if(!mn)continue;
   if(job++%parts!=part)continue; put(a,-(N-1));put(b,N-1);rec(1,a,b);unput(b,N-1);unput(a,-(N-1)); if(A>5&&(double)clock()/CLOCKS_PER_SEC>tl){printf("INCOMPLETE: time limit after job %d\n",job);complete=false;goto done;}}
 done:
 printf("%dx%d part %d/%d jobs %d nodes %lld magic tours with canonical pair of ends (equivalent tours may repeat) %lld t=%.1f\n",m,n,part,parts,job,nodes,sol,(double)clock()/CLOCKS_PER_SEC);
 if(A>6){for(int i=1;i<=N/2;i++)printf("%lld ",lev[i]);puts("");}
 return complete?0:3;}
