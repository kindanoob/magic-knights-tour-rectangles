// Separate count of the pairs of ends that join.cpp must go through.   Usage: ./count_pairs ends.bin
#include <bits/stdc++.h>
using namespace std;typedef unsigned __int128 M;
int main(int n,char**g){if(n!=2)return 2;ifstream f(g[1],ios::binary);if(!f){fprintf(stderr,"cannot open %s\n",g[1]);return 1;}long long ends=0;unsigned char b[30];set<M> a,w;auto adj=[](int x,int y){return abs(x/6-y/6)*abs(x%6-y%6)==2;};
while(f.read((char*)b,30)){ends++;M m=0;int p=-1,q=-1;for(int i=0;i<30;i++)if(b[i]){m|=(M)1<<(b[i]-1);if(b[i]==1)p=i;if(b[i]==72)q=i;}
 bool wr=p>=0&&q>=0&&adj(p,q)&&min(p,q)<18;(wr?w:a).insert(m);}
if(f.bad()||f.gcount()||ends!=16937582){fprintf(stderr,"%s is not the complete list of ends: %lld entries\n",g[1],ends);return 1;}
vector<M>A(a.begin(),a.end()),W(w.begin(),w.end());M F=((M)1<<72)-1;auto sp=[&](M m){return m|((m<<1)&F)|(m>>71)|(m>>1)|((m&1)<<71);};
long long t=0;
#pragma omp parallel for reduction(+:t) schedule(dynamic,64)
for(size_t i=0;i<A.size();i++){M s=sp(A[i]);for(size_t j=0;j<i;j++)t+=!(s&A[j]);}
long long u=0;
#pragma omp parallel for reduction(+:u)
for(size_t i=0;i<W.size();i++){M s=sp(W[i]);for(auto x:A)u+=!(s&x);}
auto rv=[](M m){M r=0;for(int k=0;k<72;k++)if(m>>k&1)r|=(M)1<<(71-k);return r;};
long long fx=0;vector<M> SA,SW;for(auto x:A){M y=rv(x);if(!a.count(y))puts("not closed");if(y==x)SA.push_back(x);else if(x<y&&!(sp(x)&y))fx++;}
for(auto x:W)if(rv(x)==x)SW.push_back(x);
for(size_t i=0;i<SA.size();i++){for(size_t j=0;j<i;j++)fx+=!(sp(SA[i])&SA[j]);for(auto y:SW)fx+=!(sp(SA[i])&y);}
printf("fixed %lld, expected job pairs %lld\n",fx,(t+u+fx)/2);
printf("pairs without %lld, with closing move %lld, total %lld, half %lld\n",t,u,t+u,(t+u)/2);}
