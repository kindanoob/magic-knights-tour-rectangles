// Control: random closed 6x12 tours whose first three and last three columns add up to 219 (simulated annealing).
// Usage: ./random_tours SEED HOW_MANY >> tours.txt
#include <bits/stdc++.h>
using namespace std;int main(int n,char**a){if(n!=3||atoi(a[2])<1){fprintf(stderr,"usage: random_tours SEED HOW_MANY\n");return 2;}mt19937 g(atoi(a[1]));int want=atoi(a[2]);auto adj=[](int x,int y){int p=abs(x/12-y/12),q=abs(x%12-y%12);return p*q==2;};
 int got=0;while(got<want){vector<int>t;{ // random closed tour by Warnsdorff + repair
   while(1){vector<int> d(72);vector<char>u(72);t={int(g()%72)};u[t[0]]=1;while(1){int b=-1,bs=1e9;for(int y=0;y<72;y++)if(!u[y]&&adj(t.back(),y)){int c=0;for(int z=0;z<72;z++)c+=!u[z]&&adj(y,z);c=c*1000+g()%1000;if(c<bs){bs=c;b=y;}}if(b<0)break;u[b]=1;t.push_back(b);}if(t.size()==72&&adj(t[0],t[71]))break;}}
  auto cost=[&](){int s[12]={};for(int i=0;i<72;i++)s[t[i]%12]+=i+1;int c=0;for(int i=0;i<12;i++)if(i<3||i>8)c+=abs(s[i]-219);return c;};
  int c=cost();double T=30;for(long it=0;it<6000000&&c;it++){T=max(1.0,30*exp(-it/1.2e6));int i=g()%72,j=g()%72;if(i>j)swap(i,j);
    if(g()%50==0){auto o=t;rotate(t.begin(),t.begin()+g()%72,t.end());int e=cost();if(e<=c||exp((c-e)/T)*4294967296.>g())c=e;else t=o;continue;}
    if(j-i<2)continue;int A=t[(i+71)%72],D=t[(j+1)%72];if(D==t[i]||A==t[j])continue;if(!adj(A,t[j])||!adj(t[i],D))continue;reverse(t.begin()+i,t.begin()+j+1);int e=cost();if(e<=c||exp((c-e)/T)*4294967296.>g())c=e;else reverse(t.begin()+i,t.begin()+j+1);}
  if(c)continue;got++;vector<int>b(72);for(int i=0;i<72;i++)b[t[i]]=i+1;
  bool f=((t[0]/12+t[0]%12)&1);for(int r=0;r<6;r++)for(int x=0;x<12;x++)printf("%d%c",b[(f?5-r:r)*12+x],x<11?' ':'\n');puts("");fflush(stdout);}}
