// All ways a CLOSED tour of 6x12 with equal columns can look on its first three columns.
// Written from scratch. Cell = 6*col+row. Labels are taken mod 72, so the step 72->1 is an
// ordinary move of the loop. Output: 30 bytes (columns 1..5), label or 0.
// First the moves are chosen cell by cell, then the labels: free ones are tried, the last (at most three)
// follow from the three column sums.   Usage: ./list_ends ends.bin   (writes 508 MB, about 3 minutes)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 M;
static int deg[72], nb[72][2]; static vector<int> fw[72];
static long long shapes=0, out=0; static FILE* fo;
struct P{int c[36]; int n; int k[3];};
static P ps[12]; static int np, lab[72];
static bool adj(int a,int b){int x=abs(a/6-b/6),y=abs(a%6-b%6);return x*y==2;}
static void emit(){
    // columns 4,5: necessary conditions only
    int at[73]; memset(at,-1,sizeof at); bool full[5]; int s[5]={0},cnt[5]={0};
    for(int v=0;v<30;v++) if(deg[v]){at[lab[v]]=v;s[v/6]+=lab[v];cnt[v/6]++;}
    for(int c=3;c<5;c++){int h=6-cnt[c],r=219-s[c];
        if(h==0){if(r)return;} else if(r<h*(h+1)/2||r>h*(145-h)/2)return;}
    // an end of a path (degree 1): its unknown neighbour label must not be placed elsewhere
    for(int v=18;v<30;v++)if(deg[v]==1){int k=lab[v];int a=at[k%72+1],b=at[(k+70)%72+1];
        if(a>=0&&!adj(v,a))return; if(b>=0&&!adj(v,b))return;}
    unsigned char b[30]; for(int v=0;v<30;v++)b[v]=deg[v]?lab[v]:0;
    if(fwrite(b,1,30,fo)!=30){perror("write");exit(1);} out++;
}
static int rk, pivcol[3];
static void solveAll(){
    // order: free paths first, pivots last
    // choose pivots greedily
    long long B[3][15]={};
    for(int i=0;i<3;i++){for(int j=0;j<np;j++)B[i][j]=ps[j].k[i];for(int j=0;j<3;j++)B[i][np+j]=i==j;}
    rk=0;bool isP[12]={};
    for(int j=np-1;j>=0&&rk<3;j--){int r=rk;while(r<3&&!B[r][j])r++;if(r==3)continue;if(r!=rk)swap_ranges(B[r],B[r]+np+3,B[rk]);
        for(int i=0;i<3;i++)if(i!=rk&&B[i][j]){long long a=B[rk][j],b=B[i][j];for(int t=0;t<np+3;t++)B[i][t]=B[i][t]*a-B[rk][t]*b;}
        pivcol[rk]=j;isP[j]=true;rk++;}
    vector<int> fr;for(int j=0;j<np;j++)if(!isP[j])fr.push_back(j);
    // directions; the wrap contributes -72*(cells after the wrap) in at most one path
    for(int dm=0;dm<(1<<np);dm++){
        long long base[3]={219,219,219};
        for(int j=0;j<np;j++){int d=dm>>j&1?-1:1;for(int t=0;t<ps[j].n;t++)if(ps[j].c[t]<18)base[ps[j].c[t]/6]-=d*t;}
        // wrap position w: path j, first wrapped index t (1..n-1), or none
        for(int wj=-1;wj<np;wj++)for(int wt=1;wt<(wj<0?2:ps[wj].n);wt++){
            long long rh[3]={base[0],base[1],base[2]};
            int fixedS=0;
            if(wj>=0){int d=dm>>wj&1?-1:1;fixedS=d==1?72-wt+1:wt; // label at index wt is 1 (d=1) or 72 (d=-1)
                if(((ps[wj].c[0]/6+ps[wj].c[0]%6)&1)!=(fixedS+1)%2)continue;
                for(int t=wt;t<ps[wj].n;t++)if(ps[wj].c[t]<18)rh[ps[wj].c[t]/6]+=d*72;}
            long long q[3];for(int i=0;i<3;i++){q[i]=0;for(int t=0;t<3;t++)q[i]+=B[i][np+t]*rh[t];}
            int st[12];
            auto place=[&](int j,int s,M&u)->bool{
                int d=dm>>j&1?-1:1;if(s<1||s>72)return false;
                if(((ps[j].c[0]/6+ps[j].c[0]%6)&1)!=(s+1)%2)return false;
                if(j==wj){if(s!=fixedS)return false;}
                else{int e=s+d*(ps[j].n-1);if(e<1||e>72)return false;}
                for(int t=0;t<ps[j].n;t++){int k=s+d*t;if(k<1)k+=72;if(k>72)k-=72;M b=(M)1<<k;if(u&b)return false;u|=b;lab[ps[j].c[t]]=k;}
                return true;};
            function<void(size_t,M)> rec=[&](size_t i,M u){
                if(i==fr.size()){
                    for(int r=rk;r<3;r++){long long x=q[r];for(int j:fr)x-=B[r][j]*st[j];if(x)return;}
                    for(int r=0;r<rk;r++){long long x=q[r];for(int j:fr)x-=B[r][j]*st[j];long long a=B[r][pivcol[r]];if(x%a)return;
                        long long s=x/a;if(s<1||s>72||!place(pivcol[r],s,u))return;}
                    emit();return;}
                int j=fr[i];if(j==wj){st[j]=fixedS;M v=u;if(place(j,fixedS,v))rec(i+1,v);return;}
                for(int s=1;s<=72;s++){M v=u;st[j]=s;if(place(j,s,v))rec(i+1,v);}
            };
            rec(0,0);
        }
    }
}
static void shape(){
    np=0;bool seen[72]={};
    for(int v=18;v<30;v++)if(deg[v]==1&&!seen[v]){P&p=ps[np++];p.n=0;p.k[0]=p.k[1]=p.k[2]=0;int a=-1,x=v;
        while(1){seen[x]=true;p.c[p.n++]=x;if(x<18)p.k[x/6]++;int y=-1;for(int i=0;i<deg[x];i++)if(nb[x][i]!=a)y=nb[x][i];
            if(y<0)break;a=x;x=y;}}
    for(int v=0;v<18;v++)if(!seen[v])return;   // a small loop
    shapes++;solveAll();
}
static void go(int v){
    if(v==18){shape();return;}
    int need=2-deg[v]; if(need==0){go(v+1);return;}
    auto&f=fw[v];
    auto on=[&](int a,int b){nb[a][deg[a]++]=b;nb[b][deg[b]++]=a;};auto off=[&](int a,int b){deg[a]--;deg[b]--;};
    for(size_t i=0;i<f.size();i++)if(deg[f[i]]<2){on(v,f[i]);
        if(need==1)go(v+1);else for(size_t j=i+1;j<f.size();j++)if(deg[f[j]]<2){on(v,f[j]);go(v+1);off(v,f[j]);}
        off(v,f[i]);}
}
int main(int n,char**a){if(n!=2)return 2;fo=fopen(a[1],"wb");if(!fo){perror("open");return 1;}for(int i=0;i<72;i++)for(int j=i+1;j<72;j++)if(adj(i,j))fw[i].push_back(j);
    go(0);if(fclose(fo)){perror("close");return 1;}printf("shapes %lld labelled %lld\n",shapes,out);}
