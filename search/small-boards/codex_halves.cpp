// Independent exact four-row check on actual squares. Only edges between
// an outer and inner row are allowed within a half, then match the signatures.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cerrno>
#include <cstdlib>
using namespace std;
using U=unsigned long long;
int n;
U moves[40];
int row[40],col[40];
struct Half{
    array<short,22> s{};
    short last;
    bool operator<(const Half& b)const{return s<b.s;}
};
Half curr;
vector<Half> done;
long long visits=0;
void path(int v,int t,U rest){
    ++visits;
    curr.s[row[v]]+=t;curr.s[4+col[v]]+=t;
    if(rest==0){curr.last=v;done.push_back(curr);}
    else {
        U choices=rest & moves[v];
        // An odd length residual path must have both ends in the same part.
        // Remove isolated/impossible leaves, treating the next cell as start.
        int leaves=0;
        for(U x=rest;x&&choices;x&=x-1){
            int a=__builtin_ctzll(x);U nb=moves[a]&rest;
            if(!nb && (rest&(rest-1)))choices=0;
            if((nb&(nb-1))==0){
                if(row[a]==0||row[a]==3)choices&=1ULL<<a;
                else if(++leaves>2)choices=0;
            }
        }
        while(choices){
            int a=__builtin_ctzll(choices);
            choices&=choices-1;path(a,t+1,rest^(1ULL<<a));
        }
    }
    curr.s[row[v]]-=t;curr.s[4+col[v]]-=t;
}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int argc,char**argv){
    long long value=0;
    if(argc!=2||!readInt(argv[1],4,18,value)||value%2){cerr<<"usage: codex_halves COLUMNS (even, 4 to 18)"<<endl;return 2;}
    n=value;
    for(int i=0;i<2*n;i++){
        col[i]=i%n;
        for(int r=i<n?0:1;r<4;r+=i<n?3:1){
            if(((r+col[i])%2)==(i>=n)){row[i]=r;break;}
        }
    }
    for(int i=0;i<n;++i)for(int j=n;j<2*n;++j)
        if(abs(row[i]-row[j])*abs(col[i]-col[j])==2){
            moves[i]|=1ULL<<j;moves[j]|=1ULL<<i;
        }
    for(int i=0;i<n;i++)path(i,1,((1ULL<<(2*n))-1)^(1ULL<<i));
    sort(done.begin(),done.end());
    long long joined=0;
    for(auto p:done){
        reverse(p.s.begin(),p.s.begin()+4); // complement class by reflecting in horizontal axis
        auto bounds=equal_range(done.begin(),done.end(),p);
        for(auto it=bounds.first;it!=bounds.second;++it){
            int a=p.last,b=it->last;
            joined+=abs(3-row[a]-row[b])*abs(col[a]-col[b])==2;
        }
    }
    cout<<n<<" visited "<<visits<<" walks "<<done.size()<<" exact matches "<<joined<<endl;
}
