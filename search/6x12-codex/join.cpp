#include<bits/stdc++.h>
using namespace std;
using M=__uint128_t;
using Bits=uint64_t;
struct Board{unsigned char a[30];};
map<M,vector<Board>> groups;
int first(M x){return (Bits)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
// The three complete lists: number of entries and fingerprint (FNV-1a, 64 bits). SHA-256 values are in README.md.
const long long ENTRIES[3]={9579604,1667912,7521040};
const uint64_t FINGER[3]={15752702443532432389ull,12933747700613717617ull,3604762950722041773ull};
bool readEnds(string cache){
 for(int i=0;i<3;i++){
    ifstream f(cache+"/p"+to_string(i),ios::binary);
    if(!f){cerr<<"cannot open "<<cache<<"/p"<<i<<endl;return false;}
    Board b;long long entries=0;uint64_t finger=14695981039346656037ull;
    while(f.read((char*)&b,30)){
        entries++;for(int x:b.a)finger=(finger^x)*1099511628211ull;
        M mask=0;
        for(int x:b.a)if(x)mask|=M(1)<<x;
        groups[mask].push_back(b);
    }
    if(f.bad()||f.gcount()||entries!=ENTRIES[i]||finger!=FINGER[i]){
        cerr<<cache<<"/p"<<i<<" is not the complete list: "<<entries<<" entries, fingerprint "<<finger<<endl;return false;
    }
    cerr<<"groups "<<groups.size()<<endl;
 }
 return true;
}
struct Entry {
 const Board *board;
 int row[6],c[2];
};
const M all=(M(1)<<73)-2;
struct Solver {
    ostringstream results;
    bitset<512> possible[4][4];
    int row[6],col[12],where[74],value[72];
    Bits attack[72]={},square[72]={},lines[18]={},color[2]={};
    long long pairs=0,candidates=0,passed=0,nodes=0,found=0;
    vector<Entry> left,right;
    Solver(){
        for(int i=18;i<54;i++){
            Bits b=square[i]=Bits(1)<<(i-18);
            lines[i/6]|=b;lines[12+i%6]|=b;color[(i%6+i/6+1)%2]|=b;
            for(int j=0;j<72;j++)if(abs(j/6-i/6)*abs(j%6-i%6)==2)attack[j]|=b;
        }
    }
    void finish(Bits empty,M missing,M fringe){
        nodes++;
        int chosen=0,score=99;Bits moves=0;
        for(int i=3;i<18;i++){
            if(i==9)i=12;
            Bits h=empty&lines[i];
            int s=i<12?col[i]:row[i-12];
            if(!h){if(s)return;continue;}
            if((h&(h-1))==0){
                if(s<1||s>72||!(missing>>s&1)||!(h&color[s&1]))return;
                if(where[s-1]>=0&&!(attack[where[s-1]]&h))return;
                if(where[s+1]>=0&&!(attack[where[s+1]]&h))return;
                chosen=s;moves=h;break;
            }
            int n=__builtin_popcountll(h);
            if(s<n*(n+1)/2||s>n*(145-n)/2)return;
        }
        if(!empty){
            found++;
            {
                for(int r=0;r<6;r++){
                    for(int i=r;i<72;i+=6)results<<value[i]<<' ';
                    results<<'\n';
                }
                results<<endl;
            }
            return;
        }
        if(!chosen)for(M mask=fringe;mask;mask&=mask-1){
            int k=first(mask);
            Bits x=empty;
            if(where[k-1]>=0)x&=attack[where[k-1]];
            if(where[k+1]>=0)x&=attack[where[k+1]];
            if(!x)return;
            int cost=__builtin_popcountll(x);
            if(cost<score){score=cost;chosen=k;moves=x;}
        }
        M rest=missing^(M(1)<<chosen);
        M next=(fringe|(M(5)<<(chosen-1)))&rest;
        while(moves){
            int v=18+__builtin_ctzll(moves);moves&=moves-1;
            col[v/6]-=chosen;row[v%6]-=chosen;
            where[chosen]=v;value[v]=chosen;
            finish(empty^square[v],rest,next);
            where[chosen]=-1;col[v/6]+=chosen;row[v%6]+=chosen;
        }
    }
    // Propagate the required moves at this end into the next two columns.
    // The opposite end is relaxed to free cells for all other labels.
    bool viable(const Board &b, const Entry &e,M missing,M forbidden){
        M choices[12]={};
        M colors[2]={};
        Bits domains[74],holes=0;
        M freeLabels=missing&~((forbidden<<1)|(forbidden>>1));
        for(M mask=missing;mask;mask&=mask-1){
            int k=first(mask);
            colors[k&1]|=M(1)<<k;
            domains[k]=color[k&1];
        }
        for(int i=18;i<30;i++){
            int k=b.a[i];
            if(!k){holes|=square[i];continue;}
            if(missing>>(k-1)&1)domains[k-1]&=attack[i];
            if(missing>>(k+1)&1)domains[k+1]&=attack[i];
        }
        for(Bits h=holes;h;h&=h-1){
            int i=__builtin_ctzll(h);
            for(M mask=freeLabels&colors[1-(i/6+3+i%6)%2];mask;mask&=mask-1){
                int k=first(mask);
                if(domains[k]>>i&1)choices[i]|=M(1)<<k;
            }
            if(!choices[i])return false;
        }
        for(int c=0;c<2;c++){
            Bits h=holes&lines[c+3];
            if(!h)continue;
            int s=219-(e.c[c]&1023);
            int i=__builtin_ctzll(h);
            h&=h-1;
            if(!h)choices[i]&=M(1)<<s;
            else if(!(h&(h-1))){
                int j=__builtin_ctzll(h);
                M x=0,y=0;
                for(M mask=choices[i];mask;mask&=mask-1){
                    int k=first(mask),t=s-k;
                    if(t>0&&t<=72&&abs(k-t)>1&&(choices[j]>>t&1)){
                        x|=M(1)<<k;y|=M(1)<<t;
                    }
                }
                choices[i]=x;choices[j]=y;
                if(!x)return false;
            }
        }
        for(M mask=missing;mask;mask&=mask-1){
            int k=first(mask);
            domains[k]&=~Bits(4095);
        }
        for(Bits h=holes;h;h&=h-1){
            int i=__builtin_ctzll(h);
            if(!choices[i])return false;
            for(M mask=choices[i];mask;mask&=mask-1)domains[first(mask)]|=Bits(1)<<i;
        }
        for(int pass=0;pass<2;pass++){
            Bits forced=0,covered=0;
            for(M mask=missing;mask;mask&=mask-1){
                int k=first(mask);
                Bits d=domains[k];
                if(missing>>(k-1)&1){
                    Bits prev=domains[k-1],allowed=0;
                    if(__builtin_popcountll(prev)<=5){
                        for(;prev;prev&=prev-1)allowed|=attack[18+__builtin_ctzll(prev)];
                        d&=allowed;
                    }
                }
                if(missing>>(k+1)&1){
                    Bits next=domains[k+1],allowed=0;
                    if(__builtin_popcountll(next)<=5){
                        for(;next;next&=next-1)allowed|=attack[18+__builtin_ctzll(next)];
                        d&=allowed;
                    }
                }
                d&=~forced;
                if(!d)return false;
                if(!(d&(d-1)))forced|=d;
                domains[k]=d;covered|=d;
            }
            if(holes&~covered)return false;
        }
        return true;
    }
    void prepare(vector<Entry>& out,const vector<Board>& group,M missing,M forbidden){
        out.clear();
        for(auto &b:group){
            Entry e={&b};
            for(int i=0;i<30;i++){
                int k=b.a[i];
                e.row[i%6]+=k? k : (i/6+i%6)%2?1024:4096;
                if(i>=18)e.c[i/6-3]+=k?k:(i/6+i%6)%2?1024:4096;
            }
            bool valid=true;
            for(int s:e.c){
                int rem=219-(s&1023);
                if(!possible[(s>>10)&3][s>>12][rem])valid=false;
            }
            if(valid&&viable(b,e,missing,forbidden))out.push_back(e);
        }
    }
    void combine(M a,M b,const vector<Board>& A,const vector<Board>& B){
        pairs++;M missing=all^(a|b);
        for(auto& line:possible)for(auto& cell:line)cell.reset();
        possible[0][0][0]=true;
        for(M mask=missing;mask;mask&=mask-1){
            int k=first(mask);
            for(int i=3;i>=!(k&1);i--)for(int j=3;j>=(k&1);j--)
                possible[i][j]|=possible[i-!(k&1)][j-(k&1)]<<k;
        }
        prepare(left,A,missing,b);if(left.empty())return;
        prepare(right,B,missing,a);
        candidates+=1LL*left.size()*right.size();
        for(auto &l:left)for(auto &r:right){
            bool valid=true;
            for(int i=0;i<6;i++){
                int code=l.row[i]+r.row[5-i]+5120;
                int s=438-(code&1023);
                if(s<=0||!possible[(code>>10)&3][code>>12][s]){valid=false;break;}
                row[i]=s;
            }
            if(!valid)continue;
            passed++;
            fill(where,where+74,-1);
            Bits holes=(Bits(1)<<36)-1;
            for(int i=0;i<30;i++){
                int x=l.board->a[i],y=r.board->a[i];
                if(x){value[i]=x;where[x]=i;holes&=~square[i];}
                if(y){value[71-i]=y;where[y]=71-i;holes&=~square[71-i];}
            }
            for(int i=0;i<2;i++){
                col[3+i]=219-(l.c[i]&1023);col[8-i]=219-(r.c[i]&1023);
            }
            col[5]=col[6]=219;
            finish(holes,missing,missing&(((a|b)<<1)|((a|b)>>1)));
        }
    }
};
int main(int argc,char**argv){
 if(argc!=2){cerr<<"usage: join CACHE   (writes to progress/jobs)"<<endl;return 2;}
 if(!readEnds(argv[1]))return 1;
 {   // finished jobs are kept only if they were made from the complete lists; jobs without this note are not accepted
    const string tag="512 parts, complete lists p0 p1 p2",name="progress/jobs/input.txt";string old;ifstream f(name);
    if(getline(f,old)){if(old!=tag){cerr<<"progress/jobs holds jobs from another input"<<endl;return 1;}}
    else{
        for(int i=0;i<512;i++)if(ifstream("progress/jobs/"+to_string(i)+".done")){cerr<<"progress/jobs holds jobs of unknown origin, start with an empty folder"<<endl;return 1;}
        ofstream o(name);o<<tag<<endl;o.close();if(!o){cerr<<"cannot write to progress/jobs"<<endl;return 1;}
    }
 }
 vector<M> keys;
 vector<const vector<Board>*> data;
 for(auto &[x,v]:groups){keys.push_back(x);data.push_back(&v);}
 const int shards=512;
 if(keys.size()!=141659){cerr<<"wrong number of groups"<<endl;return 1;}
 #pragma omp parallel for schedule(dynamic,1) num_threads(4)
 for(int part=0;part<shards;part++){
    string name="progress/jobs/"+to_string(part);
    if(ifstream(name+".done"))continue;
    Solver solver;
    for(int i=part;i<(int)keys.size();i+=shards){
        M clash=keys[i]|keys[i]<<1|keys[i]>>1;
        for(int j=0;j<i;j++)if(!(clash&keys[j]))
            solver.combine(keys[i],keys[j],*data[i],*data[j]);
    }
    ofstream output(name+".tmp");
    output<<solver.pairs<<" "<<solver.candidates<<" "<<solver.passed<<" "<<solver.nodes<<" "<<solver.found<<endl;
    output<<solver.results.str();
    output.close();
    if(!output || rename((name+".tmp").c_str(),(name+".done").c_str()))abort();
    #pragma omp critical
    cerr<<"job "<<part<<" found "<<solver.found<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
}
