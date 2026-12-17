#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using Mask=unsigned;
int threshold;
vector<Mask> Q,T;
vector<vector<int>> hits;
vector<int> cnt,chosen;
long long calls;
int pack(const vector<int>& a,int cap){
    ++calls;
    if(a.empty()||!cap) return 0;
    int best=0;
    for(int i=0;i+best<int(a.size());++i){
        vector<int>b;
        for(int j=i+1;j<int(a.size());++j)
            if(popcount(T[a[i]]&T[a[j]])<threshold) b.push_back(a[j]);
        best=max(best,1+pack(b,cap-1));
        if(best==cap) break;
    }
    return best;
}
void flip(int j){
    chosen[j]^=1;
    for(int i:hits[j]) cnt[i]+=chosen[j]?1:-1;
}
int main(int argc,char** argv){
    int n=stoi(argv[1]),r=stoi(argv[2]),k=n-r;
    threshold=k-2;
    mt19937 gen(71900+100*r+n);
    for(Mask a=0;a<1u<<n;++a){
        if(popcount(a)==k-1) T.push_back(a);
        if(popcount(a)==k) Q.push_back(a);
    }
    cnt.resize(T.size()); chosen.resize(Q.size()); hits.resize(Q.size());
    for(int j=0;j<int(Q.size());++j)
        for(int i=0;i<int(T.size());++i)
            if((T[i]&Q[j])==T[i]) hits[j].push_back(i);
    int C=0;
    for(int x;cin>>x;){
        flip(find(Q.begin(),Q.end(),x)-Q.begin());
        ++C;
    }
    int best=10000, minimum=C, proposals=0;
    vector<int> seed=chosen,save;
    uniform_real_distribution<double> uniform;
    for(int trial=0;trial<20;++trial){
        for(int j=0;j<int(Q.size());++j) if(chosen[j]!=seed[j]) flip(j);
        int score=C,m=C;
        for(int it=0;it<5000;++it){
            double temp=(0.58*r)*(1.-it/5000.)+0.05;
            int limit=min(C+3*r,score+int(-temp*log(1-uniform(gen))));
            int a=gen()%Q.size(),b=-1;
            if(gen()%2 && m>0 && m<int(Q.size())){
                do b=gen()%Q.size(); while(chosen[a]==chosen[b]);
            }
            int next=m+(b>=0?0:chosen[a]?-1:1);
            if(next>limit) continue;
            flip(a);
            if(b>=0) flip(b);
            vector<int> u;
            for(int i=0;i<int(T.size());++i) if(!cnt[i]) u.push_back(i);
            int t=pack(u,(limit-next)/r+1);
            ++proposals;
            if(next+r*t<=limit){
                score=next+r*t;
                m=next;
                if(score<minimum){
                    minimum=score;save=chosen;break;
                }
                if(t && score<best){ best=score;save=chosen; }
            }else{
                flip(a); if(b>=0) flip(b);
            }
        }
        if(minimum<C) break;
    }
    cout<<r<<" "<<n<<" "<<proposals<<" "<<calls<<" "<<minimum-C<<" "<<best-C<<"\n";
    for(int j=0;j<int(Q.size());++j) if(save.at(j)) cout<<Q[j]<<" ";
    cout<<"\n";
}
