#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <random>
#include <vector>
#include <sstream>
using namespace std;
#include <bitset>
using B=bitset<495>;
B bit1(int i){return B().set(i);}
int sizeB(B a){return a.count();}
int low(B a){return a._Find_first();}
#define EACH(i,A) for(int i=(A)._Find_first();i<495;i=(A)._Find_next(i))
int n,t,budget,mask[495],L,scoreP;
B adj[495],blocks[220],bad[495],P;
int nb;
int faces[495][4],nf[495];
long long visits,greedies,exact;
mt19937 rng(719);
int score(B a){
    int d[12]={},s=0;
    EACH(i,a) for(int x=mask[i];x;x&=x-1) s+=d[countr_zero((unsigned)x)]++;
    return s;
}
bool greedy(B a,int k,int tries){
    for(int rep=0;rep<tries;++rep){
        B b=a;
        int cost=0;
        while(b.any()){
            int best=2;
            B sel=0;
            int ties=0;
            for(int j=0;j<nb;++j){
                B z=blocks[j]&b;
                int u=sizeB(z);
                if(u<best||u<=2)continue;
                if(u>best) best=u,ties=0;
                if(!ties||rng()%(ties+1)==0) sel=z;
                ++ties;
            }
            if(sel.none())break;
            b^=sel; ++cost;
        }
        while(b.any() && cost+sizeB(b)>k){
            int d=600,x=-1;
            EACH(i,b){
                int f=sizeB(adj[i]&b);
                if(f<d)d=f,x=i;
            }
            b^=bit1(x);
            d=600;
            int y=-1;
            EACH(j,adj[x]&b){
                int f=sizeB(adj[j]&b);
                if(f<d)d=f,y=j;
            }
            if(y>=0)b^=bit1(y);
            ++cost;
        }
        if(cost+sizeB(b)<=k)return true;
    }
    return false;
}
B violation(B cand,B chosen,B freeP){
    if(sizeB(chosen)+sizeB(freeP)>t ||
       (sizeB(chosen)+sizeB(freeP)==t && score(chosen|freeP)>scoreP)) return chosen;
    while(cand.any() && sizeB(cand)+sizeB(chosen)+sizeB(freeP)>=t){
        int i=low(cand);cand^=bit1(i);
        B q=violation(cand&~adj[i],chosen|bit1(i),freeP&~adj[i]);
        if(q.any())return q;
    }
    return 0;
}
bool cover(B a,int k){
    ++exact;
    if(sizeB(a)<=k)return true;
    if(sizeB(a)>(n-3)*k || k<=0)return false;
    int x=-1,d=600;
    EACH(i,a){
        int f=sizeB(adj[i]&a);
        if(f<d)d=f,x=i;
    }
    vector<B> opts;
    for(int j=0;j<nb;++j) if(blocks[j][x])opts.push_back(blocks[j]&a);
    sort(opts.begin(),opts.end(),[](B a,B b){return sizeB(a)>sizeB(b);});
    if(sizeB(opts[0])==1)return cover(a^bit1(x),k-1);
    for(B s:opts) if(sizeB(s)>1 && cover(a^s,k-1))return true;
    return false;
}
void dfs(B a,B fixed){
    ++visits;
    bool changed=true;
    while(changed){
        if(sizeB(a)+t<=2*budget)return;
        changed=false;
        EACH(i,a){
            B singles;
            bool fail=false;
            for(int j:faces[i]){
                B u=blocks[j]&a&~bad[i]&~bit1(i);
                if(u.none() || (sizeB(u)==1 && (singles&adj[low(u)]).any())){
                    fail=true;break;
                }
                if(sizeB(u)==1) singles|=u;
            }
            if(fail){
                if(fixed[i])return;
                a.reset(i);changed=true;
            }
        }
    }
    int x=-1,mx=0;
    EACH(i,a&~fixed){
        int c=sizeB(bad[i]&a);
        if(c>mx)mx=c,x=i;
    }
    if(mx<5){
        ++greedies;
        if(greedy(a,budget,2))return;
    }
    if(mx){
        dfs(a^bit1(x),fixed);
        dfs(a&~bad[x],fixed|bit1(x));
        return;
    }
    B w=violation(a&~P,0,P);
    if(w.none()){
        if(!cover(a,budget)){
            cerr<<"UNRESOLVED ";
            EACH(i,a)cerr<<mask[i]<<" ";
            cerr<<endl;exit(1);
        }
        return;
    }
    EACH(i,w&~fixed){
        dfs(a^bit1(i),fixed);
        fixed|=bit1(i);
    }
}
int main(int argc,char**argv){
    n=stoi(argv[1]);t=stoi(argv[2]);budget=3*t;
    assert(n<=12 && t>=1);
    for(unsigned m=0;m<1u<<n;++m)if(popcount(m)==4)mask[L++]=m;
    for(int i=0;i<L;++i)for(int j=0;j<L;++j)
        if(i!=j && popcount(unsigned(mask[i]&mask[j]))==3)adj[i]|=bit1(j);
    for(unsigned m=0;m<1u<<n;++m)if(popcount(m)==3){
        for(int i=0;i<L;++i) if((mask[i]&m)==m)blocks[nb]|=bit1(i),faces[i][nf[i]++]=nb;
        ++nb;
    }
    string line;
    int count=0;
    while(getline(cin,line)){
        istringstream in(line);
        P=0;
        for(int j=0,m;j<t;++j){in>>m;P|=bit1(find(mask,mask+L,m)-mask);}
        assert(sizeB(P)==t);
        scoreP=score(P);
        B a=P;
        for(int i=0;i<L;++i){
            bad[i]=0;
            B touched=adj[i]&P;
            if(touched.any() && (sizeB(touched)>1 || score((P^touched)|bit1(i))<=scoreP)) a|=bit1(i);
        }
        EACH(i,a&~P) EACH(j,a&~P&~adj[i]){
            if(j<=i)continue;
            B touched=(adj[i]|adj[j])&P;
            if(sizeB(touched)<2 || (sizeB(touched)==2 && score((P^touched)|bit1(i)|bit1(j))>scoreP)){
                bad[i]|=bit1(j);bad[j]|=bit1(i);
            }
        }
        dfs(a,P);
        cout<<n<<" "<<t<<" "<<++count<<" "<<visits<<" "<<greedies<<" "<<exact<<endl;
    }
}
