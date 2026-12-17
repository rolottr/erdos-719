#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <random>
#include <vector>
#include <sstream>
using namespace std;
using B=__uint128_t;
B bit1(int i){return B(1)<<i;}
int sizeB(B a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
int low(B a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
#define EACH(i,A) for(B tmp##i=(A),i;tmp##i && ((i=low(tmp##i)),true);tmp##i&=tmp##i-1)
int n,t,budget,mask[128],L,scoreP;
B adj[128],blocks[220],bad[128],P;
int nb;
long long visits,greedies,exact;
mt19937 rng(719);
int score(B a){
    int d[10]={},s=0;
    EACH(i,a) for(int x=mask[i];x;x&=x-1) s+=d[countr_zero((unsigned)x)]++;
    return s;
}
bool greedy(B a,int k,int tries){
    for(int rep=0;rep<tries;++rep){
        B b=a;
        int cost=0;
        while(b){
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
            if(!sel)break;
            b^=sel; ++cost;
        }
        while(b && cost+sizeB(b)>k){
            int d=200,x=-1;
            EACH(i,b){
                int f=sizeB(adj[i]&b);
                if(f<d)d=f,x=i;
            }
            b^=bit1(x);
            d=200;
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
    while(cand && sizeB(cand)+sizeB(chosen)+sizeB(freeP)>=t){
        int i=low(cand);cand^=bit1(i);
        B q=violation(cand&~adj[i],chosen|bit1(i),freeP&~adj[i]);
        if(q)return q;
    }
    return 0;
}
bool cover(B a,int k){
    ++exact;
    if(sizeB(a)<=k)return true;
    if(sizeB(a)>4*k || k<=0)return false;
    int x=-1,d=200;
    EACH(i,a){
        int f=sizeB(adj[i]&a);
        if(f<d)d=f,x=i;
    }
    vector<B> opts;
    for(int j=0;j<nb;++j) if(blocks[j]&bit1(x))opts.push_back(blocks[j]&a);
    sort(opts.begin(),opts.end(),[](B a,B b){return sizeB(a)>sizeB(b);});
    if(sizeB(opts[0])==1)return cover(a^bit1(x),k-1);
    for(B s:opts) if(sizeB(s)>1 && cover(a^s,k-1))return true;
    return false;
}
void dfs(B a,B fixed){
    ++visits;
    if(sizeB(a)+t<=2*budget)return;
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
    if(!w){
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
    n=stoi(argv[1]);t=stoi(argv[2]);budget=t*(n-2)/2;
    for(unsigned m=0;m<1u<<n;++m)if(popcount(m)==3)mask[L++]=m;
    for(int i=0;i<L;++i)for(int j=0;j<L;++j)
        if(i!=j && popcount(unsigned(mask[i]&mask[j]))==2)adj[i]|=bit1(j);
    for(unsigned m=0;m<1u<<n;++m)if(popcount(m)==4){
        for(int i=0;i<L;++i) if((mask[i]&m)==mask[i])blocks[nb]|=bit1(i);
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
            if(touched && (sizeB(touched)>1 || score((P^touched)|bit1(i))<=scoreP)) a|=bit1(i);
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
