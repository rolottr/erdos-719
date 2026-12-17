#include <bits/stdc++.h>
using namespace std;
int main(int argc,char **argv){
    int n=atoi(argv[1]), k=atoi(argv[2]), m=atoi(argv[3]), seed=atoi(argv[4]);
    mt19937 rng(seed);
    int N=1<<n;
    vector<vector<int>> hits(N),through(N);
    vector<int> blocks,targets;
    for(int b=1;b<N;b++){
        if(popcount(unsigned(b))==k-1) targets.push_back(b);
        if(popcount(unsigned(b))!=k) continue;
        blocks.push_back(b);
        for(int i=b;i;i&=i-1){
            int t=b^(i&-i);
            hits[b].push_back(t);
            through[t].push_back(b);
        }
    }
    int best=N;
    for(int run=0;run<(argc>5?100:50);run++){
        vector<int> deg(N),tab(N),loss(N),pool=targets,pos(N),chosen;
        for(int i=0;i<int(pool.size());i++) pos[pool[i]]=i;
        auto move=[&](int b,int delta){
            for(int t:hits[b]){
                if((deg[t]+=delta)==1 && delta>0){
                    pos[pool.back()]=pos[t];pool[pos[t]]=pool.back();pool.pop_back();
                }
                if(deg[t]==0){
                    pos[t]=pool.size();pool.push_back(t);
                }
            }
        };
        shuffle(blocks.begin(),blocks.end(),rng);
        for(int i=0;i<m;i++) move(blocks[i],1),chosen.push_back(blocks[i]);
        for(int it=1;it<=500000;it++){
            if(int(pool.size())<best){
                best=pool.size();
                cout<<run<<" "<<it<<" "<<best<<endl;
                if(!best){
                    for(int b:chosen) cout<<b<<" ";
                    cout<<endl;
                    return 0;
                }
            }
            int t=pool[rng()%pool.size()],score=-1000,ties=0,add=-1,drop=-1;
            for(int b:chosen){
                loss[b]=0;
                for(int s:hits[b]) loss[b]+=deg[s]==1;
            }
            for(int b:through[t]){
                int gain=0;
                for(int s:hits[b]) gain+=!deg[s];
                for(int j=0;j<m;j++){
                    int a=chosen[j],u=a&b;
                    int v=gain-loss[a]+(popcount(unsigned(u))==k-1 && deg[u]==1);
                    if(tab[b]>=it && int(pool.size())-v>=best) v-=10;
                    if(v>score) score=v,ties=0;
                    if(v==score && rng()%++ties==0) add=b,drop=j;
                }
            }
            tab[chosen[drop]]=it+(argc>5?1:2)+rng()%(argc>5?atoi(argv[5]):12);
            move(chosen[drop],-1);move(add,1);chosen[drop]=add;
        }
    }
}
