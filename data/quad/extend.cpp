#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
    int n=atoi(argv[1]);
    int a[9]; int h=atoi(argv[2]);
    long long total=0;
    while(cin>>a[0]){
        int used=a[0];
        for(int i=1;i<h;i++){cin>>a[i];used|=a[i];}
        if(used>=1<<n)continue;
        int d[12]={},e[12][12]={};
        auto inc=[&](int b,int val){
            for(int q=b;q;q&=q-1){
                int i=__builtin_ctz(q);
                d[i]+=val;
                for(int r=q&(q-1);r;r&=r-1)e[i][__builtin_ctz(r)]+=val;
            }
        };
        auto key=[&](int b){
            int s=0,p=0;
            for(int q=b;q;q&=q-1){
                int i=__builtin_ctz(q);
                s+=1<<(3*(d[i]-1));
                for(int r=q&(q-1);r;r&=r-1)p+=1<<(3*(e[i][__builtin_ctz(r)]-1));
            }
            return pair{s,p};
        };
        for(int i=0;i<h;i++) inc(a[i],1);
        for(int b=15;b<(1<<n);++b){
            if(__builtin_popcount(b)!=4)continue;
            int extra=b&~used;
            if(extra && (extra&-extra)!=((~used)&-(~used)))continue;
            if(extra && (extra+(extra&-extra))&(extra+(extra&-extra)-1))continue;
            bool ok=true;
            for(int i=0;i<h;i++) if(__builtin_popcount(b&a[i])>=3){ok=false;break;}
            if(!ok)continue;
            inc(b,1);
            auto v=key(b);
            for(int i=0;i<h;i++) if(key(a[i])<v){ok=false;break;}
            inc(b,-1);
            if(!ok)continue;
            a[h]=b;
            for(int i=0;i<=h;i++)cout<<a[i]<<" ";
            cout<<"\n";
            total++;
        }
    }
    cerr<<total<<endl;
}
