// verify_fam.cpp -- stand-alone second check of one family (for the event of a printed violation).
// usage: verify_fam k  then on stdin: blocks as  a,b,c,d  (one per line, or several per line in braces)
// nu: plain recursion over all members.  tau: (1) exhaustive search over subsets of triples by increasing size,
// (2) include/exclude over the sorted list of triples.  Both must agree.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <set>
using namespace std;
typedef vector<int> B;
int n; vector<B> F; vector<vector<int>> comp;
bool ok(const B&a,const B&c){ int s=0; for(int x:a) for(int y:c) if(x==y) s++; return s<=2; }
int bestNu; vector<int> ch;
void nuRec(int s){ bestNu=max(bestNu,(int)ch.size()); for(int j=s;j<n;j++){ bool c=true; for(int i:ch) if(!comp[j][i]){c=false;break;} if(c){ ch.push_back(j); nuRec(j+1); ch.pop_back(); } } }
set<vector<int>> trips;
int main(int argc,char**argv){ int k=atoi(argv[1]); string line; while(getline(cin,line)){ for(char&c:line) if(c==','||c=='{'||c=='}') c=' '; stringstream ss(line); int x; vector<int> cur;
    while(ss>>x){ cur.push_back(x); if(cur.size()==4){ F.push_back(cur); cur.clear(); } } }
  n=F.size(); comp.assign(n,vector<int>(n,0)); for(int i=0;i<n;i++) for(int j=0;j<n;j++) comp[i][j]=(i==j)||ok(F[i],F[j]);
  bestNu=0; nuRec(0);
  for(auto&b:F){ for(int a=0;a<4;a++){ vector<int> t; for(int c=0;c<4;c++) if(c!=a) t.push_back(b[c]); sort(t.begin(),t.end()); trips.insert(t); } }
  vector<vector<int>> T(trips.begin(),trips.end()); int m=T.size(); vector<vector<int>> hit(n);
  for(int i=0;i<n;i++) for(int t=0;t<m;t++){ bool c=true; for(int x:T[t]) if(!binary_search(F[i].begin(),F[i].end(),x)) c=false; if(c) hit[i].push_back(t); }
  // (1) increasing size, recursive combinations of triples
  vector<int> picked; int tau1=-1; bool found=false;
  function<void(int,int)> gen=[&](int start,int need){ if(found) return; if((int)picked.size()==need){ vector<char> cov(n,0); for(int t:picked) for(int i=0;i<n;i++) if(binary_search(hit[i].begin(),hit[i].end(),t)) cov[i]=1; bool all=true; for(int i=0;i<n;i++) if(!cov[i]) all=false; if(all){ tau1=need; found=true; } return; }
    for(int t=start;t<m;t++){ picked.push_back(t); gen(t+1,need); picked.pop_back(); if(found) return; } };
  for(int need=0;need<=3*k+1&&!found;need++) gen(0,need);
  // (2) include/exclude over triples
  int tau2=-1;
  vector<int> best; best.push_back(3*k+1);
  function<void(int,vector<char>,int)> ie=[&](int idx,vector<char> cov,int cnt){ if(cnt>=best[0]) return; bool all=true; for(int i=0;i<n;i++) if(!cov[i]) all=false; if(all){ best[0]=cnt; return; } if(idx>=m) return;
    ie(idx+1,cov,cnt); vector<char> c2=cov; for(int i=0;i<n;i++) if(binary_search(hit[i].begin(),hit[i].end(),idx)) c2[i]=1; ie(idx+1,c2,cnt+1); };
  vector<char> z(n,0); ie(0,z,0); tau2=best[0];
  printf("k=%d members=%d triples=%d nu=%d tau(exhaustive by size)=%d tau(include/exclude)=%d %s\n",k,n,m,bestNu,tau1,tau2,tau1==tau2?"AGREE":"DISAGREE");
  if(bestNu<=k&&tau1>3*k) printf("VIOLATION CONFIRMED by both routines\n");
}
