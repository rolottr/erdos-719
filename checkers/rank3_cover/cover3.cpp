// cover3.cpp -- cover2.cpp (md5 803576e9dc68decd5abb81c0e0406ac0) plus a split of the check of one shape over parts.
// The search itself is not changed: processTuple is renamed tupleBody and its loop over the transversals D' is indexed.
// Split.  check file k nthreads [lo hi] [limit] [flags] [R/M] [t/S] [p/B].  The tuples of a shape are numbered in the order in
// which processTuple is reached (0, 1, 2, ...).  With part R/M only the tuples whose number is R mod M are processed; the
// others are generated and counted exactly as before and skipped.  With t/S only the transversals D' whose index in V is
// t mod S are processed inside each processed tuple.  With p/B (B a power of two) phase A is restricted to the p-th path
// through the first log2(B) decisions of dfsD, so that V holds one chunk of the transversals (split of phase A; a path
// whose include is refused, or a part beyond the existing levels, is empty).
// The union over R = 0..M-1 (and t = 0..S-1, p = 0..B-1) is the unsplit run: nothing
// is carried from one tuple to the next that changes a decision (see the note at processTuple).  R >= M processes no tuple.
// Progress.  After every processed tuple a line PROG goes to stderr: shape, part, tuple number, private nodes and leaves of
// that tuple, seconds, wall-clock time; flushed.  START (after phase A) and END (per shape) lines go to stderr too; the
// END line carries reached, processed, generated, transversals (size of the chunk) and dnodes (nodes of phase A).
// cover2.cpp -- fixed version of cover.cpp: own-code check of tau <= 3*nu for families of four-sets with nu = k (k <= 6).
// Modes: gen, legacy, check.  See report_cover.md (reduction, Lemmas 1-6) and report_cover_fix.md (corrected Lemma 5 c).
// Change against cover.cpp: the points of U that blocks use as private points are no longer one representative per
// signature class.  Points of U with the same membership (same set of packed blocks containing them) form a twin class,
// and the blocks that use a twin class are partitioned into groups that share one point, each group its own point.
// Flags (8th argument of check): plain = no class reduction at all (every point of U outside the block, new points with
// set partitions, automorphisms as the only reduction); dump = print every examined tuple and every leaf with its
// canonical code and exact tau (for the cross-check of the reduction); tuples = print examined tuples only.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <functional>
#include <numeric>
#include <map>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned int u32; typedef unsigned long long u64; typedef __uint128_t u128;
typedef vector<int> vi;
static inline int pc(u128 x){ return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64)); }
static inline int lsb(u128 x){ u64 lo=(u64)x; return lo?__builtin_ctzll(lo):64+__builtin_ctzll((u64)(x>>64)); }
static inline u128 bit(int i){ return ((u128)1)<<i; }
static inline u128 maskLow(int n){ return n>=128?(u128)-1:(bit(n)-1); }
static inline bool compat(u32 a,u32 b){ return __builtin_popcount(a&b)<=2; }
static double nowS(){ using namespace chrono; return duration<double>(steady_clock::now().time_since_epoch()).count(); }
static const int P6[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

// ---------------- family routines (members are point bitmasks, <= 30 points) ----------------
struct Fam{ int n=0; vector<u32> m; vector<u128> comp; vector<u32> tri; vector<u128> hit; vector<array<int,4>> triOf; vector<int> lab; };
static void buildFam(const vector<u32>& mem, Fam& f, const vector<int>& lab){
  f.n=mem.size(); f.m=mem; f.lab=lab; f.comp.assign(f.n,0);
  for(int i=0;i<f.n;i++){ f.comp[i]|=bit(i); for(int j=i+1;j<f.n;j++) if(compat(mem[i],mem[j])){ f.comp[i]|=bit(j); f.comp[j]|=bit(i);} }
  vector<pair<u32,int>> tv; tv.reserve(4*f.n);
  for(int i=0;i<f.n;i++){ u32 m=mem[i]; int pts[4],c=0; for(int b=0;b<32&&c<4;b++) if(m>>b&1) pts[c++]=b;
    for(int a=0;a<4;a++) tv.push_back({m&~(1u<<pts[a]),i}); }
  sort(tv.begin(),tv.end()); f.tri.clear(); f.hit.clear(); f.triOf.assign(f.n,{-1,-1,-1,-1});
  for(size_t s=0;s<tv.size();){ size_t e=s; while(e<tv.size()&&tv[e].first==tv[s].first) e++;
    int ti=(int)f.tri.size(); f.tri.push_back(tv[s].first); u128 h=0;
    for(size_t z=s;z<e;z++){ h|=bit(tv[z].second); int mi=tv[z].second; for(int a=0;a<4;a++) if(f.triOf[mi][a]<0){ f.triOf[mi][a]=ti; break; } }
    f.hit.push_back(h); s=e; }
}
static int greedyCover(const Fam& f, u128 unc){ int c=0; while(unc){ int bt=-1,bc=-1; for(size_t t=0;t<f.tri.size();t++){ int h=pc(f.hit[t]&unc); if(h>bc){bc=h;bt=t;} } unc&=~f.hit[bt]; c++; } return c; }
struct TauC{ const Fam* f; int best; long long nodes, budget; bool exact; };
static void tauMinRec(TauC& C, u128 unc, int depth){
  if(unc==0){ if(depth<C.best) C.best=depth; return; }
  if(depth+1>=C.best) return;
  if(++C.nodes>C.budget){ C.exact=false; return; }
  const Fam& f=*C.f;
  int lb1=0; { u128 u=unc; while(u){ int v=lsb(u); lb1++; u^=bit(v); u&=f.comp[v]; } }
  if(depth+lb1>=C.best) return;
  if(!f.lab.empty()){ int up[8]={0}; bool pk[8]={0}; u128 u=unc; while(u){ int i=lsb(u); u^=bit(i); int l=f.lab[i]; if(l>=0){ if(l&1) up[l>>1]++; else pk[l>>1]=true; } }
    int lb2=0; for(int b=0;b<8;b++){ int v; if(pk[b]) v=(up[b]<=1)?1:(up[b]<=3)?2:3; else if(up[b]) v=(up[b]<=2)?1:2; else continue; lb2+=v; }
    if(depth+lb2>=C.best) return; }
  int i=lsb(unc); for(int a=0;a<4;a++){ int t=f.triOf[i][a]; tauMinRec(C, unc&~f.hit[t], depth+1); if(!C.exact) return; }
}
// exact minimum cover size if it is <= cap, else cap+1; -1 if the node budget was exceeded.
static int tauMin(const Fam& f, int cap, long long budget, bool& exact){
  u128 full=maskLow(f.n); int g=greedyCover(f,full); TauC C{&f,(g<=cap?g:cap+1),0,budget,true};
  if(C.best>0) tauMinRec(C,full,0); exact=C.exact; return C.best; }
struct ClC{ const vector<u128>* comp; long long nodes=0, budget; bool exact=true; };
// is there a clique of size `need` in the compatibility graph restricted to P?  Branch and bound with a greedy
// colouring bound: every colour class is a set of pairwise incompatible members, so a clique takes at most one member per class.
static bool cliqRec(ClC& C, u128 P, int need){ if(need==0) return true; if(pc(P)<need) return false;
  if(++C.nodes>C.budget){ C.exact=false; return false; } const vector<u128>& comp=*C.comp;
  int m=0, ncol=0, colof[128], ord[128]; u128 un=P;
  while(un){ u128 avail=un; while(avail){ int v=lsb(avail); avail^=bit(v); avail&=~comp[v]; un^=bit(v); ord[m]=v; colof[m]=ncol; m++; } ncol++; }
  for(int i=m-1;i>=0;i--){ if(colof[i]+1<need) return false; int v=ord[i]; P^=bit(v);
    if(cliqRec(C,P&comp[v],need-1)) return true; if(!C.exact) return false; }
  return false; }
static bool nuAtMost(const vector<u32>& mem, int k){ Fam f; buildFam(mem,f,{}); ClC C{&f.comp,0,(long long)1e9,true}; return !cliqRec(C,maskLow(f.n),k+1); }
// second, independently written routine: include/exclude over triples, depth bounded.
static bool tauLE2(const vector<u32>& mem, int limit, int idx=0, u128 unc=(u128)-1, int depth=0){
  static Fam f; static vector<u32> base; static int call=0;
  if(unc==(u128)-1){ base=mem; buildFam(mem,f,{}); unc=maskLow(f.n); call=0; }
  if(unc==0) return true; if(depth>=limit) return false;
  // a remaining uncovered member with no candidate triple left
  for(int i=0;i<f.n;i++) if(unc>>i&1){ bool any=false; for(int a=0;a<4;a++) if(f.triOf[i][a]>=idx) any=true; if(!any) return false; }
  if(idx>=(int)f.tri.size()) return false;
  int remT=(int)f.tri.size()-idx; if(depth+1<limit && remT>1 && tauLE2(mem,limit,idx+1,unc,depth)) return true;   // exclude triple idx
  return tauLE2(mem,limit,idx+1,unc&~f.hit[idx],depth+1);                                                           // include triple idx
}

// ---------------- shape generation ----------------
struct Gen{ int k=0; vector<vi> perms; vector<vector<u32>> remap;
  void init(int kk){ k=kk; perms.clear(); vi p(k); iota(p.begin(),p.end(),0); do{ perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
    remap.assign(perms.size(),{}); for(size_t i=0;i<perms.size();i++){ remap[i].assign(1<<k,0); for(int m=0;m<(1<<k);m++){ u32 r=0; for(int b=0;b<k;b++) if(m>>b&1) r|=1u<<perms[i][b]; remap[i][m]=r; } } }
  vi canon(const vi& code) const {
    vi best;
    for(size_t i=0;i<perms.size();i++){
      vi c; c.reserve(code.size()); for(int m:code) c.push_back(remap[i][m]); sort(c.begin(),c.end()); if(best.empty()||c<best) best=c; }
    return best; }
};
static bool nextComb(vi& c, int n){ int r=c.size(); if(r==0) return false; int i=r-1; while(i>=0&&c[i]==n-r+i) i--; if(i<0) return false; c[i]++; for(int j=i+1;j<r;j++) c[j]=c[j-1]+1; return true; }
static vector<vi> extendLevel(const vector<vi>& prev, int k, bool conn, int nthreads){
  Gen g; g.init(k); vector<vi> results; mutex mtx; atomic<int> next(0); atomic<bool> fail(false);
  auto worker=[&](){ vector<vi> local; int idx;
    while((idx=next++)<(int)prev.size()){ const vi& code=prev[idx]; int nU=code.size();
      for(int r=(conn?2:0);r<=4;r++){ if(r>nU) continue; vi sel(max(r,0)); iota(sel.begin(),sel.end(),0);
        bool first=true; while(first||nextComb(sel,nU)){ first=false;
          int cnt[8]={0}; bool bad=false; for(int p:sel) for(int b=0;b<k-1;b++) if(code[p]>>b&1) cnt[b]++;
          for(int b=0;b<k-1;b++) if(cnt[b]>2) bad=true; if(bad) continue;
          bool hasPair=false; for(int b=0;b<k-1;b++) if(cnt[b]==2) hasPair=true;
          if(conn&&!hasPair) continue;
          vi nc=code; for(int p:sel) nc[p]|=1<<(k-1); for(int j=0;j<4-r;j++) nc.push_back(1<<(k-1));
          local.push_back(g.canon(nc)); } } }
    lock_guard<mutex> lk(mtx); for(auto& c:local) results.push_back(c); };
  vector<thread> th; for(int t=0;t<nthreads;t++) th.emplace_back(worker); for(auto& t:th) t.join();
  if(fail) { fprintf(stderr,"internal flag\n"); }
  sort(results.begin(),results.end()); results.erase(unique(results.begin(),results.end()),results.end()); return results; }
static string shapeLine(const vi& code, int k){
  map<int,int> id; int next=0; string s=to_string(k);
  for(int b=0;b<k;b++){ vi pts; for(size_t p=0;p<code.size();p++) if(code[p]>>b&1) pts.push_back((int)p); sort(pts.begin(),pts.end());
    for(int p:pts){ if(!id.count(p)) id[p]=next++; s+=" "+to_string(id[p]); } }
  return s; }

// ---------------- legacy mode (reproduces the earlier single-point enumeration) ----------------
struct Legacy{ int k,nU; u32 blk[6]; u32 facem[6][4]; int bestTau=-99; long long kept=0, visited=0;
  vector<u32> cands, cur;
  bool isPriv(int i,u32 mem){ for(int j=0;j<k;j++) if(j!=i) for(int a=0;a<4;a++) if((mem&facem[j][a])==facem[j][a]) return false; return true; }
  bool hasC(const vector<u32>& F, int t){ Fam f; buildFam(F,f,{}); ClC C{&f.comp,0,(long long)1e9,true}; return cliqRec(C,maskLow(f.n),t); }
  void dfs(size_t idx){ if(idx==cands.size()){ visited++; if(hasC(cur,k+1)) return;
      bool maximal=true; for(u32 c:cands){ bool in=false; for(u32 m:cur) if(m==c){in=true;break;} if(in) continue; cur.push_back(c); bool bad=hasC(cur,k+1); cur.pop_back(); if(!bad){maximal=false;break;} }
      if(!maximal) return; kept++; Fam f; buildFam(cur,f,{}); bool ex; int t=tauMin(f,4*k,(long long)1e8,ex); if(!ex){ printf("UNDECIDED legacy\n"); return; } bestTau=max(bestTau,t);
      if(t>3*k) printf("COUNTEREXAMPLE k=%d tau=%d\n",k,t); return; }
    cur.push_back(cands[idx]); if(hasC(cur,k+1)==false) dfs(idx+1); cur.pop_back(); dfs(idx+1); }
};

// ---------------- the complete check ----------------
struct Checker{
  int k,nU,limit; u32 blk[6]; int pt[6][4]; u32 facem[6][4]; u32 U;
  int nd; vector<u32> Dm; vector<u128> touch; u128 faceHit[6][4], hitCache[6][16]; u128 Dmask; vector<int> dord; vector<u128> minUnhit;
  vector<pair<int,int>> opt[16]; int minc[16];
  vector<array<int,6>> autB; vector<array<int,24>> autP;
  // twin classes of U: clsPts[c] = points with one membership (increasing), clsOf[p] = their class
  int clsOf[24]; vector<vi> clsPts; vector<int> usable[6]; vector<vi> sigReps;
  // original signature class of each point (membership, extendable faces, D-members hit by g+q); only for the counter
  int sigCls[24];
  int nGrp[24], grpPt[24][24]; // groups per twin class and the point each group shares
  bool plain=false, dump=false, tuples=false, oldgen=false; int autCap=20000;
  map<vi,bool> patMemo;
  // --- the split (cover3).  nReached counts the tuples in the order in which processTuple is reached; tuple number idx is
  // processed iff idx % nPart == part, and inside it only the transversals with index % nSub == sub.  Shape id for the log. ---
  int nPart=1, part=0, nSub=1, sub=0, shapeId=-1; long long nReached=0;
  // Split of phase A (the enumeration of the transversals D'): with dPart p of 2^dDepth parts, dfsD starts at level dDepth
  // on the p-th path through the first dDepth decisions (bit j of p: 1 = exclude dord[j], 0 = include dord[j] when
  // pushMember accepts it; a path whose include is refused does not exist in the unsplit tree and gives an empty part).
  // So V holds the chunk of transversals that the unsplit dfsD produces inside that subtree; the chunks over p are the
  // unsplit V, each transversal once.  dDepth = 0 is the unsplit run.
  int nDPart=1, dPart=0, dDepth=0;
  vector<u128> V;
  vector<u32> cur; vector<int> curlab; vector<u128> comp; int lab[6], phiMax[6], phi[6];
  long long nTuples=0,nTrans=0,nDNodes=0,nPNodes=0,nLeaves=0,nGreedy=0,nTau=0,nUndec=0,nGen=0,nDistTwin=0,nDistSig=0; int maxTau=-1; vector<string> viol; bool hasInU=false;
  // --- prepare ---
  bool prepare(const vi& pts){ // pts: 4k point ids
    nU=0; for(int x:pts) nU=max(nU,x+1); for(int i=0;i<k;i++){ blk[i]=0; for(int a=0;a<4;a++){ pt[i][a]=pts[4*i+a]; blk[i]|=1u<<pt[i][a]; } for(int a=0;a<4;a++) facem[i][a]=blk[i]&~(1u<<pt[i][a]); }
    U=0; for(int i=0;i<k;i++) U|=blk[i];
    // D: four-sets inside U containing faces of two packed blocks (they arise from a shared pair)
    Dm.clear(); for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){ u32 P=blk[i]&blk[j]; if(__builtin_popcount(P)!=2) continue;
      for(int a=0;a<4;a++) for(int b=0;b<4;b++){ if(P>>pt[i][a]&1) continue; if(P>>pt[j][b]&1) continue; u32 x=P|(1u<<pt[i][a])|(1u<<pt[j][b]);
        bool found=false; for(u32 y:Dm) if(y==x){found=true;break;} if(!found) Dm.push_back(x); } }
    nd=Dm.size(); if(nd>120) return false;
    touch.assign(nd,0); for(int x=0;x<nd;x++) for(int i=0;i<k;i++) for(int a=0;a<4;a++) if((Dm[x]&facem[i][a])==facem[i][a]){ touch[x]|=bit(i); break; }
    for(int i=0;i<k;i++) for(int a=0;a<4;a++){ faceHit[i][a]=0; for(int x=0;x<nd;x++) if((Dm[x]&facem[i][a])==facem[i][a]) faceHit[i][a]|=bit(x); }
    for(int i=0;i<k;i++) for(int S=0;S<16;S++){ hitCache[i][S]=0; for(int a=0;a<4;a++) if(S>>a&1) hitCache[i][S]|=faceHit[i][a]; }
    Dmask=maskLow(nd);
    // options per face pattern
    for(int phi=0;phi<16;phi++){ opt[phi].clear(); int best=99; for(int S=1;S<16;S++){ int c=__builtin_popcount(S)+((phi&~S)==0?0:__builtin_popcount(phi&~S)<=2?1:2);
        if(c>limit) continue; bool dom=false; for(int T=S+1;T<16;T++) if((T&S)==S){ int cT=__builtin_popcount(T)+((phi&~T)==0?0:__builtin_popcount(phi&~T)<=2?1:2); if(cT<=c){dom=true;break;} } if(dom) continue; opt[phi].push_back({S,c}); }
      sort(opt[phi].begin(),opt[phi].end(),[](const pair<int,int>&x,const pair<int,int>&y){ return x.second!=y.second?x.second<y.second:x.first<y.first; });
      minc[phi]=opt[phi].empty()?99:opt[phi].begin()->second; }
    // minimal unhit sets of the two-face selections
    vector<u128> un; vi sel(k,0); long long total=1; for(int i=0;i<k;i++) total*=6;
    for(long long t=0;t<total;t++){ long long s=t; u128 hit=0; for(int i=0;i<k;i++){ int q=s%6; s/=6; hit|=faceHit[i][P6[q][0]]|faceHit[i][P6[q][1]]; } un.push_back(Dmask&~hit); }
    sort(un.begin(),un.end(),[](u128 a,u128 b){ return pc(a)!=pc(b)?pc(a)<pc(b):a<b; });
    minUnhit.clear(); for(u128 u:un){ bool sub=false; for(u128 v:minUnhit) if((v&~u)==0){sub=true;break;} if(!sub) minUnhit.push_back(u); }
    vector<int> cnt(nd,0); for(long long t=0;t<total;t++){ long long s=t; for(int i=0;i<k;i++){ int q=s%6; s/=6; for(int x=0;x<nd;x++) if((faceHit[i][P6[q][0]]>>x&1)||(faceHit[i][P6[q][1]]>>x&1)) cnt[x]++; } }
    dord=vi(nd); iota(dord.begin(),dord.end(),0); sort(dord.begin(),dord.end(),[&](int a,int b){ return cnt[a]!=cnt[b]?cnt[a]<cnt[b]:a<b; });
    // automorphisms
    vi code(nU); for(int p=0;p<nU;p++){ int m=0; for(int i=0;i<k;i++) if(blk[i]>>p&1) m|=1<<i; code[p]=m; }
    autB.clear(); autP.clear(); Gen g; g.init(k); map<int,vi> cls; for(int p=0;p<nU;p++) cls[code[p]].push_back(p);
    // block permutations preserving the point-code multiset, with all bijections between twin classes
    for(size_t pi=0;pi<g.perms.size();pi++){ const vi& perm=g.perms[pi]; map<int,int> need; for(auto& kv:cls) need[g.remap[pi][kv.first]]=(int)kv.second.size();
      bool ok=true; for(auto& kv:cls) if(need[kv.first]!=(int)kv.second.size()) ok=false; if(!ok) continue;
      vector<vi> src, tgt; bool bad=false; for(auto& kv:cls){ int nm=g.remap[pi][kv.first]; auto it=cls.find(nm); if(it==cls.end()){bad=true;break;} src.push_back(kv.second); tgt.push_back(it->second); }
      if(bad) continue; int m=src.size(); vector<vi> pm(m); for(int c=0;c<m;c++){ pm[c]=vi(src[c].size()); iota(pm[c].begin(),pm[c].end(),0); }
      long long prod=1; for(int c=0;c<m;c++){ long long f=1; for(size_t q=2;q<=pm[c].size();q++) f*=q; prod*=f; if(prod>200000){prod=200000;break;} }
      for(long long t=0;t<prod;t++){ long long s=t; array<int,24> sigma; for(int p=0;p<24;p++) sigma[p]=p;
          for(int c=0;c<m;c++){ int n=pm[c].size(); long long f=1; for(int q=1;q<=n;q++) f*=q; int which=(int)(s%f); s/=f; vi q=pm[c]; for(int z=0;z<which;z++) next_permutation(q.begin(),q.end()); for(int z=0;z<n;z++) sigma[src[c][z]]=tgt[c][q[z]]; }
          if((int)autP.size()<autCap){ autP.push_back(sigma); array<int,6> pb; for(int b=0;b<k;b++) pb[b]=perm[b]; autB.push_back(pb); } }
    }
    if(autP.empty()){ array<int,24> sigma; for(int p=0;p<24;p++) sigma[p]=p; autP.push_back(sigma); array<int,6> pb; for(int b=0;b<k;b++) pb[b]=b; autB.push_back(pb); }
    // twin classes: points of U with the same membership.  Every permutation inside a twin class (all other points fixed)
    // maps every packed block to itself, so it is an automorphism of the shape and is contained in autP.
    { map<int,int> cid; clsPts.clear(); for(int p=0;p<nU;p++){ int c=code[p]; auto it=cid.find(c); int id; if(it==cid.end()){ id=(int)clsPts.size(); cid[c]=id; clsPts.push_back({}); } else id=it->second; clsOf[p]=id; clsPts[id].push_back(p); }
      for(int i=0;i<k;i++){ usable[i].clear(); for(int c=0;c<(int)clsPts.size();c++){ if(blk[i]>>clsPts[c][0]&1) continue; if(phiMaxCalc(i,clsPts[c][0])>0) usable[i].push_back(c); } } }
    // the signature classes of cover.cpp (kept for the counter and for the oldgen flag, which reproduces the old generation)
    { map<vector<long long>, int> classId; vector<int> repOf; sigReps.assign(k,{});
      for(int q=0;q<nU;q++){ sigCls[q]=-1; vector<long long> sig; bool any=false;
        for(int j=0;j<k;j++){ if(blk[j]>>q&1){ sig.push_back(-1); continue; } int pm_=phiMaxCalc(j,q); if(pm_==0){ sig.push_back(-2); continue; } any=true; sig.push_back(pm_);
          for(int a=0;a<4;a++) if(pm_>>a&1){ u32 f=facem[j][a]; int fp[3],c=0; for(int b=0;b<32;b++) if(f>>b&1) fp[c++]=b;
            for(int x1=0;x1<3;x1++) for(int x2=x1+1;x2<3;x2++){ u32 gq=(1u<<fp[x1])|(1u<<fp[x2])|(1u<<q); u128 cf=0; for(int x=0;x<nd;x++) if((Dm[x]&gq)==gq) cf|=bit(x); sig.push_back((long long)(u64)cf); sig.push_back((long long)(u64)(cf>>64)); } } }
        if(!any) continue; if(!classId.count(sig)){ classId[sig]=(int)repOf.size(); repOf.push_back(q); } sigCls[q]=classId[sig]; }
      for(int i=0;i<k;i++) for(auto& kv:classId){ int q=repOf[kv.second]; if(!(blk[i]>>q&1) && phiMaxCalc(i,q)>0) sigReps[i].push_back(q); } }
    patMemo.clear(); return true; }
  int phiMaxCalc(int i,int q){ int m=15; for(int j=0;j<k;j++){ if(j==i) continue; if(!(blk[j]>>q&1)) continue; u32 P=blk[i]&blk[j]; if(__builtin_popcount(P)!=2) continue;
      for(int a=0;a<4;a++) if((P&facem[i][a])==P) m&=~(1<<a); } return m; }
  // --- face-selection test: is there a cover of M, all private members of pattern phi, and the D-members in toHit, of size <= limit? ---
  int suf[7];
  bool selRec(int i,int budget,u128 unhit){ if(unhit==0) return suf[i]<=budget; if(i==k) return false; if(suf[i]>budget) return false;
    u128 dec=maskLow(i), u=unhit; while(u){ int x=lsb(u); u^=bit(x); if((touch[x]&~dec)==0) return false; }
    int ph=phi[i]; for(auto& o:opt[ph]){ if(o.second>budget) break; if(selRec(i+1,budget-o.second,unhit&~hitCache[i][o.first])) return true; } return false; }
  bool selTest(const int* ph, u128 toHit){ for(int i=0;i<k;i++) phi[i]=ph[i]; suf[k]=0; for(int i=k-1;i>=0;i--) suf[i]=suf[i+1]+minc[ph[i]]; return selRec(0,limit,toHit); }
  bool goodD(u128 toHit){ if(limit<3*k) return false; for(u128 u:minUnhit) if((u&toHit)==0) return true; return false; }
  // --- incremental family with compatibility rows ---
  bool pushMember(u32 mem, int label){ int n=cur.size(); if(n>=127) return false; u128 row=bit(n); for(int j=0;j<n;j++) if(compat(cur[j],mem)) row|=bit(j);
    ClC C{&comp,0,(long long)2e9,true}; if(cliqRec(C,row&~bit(n),k)) return false; if(!C.exact){ fprintf(stderr,"clique budget exceeded\n"); exit(3); }
    for(int j=0;j<n;j++) if(row>>j&1) comp[j]|=bit(n); cur.push_back(mem); curlab.push_back(label); comp.push_back(row); return true; }
  void popMember(){ int n=cur.size()-1; for(int j=0;j<n;j++) comp[j]&=~bit(n); cur.pop_back(); curlab.pop_back(); comp.pop_back(); }
  void startFamily(){ cur.clear(); curlab.clear(); comp.clear(); for(int i=0;i<k;i++){ u32 row=0; for(int j=0;j<(int)cur.size();j++) if(compat(cur[j],blk[i])){ row|=bit(j); comp[j]|=bit(i);} row|=bit(i); cur.push_back(blk[i]); curlab.push_back(2*i); comp.push_back(row); } }
  // --- phase A: all valid transversals D' of the two-face selections ---
  void dfsD(int j,u128 E,u128 inc){ nDNodes++; u128 toHit=Dmask&~E; if(goodD(toHit)) return; if(j==nd){ V.push_back(inc); return; }
    int x=dord[j]; if(pushMember(Dm[x],-1)){ dfsD(j+1,E,inc|bit(x)); popMember(); } dfsD(j+1,E|bit(x),inc); }
  // --- phase B: private phase for one tuple and one D' ---
  u128 incD; int privM[6][4]; // private member masks
  // canonical code of the current family relative to the shape: the least, over the automorphisms of the shape, of the
  // sorted list of members; points of U by their image, a new point by the rank of the set of blocks that use it.
  string canonFam(){ string best; for(size_t a=0;a<autP.size();a++){ const array<int,6>& perm=autB[a]; const array<int,24>& sig=autP[a];
      vector<pair<vi,int>> fs; for(int i=0;i<k;i++) if(lab[i]>=nU){ vi s; for(int j=0;j<k;j++) if(lab[j]==lab[i]) s.push_back(perm[j]); sort(s.begin(),s.end()); fs.push_back({s,lab[i]}); }
      sort(fs.begin(),fs.end()); int fc[40]; for(size_t z=0;z<fs.size();z++) fc[fs[z].second]=nU+(int)(z>0&&fs[z].first==fs[z-1].first?fc[fs[z-1].second]-nU:z);
      vector<array<int,4>> mem; for(u32 m:cur){ array<int,4> t; int c=0; for(int b=0;b<32&&c<4;b++) if(m>>b&1) t[c++]=(b<nU)?sig[b]:fc[b]; sort(t.begin(),t.end()); mem.push_back(t); }
      sort(mem.begin(),mem.end()); string s; for(auto&t:mem){ for(int x:t){ s+=to_string(x); s+=','; } s+=";"; } if(best.empty()||s<best) best=s; } return best; }
  void leaf(){ nLeaves++; Fam f; buildFam(cur,f,curlab); u128 full=maskLow(f.n); int g=greedyCover(f,full);
    if(!dump){ if(g<=limit){ nGreedy++; return; } }
    bool ex=true; int t=g; if(dump){ t=tauMin(f,4*k,(long long)3e7,ex); nTau++; printf("LEAF %s tau=%d%s\n",canonFam().c_str(),t,ex?"":" undecided"); fflush(stdout); }
    else { t=tauMin(f,limit,(long long)3e7,ex); nTau++; }
    if(t<=limit){ maxTau=max(maxTau,t); return; } if(!ex){ nUndec++; return; }
    string s="VIOLATION k="+to_string(k)+" tau>"+to_string(limit)+" shape=["; for(int i=0;i<k;i++){ s+="{"; for(int a=0;a<4;a++){ s+=to_string(pt[i][a]); if(a<3) s+=","; } s+="}"; } s+="] family:";
    for(u32 m:cur){ s+=" {"; bool f1=true; for(int b=0;b<32;b++) if(m>>b&1){ if(!f1) s+=","; s+=to_string(b); f1=false; } s+="}"; } viol.push_back(s); fprintf(stderr,"%s\n",s.c_str()); }
  void privRec(int i){ if(i==k){ leaf(); return; } int pm=phiMax[i];
    for(int v=pm;;v=(v-1)&pm){ phi[i]=v; int added=0; bool ok=true;
        for(int a=0;a<4;a++) if(v>>a&1){ if(pushMember(privM[i][a],2*i+1)) added++; else { ok=false; break; } }
        if(ok){ nPNodes++; int ph[6]; for(int j=0;j<k;j++) ph[j]=j<=i?phi[j]:phiMax[j]; bool good=selTest(ph,incD);
          if(!good && hasInU){ // greedy on the actual maximal completion
            vector<u32> mem=cur; for(int j=i+1;j<k;j++) for(int a=0;a<4;a++) if(phiMax[j]>>a&1) mem.push_back(privM[j][a]); Fam f; buildFam(mem,f,{}); if(greedyCover(f,maskLow(f.n))<=limit) good=true; }
          if(!good) privRec(i+1); }
        while(added--) popMember();
        if(v==0) break; } }
  // Note on state between tuples (cover3).  The only objects written while tuples are processed that outlive the tuple are
  // the counters (nTuples, nPNodes, nLeaves, nGreedy, nTau, nUndec, nDistTwin, nDistSig, maxTau, viol), which are only
  // added to, and nothing below reads them.  patMemo is written and read in patOK only, and patOK is called from genTuples
  // only, so it depends on the generated prefix alone, not on which tuples were processed.  nGrp and grpPt are the stack of
  // genTuples (incremented before the recursive call, decremented after) and are not read in the private phase.  V is fixed
  // after phase A.  cur, curlab, comp are reset by startFamily for every (tuple, D'); phi and suf are scratch filled before
  // use; hasInU, incD, privM are set per tuple or per D'.  So a processed tuple gives the same nodes, leaves, violations and
  // undecided counts whatever other tuples were skipped before it.
  void processTuple(){ long long idx=nReached++; if(idx%nPart!=part) return; nTuples++; long long n0=nPNodes,l0=nLeaves; double t0=nowS();
    tupleBody();
    fprintf(stderr,"PROG shape=%d part=%d/%d sub=%d/%d tuple=%lld nodes=%lld leaves=%lld s=%.1f wall=%ld\n",shapeId,part,nPart,sub,nSub,idx,nPNodes-n0,nLeaves-l0,nowS()-t0,(long)time(0)); fflush(stderr); }
  void tupleBody(){ hasInU=false; for(int i=0;i<k;i++){ u32 pb=(lab[i]<nU)?(1u<<lab[i]):(1u<<(nU+lab[i]-nU)); if(lab[i]<nU) hasInU=true; for(int a=0;a<4;a++) privM[i][a]=facem[i][a]|pb; }
    { bool dt=false, ds=false; for(int a=0;a<k;a++) for(int b=a+1;b<k;b++) if(lab[a]<nU&&lab[b]<nU&&lab[a]!=lab[b]){ if(clsOf[lab[a]]==clsOf[lab[b]]) dt=true; if(sigCls[lab[a]]>=0&&sigCls[lab[a]]==sigCls[lab[b]]) ds=true; }
      if(dt) nDistTwin++; if(ds) nDistSig++; }
    if(tuples||dump){ string s="TUPLE"; for(int i=0;i<k;i++){ s+=" "+to_string(lab[i]); } printf("%s\n",s.c_str()); fflush(stdout); }
    // root test: greedy on the whole universe
    { vector<u32> mem(blk,blk+k); for(u32 x:Dm) mem.push_back(x); for(int i=0;i<k;i++) for(int a=0;a<4;a++) if(phiMax[i]>>a&1) mem.push_back(privM[i][a]); Fam f; buildFam(mem,f,{}); if(greedyCover(f,maskLow(f.n))<=limit){ nGreedy++; return; } }
    for(size_t s=0;s<V.size();s++){ if(s%nSub!=sub) continue; u128 d=V[s]; incD=d; startFamily(); for(int x=0;x<nd;x++) if(d>>x&1) pushMember(Dm[x],-1); privRec(0); } }
  vi canonTuple(){ vi best(lab,lab+k); for(size_t a=0;a<autP.size();a++){ vi nl(k); const array<int,6>& perm=autB[a]; const array<int,24>& sig=autP[a];
        for(int i=0;i<k;i++){ int t=perm[i]; nl[t]=(lab[i]<nU)?sig[lab[i]]:lab[i]; } // fresh class labels: re-encode restricted growth
        int cls[8]; for(int c=0;c<8;c++) cls[c]=-1; int nc=0; for(int i=0;i<k;i++) if(nl[i]>=nU){ int old=nl[i]-nU; if(cls[old]<0) cls[old]=nc++; nl[i]=nU+cls[old]; }
        if(nl<best) best=nl; } return best; }
  void genTuples(int i,int nc){ if(i==k){ nGen++; vi c=canonTuple(); bool eq=true; for(int j=0;j<k;j++) if(c[j]!=lab[j]) eq=false; if(!eq) return; nTrans++; processTuple(); return; }
    for(int c=0;c<=nc;c++){ lab[i]=nU+c; phiMax[i]=15; if(!patOK(i)) continue; genTuples(i+1,max(nc,c+1)); }
    if(oldgen){ for(int q:sigReps[i]){ lab[i]=q; phiMax[i]=phiMaxCalc(i,q); if(!patOK(i)) continue; genTuples(i+1,nc); } return; }
    if(plain){ for(int q=0;q<nU;q++){ if(blk[i]>>q&1) continue; int pm=phiMaxCalc(i,q); if(pm==0) continue; lab[i]=q; phiMax[i]=pm; if(!patOK(i)) continue; genTuples(i+1,nc); } return; }
    for(int c:usable[i]){ for(int g=0;g<nGrp[c];g++){ lab[i]=grpPt[c][g]; phiMax[i]=phiMaxCalc(i,lab[i]); if(!patOK(i)) continue; genTuples(i+1,nc); }
      if(nGrp[c]<(int)clsPts[c].size()){ grpPt[c][nGrp[c]]=clsPts[c][nGrp[c]]; nGrp[c]++; lab[i]=grpPt[c][nGrp[c]-1]; phiMax[i]=phiMaxCalc(i,lab[i]); if(patOK(i)) genTuples(i+1,nc); nGrp[c]--; } } }
  bool patOK(int i){ int ph[6]; for(int j=0;j<k;j++) ph[j]=j<=i?phiMax[j]:15; vi key(ph,ph+k); auto it=patMemo.find(key); if(it!=patMemo.end()) return !it->second; bool good=selTest(ph,Dmask); patMemo[key]=good; return !good; }
  void run(){ if(limit<=0) limit=3*k; for(int c=0;c<24;c++) nGrp[c]=0; nReached=0; V.clear(); startFamily();
    { int dep=min(dDepth,nd); u128 E=0, inc=0; bool live=(dPart>>dep)==0;   // a part beyond the existing levels is empty
      for(int j=0;j<dep;j++){ int x=dord[j]; if(dPart>>j&1) E|=bit(x); else if(pushMember(Dm[x],-1)) inc|=bit(x); else { live=false; break; } }
      if(live) dfsD(dep,E,inc); }
    nTrans=V.size();
    fprintf(stderr,"START shape=%d part=%d/%d sub=%d/%d dpart=%d/%d transversals=%zu D=%d wall=%ld\n",shapeId,part,nPart,sub,nSub,dPart,nDPart,V.size(),nd,(long)time(0)); fflush(stderr);
    genTuples(0,0); }
};

int main(int argc,char**argv){
  if(argc<2){ fprintf(stderr,"usage: cover gen K conn|all nthreads | legacy file kmax | check file k nthreads [lo hi] [limit] [flags] [R/M] [t/S] [p/B]\n"); return 1; }
  string cmd=argv[1];
  if(cmd=="gen"){ int K=atoi(argv[2]); bool conn=(string(argv[3])=="conn"); int nt=atoi(argv[4]);
    vector<vi> lv={{1,1,1,1}}; double t0=nowS();
    for(int k=2;k<=K;k++){ lv=extendLevel(lv,k,conn,nt); fprintf(stderr,"k=%d: %zu shapes (%.1fs)\n",k,lv.size(),nowS()-t0); }
    for(auto& c:lv) printf("%s\n",shapeLine(c,K).c_str()); return 0; }
  if(cmd=="legacy"){ ifstream in(argv[2]); int kmax=atoi(argv[3]); string line; int id=0; double t0=nowS(); long long tot[8]={0}; int mx[8]={0};
    while(getline(in,line)){ stringstream ss(line); int k; ss>>k; if(k>kmax) continue; Legacy L; L.k=k; L.nU=0; int pts[24];
      for(int i=0;i<k;i++) for(int a=0;a<4;a++){ ss>>pts[4*i+a]; L.nU=max(L.nU,pts[4*i+a]+1); }
      for(int i=0;i<k;i++){ L.blk[i]=0; for(int a=0;a<4;a++) L.blk[i]|=1u<<pts[4*i+a]; } for(int i=0;i<k;i++) for(int a=0;a<4;a++) L.facem[i][a]=L.blk[i]&~(1u<<pts[4*i+a]);
      u32 U=0; for(int i=0;i<k;i++) U|=L.blk[i]; vector<u32> D; for(int a=0;a<L.nU;a++) for(int b=a+1;b<L.nU;b++) for(int c=b+1;c<L.nU;c++) for(int d=c+1;d<L.nU;d++){ u32 q=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d); int touched=0; for(int i=0;i<k;i++) for(int x=0;x<4;x++) if((q&L.facem[i][x])==L.facem[i][x]){touched++;break;} if(touched>=2) D.push_back(q); }
      L.bestTau=-99; L.kept=0; for(int p=-1;p<(int)L.nU;p++){ u32 pb=1u<<(p<0?L.nU:p); L.cands=D; for(int i=0;i<k;i++){ if(p>=0&&(L.blk[i]>>p&1)) continue; for(int a=0;a<4;a++){ u32 mem=L.facem[i][a]|pb; if(L.isPriv(i,mem)) L.cands.push_back(mem); } }
        L.cur.assign(L.blk,L.blk+k); L.dfs(0); }
      id++; tot[k]+=L.kept; mx[k]=max(mx[k],L.bestTau); printf("shape %d (k=%d, points %d, D %zu): maximal %lld, max tau %d\n",id,k,L.nU,D.size(),L.kept,L.bestTau); }
    for(int k=1;k<=kmax;k++) printf("k=%d: maximal families %lld, max tau %d (%.1fs)\n",k,tot[k],mx[k],nowS()-t0); return 0; }
  if(cmd=="check"){ ifstream in(argv[2]); int k=atoi(argv[3]); int nt=atoi(argv[4]); int lo=argc>5?atoi(argv[5]):0, hi=argc>6?atoi(argv[6]):1<<30; int limOv=argc>7?atoi(argv[7]):0; string flags=argc>8?argv[8]:"";
    bool plain=flags.find("plain")!=string::npos, dump=flags.find("dump")!=string::npos, tuples=flags.find("tuples")!=string::npos, oldgen=flags.find("oldgen")!=string::npos; vector<vi> shapes; string line;
    // cover3: part R/M (9th argument) and transversals t/S (10th argument)
    int nPart=1,part=0,nSub=1,sub=0,dPart=0,nDPart=1,dDepth=0;
    if(argc>9 && sscanf(argv[9],"%d/%d",&part,&nPart)!=2){ fprintf(stderr,"bad part, want R/M\n"); return 1; }
    if(argc>9 && (nPart<1||part<0)){ fprintf(stderr,"bad part, want R/M with M >= 1 and R >= 0\n"); return 1; }
    if(argc>10 && (sscanf(argv[10],"%d/%d",&sub,&nSub)!=2||nSub<1||sub<0||sub>=nSub)){ fprintf(stderr,"bad transversal part, want t/S with 0 <= t < S\n"); return 1; }
    // cover3: phase A split, 11th argument p/B with B a power of two and 0 <= p < B
    if(argc>11){ int B=0,p=0; if(sscanf(argv[11],"%d/%d",&p,&B)!=2||B<1||p<0||p>=B||(B&(B-1))!=0){ fprintf(stderr,"bad phase A part, want p/B with B a power of two and 0 <= p < B\n"); return 1; }
      int dd=0; while((1<<dd)<B) dd++; dDepth=dd; dPart=p; nDPart=B; }
    bool split=(nPart>1||part>0||nSub>1||nDPart>1); char sfx[80]=""; if(split) snprintf(sfx,sizeof sfx," part=%d/%d sub=%d/%d dpart=%d/%d",part,nPart,sub,nSub,dPart,nDPart);
    while(getline(in,line)){ stringstream ss(line); int kk; ss>>kk; if(kk!=k) continue; vi pts(4*k); for(int i=0;i<4*k;i++) ss>>pts[i]; shapes.push_back(pts); }
    if(hi>(int)shapes.size()) hi=shapes.size(); double t0=nowS(); atomic<int> next(lo); mutex mout; int done=0; long long nT=0,nTr=0,nL=0,nU_=0,nG=0,nDT=0,nDS=0; int maxT=-1; int violCnt=0; vector<string> allViol;
    auto worker=[&](){ int idx; while((idx=next++)<hi){ Checker C; C.k=k; C.limit=limOv?limOv:3*k; C.plain=plain; C.dump=dump; C.tuples=tuples; C.oldgen=oldgen; if(dump||tuples) C.autCap=2000000; C.nPart=nPart; C.part=part; C.nSub=nSub; C.sub=sub; C.nDPart=nDPart; C.dPart=dPart; C.dDepth=dDepth; C.shapeId=idx; bool ok=C.prepare(shapes[idx]); double ts=nowS();
        if(ok){ C.limit=limOv; C.run(); } double dt=nowS()-ts; lock_guard<mutex> lk(mout); done++;
        if(tuples||dump){ printf("SHAPE %d generated %lld examined %lld\n",idx,C.nGen,C.nTuples); fflush(stdout); }
        printf("shape %d of %d (k=%d, points %d, D %d, min-unhit %zu, transversals %zu, tuples %lld, private nodes %lld, leaves %lld, max tau %d, violations %zu) %.2fs%s\n",
          idx,hi,k,C.nU,C.nd,C.minUnhit.size(),C.V.size(),C.nTuples,C.nPNodes,C.nLeaves,C.maxTau,C.viol.size(),dt,split?sfx:""); fflush(stdout);
        fprintf(stderr,"END shape=%d part=%d/%d sub=%d/%d dpart=%d/%d reached=%lld processed=%lld private_nodes=%lld leaves=%lld violations=%zu undecided=%lld max_tau=%d generated=%lld transversals=%zu dnodes=%lld s=%.2f wall=%ld\n",
          idx,part,nPart,sub,nSub,dPart,nDPart,C.nReached,C.nTuples,C.nPNodes,C.nLeaves,C.viol.size(),C.nUndec,C.maxTau,C.nGen,C.V.size(),C.nDNodes,dt,(long)time(0)); fflush(stderr);
        for(auto&s:C.viol){ violCnt++; allViol.push_back(s); fprintf(stderr,"%s\n",s.c_str()); } nT+=C.nTuples; nTr+=C.nPNodes; nL+=C.nLeaves; nU_+=C.nUndec; nG+=C.nGen; nDT+=C.nDistTwin; nDS+=C.nDistSig; if(C.maxTau>maxT) maxT=C.maxTau; } };
    vector<thread> th; for(int t=0;t<nt;t++) th.emplace_back(worker); for(auto&t:th) t.join();
    printf("DONE k=%d shapes=%d max_tau=%d violations=%d undecided=%lld tuples=%lld private_nodes=%lld leaves=%lld generated=%lld distinct_twin_class_assignments=%lld distinct_class_assignments=%lld time=%.1fs%s\n",k,done,maxT,violCnt,nU_,nT,nTr,nL,nG,nDT,nDS,nowS()-t0,split?sfx:""); return 0; }
  return 1; }
