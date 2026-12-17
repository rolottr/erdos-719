# Adversarial Mathematical & Computational Review (`review session`)

**Target Bundle:** `scratch`
**Scope:** Full adversarial audit of claim_719_quad.md, 719_definitions.lean, verify_general_719.py, and all scripts, proofs, logs, and witnesses in `code/`, supported by adv_check_q2.py.

---

## Executive Summary & Overall Verdicts

| Component | Overall Verdict | Key Findings |
|---|---|---|
| **1. Primal–Pure Reduction, Modular Pairing & Boundary Cases** | **SOUND** | Reduction `|D| = e(H) - rt`, $\Delta = m + rt - C \ge m + \tau - C$, modular pairing ($r+1 \le n \le 2r$), and $r=2, n=5$ (exhaustively checked over all 1,024 triangle families; minor wording nit for $\|\mathcal Q\|=1$) are mathematically sound. |
| **2. Quadratic Pure Cone `8(n-1) <= (r+1)(r-2)` (`r >= 5`)** | **SOUND** | Light/heavy private-neighbor split, $2/(h-3) \le 4/h$, $(4/h)^3 \le 8/(h(h-3))$, 3-for-2 exchange (`A', B', Q`), $n \le 3r$ ($r \ge 25$), and real $n \le r\ln r$ ($r \ge 28$) all hold unconditionally. (For $5 \le r \le 17$, the bound is weaker than $n \le 2r$.) |
| **3. Explicit Codes & Finite Pure Ratios** | **SOUND** | All 6 codes (`35, 51, 66, 66, 132, 80`), lower bound $\lceil (h+1)/2\rceil$, Tutte–Berge parity bound for even $r \in \{4,6\}$, and $r=3$ Caro–Wei bound are sound. Extra pure $3t$ cutoffs at `(3,11)` $t=8$ and `(3,12)` $t=7$ depend on un-replayed C++ artifacts (Component 5). |
| **4. Clique-Degree Inequality & 6-Point Flag-Gram Certificates** | **SOUND_WITH_CAVEAT** | Computational inequalities and all 4 rational SDP proofs (`proof11_38.json`, `proof11_41.json`, `proof12_50.json`, `proof12_59.json`) are **SOUND** (`exact.py` passes cleanly; $2^{20}$ masks covered by 2,136 orbits; all 3 $Z$-terms have $\mathbb{E}[Z] \ge 0$ verified on $n=6,7,8$). **Caveat:** claim_719_quad.md misstates Term 2 as estimating $12(d-i)(d-i-1)$, whereas exact.py and cert.py actually estimate $12((d-i)^2 + i)$ (still $\ge 0$ for $i \ge 0$, and `proof['int']` is all zeros in all 4 proof files). |
| **5. Small Packing Replay (`replay.py`), C++ Un-replayed Steps, Covers & Bundle** | **SOUND_WITH_CAVEAT** | replay.py (`t <= 6` on $n=12$, counts `1, 3, 15, 112, 1477, 32660`) and verify.py are **SOUND** and ran cleanly (`40.7s`). `core.cpp` and `extend.cpp` pass line-by-line soundness review, **but** `(3,12)` $t=7$ and `(3,11)` $t=8$ pure bounds are un-replayed (missing `links.py`, `p12_*.txt`, GNU libstdc++), `checks.txt`/`cleanup.txt`/solver inputs (`mat.npz`, `extra*.npy`, `orbits.py`) are absent from the bundle, and covering lower bounds for `(3,11), (3,12), (4,11), (5,11), (5,12)` rely on unbundled logs or `[ARS90]` (though `min Delta = 0` uses only the verified upper covers). |

---

## Detailed Per-Claim Audit

### 1. Primal–Pure Framework, Modular Colors & Boundary Regimes

| Claim | Verdict | Verification & Notes |
|---|---|---|
| Primal–pure bridge: `|D| = e(H) - rt`, `ex_r = binom(n,r) - C`, `Delta = m + rt - C >= m + tau - C` | **SOUND** | Checked claim_719_quad.md. If $F \subseteq H$ hits all $(r+1)$-cliques and $\|F\| \le rt$, then $H' = H \setminus F$ is $K_{r+1}^r$-free, so $e(H) - rt \le e(H) - \|F\| = e(H') \le \mathrm{ex}_r$, and adding complements of $F$ to $M$ gives a full cover of size $\le m + \tau$. |
| Modular paired coloring (`r+1 <= n <= 2r`) | **SOUND** | Label-sum mod $n$ shifts by $x - a \not\equiv 0 \pmod n$ on $r$-face adjacency, so each color class is independent in $J$. Padding to $2r$ classes gives $r$ bipartite pairs. By König's theorem (valid even with isolated vertices), minimum hitting cost on a pair is $s - b = \alpha \le t$. Summing gives $\tau \le rt$. Re-verified via verify.py on 1,053 boundary families ($2 \le r \le 7, 0 \le n \le r+2$). |
| Degenerate orders (`n < r`, `n = r`, `n = r+1`, `n = r+2`, `t = 0`) | **SOUND** | Checked claim_719_quad.md. All edge cases ($C(n,1,0)=1$, $C(n,2,1)=\lceil n/2 \rceil \le r$ for $r \ge 2$, $\mathcal Q = \emptyset \iff t = 0$) match. |
| `r = 2, n = 5` proof (`tau <= 2t`) | **SOUND_WITH_CAVEAT** | Checked claim_719_quad.md. Exhaustively verified all $2^{10} = 1,024$ triangle subfamilies of $\binom{[5]}{3}$ in adv_check_q2.py: $\tau \le 2t$ holds on every family, and the 4-edge $K_{2,3}$-complement ($t \ge 2$) vs. common-edge / 4-point-union ($t = 1$) split holds. **Minor caveat:** the prose *"If $t=1$, two distinct triangles share an edge..."* implicitly assumes $|\mathcal Q| \ge 2$; the $|\mathcal Q| = 1$ case trivially requires 1 edge. |

---

### 2. Quadratic Pure Cone `8(n - 1) <= (r + 1)(r - 2)` (`r >= 5`)

| Claim | Verdict | Verification & Notes |
|---|---|---|
| Private neighbors of $A \in P$ lie in one row or one column | **SOUND** | Two nonadjacent private neighbors would replace $A$ to increase $P$. In the $(A \text{-removed}) \times ([n]\setminus A\text{-added})$ array, two distinct neighbors $A - a_1 + x_1$ and $A - a_2 + x_2$ share an $r$-face iff $a_1 = a_2$ or $x_1 = x_2$ (rook's graph); every clique in a rook's graph lies in a single row or a single column. |
| Step 1 (Light $A$) & Step 2 (Heavy $A$, $\ge 4$ private neighbors in column $x_A$) | **SOUND** | For $h = r+1 \ge 6$: in Step 1, keeping the private row (or avoiding $\le 3$ private rows in a column) leaves $h - 2 \ge 4 \ge 1$ faces for $A$, hits all private neighbors, and omits each row with probability $\le 2/(h-3)$ ($h-3 \ge 3 \ge 2$). In Step 2, omitting 4 random rows keeps $h-4 \ge 2$ faces for $A$, and all $\le 4$ members of $\mathcal Q$ in column $x_A$ on those 4 rows are deletions of $A \cup \{x_A\}$, so pairing + at most one singleton hits all of them with $\le 2$ faces (saving $\ge 2$ overall), with row omission probability $4/h$. |
| `2/(h-3) <= 4/h` and `(4/h)^3 <= 8/(h(h-3))` (`h >= 6`) | **SOUND** | $2h \le 4(h-3) \iff h \ge 6$; $64/h^3 \le 8/(h(h-3)) \iff h^2 - 8h + 24 = (h-4)^2 + 8 \ge 0$. Verified for $h = 6..499$ in adv_check_q2.py. |
| Heavy–Heavy 3-for-2 exchange (`A', B', Q` replacing `A, B`) | **SOUND** | Audited claim_719_quad.md and stress-tested 80 maximum packings, 80 exact probability distributions, and 383/383 synthetic 3-for-2 exchanges in adv_check_q2.py. If $Q$ with $N_P(Q)=\{A,B\}$ has positive non-coverage probability, $Q$ cannot lie in $x_A$ or $x_B$ (Step 2 covers all of column $x_A$, private or non-private). At most 1 private neighbor of $A$ (or $B$) shares $Q$'s row, leaving $\ge 3$ nonadjacent to $Q$. Picking such $A'$, $A' \not\subseteq B \cup \{x_B\}$ (otherwise $|A' \cap B| \ge h-1$, contradicting that $A'$ is a private neighbor of $A$), so $|A' \cap (B \cup \{x_B\})| \le h-1$ and at most 2 deletions of $B \cup \{x_B\}$ share an $r$-face with $A'$. At least 1 remaining $B'$ forms an independent triple $\{A', B', Q\}$ replacing $\{A, B\}$. |
| Resulting expectation bound & corollaries `n <= 3r` (`r >= 25`), `n <= r log r` (`r >= 28`) | **SOUND_WITH_CAVEAT** | Substituting $g \le nt$ into $(h-2)t + \frac{8(g-t)}{h(h-3)} \le (h-1)t$ yields $8(n-1) \le (r+1)(r-2)$. For $n \le 3r$, $r^2 - 25r + 6 \ge 0$ holds for $r \ge 25$ (fails at $r=24$: $-18 < 0$). For real $n \le r \ln r$, $(r-1+6/r)/8 \ge \ln r$ fails at $r=27$ ($3.2778 < 3.2958$) and holds for all $r \ge 28$. **Caveat:** for $5 \le r \le 17$, $(r+1)(r-2)/8 + 1 \le 2r$, so the quadratic formula does not extend past the $n \le 2r$ modular cone until $r \ge 18$. |

---

### 3. Explicit Constant-Weight Codes & Finite Pure Ratios

| Claim | Verdict | Verification & Notes |
|---|---|---|
| Explicit codes (`35, 51, 66, 66, 132, 80`) and permutation bound $g \le \rho t$ | **SOUND** | Uniform random $\pi \in S_n$ gives $\mathbb{E}[\|\pi(C) \cap \mathcal Q\|] = g d / \binom{n}{h} \le t$. All 6 code sizes and pairwise intersections $\le r - 1$ verified in verify.py and adv_check_q2.py, confirming $\rho = 66/7, 165/17, 7, 7, 7, 99/10$. |
| Lower bound $\lceil (h+1)/2 \rceil$ on $h+1$ points and `(5,11), (5,12)` exact `max tau/t = 4` | **SOUND_WITH_CAVEAT** | All $h+1$ subsets of size $h$ on $h+1$ points have $t=1$ and face degree 2, giving $\tau = \lceil (h+1)/2 \rceil$ ($3$ for $r=3,4$; $4$ for $r=5,6$). Maximal matching leaves an independent set of size $g - 2b \le t$, costing $\le (g+t)/2 \le 4t$ when $\rho = 7$. **Caveat:** line 63 emphasizes *"At $r=5$ this **exceeds $3t$**"*; for Erdős #719 at $r=5$, the required bound is $5t$, so $4t$ remains well inside $rt$. |
| Even $r \in \{4,6\}$ triple-grouping + Tutte–Berge parity bound (`11/3`, `149/30`) | **SOUND** | Removing $q=(g-s)/3$ triples sharing a face leaves residual graph $G$ with $\Delta(G) \le h = r+1$. Tutte–Berge gives $U$ such that $s - \nu(G) = \frac{1}{2}(s - \|U\| + \mathrm{odd}(G-U)) = \sum_i \lceil s_i/2 \rceil$, where components $C_i$ have $s_i \le (r+2)a_i$. Since $r+2$ is even, odd $s_i$ forces $s_i \le (r+2)a_i - 1$ (and $a_i \ge 1$), giving $6\lceil s_i/2\rceil - 2s_i \le (r+4)a_i$, summing to $\tau/t \le \rho/3 + (r+4)/6$ ($11/3$ for `(4,11)`, $149/30$ for `(6,12)`). |
| `r = 3` randomized proposal + Caro–Wei (`4 - 14/73`, `4 - 17/91`) | **SOUND** | Each row omission probability is $\le 1/2$ ($0$ or $1/3$ or $1/4$ in row case; $2/4 = 1/2$ in column case with $\le 2$ missed private neighbors hit by $\le 1$ shared face). Picking two packing neighbors per nonprivate $Q$ gives $\mathbb{E}[e] \le (g-t)/4$; Caro–Wei + Cauchy gives $\alpha \ge t^2/(t+2e) \ge 2t/(\rho+1)$, saving $\ge 2t/(\rho+1)$ faces and yielding $4 - 14/73$ and $4 - 17/91$. |
| First unresolved pure `3t` sizes `9` (`n=11`) and `8` (`n=12`) | **SOUND_WITH_CAVEAT** | Follows from `t <= 8` (`n=11`) and `t <= 7` (`n=12`), which are claimed via un-replayed C++ logs rather than `verify.py` (see Section 5). |

---

### 4. Clique-Degree Inequality & 6-Point Flag-Gram Certificates

| Claim | Verdict | Verification & Notes |
|---|---|---|
| Clique-degree inequality $b_n(a) t \ge a g - D_J$ | **SOUND** | Deleting $S = N_J[v]$ for minimum-degree vertex $v$ ($\deg_J(v) = d$, row counts $p_1 \le \dots \le p_4 \le n-4$) drops $t$ by $\ge 1$, $g$ by $d+1$, and $D_J = 2e(J)$ by $\sum_{u \in S} \deg(u) + e_J(S, V \setminus S) \ge d(d+1) + [d(d-1) - \sum_i p_i(p_i-1) - 2\sum_{i<j}\min(p_i, p_j)]$. Positive $b_n(a)$ telescopes cleanly. Checked `cost(11,a) = {120,136,152,168,186}`, `cost(12,a) = {126,144,162,180,198}`, and tested 699 instances across $n=7..12$ in adv_check_q2.py (max ratio $= 1.0000 \le 1$). |
| Orbit partition of $2^{20}$ masks by 2,136 representatives (flags.py) | **SOUND** | Exhaustively verified in adv_check_q2.py: the 2,136 $S_6$-orbits in `types()` are pairwise disjoint and their union has size exactly $2^{20} = 1,048,576$. $S_6$-invariance of all evaluated quantities confirmed on 50 random permutations. |
| Unbiased 6-point expectations for $m, m(m-1), g, D_J$ (exact.py) | **SOUND** | Scaling factors $\binom{n}{3}/20$, $2\binom{n}{6}/\binom{n-6+d}{d}$, $\binom{n}{4}/15$, and $\binom{n}{3}(n-3)(n-4)/120 = \binom{n}{6}/(n-5)$ verified algebraically and by exact brute-force summation over all $\binom{n}{6}$ subsets across $n=6,7,8$. |
| SOS Gram Term 1 (`sq`) & Term 3 (`tail`) nonnegativity ($\mathbb{E}[Z] \ge 0$) | **SOUND** | Verified algebraically and by exact $\binom{n}{6}$ summation on $n=6,7,8$ using all 4 proof JSON matrices: $\mathbb{E}[\text{sq}] = \sum_{k,R} \frac{\binom{n-k}{6-k}}{\binom{n}{6}} \frac{s(s-1)}{N} \|\sum_{x \notin R} R_{\cdot, u_x}\|_2^2 \ge 0$, and $\mathbb{E}[\text{tail}/12] = \sum_{|R|=2} \frac{\binom{n-2}{4}}{\binom{n}{6}} \|\sum_{e \subseteq [n]\setminus R} R_{\cdot, r(e)}\|_2^2 \ge 0$ (`ew[l] = 12*comb(n-2,l)//comb(4,l)` divides exactly for $l \in \{2,3,4\}$). |
| **SOS Term 2 (`proof['int']`) in exact.py vs. claim_719_quad.md** | **SOUND_WITH_CAVEAT** | **Discrepancy found between prose and code:** claim_719_quad.md claims Term 2 estimates $12(d-i)(d-i-1) = 12(d^2 - (2i+1)d + i(i+1))$. However, exact.py (and cert.py) uses `- 2*i*(n-k)*R`, whose true conditional expectation is $12((d-i)^2 + i)$ (confirmed across 120 explicit tests on $n=6,7,8$). Because $i \ge 0$, $12((d-i)^2 + i) \ge 0$ always holds, **and** in all four stored proofs (`proof11_38.json`, `proof11_41.json`, `proof12_50.json`, `proof12_59.json`), `proof['int']` is identically `[0, ..., 0]`. Thus the proof certificates remain 100% sound. |
| Edge-deletion padding (`m -> m_0`), rational `exact.py` bounds & quadratic excess `arithmetic()` | **SOUND** | Even if edge deletion drops $t'$ below $t$ (including into $t' \le 6$), the certificate for $m_0 = c - 1 - 3t$ proves $t \ge t' \ge \text{rhs}(m_0) > t$, a contradiction. Running exact.py reproduces all 11 rounded-down values in the table (`7.0328, 8.1027, 9.1383, 10.0525` at $n=11$; `7.0110, 8.2012, 9.2999, 10.4358, 11.6527, 12.7975, 13.8701` at $n=12$). Pair-excess arithmetic in verify.py closes $t \in [11,21]$ ($n=11$) and $t \in [14,28]$ ($n=12$); larger $t$ already have $3t \ge c$. |

---

### 5. Small Packing Replay, Un-replayed C++ Search, Covers, Standalone Verifier & Bundle

| Claim | Verdict | Verification & Notes |
|---|---|---|
| replay.py (`n=12, t <= 6`, counts `1, 3, 15, 112, 1477, 32660`) | **SOUND** | Canonicalizer (`orders(groups)` + sorted incidence columns) and deletion-minimality (`min(keys) == keys[-1]`) audited and checked against brute-force enumeration on $n=7,8$ ($t \le 4$) and $n=12$ ($t=3$, count 15), plus permutation invariance on $t \le 4$. Superset peeling (`len(u)==1` and `len(u)==2` with `near[b]&s`), pair exclusion `bad`, and exact `cover()` pruning (`len(s)>1 or len(sizes[0])==1`) are all sound. Full verify.py passed in 40.7s. |
| Un-replayed C++ pure search (pack.py, core.cpp, extend.cpp) for `(3,12)` `t=7` (`935,903`) and `(3,11)` `t=8` (`6,966,161`) | **SOUND_WITH_CAVEAT** | Line-by-line code audit confirms soundness of `core.cpp` (including `~bad[i]` inside `peel`, `violation()` exchange branching, `greedy`, `cover`) and `extend.cpp` (base-8 `key(b)` has max vertex degree $\le 8 < 10$ and 4 vertices/block, so no carry or `int` overflow; `used < 1<<11` correctly filters to 11 vertices). **Caveat:** un-replayed here because `pack.py` imports missing `links`, `core.cpp`/`extend.cpp` require GNU libstdc++ extensions (`_Find_first`, `<bits/stdc++.h>`) and intermediate `p12_*.txt` files, and only logs pack.txt and pure.txt are bundled. These $t=7,8$ cases are not required for the primal `min Delta = 0` theorem. |
| Full-cover table entries & `min Delta = 0` independence from lower bounds | **SOUND_WITH_CAVEAT** | Upper cover witnesses (`63, 84, 84, 100, 176, 132`) are all independently verified in `verify.py` and `adv_check_q2.py` (cover3_11.json, cyclic `(3,12)` construction, t84.txt, t100.txt, t176b.txt, Witt $S(5,6,12)$). Consequently `Delta >= 0` and `min Delta = 0` across all 6 table rows hold **without** any external covering lower bound. **Caveat:** exact table equality `C(11,8,7)=63` and `C(12,9,8)=84` relies on unbundled `links.py` (logs in c311.txt, c312.txt), and `(4,11), (5,11), (5,12)` lower bounds rely on cited `[ARS90]` (explicitly disclosed in claim_719_quad.md). |
| verify_general_719.py, 719_definitions.lean, and bundle completeness | **SOUND_WITH_CAVEAT** | `verify_general_719.py --self-test` (75 trials) and 18/18 cli.json / `code/witnesses/*.json` checks passed (`H3_12_12.json` gives `slack = 28`). Note `ex_r_n` is a user-supplied input rather than computed. `719_definitions.lean` provides only pre-solution specifications and 6 unit tests (no Lean proof of the results in `claim_719_quad.md`, as noted at line 146). Bundle lacks `checks.txt`, `cleanup.txt`, and solver-regeneration inputs (`links.py`, `orbits.py`, `mat.npz`, `extra11.npy`, `extra12.npy`), though `verify.py` and `exact.py` run cleanly standalone. |

---

## Executed Verification Commands

1. `cd scratch && python3 -B verify_general_719.py --self-test` — passed (`75` brute-force trials).
2. `cd scratch && python3 -B verify_general_719.py --check code/witnesses/H3_12_12.json` — passed (`slack: 28`, `nu_H: 12`, `violates_erdos_719: false`).
3. `cd scratch && python3 -B exact.py` — passed (`5.62s`), reproduced all 11 rounded lower bounds for $n=11, 12$.
4. `cd scratch && python3 -B verify.py` — passed (`40.70s`), all assertions including `1, 3, 15, 112, 1477, 32660` replay, 1,053 boundary families, 1,088 small graphs, 239 pure samples, 78 primal samples, and large-packing arithmetic.
5. `cd scratch && python3 -B scratch/adv_check_q2.py` — passed (`31s`), all 9 adversarial test suites completed with 0 failures.
