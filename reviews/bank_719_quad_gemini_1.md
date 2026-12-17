# Independent Adversarial Mathematical Review Report (`rev-gemini-719q`)

- **Target bundle:** `/tmp/bank_review_719q_a/` (`claim_719_quad.md`, `719_definitions.lean`, `verify_general_719.py`, `code/*`)
- **Independent verification script:** [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py) (exited `0`, all assertions passed)
- **Bundled stdlib replay:** `(cd /tmp/bank_review_719q_a/code && python3 -B verify.py)` (exited `0` in `40s`)

---

## Executive Summary & Component Verdicts

| Component | Overall Verdict | Key Findings |
|---|---|---|
| **1. Quadratic Pure Cone (`8(n-1) <= (r+1)(r-2)`, `r >= 5`) & Finite Pure Ratios** | **`SOUND`** | Every probabilistic, combinatorial, and algebraic step—including Light/Heavy cases, the 3-for-2 exchange (`A', B', Q`), `n <= 3r` (`r >= 25`), `n <= r log r` (`r >= 28`), explicit codes (`35, 51, 66, 66, 132, 80`), even-$r$ Tutte–Berge, $r=5$ sharpness (`4`), and $r=3$ random-independent-set savings—is airtight. |
| **2. König Boundary Audit, Small-Packing Replay (`t <= 6`), & Un-replayed Searches / Covering Lower Bounds** | **`SOUND_WITH_CAVEAT`** | All boundary cases ($n \le r+2$, pure $(r=2, n=5)$) and the full `t <= 6` stdlib replay (`1, 3, 15, 112, 1477, 32660`) are completely sound and independently cross-checked. Caveats apply only to claims **not** needed for primal slack $\min \Delta = 0$: `t = 7` (`935,903`) & `t = 8` (`6,966,161`) pure C++ runs (`core.cpp`/`extend.cpp` audit clean, but un-replayed and missing `p12_7.txt`/`links.py`), and exact table covering lower bounds (`c311.txt` SAT un-replayed; `[ARS90]` external citations for `(4,11), (5,11), (5,12)`). |
| **3. Clique-Degree Bound, 6-Point Flag-Gram Certificates, Large-Packing Arithmetic, & Verifier/Bundle** | **`SOUND_WITH_CAVEAT`** | Inequality (1) `b_n(a) t >= a g - D_J`, all 4 exact rational Flag-Gram proofs (`2,136` orbits), large-packing convexity arithmetic, and `min Delta = 0` across all 6 table cases are **100% mathematically sound** and depend only on verified upper-cover witnesses (no covering lower bounds). **Concrete benign code-vs-prose bug found:** `exact.py:73` and `cert.py:35` estimate `12((d-i)^2 + i)` instead of `12(d-i)(d-i-1)` as stated in `claim_719_quad.md:117` (benign: all `proof['int'] == [0, ..., 0]` and `(d-i)^2 + i >= 0` universally). Minor bundle completeness caveats noted (missing `checks.txt`, `cleanup.txt`, `links.py`, `orbits.py`). |

**Bottom line on main theorems:**
- **Pure Quadratic Cone** ($\tau \le rt$ for $r \ge 5$, $8(n-1) \le (r+1)(r-2)$, hence $n \le 3r$ for $r \ge 25$ and $n \le r \ln r$ for $r \ge 28$): **`SOUND`**.
- **Exact Primal Slack $\min \Delta = 0$ (Erdős #719) for $(3,11), (3,12), (4,11), (5,11), (5,12), (6,12)$:** **`SOUND`** (unconditional, stdlib-replayed, and genuinely independent of all covering lower bounds).

---

## Component 1: Quadratic Pure Cone & Finite Pure Ratios

**Overall Verdict: `SOUND`**

### Claim 1.1 — Private-Neighbor Rook-Graph Structure ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L44))
- **Verdict:** `SOUND`
- **Audit:** Fix a maximum packing $P \subseteq \mathcal Q$. Any neighbor $Q$ of $A \in P$ has $|Q \cap A| = h - 1 = r$, so is uniquely $Q = A - a + x$ ($a \in A$, $x \in [n] \setminus A$). Two distinct neighbors $A - a_1 + x_1$ and $A - a_2 + x_2$ intersect in $(h - 2 + \mathbf{1}_{a_1=a_2}) + \mathbf{1}_{x_1=x_2}$ points, so they are adjacent in $J$ iff $a_1 = a_2$ (same row) or $x_1 = x_2$ (same column). Two nonadjacent private neighbors of $A$ could replace $A$ in $P$, contradicting $|P| = t$. Every clique in $K_h \square K_{n-h}$ lies in a single row or a single column. Verified directly across 90 random/adversarial families in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 1.2 — Randomized Light/Heavy Face-Omission Scheme ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L46-L49))
- **Verdict:** `SOUND`
- **Audit:** Assume $h = r + 1 \ge 6$. Because $P$ is a packing, the face sets $\binom{A}{r}$ ($A \in P$) are pairwise disjoint, so independent per-$A$ choices act on disjoint faces.
  - **Step 1 (Light $A$):**
    - No private neighbors: omit 2 uniform rows out of $h$; omission prob $2/h < 2/(h-3)$.
    - Row-only private neighbors (row $a_0$): keep $a_0$, omit 2 uniform rows from the remaining $h - 1 \ge 5$; omission prob $0$ (row $a_0$) or $2/(h-1) < 2/(h-3)$. All private neighbors stay covered.
    - Column private neighbors numbering $p \in \{2, 3\}$: keep their $p$ rows, omit 2 uniform rows from the remaining $h - p \ge h - 3 \ge 3 \ge 2$ rows; omission prob $0$ or $2/(h-p) \le 2/(h-3)$. All private neighbors stay covered.
    - In all light subcases, $A$ keeps $h - 2 \ge 4$ faces (stays covered) and saves exactly $2$ faces.
  - **Step 2 (Heavy $A$, $\ge 4$ private neighbors in column $x_A$):**
    - Omit 4 uniform rows out of $h \ge 6$ (leaving $h - 4 \ge 2$ faces covering $A$); row omission prob is $4/h$.
    - Cover **all** members of $\mathcal Q$ in column $x_A$ on those 4 omitted rows (private or nonprivate), say $S \subseteq \{(A \cup \{x_A\}) \setminus \{a_i\} : i = 1,\dots,4\}$. Any two deletions of the $(h+1)$-set $A \cup \{x_A\}$ share an $r$-face, so pairing + at most one singleton covers $S$ using $\lceil |S|/2 \rceil \le 2$ faces. All column-$x_A$ members on the remaining $h - 4$ rows stay covered by kept faces of $A$. Thus **every** member of $\mathcal Q$ in column $x_A$ (in particular every private neighbor of $A$) is covered with probability $1$, with net saving $\ge 4 - 2 = 2$.
  - **Key comparison:** $2/(h-3) \le 4/h \iff 2h \le 4h - 12 \iff h \ge 6$ (exact equality $2/3 = 4/6$ at $h=6$; fails at $h=5$). Verified for $h \in [6, 4999]$ in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 1.3 — 3-for-2 Exchange Ruling Out Heavy–Heavy Degree-2 Survivors ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L51))
- **Verdict:** `SOUND`
- **Audit:** Suppose $Q \in \mathcal Q \setminus P$ is still uncovered and has exactly two packing neighbors $A, B \in P$, both heavy with special columns $x_A \notin A$ and $x_B \notin B$.
  1. Since Step 2 deterministically covers *all* members of $\mathcal Q$ in column $x_A$ of $A$ and in column $x_B$ of $B$, $Q$ lies outside both special columns.
  2. At $A$, writing $Q = A - a_Q + y_A$ with $y_A \ne x_A$, a private neighbor $A' = A - a' + x_A \in P_A$ satisfies $|A' \cap Q| = h - 2 + \mathbf{1}_{a' = a_Q}$. Hence at most one member of $P_A$ is adjacent to $Q$, leaving $|P_A^*| \ge |P_A| - 1 \ge 3$ private neighbors nonadjacent to $Q$. Symmetrically $|P_B^*| \ge 3$ at $B$, and $P_A^* \cap P_B^* = \varnothing$ by privacy.
  3. Pick any $A' \in P_A^*$. Could $A' \subseteq B \cup \{x_B\}$? If so, $|A' \cap B| = |A' \setminus \{x_B\}| \ge h - 1$. Since $A' \sim A$ and $B \not\sim A$, $A' \ne B$, so $|A' \cap B| = h - 1$, contradicting that $A'$ is private to $A$. Hence $I := A' \cap (B \cup \{x_B\})$ has $|I| \le h - 1$.
  4. Every $B' \in P_B^*$ is a single-point deletion $(B \cup \{x_B\}) \setminus \{b'\}$ with $b' \in B$. For $|A' \cap B'| = |I \setminus \{b'\}| = h - 1$, we must have $|I| = h - 1$ and $b' \notin I$. Since $|(B \cup \{x_B\}) \setminus I| = (h + 1) - (h - 1) = 2$, at most $2$ deletions of $B \cup \{x_B\}$ can be adjacent to $A'$. (This holds regardless of whether $x_A = x_B$, $x_A \in B$, or $x_B \in A$.)
  5. Since $|P_B^*| \ge 3 > 2$, some $B' \in P_B^*$ is nonadjacent to $A'$. Every vertex in $P \setminus \{A, B\}$ is nonadjacent to $A'$ (privacy), $B'$ (privacy), and $Q$ (since $N_J(Q) \cap P = \{A, B\}$), and $\{A', B', Q\}$ is an independent triple outside $P$. Thus $(P \setminus \{A, B\}) \cup \{A', B', Q\}$ is a packing of size $t + 1$, contradiction.
- **Empirical stress test:** Verified across 90 biased/random families ($r = 5, 6$) and **exhaustively over all 3,844 worst-case $|A \cap B| = h - 2 = 4$ configurations** at $(r=5, h=6, n=10)$ in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py) (`0` failures).

### Claim 1.4 — Survival Bound, Expectation Inequality, and `3r` / `r log r` Thresholds ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L53-L57))
- **Verdict:** `SOUND`
- **Audit:**
  - Any $Q \in \mathcal Q \setminus P$ with $k = 1$ packing neighbor is private (survival prob $0$).
  - For $k = 2$, at least one packing neighbor is light (Claim 1.3), so survival prob $\le \frac{2}{h-3} \cdot \frac{4}{h} = \frac{8}{h(h-3)}$ (using independence across $A \in P$ and $2/(h-3) \le 4/h$).
  - For $k \ge 3$, survival prob $\le (4/h)^k \le (4/h)^3 = 64/h^3 \le 8/(h(h-3)) \iff h^2 - 8h + 24 = (h - 4)^2 + 8 \ge 0$, which holds strictly for all real $h$.
  - Linearity of expectation + 1 face per survivor gives $\tau \le (h - 2)t + \frac{8(g - t)}{h(h - 3)}$.
  - Modular coloring $A \mapsto \sum_{v \in A} v \pmod n$ properly colors $J$ for all $n \ge 1$ (an exchange shifts the sum by $x - a \not\equiv 0 \pmod n$), giving $g \le nt$ unconditionally (and vacuously at $n = 0$).
  - Substituting $g \le nt$ yields $\tau \le (h-1)t = rt$ whenever $8(n - 1) \le h(h - 3) = (r + 1)(r - 2)$.
  - **$n \le 3r$:** $8(3r - 1) \le (r+1)(r-2) \iff r^2 - 25r + 6 \ge 0$, which fails at $r = 24$ ($-18 < 0$) and holds for all $r \ge 25$ ($6 \ge 0$, derivative $2r - 25 > 0$).
  - **$n \le r \ln r$:** Dividing $8(r \ln r - 1) \le r^2 - r - 2$ by $8r$ gives $\ln r \le (r - 1 + 6/r)/8$. Setting $f(r) = (r - 1 + 6/r)/8 - \ln r$, $f'(r) = (r^2 - 8r - 6)/(8r^2) > 0$ for all $r \ge 9$, $f(27) \approx -0.018 < 0$, and $f(28) \approx +0.070 > 0$. (Minor note: for integer $n \le 27 \ln 27 \approx 88.9876$, $n \le 88$ already satisfies $8(87) = 696 \le 700 = 28 \cdot 25$, so the real threshold is exact at $r \ge 28$ and conservative by 1 for integers.)
  - Beats the paired-color linear bound $n \le 2r$ strictly starting at $r = 18$.

### Claim 1.5 — Explicit Constant-Weight Packing Codes ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L61))
- **Verdict:** `SOUND`
- **Audit:** Averaging $|\pi(\mathcal C) \cap \mathcal Q| \le t$ over uniform $\pi \in S_n$ gives $g \le \rho t$ with $\rho = \binom{n}{h}/d$. Independently verified from raw bundle data ([codes.txt](file:///tmp/bank_review_719q_a/code/codes.txt), [weight5.txt](file:///tmp/bank_review_719q_a/code/weight5.txt), and Witt starters in [verify.py](file:///tmp/bank_review_719q_a/code/verify.py#L28-L31)) in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py):
  - $(3,11)$: $d = 35$, $\rho = 330/35 = 66/7$.
  - $(3,12)$: $d = 51$, $\rho = 495/51 = 165/17$.
  - $(4,11)$: $d = 66$ (Witt $S(4,5,11)$), $\rho = 462/66 = 7$.
  - $(5,11)$: $d = 66$ (complements of $S(4,5,11)$), $\rho = 462/66 = 7$.
  - $(5,12)$: $d = 132$ (Witt $S(5,6,12)$), $\rho = 924/132 = 7$.
  - $(6,12)$: $d = 80$ (complements of 80 weight-5 words), $\rho = 792/80 = 99/10$.

### Claim 1.6 — $t = 1$ Lower Bounds & Sharp $\max \tau/t = 4$ at $r = 5$ ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L63))
- **Verdict:** `SOUND`
- **Audit:** $\mathcal Q = \binom{[h+1]}{h}$ has $t = 1$, each $r$-face hits at most 2 members, so $\tau = \lceil (h+1)/2 \rceil$ ($3, 3, 4, 4$ for $r = 3, 4, 5, 6$), realized in $H$ by an isolated $K_{h+1}^r$. Maximal matching in $J$ leaves $\le t$ unmatched vertices, giving $\tau \le (g + t)/2 \le (\rho + 1)t/2 = 4t$ at $\rho = 7$, establishing exactness $\max_{t>0} \tau/t = 4 < 5 = r$ at both $(5,11)$ and $(5,12)$.

### Claim 1.7 — Even-$r$ ($r = 4, 6$) Tutte–Berge Bound $\tau/t \le \rho/3 + (r+4)/6$ ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L64))
- **Verdict:** `SOUND`
- **Audit:** Greedily removing 3-sets sharing an $r$-face costs $(g - s)/3$ and leaves a residual family of size $s$ where every $r$-face has degree $\le 2$, so residual graph $G'$ has $\Delta(G') \le h = r + 1$. By Tutte–Berge, for a minimizing deletion set $U$ with components of sizes $s_i$ ($\sum s_i = s - |U|$) and independence numbers $a_i \ge 1$ ($\sum a_i \le t$),
  $$s - \nu(G') = \frac{s - |U| + \mathrm{odd}(G' - U)}{2} = \sum_i \lceil s_i/2 \rceil.$$
  Greedy coloring gives $s_i \le (r+2)a_i$. Since $r$ is even, $(r+2)a_i$ is even, forcing $s_i \le (r+2)a_i - 1$ for odd $s_i$. Thus for even $s_i$, $6\lceil s_i/2\rceil - 2s_i = s_i \le (r+2)a_i < (r+4)a_i$; for odd $s_i$, $6\lceil s_i/2\rceil - 2s_i = s_i + 3 \le (r+2)a_i + 2 \le (r+4)a_i$ (as $a_i \ge 1$). Since $-2s \le -2\sum s_i$, we obtain $6(s - \nu(G')) - 2s \le (r+4)t$, so $\tau \le (g-s)/3 + s/3 + (r+4)t/6 \le (\rho/3 + (r+4)/6)t$. Yields exact table bounds $11/3 < 4$ at $(4,11)$ and $149/30 < 6$ at $(6,12)$.

### Claim 1.8 — $r = 3$ Random-Independent-Set Savings ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L65))
- **Verdict:** `SOUND` *(note: final sentence on first unresolved packing sizes `9` and `8` depends on un-replayed C++ runs; see Claim 2.4)*
- **Audit:** At $r = 3$ ($h = 4$), each $A \in P$ proposes omitting 1 nonprivate row (row case: prob $0, 1/3, 1/4 \le 1/2$) or 2 uniform rows + at most 1 pairing face for missed private neighbors (column case: prob $2/4 = 1/2$), saving $\ge 1$ face if executed while covering $A$ and its private neighbors. For each nonprivate $Q$, picking two packing neighbors $A_Q, B_Q$ adds an edge $\{A_Q, B_Q\}$ on $P$ with prob $\le (1/2)^2 = 1/4$, so $\mathbb E[e] \le (g-t)/4$. Executing proposals on an independent set $I$ of this conflict graph keeps every nonprivate $Q$ covered. Caro–Wei + Cauchy–Schwarz gives $|I| \ge t^2/(t + 2e) \ge 2t^2/(g + t) \ge 2t/(\rho + 1)$, yielding exact ratios $4 - 14/73$ at $(3,11)$ and $4 - 17/91$ at $(3,12)$. Stress-tested on 40 families in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

---

## Component 2: König Boundary Audit, Small-Packing Replay (`t <= 6`), & Un-replayed Searches / Covering Lower Bounds

**Overall Verdict: `SOUND_WITH_CAVEAT`**

### Claim 2.1 — Paired-Color König Proof & Boundary Cases $n \le r+2, t=0$ ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L30-L36), [L38-L40](file:///tmp/bank_review_719q_a/claim_719_quad.md#L38-L40))
- **Verdict:** `SOUND`
- **Audit:** For $r \ge 2$ and $r+1 \le n \le 2r$, modulo-$n$ label-sum coloring properly colors $J$ into $n \le 2r$ classes; padding to $2r$ classes and pairing yields $r$ bipartite graphs where König gives $s_i - b_i = \alpha_i \le t$, summing to $\tau \le rt$. All degenerate boundaries ($n < r$, $n = r$, $n = r+1$ with $C(n,1,0)=1$, $n = r+2$ with $t=1, \tau = \lceil s/2\rceil \le r$ and $C(n,2,1)=\lceil n/2\rceil$, $t=0$) check out with zero division/modulo-zero issues at $n = 0$. Replayed by [verify.py](file:///tmp/bank_review_719q_a/code/verify.py#L83-L106) over 1,053 boundary families and 1,088 order-4/5 graphs.

### Claim 2.2 — $(r=2, n=5)$ Pure $\tau \le 2t$ Proof ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L37))
- **Verdict:** `SOUND`
- **Audit:** For $t \ge 2$, the 4 internal edges of a $2+3$ partition leave $K_{2,3}$ (triangle-free), giving $\tau \le 4 \le 2t$. For $t = 1$ with $|\mathcal Q| \ge 2$, two distinct triangles share an edge $e = \{u, v\}$ and span a 4-set $U$; any third triangle meeting both in $\ge 2$ points either contains $e$ or lies in $\binom{U}{3}$. A triangle in $\binom{U}{3}$ omitting $e$ is edge-disjoint from $\{u, v, z\}$ ($z \notin U$), ruling out any vertex outside $U$, so either $e$ alone ($\tau = 1$) or two disjoint edges in $U$ ($\tau = 2$) hit $\mathcal Q$. Independently verified exhaustively over **all 1,023 nonempty arbitrary triangle families on 5 points** (max $\tau/t = 2$) in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 2.3 — Stdlib Small-Packing Replay `t <= 6` on 12 Points ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L73-L79), [replay.py](file:///tmp/bank_review_719q_a/code/replay.py))
- **Verdict:** `SOUND`
- **Audit:**
  - **Inductive reductions (line 75):** If $A \in \mathcal Q$ has an empty row or two rows each with a unique neighbor in $\mathcal Q$ that are adjacent, then 3 faces cover $N_J[A]$ while $\alpha(J(\mathcal Q \setminus N_J[A])) \le t - 1$, contradicting minimality. Both tests remain sound in a candidate superset $B \supseteq \mathcal Q$ because a zero row is already impossible, so `len(B & stars[f]) == 2` forces that unique candidate into $\mathcal Q$ whenever $A \in \mathcal Q$.
  - **Score-maximizing packing & branching (`replay.py:54-97`):** Replacing $Y \subseteq P$ by $X$ with $|X| = |Y|$ changes $2\sum_v \binom{d_v}{2}$ by $\sum_v k_v(2 d_v + k_v)$ because $\sum_v k_v = 4|X| - 4|Y| = 0$. Closing when $|B| \le 5t$ is sound since maximal matching in $J(\mathcal Q)$ gives $\tau(\mathcal Q) \le (|\mathcal Q| + t)/2 \le (5t+t)/2 = 3t$. `peel(B)` mutating `B` occurs strictly before creating new sets `B - {a}` and `B - bad[a]`. `cover(B, 3*t)` is an upper-bound verifier: returning `True` always witnesses a $\le 3t$ cover of $B \supseteq \mathcal Q$.
  - **Enumeration completeness & canonicalization (`replay.py:16-44`):**
    - Any $t$-block packing $R$ has a block $a^*$ minimizing its sorted vertex-degree tuple `key(b)`. Deleting $a^*$ leaves a $(t-1)$-block packing $P'$ isomorphic to some representative $P$ in `prev` using initial segment $\{0, \dots, m-1\}$; permuting unused vertices $\ge m$ maps $a^*$ to a block satisfying `(a >> m) & ((a >> m) + 1) == 0` while preserving minimality of `key`.
    - `rep(order)` computes the sorted 12 vertex-incidence column bitmasks of the $t \times 12$ incidence matrix; equality of `min(map(rep, orders(groups)))` guarantees a vertex bijection mapping $R_1$ onto $R_2$ (zero non-isomorphic collisions!).
  - **Independent cross-check:** [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py) built a completely independent brute-force enumerator (no min-degree-tuple deletion filter, full $S_t$ block canonicalization) and confirmed an **exact 1-to-1 bijection** of isomorphism classes at $t = 1, 2, 3, 4$ (`1, 3, 15, 112`), verified all `1,477` representatives at $t = 5$ are pairwise non-isomorphic, and re-ran `verify.py` completing all `32,660` types at $t = 6$ with exit `0`.

### Claim 2.4 — Un-replayed `t = 7` ($n=12$, `935,903`) and `t = 8` ($n=11$, `6,966,161`) C++ Pure Searches ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L81), [core.cpp](file:///tmp/bank_review_719q_a/code/core.cpp), [extend.cpp](file:///tmp/bank_review_719q_a/code/extend.cpp), [pack.py](file:///tmp/bank_review_719q_a/code/pack.py), [pure.txt](file:///tmp/bank_review_719q_a/code/pure.txt))
- **Verdict:** `SOUND_WITH_CAVEAT`
- **Audit:**
  - **Code audit (`core.cpp` & `extend.cpp`):** Found zero algorithmic bugs.
    - `core.cpp`: excluding `bad[i]` during `peel` (`line 101`) is sound when testing $i \in \mathcal Q$; `violation` (`lines 65-74`) only returns genuinely improving independent sets; sequential forced-out/forced-in branching (`lines 136-139`) runs only when `mx == 0` (no remaining `bad` edges into `a & ~fixed`); `greedy` and `cover` only close branches when witnessing a valid $\le 3t$ cover.
    - `extend.cpp`: consecutive-new-vertex bitwise filter (`lines 32-33`) exhaustively verified exact for all $m \in [4, 11]$ and all 4-sets on 11 points; invariant deletion key `(s, p)` has max vertex degree $d_i \le 8$ (max shift $3 \cdot 7 = 21$, $4 \cdot 2^{21} \ll 2^{31}$) and max pair degree $e_{ij} \le 4$ (no 32-bit overflow).
    - `pure.txt`: shard input counts sum exactly to `935,903` ($t=7, n=12$) and `6,966,161` ($t=8, n=11$) with `0` exact fallback calls.
  - **Caveat:** Neither `t = 7` nor `t = 8` is replayed by `verify.py`. Moreover, `pack.py` imports `from links import key` (`../agent_g_r2/covers.py` in `run.sh`), which is absent from the bundle, and `p12_7.txt` is not bundled. Thus the extra pure claims at $t=7$ ($n=12$) and $t=8$ ($n=11$) remain **un-replayed** (note: primal slack $\min \Delta = 0$ only uses `t <= 6`!).

### Claim 2.5 — Table Covering Numbers & Extremal Values ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L5-L16), [L130](file:///tmp/bank_review_719q_a/claim_719_quad.md#L130))
- **Verdict:** `SOUND_WITH_CAVEAT`
- **Audit:**
  - **Upper covers (`SOUND`):** All 6 explicit upper-cover witnesses—`(3,11): 63` ([cover3_11.json](file:///tmp/bank_review_719q_a/code/cover3_11.json)), `(3,12): 84` (cyclic 3-part), `(4,11): 84` ([t84.txt](file:///tmp/bank_review_719q_a/code/t84.txt)), `(5,11): 100` ([t100.txt](file:///tmp/bank_review_719q_a/code/t100.txt)), `(5,12): 176` ([t176b.txt](file:///tmp/bank_review_719q_a/code/t176b.txt)), `(6,12): 132` (Witt $S(5,6,12)$)—were independently verified in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py) to cover 100% of all $(n-r-1)$-sets.
  - **Independence of $\min \Delta = 0$ from covering lower bounds (`SOUND`):** Verified! For $r \ge 4$, pure $\tau \le rt$ directly gives $\Delta = m + rt - C \ge 0$. For $(3, 11)$ and $(3, 12)$, $C \le c$ ($c = 63, 84$) implies that any violation $m + 3t < C$ must satisfy $m \le c - 1 - 3t$, which is unconditionally refuted across all $t \ge 0$ without ever using $C \ge c$.
  - **Lower bounds in the table (`CAVEAT`):**
    - `(6, 12)` $C \ge 792/6 = 132$ is elementary and exact.
    - `(3, 11)` $C \ge 63$ relies on the un-replayed SAT log [c311.txt](file:///tmp/bank_review_719q_a/code/c311.txt) (whose generator `links.py`/`covers.py` is missing from the bundle), and `(3, 12)` $C \ge 12 \cdot 63 / 9 = 84$ depends on $C(11, 8, 7) \ge 63$.
    - `(4, 11): 84`, `(5, 11): 96`, and `(5, 12): 165` rely on the cited publication `[ARS90]` (explicitly disclosed on lines 16 & 130; [c411.txt](file:///tmp/bank_review_719q_a/code/c411.txt) only eliminated 7/98 links).

---

## Component 3: Clique-Degree Bound, 6-Point Flag-Gram Certificates, Large-Packing Arithmetic, & Verifier/Bundle

**Overall Verdict: `SOUND_WITH_CAVEAT`**

### Claim 3.1 — Clique-Degree Packing Inequality (1) `b_n(a) t >= a g - D_J` ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L83-L95))
- **Verdict:** `SOUND`
- **Audit:** Re-derived from first principles:
  - Delete a minimum-degree vertex $v$ of degree $d$ and its closed neighborhood $S = N_J[v]$ ($|S| = d + 1$); then $\Delta t \ge 1$ and $\Delta g = d + 1$.
  - Partitioning edges touching $S$ into internal edges $E(S)$ and boundary edges $E(S, V \setminus S)$ gives the exact identity $D_J - D_{J'} = \sum_{u \in S} \deg(u) + |E(S, V \setminus S)| = 2\sum_{u \in S} \deg(u) - 2|E(S)|$.
  - Minimum degree gives $\sum_{u \in S} \deg(u) \ge d(d+1)$.
  - Partitioning $N_J(v)$ by its 4 removed points (rows) gives sorted sizes $0 \le p_1 \le p_2 \le p_3 \le p_4 \le n - 4$ with $\sum p_i = d$. Within row $i$ there are $p_i(p_i - 1)$ ordered edges; between rows $i < j$, adjacency requires the same added column $x \in [n] \setminus v$, so there are at most $\min(p_i, p_j)$ undirected ($2\min(p_i, p_j)$ ordered) edges per row pair.
  - Note also $d(d - 1) - \sum p_i(p_i - 1) - 2\sum_{i<j} \min(p_i, p_j) = 2\sum_{i<j}(p_i p_j - \min(p_i, p_j)) \ge 0$ always.
  - Thus $D_J - D_{J'} \ge 2d^2 - \sum p_i(p_i - 1) - 2\sum_{i<j} \min(p_i, p_j)$. Since $(a - d)(d + 1) - d(d - 1) = a(d + 1) - 2d^2$, the drop in $ag - D_J$ is at most $b_n(a) > 0$. Telescoping over $s \le t$ steps proves $b_n(a) t \ge a g - D_J$.
  - Exact maxima $\{120, 136, 152, 168, 186\}$ ($n=11$) and $\{126, 144, 162, 180, 198\}$ ($n=12$) verified; stress-tested (both inequality (1) and the single-step peeling drop) on 106 random 3-graphs ($n = 6..10$) plus all 6 exported $r=3$ witnesses ($n = 11, 12$) with 0 violations in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 3.2 — 6-Point Orbit Partition & Unbiased Local Estimators ([flags.py](file:///tmp/bank_review_719q_a/code/flags.py), [exact.py](file:///tmp/bank_review_719q_a/code/exact.py#L56-L60), [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L106))
- **Verdict:** `SOUND`
- **Audit:**
  - Verified in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py) that `flags.types()` partitions all $2^{20} = 1,048,576$ labeled 3-graphs on 6 vertices into exactly `2,136` disjoint $S_6$-orbits, and every term evaluated in `exact.py` is $S_6$-invariant (so checking the minimum over orbit representatives without orbit-size weights is exact).
  - Unbiased multipliers $\binom{n}{6}/\binom{n-j}{6-j} = \binom{n}{j}/\binom{6}{j}$:
    - `m` ($j=3$): $\binom{n}{3}/20 \implies \mathbb E = m$.
    - `pairs` ($j = 6 - |u \cap v| \in \{4,5,6\}$, unordered $\times 2$): $2\binom{n}{6}/\binom{n-6+d}{d} \implies \mathbb E = m(m-1)$.
    - `g` ($j=4$, `(4, 0)` count): $\binom{n}{4}/15 \implies \mathbb E = g$.
    - `d` ($j=5$, ordered 0-tagged extensions of present triples `(3, 0)`): $\binom{n}{3}(n-3)(n-4)/120 = \binom{n}{5}/6 \implies \mathbb E = D_J$.
  - All four exact identities confirmed by brute-force averaging over all $\binom{n}{6}$ six-subsets on real $n = 7, 8$ graphs in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 3.3 — Root-Conditioned Nonnegative SOS Terms (`sq` and `tail`) ([exact.py](file:///tmp/bank_review_719q_a/code/exact.py#L21-L31), [L52-L76](file:///tmp/bank_review_719q_a/code/exact.py#L52-L76), [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L114-L116), [L118](file:///tmp/bank_review_719q_a/claim_719_quad.md#L118))
- **Verdict:** `SOUND`
- **Audit:**
  - **Term 1 (`sq`, $k \in \{2, 3, 4\}$, $s = 6 - k \ge 2$, $N = n - k$):** Canonical root type `(k, low)` depends only on $H[R_0]$, and each outside vertex tag (`flags.py:43`) depends only on $H[R_0 \cup \{x\}]$. Sampling $W \in \binom{[n]\setminus R_0}{s}$ uniformly without replacement yields
    $$\mathbb E_W\Big[\sum_{\substack{x,y\in W\\ x\ne y}}\big((N-1)A_{u(x),u(y)} + A_{u(x),u(x)}\big)\Big] = \frac{s(s-1)}{N}\Big\|\sum_{x\notin R_0} \mathbf v_{u(x)}\Big\|^2 \ge 0$$
    since $A = R^\top R \succeq 0$.
  - **Term 3 (`tail`, pair root $R_0 = \{a, c\}$, outside pairs $P_1, P_2 \in \binom{W}{2}$):** Tag $r = 3(B_{ija} + B_{ijc}) + B_{aci} + B_{acj} \in \{0,\dots,8\}$ is symmetric in $a \leftrightarrow c$ and $i \leftrightarrow j$, depending only on $H[R_0 \cup \{i, j\}]$. For $l = |P_1 \cup P_2| \in \{2, 3, 4\}$, $\binom{4}{l} \in \{6, 4, 1\}$ all divide $12$, so integer division `ew[l] = 12 * comb(n-2, l) // comb(4, l)` is exact, and $\Pr[P_1 \cup P_2 \subseteq W] \cdot \frac{\text{ew}[l]}{12} = \frac{\binom{4}{l}}{\binom{n-2}{l}} \cdot \frac{\binom{n-2}{l}}{\binom{4}{l}} = 1$. Hence
    $$\mathbb E_W\Big[\frac{1}{12}\sum_{P_1, P_2 \in \binom{W}{2}} \text{mat}_{r_1, r_2}\,\text{ew}[|P_1 \cup P_2|]\Big] = \Big\|\sum_{P_1 \in \binom{[n]\setminus R_0}{2}} \mathbf v_{r(R_0, P_1)}\Big\|^2 \ge 0.$$
  - Both exact expectation identities (with random integer PSD matrices) were verified to **exact rational equality** by brute-force $\binom{n}{6}$-averaging on $n = 7, 8$ graphs in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).

### Claim 3.4 — Pair-Root Integrality Term `proof['int']` ([exact.py](file:///tmp/bank_review_719q_a/code/exact.py#L69-L74), [cert.py](file:///tmp/bank_review_719q_a/code/cert.py#L34-L35) vs [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L117))
- **Verdict:** `SOUND_WITH_CAVEAT` (**Benign Code-vs-Prose Bug Identified**)
- **Audit:**
  - `claim_719_quad.md` line 117 claims that `exact.py` combines `second` ($\mathbb E = 12 d^2 / N$) and `R` ($\mathbb E = 12 d / N$) to estimate $12(d - i)(d - i - 1) = 12(d^2 - (2i + 1)d + i(i + 1))$.
  - **Actual discrepancy:** Both [exact.py](file:///tmp/bank_review_719q_a/code/exact.py#L73) (`(n-k)*second - 2*i*(n-k)*R + 12*i*(i+1)`) and [cert.py](file:///tmp/bank_review_719q_a/code/cert.py#L35) (`(n-k)*A[:,1,1] - 2*i*(n-k)*R[:,1] + i*(i+1)*R.sum(axis=1)`) use `-2*i` instead of `-(2*i+1)` (missing `-(n-k)*R`). Thus their exact conditional expectation is
    $$12\big(d^2 - 2id + i(i+1)\big) = 12\big((d - i)^2 + i\big),$$
    **not** $12(d - i)(d - i - 1)$. Confirmed explicitly on real $n = 7, 8$ graphs in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py).
  - **Why proof soundness is unaffected:**
    1. Because $12((d-i)^2 + i)$ is strictly implied by the `(2,0)` PSD constraint, the SDP assigned **identically zero weights** `proof['int'] == [0, ..., 0]` in all 4 proof files (`proof11_38.json`, `proof11_41.json`, `proof12_50.json`, `proof12_59.json`), so this term contributes literally `0`.
    2. Even with arbitrary nonnegative weights $w_i \ge 0$, $12((d - i)^2 + i) \ge 0$ holds for every integer $i \ge 0$ and every real $d$.
  - **Recommendation:** Either update `claim_719_quad.md` line 117 to document $12((d-i)^2 + i)$ (or drop the unused all-zero `int` block) or fix `-2*i` to `-(2*i+1)` in `cert.py`/`exact.py` when regenerating proofs.

### Claim 3.5 — Exact Rational Re-Verification of `proof11_*.json`, `proof12_*.json`, & Padding ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L99-L112), [L120](file:///tmp/bank_review_719q_a/claim_719_quad.md#L120))
- **Verdict:** `SOUND`
- **Audit:** Padding missing triples from $m \le m_0 = c - 1 - 3t$ up to $m_0$ (valid since $m_0 \le 83 < \binom{n}{3}$) only deletes edges, so $\nu(H') \le \nu(H) = t$. Independently re-evaluated all 4 JSON proofs in exact `Fraction` arithmetic in [adv_check_q1.py](file:///tmp/bank_review_719q_a/adv_check_q1.py): all Gram factor arrays are integer with exact required dimensions (`2, 4, 4, 11, 20, 28, 20, 11, 9`), all `w >= 0` with `sum(w) > 0`, all 4 attain their global minimum at mask `0`, and the best floored 4-decimal bounds match lines 103–104 verbatim (`7.0328, 8.1027, 9.1383, 10.0525` at $n=11$; `7.0110, 8.2012, 9.2999, 10.4358, 11.6527, 12.7975, 13.8701` at $n=12$), strictly exceeding $t$ across $(11, 7..10)$ and $(12, 7..13)$.

### Claim 3.6 — Large-Packing Convexity Bound & Gap-Free $t$-Coverage ([claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L124-L129), [verify.py](file:///tmp/bank_review_719q_a/code/verify.py#L160-L168))
- **Verdict:** `SOUND`
- **Audit:** For every 4-set $Q$ with $j(Q) \in \{0,1,2,3,4\}$ missing triples, $2 \cdot \mathbf 1_{j(Q)=0} \ge 2 - 2j(Q) + \binom{j(Q)}{2}$ holds identically (equality at $j=0,1,4$; strict at $j=2,3$). Every unordered pair of distinct missing triples inside a 4-set shares a unique pair $p$ and spans a unique 4-set, giving $\sum_Q \binom{j(Q)}{2} = \sum_p \binom{d_p}{2}$ with $\sum_p d_p = 3m$. Discrete convexity yields $\sum_p \binom{d_p}{2} \ge P\binom{a}{2} + ab$ where $3m = Pa + b$, $P = \binom{n}{2}$, $0 \le b < P$. Combining `t = 0` (clique-free), `t in [1,6]` (`replay.py`), `t in [7,10]`/`[7,13]` (`exact.py`), `t in [11,20]`/`[14,27]` (`arithmetic()`), and `t >= 21`/`28` ($3t \ge c \ge C$) leaves **zero gaps** for both $(3,11)$ and $(3,12)$.

### Claim 3.7 — Standalone Verifier, Witnesses, Specification File, & Bundle Completeness ([verify_general_719.py](file:///tmp/bank_review_719q_a/verify_general_719.py), [719_definitions.lean](file:///tmp/bank_review_719q_a/719_definitions.lean), [cli.json](file:///tmp/bank_review_719q_a/code/cli.json), [instances.json](file:///tmp/bank_review_719q_a/code/instances.json))
- **Verdict:** `SOUND_WITH_CAVEAT`
- **Audit:**
  - `verify_general_719.py`: Tomita-style clique-partition upper bound in `maximum_packing`, primal/dual conflict isomorphism check, and dual packing cap `comb(n, k-2) // (k-1)` are all sound. All 18 `witnesses/H*.json` independently verified to match `cli.json` verbatim (`0` violations), and all 78 rows of `instances.json` match `verify.py` (with conservative lower-bound `ex_r_n` caveats at $r = 5$ accurately stated on line 134).
  - `719_definitions.lean`: Pure-Mathlib specification faithfully matches Erdős #719 with `0 sorry` and `0 native_decide`, containing definitions and specification unit tests only (no Lean formalization of Attempts 5–6; honestly stated on line 146).
  - **Bundle completeness caveats:** Several referenced/auxiliary files are missing from `/tmp/bank_review_719q_a/`:
    1. [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L120), [L141](file:///tmp/bank_review_719q_a/claim_719_quad.md#L141): `code/checks.txt` is missing (though `python3 -B verify.py` reproduces the full replay cleanly).
    2. [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L146): `code/cleanup.txt` is missing.
    3. [claim_719_quad.md](file:///tmp/bank_review_719q_a/claim_719_quad.md#L143): `SHA256SUMS_g_r3` is not in the bundle.
    4. Regeneration scripts [pack.py](file:///tmp/bank_review_719q_a/code/pack.py) (`from links import key`), [codes.py](file:///tmp/bank_review_719q_a/code/codes.py) (`import orbits`), and [run.sh](file:///tmp/bank_review_719q_a/code/run.sh) (`../agent_g_r2/covers.py`) cannot be re-executed standalone from this bundle without those external modules, and `p12_7.txt` is absent. (None of these affect the self-contained stdlib verifier `verify.py`.)
