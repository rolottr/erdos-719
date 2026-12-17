# Independent Adversarial Mathematical Review (`/tmp/bank_review_719r2_b/`)

**Reviewer:** `rev-gemini2-719b` (zero-history blind review)  
**Scope:** Strictly files inside `/tmp/bank_review_719r2_b/` (`claim_719_general.md`, `719_definitions.lean`, `verify_general_719.py`, and `code/`).  
**Independent Verification Scripts:** [adv_check_b.py](file:///tmp/bank_review_719r2_b/adv_check_b.py) (exit `0`, `ALL INDEPENDENT CHECKS COMPLETED SUCCESSFULLY`), [adv_check_extra.py](file:///tmp/bank_review_719r2_b/adv_check_extra.py), and [scratch_pure_check.cpp](file:///tmp/bank_review_719r2_b/scratch_pure_check.cpp).

---

## Executive Summary & Per-Component Overall Verdicts

| Component | Overall Verdict | Summary |
|---|---|---|
| **1. Primal–Complement Duality & Pure $\tau \le rt$ ($n \le 2r$)** | **SOUND_WITH_CAVEAT** | Mathematics of duality, downward monotonicity, Graham–Sloane + König pairing (including empty classes / $b=0$), and whole-graph Tutte–Berge ($\rho \le 2r$) are all **SOUND**. Minor boundary wording caveat at $n \le r+2$ ($k \le 2$, where $k-3 < 0$). |
| **2. Constant-Weight Codes & Even-$r$ Tutte–Berge Bonus** | **SOUND_WITH_CAVEAT** | All 7 explicit codes ($n=8,9,10,11,12,15$, including $d=36,66,132,507$) and the even-$r$ inequality $6\lceil s_i/2\rceil - 2s_i \le (r+4)\alpha_i$ are **SOUND** and independently verified. Caveat on prose sharpness wording at line 52 (`"first two constants are sharp"` vs star giving $3,3,4$ at $n=8,9,10$) and phrasing `"omitting some point"`. |
| **3. Grouped $L$-Face Packing, $40n \le 127r - 393$, $n \le 2r+1$, & Table ($r=3..16$)** | **SOUND** | All coefficients for $L=3..7$, stage-index telescoping (1), private-neighbor bound (2) with $\max(i-1,r+1)=r+1$ for $i < L \le r+2$, uniform $n \le 2r+1$ closure for $r \ge 3$, $r=3..16$ table, and `groups.json` are all **SOUND**. |
| **4. Small Packing Lemma, Exact Slack-0 Proofs, Witnesses & Code Audit** | **SOUND_WITH_CAVEAT** | All analytic arguments (Small Packing Lemma, quadratic absent-edge excess, `(4,10)`, `(3,9)`, `(3,10)`), all 6 `cover*.json`, all 24 `witnesses/*.json`, and source logic of `covers.py`, `shapes.py`, `pure.cpp`, `coupled.py` are **SOUND**. **Caveats:** (a) lower bounds $C(n,k,k-1) \ge c$ (needed for $\min \Delta = 0$) and `(3,10)` $t \in \{4,5\}$ closure (`pure.cpp`) are **not stdlib-replayable** in `verify.py` (and `p10_*.txt`, `coupled.txt`, `checks.json`, `SHA256SUMS_g_r2` are absent here; `pure.cpp` fails to build on macOS `libc++`); (b) `verify_general_719.py` trusts `ex_r_n`, accepts `r = 1` (`violates_erdos_719 = True` at `(3,1)`), exits `0` on violations, and lacks negative-input self-tests. |
| **5. `719_definitions.lean` Specification** | **SOUND_WITH_CAVEAT** | Pure-Mathlib definitions (`IsUniform`, `ContainsCompleteHypergraph`, `IsCompleteHypergraphDecomposition`, `cliqueExtremalNumber`, `erdos_719*_stmt`) and kernel unit tests are **SOUND**; as noted in line 169 of `claim_719_general.md`, no Lean formalization of the new bounds (`n <= 2r`, `n <= 2r+1`, `40n <= 127r - 393`) is included. |

---

## Detailed Claim-by-Claim Audit

### Component 1: Primal–Complement Duality & Pure $\tau \le rt$ ($n \le 2r$)

1. **Primal–complement correspondence (`claim_719_general.md` lines 11–18):** **SOUND_WITH_CAVEAT**
   - Let $h = r+1$, $k = n - r$ ($n \ge h$). For $e \in \binom{[n]}{r}$ and $Q \in \binom{[n]}{r+1}$, $e \subset Q \iff ([n]\setminus Q) \subset ([n]\setminus e)$, so $H$ is $K_{r+1}^r$-free iff $M = \{[n]\setminus e : e \notin H\}$ covers all $(k-1)$-subsets, giving $\mathrm{ex}_r(n; K_{r+1}^r) = \binom{n}{k} - C(n, k, k-1)$.
   - Any edge-disjoint decomposition of $H$ into $a$ copies of $K_{r+1}^r$ and $b$ copies of $K_r^r$ satisfies $(r+1)a + rb = e(H)$, so $a + b = e(H) - ra$; maximizing $a = t = \nu(H)$ yields minimum decomposition size $e(H) - rt$ and slack $\Delta = \mathrm{ex}_r - (e(H) - rt) = m + rt - C$. Taking $M$ plus a $k$-set cover of $G_M$ of size $\tau$ covers all $(k-1)$-sets, so $C \le m + \tau$. Thus $\tau \le rt \implies \Delta \ge 0$.
   - Downward monotonicity of $\tau \le rt$ in $n$ at fixed $r$ holds by embedding $[n'] \subset [n]$ (faces hitting $\mathcal Q \subseteq \binom{[n']}{r+1}$ need not contain vertices outside $[n']$).
   - **Caveat (small-$n$ boundary $n \le r+2$):**
     - For $n \le r$, $\mathcal Q = \emptyset$ ($\tau = 0 = rt$ trivially) and #719 holds trivially ($e(H) \le 1 = \mathrm{ex}_r$ at $n=r$; $H=\emptyset$ at $n < r$), though line 11 requires $n \ge h = r+1$ to define $k = n-r \ge 1$.
     - At $n = r+1$ ($k=1$), $G$ consists of $0$-sets ($\emptyset$), so "intersect in at most $k-3 = -2$ points" and "sharing $k-2 = -1$ points" only hold vacuously because there cannot be two distinct $0$-sets ($|\mathcal Q| \le 1$, $t \le 1$). At $n = r+2$ ($k=2$), $k-3 = -1$ means $t \le 1$, consistent with $k-2 = 0$ (any two distinct $1$-sets conflict, matching $|A \cap B| = r$ for distinct $(r+1)$-sets on $r+2$ vertices).

2. **Graham–Sloane + König bipartite-pair coloring proof for $n \le 2r$ ($r \ge 2$, lines 22–26):** **SOUND**
   - Coloring each $A \in \mathcal Q$ by $\sum_{x \in A} x \bmod n$ separates any two sets differing by one point ($a \ne b$ in $\{0,\dots,n-1\} \implies a \not\equiv b \pmod n$), giving $n$ independent sets and $g \le nt$.
   - For $n \le 2r$ (and $n \ge 1$, while $n = 0$ has $\mathcal Q = \emptyset$), padding with $2r - n$ empty color classes yields $r$ pairs of independent sets. On each pair $(C_{2j-1}, C_{2j})$ of total size $s$ with maximum matching size $b$:
     - Empty/edgeless edge cases ($s=0$, or one class empty so $b=0$): König's theorem ($\alpha = s - b$) holds for all finite bipartite graphs including empty/edgeless ones ($s - 0 = s \le t$ since the single class is independent, and $0 \le t$ when $s=0$).
     - Covering each of the $b$ matched edges by its unique shared $r$-face ($|A \cap B| = r$) and each of the $s - 2b$ unmatched vertices by one $r$-face costs $b + (s - 2b) = s - b = \alpha \le t$. Summing over the $r$ pairs gives $\tau \le rt$. Works identically for any proper $2r$-coloring.

3. **Code expectation density + maximal/maximum matching bounds (lines 28–33):** **SOUND**
   - For any binary code $D$ of weight $k-1$, size $d$, and minimum Hamming distance $\ge 4$ (meaning $|u \cap v| \le k-3$ for distinct $u,v \in D$), a uniformly random permutation $\pi \in S_n$ satisfies $\Pr[T \in \pi(D)] = d / \binom{n}{k-1} = 1/\rho$, and $G' \cap \pi(D)$ is independent for every subfamily $G' \subseteq G$. Linearity of expectation gives $|G'| \le \rho \cdot \alpha(G')$.
   - Maximal matching leaves an independent remainder of size $g - 2b \le t$, so $\tau \le g - b \le (g+t)/2 \le rt$ whenever $\rho \le 2r - 1$ (equality included).
   - Maximum matching + Tutte–Berge on the whole graph $\Gamma$: $b = |U| + \sum_i \lfloor s_i/2 \rfloor$ matches $2\nu(\Gamma) = g + |U| - \mathrm{occ}(\Gamma - U)$ since $\sum_i (s_i - 2\lfloor s_i/2\rfloor) = \mathrm{occ}(\Gamma - U)$. Thus $\tau \le g - b = \sum_i \lceil s_i/2 \rceil$. Because connected components of $\Gamma - U$ have no inter-component edges, $\sum_i \alpha_i \le t$; and because $\rho \le 2r$ is hereditary, $s_i \le 2r \alpha_i$, and since $2r\alpha_i$ is an even integer, $\lceil s_i/2 \rceil \le r\alpha_i$, yielding $\tau \le rt$.

---

### Component 2: Constant-Weight Codes & Even-$r$ Tutte–Berge Bonus

1. **Explicit constant-weight codes (`n = 8, 9, 10, 11, 12, 15`, lines 34–54):** **SOUND**
   - Independently verified from scratch in [adv_check_b.py](file:///tmp/bank_review_719r2_b/adv_check_b.py):
     - $n=11, w=5$ ($W$ from 6 cyclic starters mod 11): $|W| = 66$, exact $S(4,5,11)$ covering all $\binom{11}{4} = 330$ 4-sets once; pairwise intersections are strictly $\{1,2,3\}$ (no disjoint blocks!), $\rho = 462/66 = 7$.
     - $n=10, w=4$ ($A$, blocks of $W$ through 10 with 10 dropped): $|A| = 30$, exact $S(3,4,10)$, $\rho = 210/30 = 7$; complements give $w=6, d=30, \rho=7$.
     - $n=10, w=5$ ($W_{10}$, blocks of $W$ avoiding 10): $|W_{10}| = 36$, pairwise intersections $\le 3$ (distance $\ge 4$), $\rho = 252/36 = 7$.
     - $n=9, w=4$ ($A_9$, blocks of $A$ avoiding 9): $|A_9| = 18$, pairwise intersections $\le 2$ (distance $\ge 4$), $\rho = 126/18 = 7$; complements give $w=5, d=18, \rho=7$.
     - $n=8, w=4$ ($X_8$, xor-0 in $\mathbb{F}_2^3$): $|X_8| = 14$, exact $S(3,4,8)$, $\rho = 70/14 = 5$.
     - $n=12, w=6$ ($E = \{b \cup \{11\} : b \in W\} \cup \{[11]\setminus b : b \in W\}$): $|E| = 132$, exact $S(5,6,12)$ covering all $\binom{12}{5} = 792$ 5-sets once (pairwise intersections $\le 4$ directly verified, guaranteed because $W$ has no disjoint blocks), $\rho = 924/132 = 7$.
     - $n=15, w=7$ ($F_{15}$, 17 starters in `orbit15.txt` under $x \mapsto 3^j x + b \pmod{13}$ fixing 13, 14): $|F_{15}| = 507$, all $507 \times 7 = 3549$ 6-subsets distinct, distance $\ge 4$ directly verified (and complements $w=8, d=507$), $\rho = 6435/507 = 165/13$. *(Note: `verify.py` line 32 only asserts `len(F) >= 495`, which suffices for $\rho \le 13$, while the actual size is `507`.)*

2. **$C_5(G)$ bounds, sharpness, and star realization (line 52):** **SOUND_WITH_CAVEAT**
   - **Mathematical bounds:** $C_5(G) \le 3t$ at $n=8$ ($\rho=5=2\cdot 3-1$) and $C_5(G) \le 4t$ at $n=9$ ($\rho=7=2\cdot 4-1$) and $n=10$ ($\rho=7 \le 2\cdot 5-1$), and $\tau \le 4t \implies \Delta = m + 5t - C \ge t$ at $(5,10)$ are all **SOUND**.
   - **Caveat 1 ("and the first two constants are sharp"):** The star on a fixed triple gives $\lceil (n-3)/2 \rceil$ blocks with $t=1$, which equals **$3$ at $n=8$**, **$3$ at $n=9$**, and **$4$ at $n=10$**. Thus the star establishes sharpness for constant $3$ at $n=8$ and constant $4$ at $n=10$, NOT at $n=9$ (and a 2,000-trial random search for $t \le 2$ at $n=9, w=4$ found no family with $\tau > 6$). Saying "first two constants" when two constants ($3, 4$) appear across three values of $n$ ($8, 9, 10$) is ambiguous if read as referring to $n=8$ and $n=9$.
   - **Caveat 2 ("taking all five-sets omitting some point of the triple as $M$"):** Holds under the distributive reading $\{B \in \binom{[n]}{5} : \exists p \in S, p \notin B\}$ (every 5-set not containing the full triple $S$), whereas omitting a single fixed point $p \in S$ produces $\{T : p \in T\}$ instead.

3. **Even-$r$ Tutte–Berge residual parity inequality (lines 79–83):** **SOUND**
   - In the residual family $\mathcal Q_2$ after stage 3, every $r$-face has multiplicity $\le 2$, so max degree $\le r+1$ and every component $C_i$ of $\mathcal Q_2 - U$ satisfies $1 \le s_i \le (r+2)\alpha_i$ ($\alpha_i \ge 1$).
   - Check $6\lceil s_i/2\rceil - 2s_i \le (r+4)\alpha_i$ for even $r$:
     - Even $s_i$: LHS $= s_i \le (r+2)\alpha_i \le (r+4)\alpha_i$ (for all $\alpha_i \ge 0$).
     - Odd $s_i$: $s_i \ge 1 \implies \alpha_i \ge 1$; parity of $(r+2)\alpha_i$ (even since $r$ is even) forces $s_i \le (r+2)\alpha_i - 1$, so LHS $= s_i + 3 \le (r+2)\alpha_i + 2 \le (r+4)\alpha_i$ (equality at $s_i = r+1, \alpha_i = 1$).
     - Exhaustively verified in [adv_check_b.py](file:///tmp/bank_review_719r2_b/adv_check_b.py) for even $r \in [2..58]$, $\alpha \in [0..59]$, all $s \in [0..(r+2)\alpha]$, plus confirmed failure for odd $r$ at $s_i = r+2, \alpha_i = 1$.
   - Summing over components gives final-stage cost $\sum_i \lceil s_i/2\rceil \le \frac{g_2 - |U|}{3} + \frac{r+4}{6} t \le \frac{g_2}{3} + \frac{r+4}{6} t$, saving $\frac{r+5}{6}t - \frac{r+4}{6}t = t/6$ in (1) after (2), raising the $\rho$ threshold by $L/6$.

---

### Component 3: Grouped $L$-Face Packing, Linear Cone, Uniform $n \le 2r+1$, & Table

1. **Grouped $L$-face packing ($3 \le L \le r+2$) and private-neighbor inequality (1)–(2) (lines 58–67):** **SOUND**
   - Stage $i$ ($i = L, L-1, \dots, 2$) starts with $g_i$ members (left after stage $i+1$) and removes $i$ members per face until $g_{i-1}$ remain, costing $(g_i - g_{i-1})/i$, plus $g_1 \le t$ singles at the end. Telescoping gives $\frac{g}{L} + \sum_{i=1}^{L-1} \frac{g_i}{i(i+1)}$ identically.
   - In the residual family $\mathcal Q_i$ ($2 \le i < L$), every $r$-face has multiplicity $\le i$, so every $A \in \mathcal Q_i$ has degree $\le (r+1)(i-1)$.
   - For a maximum independent set $P$ of $\mathcal Q_i$ ($|P| \le t$), private neighbors of $A \in P$ form a clique (otherwise two nonadjacent private neighbors replace $A$). Neighbors $A - a_1 + x_1$ and $A - a_2 + x_2$ are adjacent iff $a_1 = a_2$ or $x_1 = x_2$, so a clique lies either in a single row (same removed point: $\le i-1$ members) or single column (same added point: $\le r+1$ members). Since $i \le L-1 \le r+1$, $i-1 \le r < r+1$, so $\max(i-1, r+1) = r+1$ holds cleanly.
   - Incidence counting $2(g_i - |P|) = 2\sum_{A\in P} p_A + 2q_i \le \sum_{A\in P} p_A + e(P, \mathcal Q_i \setminus P) \le [(r+1) + (r+1)(i-1)]|P|$ gives $g_i \le (1 + \frac{i(r+1)}{2})t$.

2. **Threshold table $L=3..7$, $40n \le 127r - 393$ ($r \ge 5$), $n \le 2r+1$ ($r \ge 3$), and $r=3..16$ table (lines 69–91):** **SOUND**
   - Exact fractional thresholds for $L=3..7$ verified identically in [adv_check_b.py](file:///tmp/bank_review_719r2_b/adv_check_b.py): $(5r-5)/2$, $(17r-25)/6$, $(73r-143)/24$, $(63r-157)/20$, $(127r-393)/40$.
   - $L = 7$ requires $7 \le r+2 \iff r \ge 5$, matching line 5 (`40n <= 127r - 393` for $r \ge 5$; at $r=5$, gives $n \le 6$, already covered by $n \le 2r$).
   - $n \le 2r + 1$ for all $r \ge 3$: $r=3$ covered to $n=8$ ($X_8$); $r=4$ to $n=9$ ($A_9$); $r=5$ to $n=12$ ($E$); $r=6$ to $n=15$ ($L=3$ even-$r$ gives $\rho \le 13 \ge 165/13$ for $F_{15}$, and $\rho = n$ covers $n \le 13$ directly); $r \ge 7$ covered by $L=3$ with Graham–Sloane ($\rho = n \le (5r-5)/2 \ge 2r+1$).
   - Every entry in the `r = 3..16` table (`8, 9, 12, 15, 15, 19, 21, 25, 31, 43`) verified exact (and optimal over all $3 \le L \le r+2$ with even-$r$ bonus for $r \ge 7$).
   - `groups.json` verified for all 7 cases (`23, 42, 42, 70, 70, 84, 264`), each a valid disjoint collection of $\lfloor \binom{n}{k-1}/3 \rfloor$ triples of $(k-1)$-sets inside single $k$-blocks.

---

### Component 4: Small Packing Lemma, Exact Slack-0 Proofs, Witnesses & Code Audit

1. **Small packing lemma ($r \ge 3, t \le 3$, lines 106–110):** **SOUND**
   - $t = 0$ is empty ($\tau = 0$). For $1 \le |P| = t \le 3$, assigning pairs of $P$ (none at $t=1$, 1 pair at $t=2$, directed triangle at $t=3$) gives each $A \in P$ at most 1 pair $\{A, B\}$.
   - Any common neighbor $C$ of $A, B \in P$ forces $|A \cap B| = h-2$ and $A \cap B \subseteq C$, so $C = (A \setminus \{a\}) \cup \{b\}$ ($a \in A \setminus B, b \in B \setminus A$). Taking the two faces $\{A \setminus \{a\} : a \in A \setminus B\}$ at $A$ (or any two distinct faces of $A$ if $A$ has no assigned pair with a common neighbor) hits $A$ and all nonprivate neighbors.
   - For private neighbors of $A$: if removed point is fixed, add $\le 1$ face ($\le 3 \le r$); if added point is fixed, the 2 already-chosen faces $A \setminus \{a_1\}, A \setminus \{a_2\}$ already hit 2 of the $h$ choices of $a \in A$, leaving $\le h-2$ private neighbors, any two of which share the $r$-face $(A \setminus \{b_1, b_2\}) \cup \{x\}$, costing at most $2 + \lceil(h-2)/2\rceil = 2 + \lfloor r/2 \rfloor \le r$ per member for all $r \ge 3$ (sharp at $r=3, 4$).

2. **Quadratic absent-edge excess & `(4,10), (3,9), (3,10)` slack-0 proofs (lines 112–125):** **SOUND**
   - $\max(0, j-1) \ge \frac{2}{r+1}\binom{j}{2}$ holds for all $0 \le j \le r+1$ (equality at $j=0, 1, r+1$). For $r=3$, $\sum_p \binom{d_p}{2} \ge \sum_p (d_p - 1) = 3m - \binom{n}{2}$.
   - At $(4,10)$ ($C \le 50$): $m + 4t \le 49 \implies g \ge 252 - 6m \ge 24t - 42 > 7t$ for $t \ge 3$, leaving $t \le 2$ (Small Packing Lemma).
   - At $(3,9)$ ($C \le 30$): $m + 3t \le 29 \implies g \ge (27t - 45)/2 > 7t$ for $t \ge 4$, leaving $t \le 3$ (Small Packing Lemma).
   - At $(3,10)$ ($C \le 45$): $m + 3t \le 44 \implies g \ge (33t - 109)/2 > 7t$ for $t \ge 6$, leaving $t \le 3$ (Small Packing Lemma) and $t \in \{4,5\}$ (`shapes.py` + `pure.cpp`).

3. **Covers, witnesses, and source audits (`covers.py`, `shapes.py`, `pure.cpp`, `coupled.py`, `anneal.cpp`, `verify.py`):** **SOUND_WITH_CAVEAT**
   - **Verified directly by [adv_check_b.py](file:///tmp/bank_review_719r2_b/adv_check_b.py):**
     - All 6 `cover*.json` are valid covers of sizes `20, 30, 30, 51, 45, 50`.
     - All 24 witness files (`opt`, `milp`, `sat`, `sa` across the 6 cases) are valid, `opt`/`milp` attain $\Delta = 0$, `sat` attains $t=1, m < c, \Delta > 0$, and `sa` matches `(19,1,2)`, `(29,1,2)`, `(29,1,3)`, `(50,1,4)`, `(44,1,2)`, `(49,1,3)` in lines 99–104.
     - `verify.py` passes all 75 brute-force trials and 31 checks cleanly.
   - **Algorithm audits & independent verification of `shapes.py` / `pure.cpp`:**
     - `shapes.py` correctly generates all isomorphism classes of 4-set packings on 10 vertices; independent backtracking isomorphism enumeration in `adv_check_b.py` confirmed exact counts `[1, 3, 13, 73, 575]` for $t=1..5$.
     - `pure.cpp` algorithm audited line-by-line (lexicographic $(|P|, \text{score}(P))$ optimality, singleton/pair pruning `bad[]`, `violation()` search, `dfs` partition, `greedy` cover upper bound, `sizeB(a)+t <= 2*budget` maximal-matching bound) and found **sound**.
     - `covers.py` audited line-by-line (including the `(10,5,50)` constraints $11 \le d(a,b) \le 12$ and $4 \le d(T) \le 6$, mathematically valid given $C(9,4,3)=25$ and $C(8,3,2)=11$ from `links(9,4,25)` in `cover5_10.txt`).
     - `coupled.py` audited: `comb(n,r-1)*comb(a,2)+a*b == (pairs-b)*comb(a,2)+b*comb(a+1,2)` holds identically; level floors match `verify.py`.
   - **Unreplayable Lower Bounds & Build/Packaging Caveats:**
     1. **Non-replayability of lower bounds $C(n,k,k-1) \ge c$:** Neither `verify.py` nor `verify_general_719.py` verifies that $C(n,k,k-1) \ge c$. Without `C >= c`, $\min \Delta = 0$ (and $\min \Delta \ge 0$ in `(3,9)`, `(4,10)`, `(3,10)` if one only had an unverified $c$) cannot be certified by stdlib replay. In this environment (`pysat`, `pynauty`, `highspy` missing), `covers.py` and `coupled.py` cannot run. In [adv_check_extra.py](file:///tmp/bank_review_719r2_b/adv_check_extra.py), we independently proved $C(8,3,2) \ge 11$ and $C(7,4,3) \ge 12$, which by Schönheim averaging proves $C(8,5,4) \ge 20$ and $C(9,6,5) \ge 30$; similarly $C(10,6,5) \ge 50$ follows from $C(9,5,4) \ge 30$, whereas $C(9,5,4) \ge 30$, $C(10,7,6) \ge 45$, and $C(10,5,4) \ge 51$ still depend on the unreplayable `covers.py` SAT logs (`cover*.txt`).
     2. **Non-replayability / macOS build failure of `pure.cpp`:** `p10_*.txt` inputs are not in `code/`, and `code/pure.cpp` fails to compile under macOS `g++` (`libc++`) due to GNU `libstdc++` extensions `_Find_first` and `_Find_next`. To independently verify the `(3,10), t \le 5` step anyway, we compiled and ran our pure-C++20 port [scratch_pure_check.cpp](file:///tmp/bank_review_719r2_b/scratch_pure_check.cpp) on all `1+3+13+73+575 = 665` independently generated types; all 665 closed with `exact=0` (`visits = 49, 551, 10117, 202743, 3071340`).
     3. **Missing referenced files & broken paths in `claim_719_general.md`:** Referenced artifacts `coupled.txt` (line 154), `checks.json` (lines 156, 165), and `SHA256SUMS_g_r2` (line 166) are absent from `/tmp/bank_review_719r2_b/`, and relative paths mix `../../code/...`, `code/...`, `experiments/deep_b_719/...`, and `author_r2/...`.

4. **Defects in `verify_general_719.py`:** **SOUND_WITH_CAVEAT** (core packing & primal–dual isomorphism logic is **SOUND**; interface/validation has defects)
   - **Defect 1 (Trusted `ex_r_n` / unverified extremal bound):** `verify_instance` accepts any integer `0 <= ex_r_n <= comb(n,r)`. Supplying an inflated `ex_r_n` (e.g. `comb(n,r)`) yields `violates_erdos_719 = False` even on counterexamples, while a deflated `ex_r_n` (e.g. `0`) yields `violates_erdos_719 = True` on valid instances.
   - **Defect 2 (Domain defect: `r = 1` accepted):** Line 44 checks `1 <= r < n` instead of `2 <= r < n`. Erdős #719 requires $r \ge 2$; on `(n=3, r=1, K_3^1, ex=1)`, `verify_instance` reports `slack = -1, violates_erdos_719 = True`.
   - **Defect 3 (CLI `--check` exits `0` on violations):** Running `--check` on a violating instance prints `"violates_erdos_719": true` and exits with code `0`.
   - **Defect 4 (`--self-test` omits negative-input and boundary tests):** `self_test()` runs 75 random positive trials for `n in 2..6` (`ex_r_n = 0`), verifying only `nu_H` vs brute force. It never checks rejection of negative/malformed inputs (`n<=0`, `r<2`, `ex_r_n<0`, duplicate edges, repeated vertices, bools) or negative conjecture verdicts (`slack < 0`).
   - **Defect 5 (Minor input-type quirk):** Non-iterable `edges_r` or `row` raises `TypeError` instead of `ValueError`, and a `dict` row (e.g. `{0: 99, 1: 88}`) is silently coerced via its keys.

---

### Component 5: `719_definitions.lean`

- `IsUniform`, `ContainsCompleteHypergraph`, `IsCompleteHypergraphDecomposition`, `extremalNumber`, `cliqueExtremalNumber`, and `erdos_719_stmt`, `erdos_719_two_stmt`, `erdos_719_codim_le_two_stmt`, `erdos_719_codim_three_stmt`, `erdos_719_codim_four_stmt` cleanly capture the problem statement, and the 6 kernel unit tests/implications are **SOUND**.
- **Caveat:** As noted in `claim_719_general.md` line 169, no Lean formalization of the analytic/finite theorems (`n <= 2r`, `n <= 2r+1`, `40n <= 127r - 393`, or the 6 finite cases) is present in `/tmp/bank_review_719r2_b/`.
