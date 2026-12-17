# Independent Adversarial Mathematical Review — Erdős #719 (`rev-gemini-719b`)

**Scope reviewed (strictly inside `/tmp/bank_review_719r2_a/`):**
- [claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md)
- [719_definitions.lean](file:///tmp/bank_review_719r2_a/719_definitions.lean)
- [verify_general_719.py](file:///tmp/bank_review_719r2_a/verify_general_719.py)
- Code & witnesses under `/tmp/bank_review_719r2_a/code/`: [verify.py](file:///tmp/bank_review_719r2_a/code/verify.py), [common.py](file:///tmp/bank_review_719r2_a/code/common.py), [orbits.py](file:///tmp/bank_review_719r2_a/code/orbits.py), [orbit15.txt](file:///tmp/bank_review_719r2_a/code/orbit15.txt), [pure.cpp](file:///tmp/bank_review_719r2_a/code/pure.cpp), [pure.txt](file:///tmp/bank_review_719r2_a/code/pure.txt), [shapes.py](file:///tmp/bank_review_719r2_a/code/shapes.py), [covers.py](file:///tmp/bank_review_719r2_a/code/covers.py), [coupled.py](file:///tmp/bank_review_719r2_a/code/coupled.py), [groups.py](file:///tmp/bank_review_719r2_a/code/groups.py), [groups.json](file:///tmp/bank_review_719r2_a/code/groups.json), [anneal.cpp](file:///tmp/bank_review_719r2_a/code/anneal.cpp), `cover*.json`, `cover*.txt`, `witnesses/*.json`.

**Independent adversarial artifacts created & executed:**
- [adv_review.py](file:///tmp/bank_review_719r2_a/adv_review.py) — from-scratch verification of all constant-weight codes, algebraic thresholds, Tutte–Berge parity, `n=9` sharpness check, all 6 covers, all 7 `groups.json` packings, all 24 witnesses (via an independent MIS solver), 16 negative-input tests on `verify_general_719.py`, and excess-bound arithmetic.
- [replay_pure10.py](file:///tmp/bank_review_719r2_a/replay_pure10.py) & [pure_portable.cpp](file:///tmp/bank_review_719r2_a/pure_portable.cpp) — independent `pynauty`-free enumeration of all 665 4-set packing isomorphism classes on $n=10$ ($t=1\dots5$) and portable C++20 replay of `code/pure.cpp`.
- [adv_stress.py](file:///tmp/bank_review_719r2_a/adv_stress.py) — constructive algorithm stress tests (Graham–Sloane + König, Abel identity, private-neighbor bound (2), Small Packing Lemma) and a mutation test of `pure.cpp` (`budget = 3*t - 1`).

---

## Component Overall Verdicts

| Component | Overall Verdict | Summary |
|---|---|---|
| **`n <= 2r` (`r >= 2`)** | **SOUND** | Graham–Sloane mod-$n$ coloring + König bipartite-pair theorem is complete and airtight across all edge cases (`n <= r` vacuous/trivial, `n = r+1, r+2`, empty/disconnected/unbalanced classes, `b = 0`). |
| **`n <= 2r + 1` (`r >= 3`)** | **SOUND** | Fully proved by explicit codes at $r=3,4,5$, $L=3$ + even-$r$ Tutte–Berge at $r=6$ (even without `orbit15`, Graham–Sloane gives $n \le 13$; `orbit15` gives $n \le 15$), and $L=3$ at $r \ge 7$. (Minor unrelated caveat on line 52 sharpness prose for $n=9$.) |
| **`40n <= 127r - 393` (`r >= 5`)** | **SOUND** | Abel summation (1), private-neighbor bound (2) for $3 \le L \le r+2$ (valid up to $r+3$), and all $L=3\dots7$ threshold derivations are algebraically exact; $L=7 \le r+2 \iff r \ge 5$. |
| **Finite `(3,8), (3,9), (4,9), (5,10), (3,10), (4,10)`** | **SOUND_WITH_CAVEAT** | **Erdős #719 ($\min \Delta = 0$) is SOUND** and completely verified (including independent `pynauty`-free replay of `shapes.py` + bit-for-bit C++20 replay of `pure.cpp` for `(3,10)` $t \le 5$, and stdlib verification of all explicit upper covers `cover*.json`). **Caveat:** the exact numerical lower bounds on $C(n,k,k-1)$ (hence the exact `C` and `ex_r` table entries) rely on un-replayed SAT+nauty logs in `covers.py`/`cover*.txt` (not needed for $\Delta \ge 0$, but needed to certify `ex_r`), `verify_general_719.py` treats `ex_r_n` as a trusted input, and `coupled.txt`/`checks.json` referenced in lines 154–156 are absent from this bundle. |

---

## Per-Claim Detailed Adversarial Audit

### 1. Primal–Complement Duality, Pure Bound, and Lean Specification Alignment
- **Claim ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L9-L18), [719_definitions.lean](file:///tmp/bank_review_719r2_a/719_definitions.lean#L28-L108)):** Verdict: **`SOUND`**
- **Audit:**
  - Setting $h = r + 1$, $k = n - r$ ($n \ge h$): two distinct $h$-sets $A, B$ share an $r$-face iff $|A \cap B| = r$, iff their complements $\bar A, \bar B \in \binom{[n]}{k-1}$ satisfy $|\bar A \cap \bar B| = 2(k-1) - (n - r) = k - 2$. Non-conflicting pairs satisfy $|\bar A \cap \bar B| \le k - 3$.
  - $H$ is $K_{r+1}^r$-free iff $M = \{[n]\setminus e : e \notin H\}$ covers $\binom{[n]}{k-1}$, so $\mathrm{ex}_r(n; K_{r+1}^r) = \binom{n}{r} - C(n,k,k-1) = \binom{n}{k} - C$ (line 15 uses $\binom{n}{k} = \binom{n}{r}$ since $k = n-r$).
  - Minimum $K_r^r/K_{r+1}^r$ decomposition size in `719_definitions.lean` (`IsCompleteHypergraphDecomposition`) equals $e(H) - r\nu(H)$: a packing $P$ of size $t = \nu(H)$ plus the $e(H) - (r+1)t$ uncovered edges achieves $e(H) - rt$, and conversely the $(r+1)$-sets in any valid decomposition form a packing of size $\le t$.
  - Deleting $\tau$ $r$-faces hitting all $(r+1)$-cliques leaves a $K_{r+1}^r$-free $r$-graph of size $\ge e(H) - \tau$, so $e(H) - \tau \le \mathrm{ex}_r$, i.e., $C \le m + \tau$. Thus $\tau \le rt \implies \Delta = m + rt - C \ge 0$.
  - Downward monotonicity of the pure bound in $n$ at fixed $r$: embedding $\mathcal Q \subseteq \binom{[n]}{r+1} \subseteq \binom{[N]}{r+1}$ preserves $\nu(\mathcal Q)$, and any $r$-face hitting a member of $\mathcal Q$ must lie inside $[n]$, so $\tau_n(\mathcal Q) = \tau_N(\mathcal Q) \le r\nu(\mathcal Q)$.
  - **Formalization boundary note:** `719_definitions.lean` quantifies over all `n : ℕ` (including `n <= r`). For `n <= r`, $\mathcal Q = \emptyset$ ($\tau = t = 0$) and $D = H$ has $|D| \le \binom{n}{r} = \mathrm{ex}_r$, which is immediate, whereas Graham–Sloane mod $n$ requires $n \ge 1$ (guaranteed by line 11's standing hypothesis $n \ge r + 1$).

### 2. `n <= 2r` (`r >= 2`) via Graham–Sloane + König
- **Claim ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L22-L27)):** Verdict: **`SOUND`**
- **Audit:**
  - For $n \ge r + 1$ (and $r \ge 2$, so $n \ge 3$), coloring $Q \in \mathcal Q$ by $\sum_{x \in Q} x \bmod n$ (with vertex labels $0, \dots, n-1$) is a proper $n$-coloring of the conflict graph: if $|A \cap B| = r$, then $A = F \cup \{a\}$, $B = F \cup \{b\}$ with $0 < |a - b| \le n - 1 < n$, so the sums cannot be congruent mod $n$.
  - Padding with $2r - n \ge 0$ empty classes to $2r$ works uniformly for even and odd $n$.
  - For each of the $r$ disjoint pairs $(X, Y)$ of color classes: $X$ and $Y$ are disjoint independent sets, so the induced conflict subgraph $H_{X,Y}$ is bipartite even when $X = \emptyset$, $Y = \emptyset$, $H_{X,Y}$ is disconnected, or maximum matching size $b = 0$.
  - By König's theorem ($\beta = b$) and Gallai's identity ($\alpha + \beta = s$), $\alpha(H_{X,Y}) = s - b \le \alpha(\Gamma(\mathcal Q)) = t$.
  - Taking the unique shared $r$-face $A \cap B$ for each of the $b$ matched pairs and any one $r$-face (exists since $|Q| = r + 1 \ge r$) for each of the $s - 2b$ unmatched vertices yields a hitting set for $X \cup Y$ of size $\le b + (s - 2b) = s - b \le t$. Summing over $r$ pairs gives $\tau \le rt$.
  - **Edge cases checked:** `n <= r` (trivial, $\mathcal Q = \emptyset$); `n = r + 1` ($k = 1$, $|\mathcal Q| \le 1$, cost $\le t$); `n = r + 2` ($k = 2$, $K_{r+2}^r$ has $t = 1$, $\tau = \lceil(r+2)/2\rceil \le r$ iff $r \ge 2$). Constructively verified in `adv_stress.py` across `r = 2..4`, `n = r+1..2r` (empty, full, and random families).

### 3. Permutation Averaging, Explicit Constant-Weight Codes, and Tutte–Berge
- **Claim 3a — Permutation averaging `g <= rho * t` ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L28-L32)):** Verdict: **`SOUND`**
  - Any weight-$(k-1)$ binary code $D$ of distance $\ge 4$ satisfies $|A \cap B| \le k - 3$ for distinct $A, B \in D$, hence $\pi(D) \cap G'$ is a packing for every permutation $\pi \in S_n$ and every subfamily $G' \subseteq G$. Taking expectation over uniform $\pi \in S_n$ yields $|G'| \cdot d / \binom{n}{k-1} = \mathbb E[|\pi(D) \cap G'|] \le t(G')$, so $|G'| \le \rho t(G')$ hereditarily. Complementation preserves distance, $d$, and $\rho$.
- **Claim 3b — Maximal matching (`rho <= 2r - 1`) and Tutte–Berge maximum matching (`rho <= 2r`) ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L32)):** Verdict: **`SOUND`**
  - Maximal matching of size $b$: $g - 2b \le t \implies \tau \le g - b \le (g + t)/2 \le (\rho + 1)t/2 \le rt$ for $\rho \le 2r - 1$.
  - Maximum matching via Tutte–Berge: there exists $U \subseteq V$ with $b = |U| + \sum_i \lfloor s_i/2 \rfloor$ where $s_i = |C_i| \ge 1$ are component sizes of $\Gamma - U$ and $|U| + \sum_i s_i = g$. Thus $\tau \le g - b = \sum_i (s_i - \lfloor s_i/2 \rfloor) = \sum_i \lceil s_i/2 \rceil$ ($|U|$ cancels identically). On each component $C_i$, hereditary density gives $s_i \le 2r\alpha_i$; since $2r\alpha_i$ is an **even integer**, both even and odd $s_i$ satisfy $\lceil s_i/2 \rceil \le r\alpha_i$. Distinct components have no edges between them, so $\sum_i \alpha_i \le t$, hence $\tau \le rt$. Edge cases $U = \emptyset$, $U = V$ (forces $g = 0$), and $s_i = 1$ all hold cleanly.
- **Claim 3c — Explicit constant-weight codes (`n = 8, 9, 10, 11, 12, 15`) ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L34-L55)):** Verdict: **`SOUND_WITH_CAVEAT`**
  - **All 7 codes and their complements independently verified from scratch in `adv_review.py`:**
    - `W` (`n=11, w=5`): $d = 66$, dist $\ge 4$, exact Steiner $S(4,5,11)$ ($66 \cdot 5 = 330 = \binom{11}{4}$), $\rho = 462/66 = 7$.
    - Derived (`n=10, w=4`, comp `w=6`): $d = 30$, dist $\ge 4$, exact $S(3,4,10)$ ($30 \cdot 4 = 120 = \binom{10}{3}$), $\rho = 210/30 = 7$.
    - `W` avoiding `10` (`n=10, w=5`): $d = 36$, dist $\ge 4$, all $36 \cdot 5 = 180$ four-subsets distinct, $\rho = 252/36 = 7$.
    - Deleted (`n=9, w=4`, comp `w=5`): exactly $12$ blocks of $A_{10}$ contain `9`, leaving $d = 18$, dist $\ge 4$, $\rho = 126/18 = 7$.
    - XOR (`n=8, w=4`): $d = 14$, dist $\ge 4$, exact $S(3,4,8)$ ($14 \cdot 4 = 56 = \binom{8}{3}$), $\rho = 70/14 = 5$.
    - Extended (`n=12, w=6`): $66 + 66 = 132$ disjoint blocks, dist $\ge 4$, exact $S(5,6,12)$ ($132 \cdot 6 = 792 = \binom{12}{5}$), $\rho = 924/132 = 7$.
    - `orbit15.txt` (`n=15, w=7`, comp `w=8`): 17 starters under $x \mapsto 3^j x + b \bmod 13$ ($0 \le j < 3$, fixing $13, 14$) produce 11 orbits of size 39 and 6 orbits of size 13 ($11 \cdot 39 + 6 \cdot 13 = 507$), pairwise disjoint, dist $\ge 4$, all $507 \cdot 7 = 3549$ six-subsets distinct, $\rho = 6435/507 = 165/13 \approx 12.692 < 13$.
  - **CAVEAT (minor exposition error on [claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L52)):** Line 52 states: *"Thus $C_5(G) \le 3t$ at eight and $\le 4t$ at nine and ten. The requested pure tests both pass, and the first two constants are sharp. Take all four-sets containing a fixed triple. They have $t=1$, and a block covers at most two tips, giving $\lceil(n-3)/2\rceil$."* However:
    - At $n = 8$: $\lceil(8-3)/2\rceil = 3$ (sharp for $C_5(G) \le 3t$).
    - At $n = 9$: $\lceil(9-3)/2\rceil = 3 < 4$ (**NOT sharp for $C_5(G) \le 4t$!** Indeed, every $t=1$ clique in $J(9,4)$ is either a star of size $\le 6$ giving $C_5 \le 3$, or a 5-set shadow of size $\le 5$ giving $C_5 = 1$, so NO $t=1$ family at $n=9$ attains $C_5(G) = 4$).
    - At $n = 10$: $\lceil(10-3)/2\rceil = 4$ (sharp for $C_5(G) \le 4t$, while the pure Erdős #719 bound at $(5,10)$ is $5t$, forcing $\Delta \ge t$).
    - Thus the star example proves sharpness at $n=8$ (`3`) and $n=10$ (`4`), not at $n=9$ (`4`). The realization of the star via $M = \{B \in \binom{[n]}{5} : S \not\subseteq B\}$ is correct for $n \ge 6$. This does not affect any upper bound or main theorem.
  - **Bonus observation (non-defect, missed strength):** Both `W` ($n=11, w=5, \rho=7$) and `W`-avoiding-10 ($n=10, w=5, \rho=7$) satisfy $\rho = 7 = 2r - 1$ for $r = 4$, which ALREADY proves the unrestricted pure bound $\tau \le 4t$ at $(4, 10)$ and $(4, 11)$ (so the table on line 89 could list $n \le 11$ for $r = 4$, and $(4, 10)$ requires no separate finite-case argument).
- **Claim 3d — Even-$r$ Tutte–Berge `+L/6` improvement ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L79-L83)):** Verdict: **`SOUND`**
  - Entering stage 2, every $r$-face has multiplicity $\le 2$ in $\mathcal Q_2$, so each member has at most $(r+1)(2-1) = r+1$ neighbors in $\Gamma_2$, hence every component $C_i$ of $\Gamma_2 - U$ satisfies $s_i \le (r+2)\alpha_i$.
  - Every connected component $C_i$ is nonempty ($s_i \ge 1$), so **$\alpha_i \ge 1$ always** (no $\alpha_i = 0$ component exists).
  - For even $s_i$: $6\lceil s_i/2 \rceil - 2s_i = s_i \le (r+2)\alpha_i \le (r+4)\alpha_i$.
  - For odd $s_i$ and **even** $r$: $(r+2)\alpha_i$ is even, so $s_i \le (r+2)\alpha_i - 1$, hence $6\lceil s_i/2 \rceil - 2s_i = s_i + 3 \le (r+2)\alpha_i + 2 \le (r+4)\alpha_i$ (using $\alpha_i \ge 1$; tight at $s_i = r+1, \alpha_i = 1$).
  - Summing over components and using $\sum s_i = g_2 - |U| \le g_2$ (the $-2|U|$ term has the favorable sign) gives $\text{cost}_2 = \sum \lceil s_i/2 \rceil \le g_2/3 + (r+4)t/6$.
  - Compared to the standard stage 2 + singles contribution after subtracting $g_2/3$ from stage 3, namely $g_2/6 + g_1/2 \le (r+2)t/6 + t/2 = (r+5)t/6$, this saves exactly $t/6$ in (1), raising $\rho/L$ by $1/6$ and therefore raising every $\rho$-threshold by exactly $L/6$. (Verified exhaustively for even $r \le 58$ in `adv_review.py`.)

### 4. Grouped $L$-Face Packing, Private-Neighbor Bound (2), `40n <= 127r - 393`, and `n <= 2r + 1`
- **Claim 4a — Grouped $L$-face packing & Abel summation (1) ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L58-L62)):** Verdict: **`SOUND`**
  - Starting with $g_L = g$, stage $i$ ($i = L, \dots, 2$) removes $i$ members sharing a face per unit cost, costing $(g_i - g_{i-1})/i$, leaving $g_{i-1}$ members with max face multiplicity $\le i - 1$. In particular, after stage $2$, $g_1$ members have max face multiplicity $\le 1$ (a packing), so $g_1 \le t$.
  - Exact Abel identity:
    $$\sum_{i=2}^{L} \frac{g_i - g_{i-1}}{i} + g_1 = \frac{g_L}{L} + \sum_{i=2}^{L-1} g_i\left(\frac{1}{i} - \frac{1}{i+1}\right) + g_1\left(1 - \frac{1}{2}\right) = \frac{g}{L} + \sum_{i=1}^{L-1} \frac{g_i}{i(i+1)}.$$
- **Claim 4b — Private-neighbor bound (2): $g_i \le (1 + i(r+1)/2)t$ for $2 \le i < L$ ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L63-L68)):** Verdict: **`SOUND`**
  - **Index check:** $\mathcal Q_i$ (size $g_i$) is the residual family *after stage $i+1$*, so no $r$-face has multiplicity $> i$ in $\mathcal Q_i$. Each $A \in \mathcal Q_i$ has $r+1$ faces, each containing at most $i-1$ *other* members of $\mathcal Q_i$, so $\Delta(\Gamma(\mathcal Q_i)) \le (r+1)(i-1)$ (no off-by-one error).
  - Fixing a maximum independent set $P$ of $\Gamma(\mathcal Q_i)$ ($|P| \le t$), every vertex in $\mathcal Q_i \setminus P$ has $\ge 1$ neighbor in $P$. Private neighbors of $A \in P$ form a clique with $A$ (two non-adjacent ones would replace $A$ to enlarge $P$).
  - Writing each neighbor of $A$ uniquely as $(A \setminus \{a\}) \cup \{x\}$ ($a \in A, x \notin A$), two distinct neighbors share an $r$-face iff $a_1 = a_2$ or $x_1 = x_2$. Any clique in this Rook's graph lies in a single row (same $a$: at most $i - 1$ members other than $A$ contain $A \setminus \{a\}$) or a single column (same $x$: at most $|A| = r + 1$ choices of $a$).
  - Thus $|N_{\text{priv}}(A)| \le \max(i - 1, r + 1) = r + 1$ whenever $i - 1 \le r + 1$, i.e., $i \le r + 2$. Since $i \le L - 1$ and $L \le r + 2$, we have $i \le r + 1 \le r + 2$ (with 1 unit to spare; valid even up to $L = r + 3$).
  - Double counting edges between $P$ and $\mathcal Q_i \setminus P$: $2(g_i - |P|) - |V_1| \le E(P, \mathcal Q_i \setminus P) \le (r+1)(i-1)|P|$ with $|V_1| \le (r+1)|P|$, yielding $2(g_i - |P|) \le i(r+1)|P|$ and $g_i \le (1 + i(r+1)/2)|P| \le (1 + i(r+1)/2)t$.
- **Claim 4c — Threshold table (`L = 3..7`), `40n <= 127r - 393` (`r >= 5`), `n <= 2r + 1` (`r >= 3`), finite table, and `groups.json` ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L69-L91)):** Verdict: **`SOUND`**
  - Exact substitution gives $\rho \le L(1 - S_L/2)r - (L - 1 + L S_L/2)$ where $S_L = \sum_{j=3}^L 1/j$:
    - $L=3$: $(5r-5)/2$; $L=4$: $(17r-25)/6$; $L=5$: $(73r-143)/24$; $L=6$: $(63r-157)/20$; $L=7$: $(127r-393)/40$.
    - All 5 match lines 73–77 exactly; $L=7$ achieves the global maximum slope $127/40$ ($L=8$ gives $219/70 < 127/40$), and $L = 7 \le r + 2 \iff r \ge 5$, yielding $40n \le 127r - 393$ for $r \ge 5$ via Graham–Sloane $\rho = n$.
  - Uniform `n <= 2r + 1` ($r \ge 3$):
    - $r = 3$: 8-point XOR code ($\rho = 5 = 2r - 1$) $\implies n \le 8$ (includes $7$).
    - $r = 4$: 9-point code ($\rho = 7 = 2r - 1$) $\implies n \le 9$ (and `W` gives $n \le 11$).
    - $r = 5$: 12-point extended code ($\rho = 7 \le 2r - 1 = 9$) $\implies n \le 12$ (includes $11$).
    - $r = 6$ (even): $L = 3$ + Tutte–Berge gives $\rho \le (30 - 4)/2 = 13$ (Graham–Sloane alone already gives $n \le 13 = 2r+1$; `orbit15` with $\rho = 165/13 \le 13$ gives $n \le 15$).
    - $r \ge 7$: $L = 3$ without bonus gives $(5r - 5)/2 \ge 2r + 1 \iff r \ge 7$.
  - Every finite table entry `(r, n)` on lines 87–89 (`(3,8),(4,9),(5,12),(6,15),(7,15),(8,19),(9,21),(10,25),(12,31),(16,43)`) verified exactly in `adv_review.py`.
  - All 7 triple packings in [groups.json](file:///tmp/bank_review_719r2_a/code/groups.json) (`23, 42, 42, 70, 70, 84, 264`) independently verified as pairwise-disjoint triples of $(k-1)$-sets each contained in a single $k$-set.

### 5. Small Packing Lemma (`r >= 3, t <= 3`) and Exact Finite Closure on `(3,8)..(4,10)`
- **Claim 5a — Small Packing Lemma (`r >= 3, t <= 3 -> tau <= rt`) ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L106-L111)):** Verdict: **`SOUND`**
  - $t = 0$: immediate.
  - $t \in \{1, 2, 3\}$: assign each unordered pair in $P$ to an endpoint so each $A \in P$ gets $\le 1$ pair (directed triangle $A \to B \to C \to A$ for $t = 3$).
  - If $A, B \in P$ have a common neighbor $Q$, then $h - 2 \ge |A \cap B| \ge |(Q \cap A) \cap (Q \cap B)| \ge 2(h-1) - h = h - 2$, so $|A \cap B| = h - 2$, $A \cap B \subset Q$, and $Q$ deletes one of the 2 elements of $A \setminus B$ and adds one of $B \setminus A$. Choosing the 2 distinct faces $\{A \setminus \{a\} : a \in A \setminus B\}$ at the assigned endpoint (or any 2 distinct faces of $A$ when unassigned or when $|A \cap B| < h - 2$) hits $A$ and every non-private neighbor of $P$.
  - For each $A$'s private neighbors (which form a Rook's-graph clique): fixed removed point costs $\le 1$ extra face ($2 + 1 = 3 \le r$ since $r \ge 3$); fixed added point $x^*$ has at least 2 of its $\le h$ possible positions already hit by the 2 distinct faces chosen at $A$, leaving $\le h - 2 = r - 1$ members, any two of which intersect in an $r$-face $(A \setminus \{b_1, b_2\}) \cup \{x^*\}$. Pairing them costs $\le \lceil(r-1)/2\rceil$, giving total cost $\le 2 + \lceil(r-1)/2\rceil \le r$ for all $r \ge 3$ (tight at $r = 3$: $2 + 1 = 3$).
  - Constructively stress-tested in `adv_stress.py` across `r = 3, 4` and `t = 0, 1, 2, 3`.
- **Claim 5b — Analytic excess-bound closures at `(4,10), (3,9), (3,10)` ([claim_719_general.md](file:///tmp/bank_review_719r2_a/claim_719_general.md#L112-L125)):** Verdict: **`SOUND`**
  - **Key structural verification:** proving $\Delta \ge 0$ uses **ONLY** explicit upper covers $C \le c_{\text{up}}$ (from `cover*.json`), NOT lower bounds on $C$: small $t$ uses the pure bound $\tau \le rt \implies m + rt \ge m + \tau \ge C$; large $t$ assumes $m + rt \le C - 1 \le c_{\text{up}} - 1$ and derives a contradiction with $g \le \rho t$.
  - `(4,10)`: $c_{\text{up}} = 50 \implies m \le 49 - 4t \implies g \ge 252 - 6m \ge 24t - 42 > 7t$ for $t \ge 3$. Exact!
  - Excess lemma ($r = 3$): $\max(0, j-1) \ge \frac{1}{2}\binom{j}{2}$ holds for $j \in \{0,1,2,3,4\}$ (and $\frac{2}{r+1}\binom{j}{2}$ for general $r$); two absent 3-edges lie in a common 4-set iff they share a pair, determining a unique 4-set; and $\binom{d}{2} \ge d - 1$ for all integers $d \ge 0$ gives $\sum_p \binom{d_p}{2} \ge 3m - \binom{n}{2}$.
  - `(3,9)`: $c_{\text{up}} = 30 \implies m \le 29 - 3t \implies g \ge 126 - 6m + \frac{1}{2}(3m - 36) \ge (27t - 45)/2 > 7t$ for $t \ge 4$. Closed purely analytically given `cover3_9.json`!
  - `(3,10)`: $c_{\text{up}} = 45 \implies m \le 44 - 3t \implies g \ge 210 - 7m + \frac{1}{2}(3m - 45) \ge (33t - 109)/2 > 7t$ for $t \ge 6$. Leaves only $t = 4, 5$.
- **Claim 5c — Exhaustive check of pure bound for `(3,10), t <= 5` ([shapes.py](file:///tmp/bank_review_719r2_a/code/shapes.py), [pure.cpp](file:///tmp/bank_review_719r2_a/code/pure.cpp), [pure.txt](file:///tmp/bank_review_719r2_a/code/pure.txt)):** Verdict: **`SOUND`**
  - `shapes.py`: inductive canonical generation with contiguous new vertex labels `range(m, m+z)` covers every isomorphism class of 4-set packings on `[10]`. Independently verified **without `pynauty`** in `replay_pure10.py`: exact counts **`[1, 3, 13, 73, 575]`** (665 total) match verbatim.
  - `pure.cpp` line-by-line audit:
    - Maximal-score packing $P$ invariant (`score(P) = sum_v binom(deg_P(v), 2)`), initial candidate filter `a`, symmetric forbidden-pair matrix `bad`, maximal-matching pruning `|a| + t <= 2*budget`, constructive `greedy` cover, improving-exchange search `violation`, and exact fallback `cover` are all mathematically sound.
    - **Subtle code-pattern checked ([pure.cpp](file:///tmp/bank_review_719r2_a/code/pure.cpp#L14), [L116-L119](file:///tmp/bank_review_719r2_a/code/pure.cpp#L116-L119)):** `EACH(i, w & ~fixed)` expands to a `for`-loop re-evaluating `(w & ~fixed)._Find_next(i)` while the body executes `fixed |= bit1(i)`. Because `fixed` is passed by value to recursive calls and `fixed |= bit1(i)` only clears bit `i` while leaving all bits strictly greater than `i` unchanged, `_Find_next(i)` visits every bit of the initial `w & ~fixed` exactly once. Safe (though fragile style).
  - **Independent full replay (`replay_pure10.py` + `pure_portable.cpp`):** compiled and ran all 665 types (`t = 1..5`) in 4.4s total, reproducing [pure.txt](file:///tmp/bank_review_719r2_a/code/pure.txt) **digit-for-digit** (`visits = 49, 557, 11653, 209972, 3109734`; `greedies = 17, 279, 6431, 124964, 1851799`; `exact = 0`).
  - **Mutation test (`adv_stress.py`):** tightening `budget = 3*t - 1` at `t = 1` immediately catches `UNRESOLVED` on the 5-set shadow `{0,1,2,3,9}` (5 four-sets, $t=1, \tau=3 > 2$).
- **Claim 5d — Exact full covers (`covers.py`, `cover*.json`, `cover*.txt`), coupled MILP/SAT/SA, and verifiers (`verify_general_719.py`, `verify.py`):** Verdict: **`SOUND_WITH_CAVEAT`**
  - **Verified in stdlib Python (`adv_review.py` + `verify.py`):**
    - All 6 upper witnesses `cover*.json` are exact valid covers of sizes `20, 30, 30, 51, 45, 50`.
    - All 24 primal witnesses (`opt`, `milp`, `sat`, `sa` for all 6 cases) independently verified with a separate MIS solver; `sa` tuples `(m, t, slack)` match table lines 99–104 verbatim.
    - `verify_general_719.py`: `--self-test` (75 trials) passes; all 16 negative/malformed inputs (`n<=r`, `r<=0`, `bool`, negative/OOB/repeated vertices, duplicate edges, invalid `ex_r_n`) properly raise `ValueError`; boundary cases (`n = r+1, r+2`, empty/complete) exact; clique-partition pruning and `comb(n, k-2)//(k-1)` bound are sound.
  - **`covers.py` source audit:** recursive link enumeration, `k=1` base case, minimum-degree relaxation (`exact=False` safely relaxes $|D_0| - (|\text{link}| - \text{deg})$ to $\text{budget} - (|\text{link}| - \text{deg})$), padding justification for `exact=True`, and the `(10, 5, 50)` constraints (lines 48–58, backed by pure Schönheim bounds $C(7,2,1)=4$, $C(8,3,2)\ge 11$, $C(9,4,3)\ge 25$, giving vertex degree $= 25$, pair degree $\in \{11,12\}$, triple degree $\in \{4,5\} \subseteq [4,6]$) are all mathematically sound.
  - **Caveats / Audit Notes:**
    1. **Un-replayed lower bounds on $C(n,k,k-1)$:** The stdlib replay verifies only upper covers (`cover*.json`). Certifying the exact numerical table entries `C` and `ex_r` (lines 97–104) requires trusting or rerunning `covers.py` (CaDiCaL + pynauty; logs in `cover*.txt` show all 77 `(10,5,50)` links, 7 `(9,5,29)` links, and 2 `(10,7,44)` links UNSAT). Again, **Erdős #719 ($\min \Delta = 0$) does NOT depend on these lower bounds.**
    2. **`verify_general_719.py` trusts supplied `ex_r_n`:** Passing an artificially lowered `ex_r_n` produces a false violation (confirmed in `adv_review.py` on $K_3$ with `ex_r_n = 0`). This trust boundary is explicitly documented on line 2 of `verify_general_719.py` and line 156 of `claim_719_general.md`.
    3. **Missing auxiliary log files in bundle:** `coupled.txt` (referenced line 154) and `checks.json` (referenced lines 156, 165) are not present in `/tmp/bank_review_719r2_a/code/`. Neither is required for any proof step, and running `verify.py` directly succeeded with all assertions passing.
    4. **Circularity note on `coupled.py`:** As transparently acknowledged on line 152, `coupled.py`'s level floors already encode the proved excess + small-packing bounds, so the MILP serves only as a cross-check rather than an independent proof.
