# Adversarial Mathematical & Interface Review: Erdős #719 Codimension 4 and $n \le 2r - 1$ Generalization

**Reviewer:** `rev-gemini2-719` (zero-history independent adversarial review)  
**Files Audited:**
- [claim_719_codim4.md](file:///tmp/bank_review_719_gemini2/claim_719_codim4.md)
- [719_upstream.lean](file:///tmp/bank_review_719_gemini2/719_upstream.lean)
- [Hypergraph_Finite.lean](file:///tmp/bank_review_719_gemini2/Hypergraph_Finite.lean)
- [verify_codim4.py](file:///tmp/bank_review_719_gemini2/verify_codim4.py)

**Independent Verification Script:** [adv_check_2.py](file:///tmp/bank_review_719_gemini2/adv_check_2.py)

---

## 1. Executive Verdicts

| Target | Overall Verdict | Summary |
|---|---|---|
| Codimension 4 ($n = r + 4$, $r \ge 3$) | **`SOUND_FOR_CODIM4`** | Every step of the mathematical proof in [claim_719_codim4.md](file:///tmp/bank_review_719_gemini2/claim_719_codim4.md#L1-L32) is rigorous and survives adversarial stress-testing (including $G = \emptyset$, $t = 0$, $s = 0$, composite $n \ge 9$, Fano at $n = 7$, punctured $\mathbb{F}_3^2$ at $n = 8$, complement duality, and zero minimum slack). Two minor Lean-interface caveats noted below (`erdos_719_codim_four_stmt` is not declared in `719_upstream.lean`; `r = 2, n = 6` lies outside $n \ge 7$). |
| Generalization ($1 \le k \le r - 1$, $n \le 2r - 1$) | **`SOUND_WITH_BOUNDARY_CAVEAT`** | The theorem itself is **true** for all $r \ge 2$ and all $n \le 2r - 1$, and Steps 1–4 are **sound** for $2 \le k \le r - 1$ once $(k-2)$-disjointness is stated without $\mathbb{N}$-truncated `k - 3`. However, the proof text in [claim_719_codim4.md](file:///tmp/bank_review_719_gemini2/claim_719_codim4.md#L34-L42) has concrete boundary/formalization defects at $k = 1$, $k = 2$ (under $\mathbb{N}$ subtraction), and $n \le r$. |
| Python Harness (`verify_codim4.py`) | **`SOUND_WITH_BOUNDARY_CAVEAT`** | Core bitmask DFS and duality checks are sound for valid inputs, but `verify_instance` accepts invalid edges with duplicate vertices (e.g. `[0, 0, 1]`), and its docstring claims an $n \le 8$ direct $K_{r+1}^r$-packing enumeration that is not implemented. |

---

## 2. Per-Claim Classification Matrix

| # | Claim / Component | Classification | Key Finding |
|---|---|---|---|
| 1a | Lean spec & equivalence (`719_upstream.lean`, `Hypergraph_Finite.lean`, `e - r\nu \le \mathrm{ex}_r`) | `SOUND_WITH_BOUNDARY_CAVEAT` | Definitions are coercion-clean and exact; `erdos_719_codim_four_stmt` is absent from `719_upstream.lean`, and `r = 2, n = 6` requires separate dispatch if quantified over `2 \le r`. |
| 1b | Eq. (1): Greedy pair-matching & arbitrary extension ($C_4(G) \le (g-s)/2 + s \le (g+t)/2$) | `SOUND` | Holds for all $n \ge 4$ and all $G \subseteq \binom{[n]}{3}$, including $G = \emptyset$, $t = 0$, $s = 0$, and even under integer floor division (`2 * C_4(G) <= g + s <= g + t`). |
| 1c | $\mathbb{Z}/n\mathbb{Z}$ sum-residue partition ($g \le nt$, $n \ge 9$) | `SOUND` | Additive cancellation in $(\mathbb{Z}/n\mathbb{Z}, +)$ holds for all $n \ge 1$ regardless of factorization; $(n+1)/2 \le n - 4 \iff n \ge 9$. |
| 1d | Eq. (2): Permutation averaging + Fano ($n=7$) + punctured $\mathbb{F}_3^2$ ($n=8$) | `SOUND` | Verified algebraically and exhaustively over all $7! = 5{,}040$ and $8! = 40{,}320$ permutations. |
| 1e | Complement duality, $\mathrm{ex}_r = \binom{n}{4} - C(n,4,3)$, adjoining covers, zero slack | `SOUND` | Exact bijection between $r$-edge-disjoint $K_{r+1}^r$ packings in $H$ and pair-disjoint triples in $G_M$; minimum full covers give slack $0$. |
| 2a | Truth of $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$ for all $r \ge 2$, $n \le 2r - 1$ | `SOUND` | Confirmed exhaustively for `(2,1)`, `(3,1)`, `(3,2)`, `(4,2)` and via sampled/structured tests for `(4,3)`, `(5,2..4)`. |
| 2b | Generalization proof Steps 1–4 for $2 \le k \le r - 1$ (subtraction-free $(k-2)$-disjointness) | `SOUND` | Holds cleanly for all $2 \le k \le r - 1$ when defined as "no two share a $(k-2)$-set" (`|T_1 \cap T_2| + 2 < k`). |
| 2c | Generalization Step 1 wording `<= k - 3` if formalized in $\mathbb{N}$ at $k = 2$ | `FLAWED` | In $\mathbb{N}$, `2 - 3 = 0`, falsely allowing disjoint singletons $\{x\} \ne \{y\}$ in a packing and breaking $\nu(H) = t$ at `(3,2)`, `(4,2)`, `(5,2)`. |
| 2d | Generalization proof at boundary $k = 1$ ($n = r + 1$, incl. `(2,1)`, `(3,1)`) | `FLAWED` | Steps 1 & 3 use invalid negative sizes $k-2=-1$, $k-3=-2$; Step 2 explicitly restricts to $k \ge 2$, leaving $k = 1$ unproved despite Step 4 claiming all $n \le 2r - 1$. |
| 2e | Equivalence `$1 \le k \le r - 1$, i.e. $n \le 2r - 1$` (missing $n \le r$) | `SOUND_WITH_BOUNDARY_CAVEAT` | $1 \le k \le r - 1$ is $r + 1 \le n \le 2r - 1$; $n \le r$ holds trivially ($D = H$, no $K_{r+1}^r$), outside the complement construction. |
| 3 | `verify_codim4.py` implementation & `--self-test` | `SOUND_WITH_BOUNDARY_CAVEAT` | Exact DFS pruning is sound; however, line 87 fails to reject repeated-vertex edges (`[0,0,1]`), and line 79 docstring misstates implemented checks. |

---

## 3. Detailed Review of Codimension 4 ($n = r + 4$, $r \ge 3$)

### 3.1 Lean Proposition & Equivalence (`719_upstream.lean` and `Hypergraph_Finite.lean`)
1. **Symbol check:** [719_upstream.lean](file:///tmp/bank_review_719_gemini2/719_upstream.lean#L50-L84) declares `Erdos719.erdos_719`, `Erdos719.erdos_719.variants.two`, and `Erdos719.erdos_719.variants.codim_le_two`. There is **no** declaration literally named `Erdos719.erdos_719_codim_four_stmt` in `719_upstream.lean` (note [claim_719_codim4.md](file:///tmp/bank_review_719_gemini2/claim_719_codim4.md#L3) refers to `Erdos719.erdos_719_codim_four_stmt` and also mentions `"The sharper finite ratio calculation later uses computation"`, which does not appear in the excerpt).
2. **Types, coercions, and degeneracy:** In `719_upstream.lean` and [Hypergraph_Finite.lean](file:///tmp/bank_review_719_gemini2/Hypergraph_Finite.lean#L52-L190):
   - `H : Finset (Finset (Fin n))`, `H.IsUniform r` (`∀ e ∈ H, e.card = r`), `IsCompleteHypergraphDecomposition r D`, and `Hypergraph.cliqueExtremalNumber n r (r + 1)` use `ℕ` cleanly with **zero** natural-number subtractions and no `ℤ`/`ℝ` coercions.
   - For `H = ∅`, `D = ∅` vacuously satisfies `IsCompleteHypergraphDecomposition` and `0 ≤ cliqueExtremalNumber n r (r + 1)`.
   - For any $K_{r+1}^r$-free `H`, `D = H` has `D.card = H.card ≤ cliqueExtremalNumber n r (r + 1)`. Note that `cliqueExtremalNumber n r (r + 1)` always filters a nonempty powerset because `H = ∅` satisfies `¬ ContainsCompleteHypergraph r (r + 1)` whenever `r + 1 ≥ 1` (`S.powersetCard r` is nonempty when `r ≤ r + 1`).
3. **Exact equivalence with $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$:**
   - Given any decomposition `D` satisfying `IsCompleteHypergraphDecomposition r D`, let $D_{r+1} = \{S \in D : |S| = r+1\}$ and $D_r = \{S \in D : |S| = r\}$. Because $r \ge 1$, $|S.\text{powersetCard } r|$ equals $1$ for $S \in D_r$ and $r+1$ for $S \in D_{r+1}$. Pairwise disjointness of `S.powersetCard r` makes $D_{r+1}$ an $r$-edge-disjoint packing of $K_{r+1}^r$ cliques in $H$ (so $|D_{r+1}| \le \nu(H)$) and yields
     $$|H| = (r + 1)|D_{r+1}| + |D_r| = |D| + r|D_{r+1}| \implies |D| = |H| - r|D_{r+1}| \ge e(H) - r\nu(H).$$
   - Conversely, from a maximum $r$-edge-disjoint packing $P$ of $K_{r+1}^r$ cliques in $H$ ($|P| = \nu(H)$), setting $D = P \cup (H \setminus \bigcup_{S \in P} \binom{S}{r})$ satisfies all three conditions of `IsCompleteHypergraphDecomposition` ($r \ne r+1$ keeps $P$ and leftover $r$-edges disjoint) and achieves $|D| = e(H) - r\nu(H)$ (with no `ℕ` underflow since $e(H) \ge (r+1)\nu(H) \ge r\nu(H)$).
   - **Boundary note on $r = 2, n = 6$:** Both `erdos_719` and `erdos_719.variants.codim_le_two` take `2 ≤ r`, whereas `claim_719_codim4.md` explicitly proves $n = r + 4 \ge 7$ ($r \ge 3$). At $r = 2, n = 6$, the max pair-disjoint triple packing has size $d = 4$, so eq. (2) gives $g \le 5t$ and eq. (1) only gives $3t > 2t = (6 - 4)t$. If a Lean `erdos_719_codim_four_stmt` quantifies over `2 ≤ r`, $r = 2, n = 6$ must be discharged via `erdos_719.variants.two` (verified exhaustively across all $2^{15} = 32{,}768$ graphs on 6 vertices in `adv_check_2.py`: $\max (e(H) - 2\nu(H)) = 9 = \mathrm{ex}_2(6; K_3)$).

### 3.2 Eq. (1): Greedy Pair-Sharing Matching + Arbitrary Extension
- Two distinct triples $T_1 \ne T_2 \in G$ sharing a pair satisfy $|T_1 \cap T_2| = 2$, so $|T_1 \cup T_2| = 4$. Replacing $\{T_1, T_2\}$ by $T_1 \cup T_2$ removes $2$ triples per $4$-set.
- When no two remaining triples share a pair, the $s$ remaining triples form an independent set in the pair-sharing graph, so $s \le t = \nu_{\text{pair}}(G)$ and $g - s = 2m$ is even.
- Extending each leftover triple to a $4$-set requires $n \ge 4$, which always holds here ($n \ge 7$). Duplicate $4$-sets from matching/extension only decrease the cover size, so
  $$C_4(G) \le \frac{g - s}{2} + s = \frac{g + s}{2} \le \frac{g + t}{2}.$$
- Even in $\mathbb{N}$ floor division, `(g + s) / 2 ≤ (g + t) / 2` holds because $g + s$ is even.
- **Degenerate cases:** $G = \emptyset \implies g = 0, s = 0, t = 0, C_4(\emptyset) = 0$; $t = 0 \iff G = \emptyset$ (any nonempty $G$ has $t \ge 1$); $s = 0 \implies C_4(G) \le g/2 \le (g+t)/2$.

### 3.3 $\mathbb{Z}/n\mathbb{Z}$ Sum-Residue Bound ($n \ge 9$)
- Partition $\binom{\mathbb{Z}/n\mathbb{Z}}{3}$ into $n$ classes $G_r = \{T \in G : \sum_{x \in T} x \equiv r \pmod n\}$.
- If $T_1, T_2 \in G_r$ share a pair $\{a, b\}$ ($a \ne b$), writing $T_i = \{a, b, c_i\}$ gives $a + b + c_1 \equiv a + b + c_2 \pmod n$, hence $c_1 \equiv c_2 \pmod n$ and $T_1 = T_2$.
- This uses only additive cancellation in the abelian group $(\mathbb{Z}/n\mathbb{Z}, +)$, so **no divisibility or primality condition on $n$ is required**; it is impossible for $T_1 \ne T_2$, $|T_1 \cap T_2| = 2$, $\sum T_1 \equiv \sum T_2 \pmod n$ to occur for *any* $n \ge 1$.
- Hence $|G_r| \le t$ for all $r \in \mathbb{Z}/n\mathbb{Z}$, $g \le nt$, and by (1),
  $$C_4(G) \le \frac{g + t}{2} \le \frac{(n + 1)t}{2} \le (n - 4)t \qquad \text{since } \frac{n+1}{2} \le n - 4 \iff n \ge 9.$$

### 3.4 Eq. (2): Permutation Averaging, Fano ($n = 7$), and Punctured $\mathbb{F}_3^2$ ($n = 8$)
- For any pair-disjoint family $D \subseteq \binom{[n]}{3}$ of size $d$ and any $\pi \in S_n$, $G \cap \pi D$ is a pair-disjoint subfamily of $G$, so $|G \cap \pi D| \le t$. Because $S_n$ acts transitively on $\binom{[n]}{3}$, each $\pi(T)$ is uniform over $\binom{[n]}{3}$, giving $t \ge \mathbb{E}_\pi |G \cap \pi D| = gd / \binom{n}{3}$.
- **$n = 7$ (Fano plane):** On $\mathbb{F}_2^3 \setminus \{0\}$ ($7$ points), for distinct nonzero $x, y$, $x + y$ is nonzero and distinct from both $x, y$. Each pair $\{x,y\}$ lies in a unique triple $\{x,y,x+y\}$, yielding $\binom{7}{2}/3 = 7$ pair-disjoint triples ($d = 7$). Thus $t \ge 7g/35 = g/5 \implies g \le 5t$, and eq. (1) gives $C_4(G) \le (5t+t)/2 = 3t = (7-4)t$.
- **$n = 8$ (Punctured $\mathbb{F}_3^2$):** On $\mathbb{F}_3^2$ ($9$ points), for $x \ne y$, $z = -x - y$ satisfies $z \ne x$ (else $2x + y = 0 \implies y = x$ in $\mathbb{F}_3$) and $z \ne y$, giving $\binom{9}{2}/3 = 12$ pair-disjoint triples with $(9-1)/2 = 4$ triples through each point. Deleting $(0,0)$ and its $4$ triples leaves $d = 8$ pair-disjoint triples on $8$ points. Thus $t \ge 8g/56 = g/7 \implies g \le 7t$, and eq. (1) gives $C_4(G) \le (7t+t)/2 = 4t = (8-4)t$.

### 3.5 Complement Duality, Covering Identity, and Zero Minimum Slack
- Under $e \mapsto [n] \setminus e$ between $\binom{[n]}{r}$ and $\binom{[n]}{4}$ ($n = r+4$), $M = \{e^c : e \notin H\}$ has $|M| = \binom{n}{4} - e(H)$.
- An $(r+1)$-set $S = [n] \setminus T$ ($|T| = 3$) spans $K_{r+1}^r$ in $H$ iff no $Q \in M$ contains $T$, i.e., $T \in G_M$.
- Two distinct cliques $[n] \setminus T_1, [n] \setminus T_2$ intersect in $(r+4) - (6 - |T_1 \cap T_2|) = r - 2 + |T_1 \cap T_2|$ vertices, so they share an $r$-edge iff $|T_1 \cap T_2| \ge 2$. Hence $\nu(H) = \nu_{\text{pair}}(G_M)$.
- $H$ is $K_{r+1}^r$-free iff $G_M = \emptyset$, i.e., $M$ is a full $(n,4,3)$-cover, giving $\mathrm{ex}_r(n; K_{r+1}^r) = \binom{n}{4} - C(n,4,3)$.
- Adjoining a $4$-cover $C$ of $G_M$ ($|C| = C_4(G_M) \le (n-4)\nu(H)$) to $M$ gives a full $(n,4,3)$-cover $M \cup C$, so $C(n,4,3) \le |M| + r\nu(H)$, equivalently $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$. (For Lean formalization, deleting $\{Q^c : Q \in C\}$ from $H$ directly exhibits a $K_{r+1}^r$-free hypergraph $H'$ with $|H'| \ge |H| - r\nu(H)$, bypassing $C(n,4,3)$.)
- Taking $M$ to be any minimum $(n,4,3)$-cover gives $G_M = \emptyset$, $\nu(H) = 0$, $e(H) = \mathrm{ex}_r$, i.e., slack $0$ at every $n \ge 7$. (Explicitly verified at $n=8, r=4$ via the $14$-block $S(3,4,8)$ affine-plane design in $\mathbb{F}_2^3$.)

---

## 4. Detailed Review of the Generalization ($1 \le k \le r - 1$, i.e. $n \le 2r - 1$)

While the target inequality $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$ **holds for all $r \ge 2$ and all $n \le 2r - 1$**, adversarial inspection of [claim_719_codim4.md](file:///tmp/bank_review_719_gemini2/claim_719_codim4.md#L34-L42) found **three boundary/quantifier defects** in the claimed proof text:

1. **Unproved boundary $k = 1$ ($n = r + 1$, e.g. `(r=2, k=1)` at $n=3$, `(r=3, k=1)` at $n=4$):**
   - Step 1 states $(k-1)$-subsets pairwise intersecting in at most $k - 3 = -2$ vertices ("no two share a $(k-2)$-set" with $k - 2 = -1$): both set sizes are negative/undefined.
   - Step 2 explicitly restricts to `(for k >= 2)`.
   - Step 3 says "sharing $k - 2 = -1$ elements have identical $(k-1) = 0$-th element", which is undefined at $k = 1$.
   - Step 4 nevertheless asserts the result `"for all n <= 2r - 1 (r >= 2)"` without handling $k = 1$.
   - *Fix:* Split $k = 1$ off explicitly: on $n = r + 1$ vertices, either $H = K_{r+1}^r$ (so $D = \{[r+1]\}$ has $|D| = 1 \le r = \mathrm{ex}_r(r+1; K_{r+1}^r)$ since $r \ge 2$) or $H$ is $K_{r+1}^r$-free ($D = H$).

2. **Fatal $\mathbb{N}$-truncation trap in Step 1 at $k = 2$ ($n = r + 2$, e.g. `(3, 2)`, `(4, 2)`, `(5, 2)`):**
   - At $k = 2$, $G_M \subseteq \binom{[n]}{1}$ consists of singletons, and any two distinct $(r+1)$-subsets $S_1, S_2 \subseteq [r+2]$ intersect in $(r+2) - 2 = r$ vertices, so **every** pair of cliques shares an $r$-edge ($\nu(H) = \min(|G_M|, 1)$).
   - Step 1 writes `"pairwise intersecting in at most k - 3 vertices (no two share a (k-2)-set)"`. In $\mathbb{Z}$, $|T_1 \cap T_2| \le -1$ matches "no two share a $0$-set ($\emptyset$)" (since every two sets share $\emptyset$), correctly yielding $t \le 1$.
   - However, in Lean/`ℕ` truncated subtraction, `(2 : ℕ) - 3 = 0`, so `(T₁ ∩ T₂).card ≤ k - 3` becomes `(T₁ ∩ T₂).card ≤ 0`, **falsely allowing any number of distinct singletons**! Verified in `adv_check_2.py`: `nat(k-3)` produces wrong $\nu(H)$ values at `(3,2)`, `(4,2)`, and `(5,2)` (e.g., on $K_5^3$, returning $5$ instead of $1$).
   - *Fix:* Define $(k-2)$-disjointness without `k - 3` subtraction: e.g. `|T₁ ∩ T₂| + 2 < k` (or for $k \ge 2$, `¬ ∃ U, U.card = k - 2 ∧ U ⊆ T₁ ∧ U ⊆ T₂`). Under that definition, Steps 1–4 are **completely sound** for all $2 \le k \le r - 1$ (tested on `(3,2)`, `(4,2)`, `(4,3)`, `(5,2)`, `(5,3)`, `(5,4)`): two distinct $(k-1)$-sets sharing a $(k-2)$-set have $k$-element union; residue classes mod $n$ allow additive cancellation of $\sum_{x \in U} x$ in $\mathbb{Z}/n\mathbb{Z}$; and $\frac{n+1}{2} \le r \iff n \le 2r - 1 \iff k \le r - 1$.

3. **Omitted regime $n \le r$ ($k \le 0$):**
   - Line 34 writes `($1 \le k \le r - 1$, i.e. $n \le 2r - 1$)` and line 42 states `for all n <= 2r - 1 (r >= 2)`. In fact $1 \le k \le r - 1$ corresponds to $r + 1 \le n \le 2r - 1$. For $0 \le n \le r$, no $K_{r+1}^r$ exists so `D = H` works trivially, outside the complement proof.

---

## 5. Audit of `verify_codim4.py`

Running `python3 verify_codim4.py --self-test` returned `ALL_CHECKS_PASSED` (`duality_trials_n7_n8: 16`). However, code inspection revealed four issues:
1. **Repeated-vertex edge bug (line 87):** `te = tuple(sorted(e)); assert len(te) == r` checks tuple length rather than distinctness (`len(set(te)) == r`). As demonstrated in `adv_check_2.py`, `verify_codim4.verify_instance(7, [[0, 0, 1]])` silently accepts `[0, 0, 1]` and reports `e_H = 1`, while `all_r = combinations(range(n), r)` ignores it in `M` and `act_cliques` — inflating `e_H` and `e_minus_r_nu`.
2. **Inaccurate docstring claim (line 79):** States `"Also directly enumerates K_{r+1}^r packings for n <= 8 as an independent sanity cross-check"`, whereas `verify_instance` only enumerates *cliques* (`act_cliques`, lines 101–105) and verifies that the *single* packing found via `exact_pair_disjoint_packing` is valid in `H` (lines 109–115); it never independently computes $\nu(H)$ by enumerating clique packings in $H$.
3. **No-op ordering key (line 47):** `bin(masks[i]).count("1")` is always `3` for every triple.
4. **Thin `--self-test` coverage (lines 137–148):** Only runs 16 random trials at $n \in \{7, 8\}$ (`p = 0.7`) asserting `nu_H >= 0`; it does not test `exact_c_n43` / `slack`, $H = \emptyset$, $H = K_n^r$, $n \ge 9$, or invalid-input negative controls.

---

## 6. Independent Adversarial Verification Summary (`adv_check_2.py`)

Command executed: `PYTHONDONTWRITEBYTECODE=1 python3 verify_codim4.py --self-test && PYTHONDONTWRITEBYTECODE=1 python3 adv_check_2.py` (both exited `0`).

Observed checks and outputs:
- **Fano ($n=7$):** Constructed $\mathbb{F}_2^3 \setminus \{0\}$ (`7` triples), confirmed every pair of `[7]` lies in a unique triple, and verified $\mathbb{E}_\pi |G \cap \pi D| = g/5$ exactly over all $7! = 5{,}040$ permutations on 5 sampled triple families $G$.
- **Punctured $\mathrm{AG}(2,3)$ ($n=8$):** Constructed $\mathbb{F}_3^2$ zero-sum triples (`12` triples, degree `4` at every point), deleted `(0,0)` leaving `8` pair-disjoint triples, and verified $\mathbb{E}_\pi |G \cap \pi D| = g/7$ exactly over all $8! = 40{,}320$ permutations on sampled and full $G$.
- **$\mathbb{Z}/n\mathbb{Z}$ sum classes:** Verified across all $n \in \{5,\dots,12\}$ and $k \in \{2,3,4\}$ that no two distinct $(k-1)$-sets in the same sum class mod $n$ share a $(k-2)$-set.
- **Codim-4 duality & Lean decomposition axioms:** Independently computed $\nu(H)$ directly on $K_{r+1}^r$ cliques, verified `verify_codim4.py` agreement, checked eq. (1) edge cases (`G = []`, `s = 0`, odd `g` with `t = 1`), verified all 3 Lean `IsCompleteHypergraphDecomposition` conditions on $D = P \cup (H \setminus E(P))$, computed exact covering numbers $C(7,4,3)=12$, $C(8,4,3)=14$ ($\mathrm{ex}_4(8;K_5^4) = 56$), verified zero slack on $S(3,4,8)$ (`e_H=56, nu_H=0, slack=0`), and exhaustively checked all $2^{15} = 32{,}768$ graphs at out-of-scope $r=2, n=6$ ($C(6,4,3)=6$, $\max(e-2\nu) = 9$).
- **Generalization $1 \le k \le r - 1$:** Verified exact duality, $D$-axioms, Steps 2–4 inequalities (for $k \ge 2$), and $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$ across:
  - Exhaustive all-$2^{\binom{n}{r}}$ hypergraphs: `(2,1)` ($8$, $C=1, \mathrm{ex}_2=2$), `(3,1)` ($16$, $C=1, \mathrm{ex}_3=3$), `(3,2)` ($1{,}024$, $C=3, \mathrm{ex}_3=7$), `(4,2)` ($32{,}768$, $C=3, \mathrm{ex}_4=12$).
  - Sampled + extremal hypergraphs (`122` instances each): `(4,3)` ($C=7, \mathrm{ex}_4=28$), `(5,2)` ($C=4, \mathrm{ex}_5=17$), `(5,3)` ($C=11, \mathrm{ex}_5=45$), `(5,4)` ($C=25, \mathrm{ex}_5=101$).
  - Confirmed $\mathbb{N}$-truncated `<= k - 3` failure on `(3,2)`, `(4,2)`, and `(5,2)`, and confirmed `verify_codim4.verify_instance(7, [[0,0,1]])` silently returned `e_H = 1`.
