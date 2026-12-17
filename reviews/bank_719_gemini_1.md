# Adversarial Mathematical Review — Erdős #719 (Codimension 4 & $n \le 2r - 1$)

**Reviewer:** `rev-gemini-719` (independent, zero-history adversarial audit)
**Reviewed files (only):**
- [`719_upstream.lean`](file:///tmp/bank_review_719_gemini/719_upstream.lean)
- [`Hypergraph_Finite.lean`](file:///tmp/bank_review_719_gemini/Hypergraph_Finite.lean)
- [`claim_719_codim4.md`](file:///tmp/bank_review_719_gemini/claim_719_codim4.md)
- [`verify_codim4.py`](file:///tmp/bank_review_719_gemini/verify_codim4.py)

---

## Executive Verdicts

| Claim | Verdict | Summary |
|---|---|---|
| **Claim 1: Codimension 4** ($n = r + 4 \ge 7$, lines 1–33 of `claim_719_codim4.md`) | **`SOUND_FOR_TARGET`** | Every mathematical step (Step (1) maximal pair-sharing matching, $\mathbb{Z}/n\mathbb{Z}$ sum-class partition for $n \ge 9$, permutation averaging (2), Fano plane at $n = 7$, $\mathbb{F}_3^2 \setminus \{0\}$ at $n = 8$, complement duality, and zero minimum slack) is completely rigorous and verified. **Caveat on signature:** `claim_719_codim4.md` covers $n = r + 4 \ge 7$ ($r \ge 3$), whereas `719_upstream.lean` quantifies over `2 ≤ r`. If the Lean target statement includes `r = 2, n = 6`, that single case is **not** proved by lines 1–33 (and (2) with $d = 4$ cannot close it); it must be dispatched via `erdos_719.variants.two` (EGP) or a finite check (we proved exhaustively that even $C_4(G) \le 2\nu_{\rm pair}(G)$ holds for all $2^{20}$ triple families on $[6]$). |
| **Claim 2: Generalization $n \le 2r - 1$** ($1 \le k \le r - 1$, lines 34–42 of `claim_719_codim4.md`) | **`REQUIRES_REPAIR_BEFORE_LEAN`** | **The theorem itself is 100% mathematically true** for all $r \ge 2$ and all $n \le 2r - 1$, and the core 2-step proof (maximal $(k-2)$-sharing matching + Graham–Sloane $\mathbb{Z}/n\mathbb{Z}$ sum-class partition) is **completely sound for all $2 \le k \le r - 1$** (strictly subsuming `codim_le_two` for $r \ge 3$, codim 3 for $r \ge 4$, and codim 4 for $n \ge 9$). However, the written proof in lines 36–42 has **three concrete boundary/formalization defects** that break verbatim Lean translation: (1) **$k = 1$ ($n = r + 1$, the sole $1 \le k \le r - 1$ case at $r = 2$) is unproved** (Step 2 stops at $k \ge 2$, and Steps 1 & 3 reference negative cardinalities $k - 2 = -1, k - 3 = -2$); (2) **fatal `ℕ`-truncation trap at $k = 2$** (`|T₁ ∩ T₂| ≤ k - 3` truncates `2 - 3` to `0` in Lean `ℕ`, breaking duality on $K_5^3$); (3) **$n \le r$ ($k \le 0$) is omitted** despite claiming "for all $n \le 2r - 1$ ($r \ge 2$)". All three repairs are elementary (5–10 lines). |

---

## 1. Statement & Duality Fidelity vs `719_upstream.lean` + `Hypergraph_Finite.lean`

### 1.1 Exact Lean definitions audited
From [`Hypergraph_Finite.lean`](file:///tmp/bank_review_719_gemini/Hypergraph_Finite.lean):
- `Finset.IsUniform H r` (line 52): `∀ e ∈ H, e.card = r`. Simple $r$-uniform hypergraph on `Fin n`; `∅` is vacuously `r`-uniform (`isUniform_empty`).
- `Finset.ContainsCompleteHypergraph H r (r + 1)` (lines 112–113): `∃ S : Finset (Fin n), S.card = r + 1 ∧ S.powersetCard r ⊆ H`.
  - When `n ≤ r`: no `S : Finset (Fin n)` has `S.card = r + 1`, so `¬ H.ContainsCompleteHypergraph r (r + 1)` is vacuously true for every `H`.
  - For `H = ∅`: every `S` with `S.card = r + 1` has `(S.powersetCard r).card = r + 1 ≥ 1`, so `¬ ∅.ContainsCompleteHypergraph r (r + 1)` holds for all `n, r : ℕ`.
- `Finset.IsCompleteHypergraphDecomposition H r D` (lines 133–137):
  1. `∀ S ∈ D, S.card = r ∨ S.card = r + 1`
  2. `H = D.biUnion (fun S ↦ S.powersetCard r)`
  3. `(D : Set (Finset (Fin n))).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)`
- `Hypergraph.cliqueExtremalNumber n r (r + 1)` (lines 184–189):
  `(((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter (fun H ↦ ¬ H.ContainsCompleteHypergraph r (r + 1))).sup Finset.card`.
  Because `∅` is always in the filtered finset, the supremum is always over a nonempty finset, and every `H' : Finset (Finset (Fin n))` with `H'.IsUniform r` and `¬ H'.ContainsCompleteHypergraph r (r + 1)` satisfies `H'.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)` via `Finset.le_sup`.

### 1.2 Does covering $G_M$ by $k$-sets induce a valid decomposition $D$ without duplicate edges or clique overlaps?
**Critical structural clarification (the cover $\mathcal{C}$ does NOT construct $D$):**
`claim_719_codim4.md` stops at the numerical inequality $e(H) - r\nu(H) \le \mathrm{ex}_r(n; K_{r+1}^r)$ and leaves the construction of `D` implicit. The exact, clean Lean bridge has **two separate objects** and works for **all** $r, n \in \mathbb{N}$ and all $r$-uniform $H$ (including $H = \emptyset$ and $n < r$):

1. **Constructing `D` from a maximum edge-disjoint $K_{r+1}^r$-packing $\mathcal{P}$ of $H$:**
   Choose $\mathcal{P} \subseteq \binom{[n]}{r+1}$ maximizing $|\mathcal{P}|$ subject to:
   - $\forall S \in \mathcal{P},\ S.\text{powersetCard } r \subseteq H$, and
   - pairwise `Disjoint (S.powersetCard r) (T.powersetCard r)` for distinct $S, T \in \mathcal{P}$.
   (Such a maximum $\mathcal{P}$ exists by `Finset.exists_max_image` since `∅` is a valid packing; write $t = |\mathcal{P}| = \nu(H)$.)
   Let $E(\mathcal{P}) = \mathcal{P}.\text{biUnion}\ (\lambda S \mapsto S.\text{powersetCard } r) \subseteq H$, and define:
   $$D := \mathcal{P} \cup (H \setminus E(\mathcal{P})).$$
   Verification of all three `IsCompleteHypergraphDecomposition` conjuncts and cardinality:
   - **Disjointness of $\mathcal{P}$ and $H \setminus E(\mathcal{P})$ as sets of `Finset (Fin n)`:** every $S \in \mathcal{P}$ has `S.card = r + 1`, while every $e \in H \setminus E(\mathcal{P})$ has `e.card = r` (by `hH`). Since $r \neq r + 1$, $\mathcal{P} \cap (H \setminus E(\mathcal{P})) = \emptyset$.
   - **Sizes:** every element of $D$ has card $r$ or $r + 1$.
   - **Exact union:** for $e \in H \setminus E(\mathcal{P})$, `e.card = r` gives `e.powersetCard r = {e}`, so $D.\text{biUnion}(\cdot.\text{powersetCard } r) = E(\mathcal{P}) \cup (H \setminus E(\mathcal{P})) = H$ (using $E(\mathcal{P}) \subseteq H$).
   - **Pairwise edge-disjointness:** distinct $S, T \in \mathcal{P}$ are edge-disjoint by choice of $\mathcal{P}$; distinct $e_1, e_2 \in H \setminus E(\mathcal{P})$ give disjoint `{e_1}`, `{e_2}`; and for $S \in \mathcal{P}, e \in H \setminus E(\mathcal{P})$, $e \notin E(\mathcal{P})$ implies $e \notin S.\text{powersetCard } r$, so `Disjoint (S.powersetCard r) {e}`.
   - **Exact cardinality without `ℕ` underflow:** by `Finset.card_biUnion`, $|E(\mathcal{P})| = (r + 1)|\mathcal{P}| \le |H|$, so:
     $$|D| = |\mathcal{P}| + (|H| - (r + 1)|\mathcal{P}|) = |H| - r|\mathcal{P}| = |H| - r\nu(H).$$

2. **Upper-bounding $|D| \le \mathrm{ex}_r(n; K_{r+1}^r)$ from a $k$-set cover $\mathcal{C}$ of $G_M$:**
   Given $\mathcal{C} \subseteq \binom{[n]}{k}$ covering every $T \in G_M$ with $|\mathcal{C}| \le r\nu(H)$:
   - Define the **$K_{r+1}^r$-free comparison hypergraph** directly:
     $$H' := H \setminus \{Q^c : Q \in \mathcal{C}\}.$$
     (Equivalently, $M' = M \cup \mathcal{C}$ covers all of $\binom{[n]}{k-1}$.)
   - **Check $H'$ is $K_{r+1}^r$-free:** For any $S \in \binom{[n]}{r+1}$, let $T = S^c \in \binom{[n]}{k-1}$. Either $T \notin G_M$ (so $\exists Q \in M, T \subseteq Q$, hence $Q^c \subseteq S$ is an $r$-edge missing from $H \supseteq H'$), or $T \in G_M$ (so $\exists Q \in \mathcal{C}, T \subseteq Q$, hence $Q^c \subseteq S$ is an $r$-edge deleted from $H$ to form $H'$). Either way, $S.\text{powersetCard } r \not\subseteq H'$.
   - **Card inequality (bypassing explicit $C(n, k, k-1)$ in Lean!):** Since $H' \subseteq H$ is $r$-uniform and $K_{r+1}^r$-free,
     $$|D| = |H| - r\nu(H) \le |H| - |\mathcal{C}| \le |H'| \le \mathrm{ex}_r(n; K_{r+1}^r).$$
     (Note: if every $Q \in \mathcal{C}$ covers at least one $T \in G_M$, then $Q \notin M$, so $Q^c \in H$ and $|H'| = |H| - |\mathcal{C}|$ holds with equality; even with redundant $Q \in \mathcal{C}$, $|H \setminus \{Q^c : Q \in \mathcal{C}\}| \ge |H| - |\mathcal{C}|$ still holds unconditionally!)

   *Conceptual observation:* Minimal $k$-set covers $\mathcal{C}$ of $G_M$ are in exact bijection with minimum $K_{r+1}^r$-edge-transversals $F \subseteq H$ of $H$ ($C_k(G_M) = \tau_{K_{r+1}^r}(H)$). Thus both claims in `claim_719_codim4.md` actually prove the stronger **Tuza-type inequality** $\tau_{K_{r+1}^r}(H) \le r \nu_{K_{r+1}^r}(H)$, from which Erdős #719 follows immediately via $H' = H \setminus F$.

### 1.3 Exactness of $\mathrm{ex}_r(n; K_{r+1}^r) = \binom{n}{k} - C(n, k, k-1)$ and $\nu(H) = \nu_{\text{comp}}(G_M)$
For $k = n - r \ge 1$ ($n = r + k$):
- $e \mapsto e^c$ is a bijection $\binom{[n]}{r} \leftrightarrow \binom{[n]}{k}$, so $|H| + |M| = \binom{n}{r} = \binom{n}{k}$.
- $S \mapsto S^c$ is a bijection $\binom{[n]}{r+1} \leftrightarrow \binom{[n]}{k-1}$. Since $e \subseteq S \iff S^c \subseteq e^c$, $S.\text{powersetCard } r \subseteq H \iff \forall Q \in M, \neg(S^c \subseteq Q) \iff S^c \in G_M$.
- Hence $H$ is $K_{r+1}^r$-free $\iff G_M = \emptyset \iff M$ covers every $(k-1)$-subset of $[n]$. Since $n = r + k \ge k$, at least one cover exists ($\binom{[n]}{k}$), so $\max\{|H| : H \text{ is } K_{r+1}^r\text{-free}\} = \binom{n}{k} - C(n, k, k-1)$ is **100% exact** (even at $k = 1$, where $C(r+1, 1, 0) = 1$ and $\mathrm{ex}_r(r+1; K_{r+1}^r) = r$).
- **Edge-disjointness under complementation:** For distinct $S_1, S_2 \in \binom{[n]}{r+1}$ with $T_i = S_i^c \in \binom{[n]}{k-1}$:
  $$|S_1 \cap S_2| + k = (n - |T_1 \cup T_2|) + k = (r + k) - (2k - 2 - |T_1 \cap T_2|) + k = r + 2 + |T_1 \cap T_2|.$$
  Wait — check algebra carefully:
  $$|S_1 \cap S_2| = n - |T_1 \cup T_2| = (r + k) - (2(k - 1) - |T_1 \cap T_2|) = r + 2 - k + |T_1 \cap T_2|,$$
  so in subtraction-free `ℕ` arithmetic:
  $$|S_1 \cap S_2| + k = r + 2 + |T_1 \cap T_2|.$$
  Therefore:
  $$\mathrm{Disjoint}(S_1.\text{powersetCard } r,\ S_2.\text{powersetCard } r) \iff |S_1 \cap S_2| < r \iff |T_1 \cap T_2| + 2 < k.$$
  For $k = 4$, $|T_1 \cap T_2| + 2 < 4 \iff |T_1 \cap T_2| \le 1$ (pair-disjoint triples): **100% exact**.
  For $k = 1, 2$, see Section 3 (critical defect in Claim 2!).

### 1.4 Upstream target signature mismatch check (`r = 2, n = 6`)
In [`719_upstream.lean`](file:///tmp/bank_review_719_gemini/719_upstream.lean), `erdos_719` (line 51) and `erdos_719.variants.codim_le_two` (line 77) quantify over `2 ≤ r`. Neither file defines `Erdos719.erdos_719_codim_four_stmt`.
- `claim_719_codim4.md` line 3 proves $n = r + 4 \ge 7$ (i.e. `3 ≤ r`), matching `verify_codim4.py` line 3 (`n = r + 4, r >= 3`) and line 81 (`assert n >= 7`).
- If the Lean target statement uses `2 ≤ r`, it includes **`r = 2, n = 6`**.
  - The proof in `claim_719_codim4.md` does **not** prove `n = 6`: the maximum pair-disjoint triple packing on $[6]$ has size $d = 4$, so formula (2) only yields $g \le \frac{\binom{6}{3}}{4} t = 5t$, and Step (1) yields $C_4(G) \le 3t$, which fails to beat $(6 - 4)t = 2t$.
  - **Independent check at $n = 6$:** We verified **exhaustively** across all $2^{15} = 32{,}768$ graphs on $[6]$ (6,115 distinct $G_M$) AND across **all $2^{20} = 1{,}048{,}576$ arbitrary triple families** $G \subseteq \binom{[6]}{3}$ (via exact backtracking over all 897 families with $\nu_{\rm pair}(G) \le 2$ and $|G| \ge 8$; $\nu = 0, 1$ are immediate and $\nu \ge 3$ is immediate from $C(6, 4, 3) = 6$) that **$C_4(G) \le 2\nu_{\rm pair}(G)$ has 0 counterexamples on $[6]$**! And for Erdős #719 itself, `r = 2, n = 6` is already covered by `erdos_719.variants.two` (Erdős–Goodman–Pósa).

---

## 2. Line-by-Line Audit of Claim 1 (Codimension 4, lines 1–33)

1. **Step (1) — Maximal pair-sharing matching (lines 7–11):**
   - Two distinct triples $T_1, T_2 \in G$ sharing a pair satisfy $|T_1 \cap T_2| = 2$, so $|T_1 \cup T_2| = 3 + 3 - 2 = 4$.
   - **Duplicate 4-set unions:** Two distinct matched pairs (e.g. $\{0,1,2\}+\{0,1,3\}$ and $\{0,2,3\}+\{1,2,3\}$) can have the same 4-element union $\{0,1,2,3\}$. Because a cover $\mathcal{C}$ is a *set* of 4-sets, deduplication only *decreases* $|\mathcal{C}|$, so $|\mathcal{C}| \le m + s = (g - s)/2 + s$ holds with zero loss.
   - **Extension of leftovers:** Requires $n \ge 4$; here $n \ge 7 \ge 4$, so $[n] \setminus T$ is nonempty for every triple $T$.
   - **Parity & integer arithmetic:** $g - s = 2m$ is always even, so $2 C_4(G) \le 2(m + s) = g + s \le g + t$ holds in exact `ℕ` arithmetic without fractions.
   - **Boundary cases:**
     - $g = 0 \implies s = 0, t = 0, C_4(\emptyset) = 0 \le 0$.
     - $s = 0 \implies g = 2m, C_4(G) \le m = g/2 \le (g + t)/2$.
     - $t = 0 \iff g = 0$ (any $T \in G$ gives a 1-element packing, so $g > 0 \implies t \ge 1$).
   - **Graph remark (line 11):** Maximal matching in the pair-sharing graph $\Gamma$ leaves an independent set of size $s \le \alpha(\Gamma) = \nu_{\rm pair}(G) = t$. **Sound.**

2. **$n \ge 9$ — $\mathbb{Z}/n\mathbb{Z}$ sum-class partition (lines 13–16):**
   - Map $T \mapsto \sum_{x \in T} x \in \mathbb{Z}/n\mathbb{Z}$ partitions $G$ into $n$ classes $G_u$.
   - If $T_1, T_2 \in G_u$ share $\{a, b\}$ ($a \neq b$), then $a + b + c_1 = u = a + b + c_2$ in $\mathbb{Z}/n\mathbb{Z}$, so additive cancellation gives $c_1 = c_2$ and $T_1 = T_2$. No coprimality or parity condition on $n$ is ever used.
   - Thus $|G_u| \le t$ for all $u \in \mathbb{Z}/n\mathbb{Z}$, giving $g = \sum_u |G_u| \le n t$.
   - Combining with Step (1) in exact `ℕ` arithmetic: $2 C_4(G) \le g + t \le (n + 1)t \le 2(n - 4)t$ holds iff $n + 1 \le 2n - 8 \iff n \ge 9$. Dividing by 2 gives $C_4(G) \le (n - 4)t$ with no rounding issue even when $n$ is even and $t$ is odd. **Sound.**

3. **Permutation averaging formula (2) (lines 18–21):**
   - For any pair-disjoint family $D \subseteq \binom{[n]}{3}$ of size $d$ and any $\pi \in S_n$, $\pi D$ is pair-disjoint, so $|G \cap \pi D| \le t$.
   - Double counting over $S_n$: every pair $(A, B) \in G \times D$ has exactly $3!(n - 3)! = n!/\binom{n}{3}$ permutations $\pi$ with $\pi(B) = A$.
   - Hence $n! \cdot t \ge \sum_{\pi \in S_n} |G \cap \pi D| = g d \cdot 3!(n - 3)!$, which cancels $3!(n - 3)! > 0$ to give $d \cdot g \le \binom{n}{3} t$ in exact `ℕ` arithmetic (no probability library needed in Lean). **Sound.**

4. **$n = 7$ — Fano plane in $\mathbb{F}_2^3 \setminus \{0\}$ (line 23):**
   - $|V| = 2^3 - 1 = 7$. For distinct $x, y \in V$, $x + y \neq 0$ (in char 2, $x + y = 0 \implies x = y$) and $x + y \notin \{x, y\}$ (since $x, y \neq 0$).
   - Every triple satisfies $x + y + z = 0$, so every unordered pair uniquely determines its third point, proving pair-disjointness and $d = \binom{7}{2}/3 = 21/3 = 7$.
   - From (2) with $\binom{7}{3} = 35$: $7g \le 35t \implies g \le 5t$. From (1): $2C_4(G) \le 6t \implies C_4(G) \le 3t = (7 - 4)t$.
   - Lean shortcut: hardcode the 7 explicit triples on `Fin 7` (e.g. `[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]`) and discharge pair-disjointness via `decide`. **Sound.**

5. **$n = 8$ — $\mathbb{F}_3^2$ minus one point (line 24):**
   - $|W| = 3^2 = 9$. For distinct $x, y \in \mathbb{F}_3^2$, the unique $z = -(x + y)$ with $x + y + z = 0$ cannot equal $x$ (else $2x + y = 0 \implies y = -2x = x$ in char 3, contradiction) nor $y$ (symmetrically).
   - Thus every unordered pair lies in a unique zero-sum triple, giving $\binom{9}{2}/3 = 36/3 = 12$ pair-disjoint triples.
   - Each point $p \in W$ pairs with the 8 remaining points in disjoint pairs, giving $8/2 = 4$ triples through $p$. Deleting $p$ and its 4 triples leaves $d = 12 - 4 = 8$ pair-disjoint triples on 8 vertices.
   - From (2) with $\binom{8}{3} = 56$: $8g \le 56t \implies g \le 7t$. From (1): $2C_4(G) \le 8t \implies C_4(G) \le 4t = (8 - 4)t$.
   - Lean shortcut: hardcode the 8 explicit triples on `Fin 8` (e.g. `[(0,2,7),(0,3,6),(0,4,5),(1,2,6),(1,3,5),(1,4,7),(2,3,4),(5,6,7)]`) and discharge pair-disjointness via `decide`. **Sound.**

6. **Minimum slack = 0 (line 32):**
   - Taking $M$ to be any minimum full $(n, 4, 3)$-cover gives $G_M = \emptyset$, $\nu(H) = 0$, and $e(H) = \binom{n}{4} - C(n, 4, 3) = \mathrm{ex}_r$, achieving equality $e(H) - r\nu(H) = \mathrm{ex}_r$. **Sound.**

---

## 3. Line-by-Line Audit of Claim 2 ($n \le 2r - 1$, $1 \le k \le r - 1$, lines 34–42)

### 3.1 Core regime $2 \le k \le r - 1$ (i.e. $r + 2 \le n \le 2r - 1$, $r \ge 3$): **MATHEMATICALLY SOUND**
Using the subtraction-free disjointness predicate `|T₁ ∩ T₂| + 2 < k` (equivalently for $k \ge 2$, "no two distinct sets share a $(k-2)$-subset"):
- **Step 1 (Duality):** Exact for all $k \ge 2$. Specifically, for $k = 2$, $k - 2 = 0$, every two distinct singletons $\{a\}, \{b\}$ share the $0$-subset $\emptyset$ (and $|T_1 \cap T_2| + 2 = 2 \not< 2$), so a packing has size $\le 1$ (matching the fact that on $n = r + 2$ vertices, any two distinct $(r+1)$-sets intersect in $r$ vertices and hence share an $r$-edge; $\nu(H) = 1$ iff $G_M \neq \emptyset$).
- **Step 2 (Maximal $(k-2)$-sharing matching):** For $k \ge 2$, any two distinct $(k-1)$-sets $T_1, T_2 \in G_M$ sharing a $(k-2)$-set satisfy $|T_1 \cap T_2| = k - 2$, so $|T_1 \cup T_2| = (k - 1) + (k - 1) - (k - 2) = k$. A maximal matching of size $m$ leaves $s = g - 2m$ sets in which no two share a $(k-2)$-set, so $s \le t = \nu(H)$. Since $n = r + k > k$, every leftover $(k-1)$-set extends to a $k$-set. Thus $2 C_k(G_M) \le 2(m + s) = g + s \le g + t$. (At $k = 2$, the matching graph is $K_g$, $s = g \bmod 2 \le t$, and $C_2(G_M) = \lceil g/2 \rceil \le (g + t)/2$.)
- **Step 3 (Graham–Sloane $\mathbb{Z}/n\mathbb{Z}$ sum-class partition):** For $k \ge 2$, partition $G_M$ into $n$ classes $G_u = \{T \in G_M : \sum_{x \in T} x \equiv u \pmod n\}$. If $T_1, T_2 \in G_u$ share a $(k-2)$-subset $A$, then $T_i = A \cup \{x_i\}$ with $\sum_{a \in A} a + x_1 \equiv \sum_{a \in A} a + x_2 \pmod n$, giving $x_1 = x_2$ and $T_1 = T_2$. (At $k = 2$, $A = \emptyset$, so $x_1 \equiv u \equiv x_2 \implies T_1 = T_2$, i.e. every class has size $\le 1$, so $|G_u| \le t$ whether $G_M = \emptyset$ or $G_M \neq \emptyset$.) Hence $g = \sum_u |G_u| \le n t$.
- **Step 4 (Combining):** $2 C_k(G_M) \le g + t \le (n + 1)t \le 2 r t \iff n + 1 \le 2r \iff n \le 2r - 1 \iff k \le r - 1$. Dividing by 2 gives $C_k(G_M) \le r t = r \nu(H)$, hence $|D| = |H| - r\nu(H) \le |H'| \le \mathrm{ex}_r(n; K_{r+1}^r)$.

*Remark:* For $r \ge 3$, $n \le 2r - 1$ strictly subsumes `codim_le_two` ($n \le r + 2$), codim 3 ($r \ge 4$), and the $n \ge 9$ ($r \ge 5$) case of codim 4. Notice $n = 7, r = 3$ and $n = 8, r = 4$ lie strictly outside $n \le 2r - 1$ ($7 > 5$, $8 > 7$), so the Fano and $\mathbb{F}_3^2 \setminus \{0\}$ constructions remain essential for codim 4.

### 3.2 Concrete defects requiring repair before Lean formalization
1. **Defect 1 — Unproved boundary case $k = 1$ ($n = r + 1$):**
   - Line 37 includes $k = 1$ (`1 ≤ k ≤ r - 1`, `r ≥ 2`), and for `r = 2`, $k = 1$ ($n = 3$) is the **only** value in `1 ≤ k ≤ r - 1`!
   - Step 1's "at most $k - 3$ vertices (no two share a $(k-2)$-set)" evaluates to $-2$ vertices and $(-1)$-sets at $k = 1$.
   - Step 2 explicitly restricts itself to **`(for k ≥ 2)`**, leaving $k = 1$ completely unproved before Step 4 jumps to `for all n ≤ 2r - 1 (r ≥ 2)`.
   - Step 3's "sharing $k - 2$ elements" / "identical $(k-1)$-st element" is undefined at $k = 1$.
   - **Repair (3 lines):** Split off $k = 1$ ($n = r + 1$) directly: either $H = \binom{[r+1]}{r}$ (take $D = \{[r+1]\}$, $|D| = 1 \le r = \mathrm{ex}_r(r+1; K_{r+1}^r)$, or $G_M = \{\emptyset\}$, $t = 1$, cover by `{(0)}`, $C_1(G_M) = 1 \le r$), or $H$ misses an edge (hence $K_{r+1}^r$-free, take $D = H$).

2. **Defect 2 — Fatal Lean `ℕ`-subtraction truncation hazard at $k = 2$ ($n = r + 2$):**
   - Step 1 writes "pairwise intersecting in at most $k - 3$ vertices".
   - In Lean 4, `ℕ` subtraction truncates `(2 : ℕ) - 3 = 0`. Defining $(k-2)$-disjointness as `(T₁ ∩ T₂).card ≤ k - 3` makes the duality **FALSE** at $k = 2$: e.g., at $(r, n, k) = (3, 5, 2)$ with $H = K_5^3$, $G_M = \{\{0\},\{1\},\{2\},\{3\},\{4\}\}$, every pair of distinct singletons has $|\{a\} \cap \{b\}| = 0 \le 2 - 3_{\mathbb{N}}$, falsely admitting a packing of size $5$ whereas $\nu(K_5^3) = 1$!
   - **Repair:** Formulate complement packing disjointness without subtraction as `(T₁ ∩ T₂).card + 2 < k` (or `¬ ∃ U, U.card = k - 2 ∧ U ⊆ T₁ ∧ U ⊆ T₂` for $k \ge 2$). Both avoid `ℕ` truncation completely and agree with `(S₁ ∩ S₂).card < r` for all $k \ge 2$ (and `card + 2 < k` even works for $k = 1$).

3. **Defect 3 — Omitted boundary regime $n \le r$ ($k \le 0$):**
   - Lines 36 and 42 state the result "for all $n \le 2r - 1$ ($r \ge 2$)", while line 37 restricts to $1 \le k \le r - 1$ ($r + 1 \le n \le 2r - 1$).
   - **Repair (2 lines):** Split off $n \le r$ directly: no `S : Finset (Fin n)` has `S.card = r + 1`, so `¬ H.ContainsCompleteHypergraph r (r + 1)`; take `D = H`, which is a valid decomposition with `D.card = H.card ≤ cliqueExtremalNumber n r (r + 1)`.

4. **Defect 4 — Implicit `D` decomposition & integer arithmetic:**
   - Explicitly include the `D = P ∪ (H \ E(P))` bridge and direct $H' = H \setminus \{Q^c : Q \in \mathcal{C}\}$ bound from Section 1.2, and keep Step 2 + Step 4 in `ℕ` as `2 * C.card ≤ g + t ≤ (n + 1) * t ≤ 2 * r * t`.

---

## 4. Audit of `verify_codim4.py` & Independent Computational Verification

### 4.1 Audit of `verify_codim4.py`
- `PYTHONDONTWRITEBYTECODE=1 python3 /tmp/bank_review_719_gemini/verify_codim4.py --self-test` passed (`{"status": "ALL_CHECKS_PASSED", "duality_trials_n7_n8": 16}`).
- Branch-and-bound pruning (`rem_pairs // 3`) in `exact_pair_disjoint_packing` is mathematically sound.
- Three minor weaknesses noted in `verify_codim4.py` (none invalidate the math):
  1. Line 47 heuristic sort `bin(masks[i]).count("1")` is a no-op because every triple mask has popcount 3.
  2. Line 87 `len(tuple(sorted(e))) == r` does not check `len(set(e)) == r` for duplicate vertices in malformed JSON input.
  3. Line 79 docstring claims independent $K_{r+1}^r$-packing enumeration for $n \le 8$, but the code only verifies that the complement-derived packing is valid (not that its size equals an independently solved direct $K_{r+1}^r$-packing on $H$), and `self_test()` does not construct `D` or check `IsCompleteHypergraphDecomposition`.

### 4.2 Independent Stress-Tests Executed (all passed)
1. **Exhaustive hypergraph enumeration against exact Lean definitions (`IsCompleteHypergraphDecomposition`, `cliqueExtremalNumber`, direct `nu(H)`, and complement duality):**
   - Verified **every single** $r$-uniform hypergraph $H$ (0 violations, 0 `D`-axiom failures, 0 duality mismatches, `min_slack = 0` at every order) for:
     - `r = 2`: `n = 0..6` (all 1, 1, 2, 8, 64, 1,024, and **32,768** graphs)
     - `r = 3`: `n = 0..5` (all 1, 1, 1, 2, 16, and **1,024** 3-graphs)
     - `r = 4`: `n = 0..6` (all 1, 1, 1, 1, 2, 32, and **32,768** 4-graphs)
     - `r = 5`: `n = 5, 6` (all 2 and 64 5-graphs)
2. **Exact verification of Fano ($n = 7$) and $\mathbb{F}_3^2 \setminus \{0\}$ ($n = 8$) constructions & permutation averaging:**
   - Constructed Fano from $\mathbb{F}_2^3 \setminus \{0\}$: verified 7 pair-disjoint triples covering all 21/21 pairs disjointly, and verified exact double-counting identity over all $7! = 5{,}040$ permutations across 5 random $G$ trials.
   - Constructed $AG(2,3)$ zero-sum triples in $\mathbb{F}_3^2$: verified no repeated points in char 3, 12 triples, degree 4 at every point, 8 pair-disjoint triples on 8 vertices after deleting $(0, 0)$ (24/28 pairs covered disjointly), and verified exact double-counting identity over all $8! = 40{,}320$ permutations.
3. **Exhaustive check of $C_4(G) \le 2\nu_{\rm pair}(G)$ on $n = 6$ (all $2^{20}$ triple families):**
   - All 32,768 graph-induced $G_M$ (6,115 distinct): max $C_4 / \nu = 2.0000$, **0 violations**.
   - All $2^{20}$ arbitrary triple families $G \subseteq \binom{[6]}{3}$: exact backtracking enumerated all 897 families with $\nu_{\rm pair}(G) \le 2$ and $|G| \ge 8$; every one is covered by $\le 4$ four-sets (**0 counterexamples** across all $2^{20}$ families).
4. **Full constructive pipeline verification across $n \le 2r - 1$ and codim 4 ($n = 7, 8, 9$):**
   - Executed Graham–Sloane $\mathbb{Z}/n\mathbb{Z}$ partition + maximal $(k-2)$-sharing matching + extension cover $\mathcal{C}$ + $K_{r+1}^r$-free witness $H' = H \setminus \{Q^c : Q \in \mathcal{C}\}$ across 33 instances each (empty, full, single-missing, 30 random across 6 densities) for all 15 pairs `(r, n)` with $2 \le r \le 6$ and $r + 1 \le n \le 2r - 1$ (`k = 1..5`): **495/495 passed**.
   - Cross-checked `verify_codim4.py` + independent direct `nu(H)` + Lean `D` axioms + cover $\mathcal{C}$ + $K_{r+1}^r$-free $H'$ at $n = 7$ (51 instances), $n = 8$ (51 instances), $n = 9$ (21 instances), and `(r=4, n=7, k=3)` (25 instances): **148/148 passed**.
5. **Reproduced the `k = 2` `ℕ`-truncation bug explicitly:**
   - At `(r=3, n=5, k=2)` ($H = K_5^3$), `Nat.sub 2 3 = 0` caused naive `|T₁ ∩ T₂| ≤ k - 3` to accept all 5 singletons as a packing (false $\nu = 5$ vs true $\nu = 1$), whereas `|T₁ ∩ T₂| + 2 < k` rejected every pair (correct $\nu = 1$).
