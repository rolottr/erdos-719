# Cross-Family Audit of Erdős #719 `CodimFourAndCone.lean` & Stage 5 Note (`33b4d82`)

- **Reviewer:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Audited commit:** `33b4d827e5d404528f74bf63a4eeeacb473e3aa8` (`wt/agent-c`, Codex `gpt-6.3-astra`)
- **Audited artifacts:**
  - `experiments/bank_719/lean_prep/CodimFourAndCone.lean` (631 lines)
  - `experiments/bank_719/note/erdos719_codim4.tex` (368 lines)
  - `experiments/bank_719/note/references.bib` (53 lines)
- **Overall Verdict:** **PASS — MATHEMATICALLY, NUMERICALLY, AND FORMALLY SOUND** (with two expected pre-promotion scope notes below)

---

## 1. Lean 4 Kernel Audit (`CodimFourAndCone.lean`)

- **Strict Compilation:** Extracted `33b4d82:experiments/bank_719/lean_prep/CodimFourAndCone.lean` and ran:
  ```bash
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true
  ```
  Exited `0` with **zero errors and zero warnings**. Imports only `formal.Erdos719.Definitions`.
- **Axiom & Hygiene Audit:** Zero `sorry`, zero `admit`, zero `native_decide`, zero `axiom` declarations. All 8 audited declarations (`clique_packing_iff`, `hypergraph_cover_bridge`, `matching_k_cover_bound`, `mod_n_sum_partition_k_bound`, `permutation_averaging`, `erdos_719_cone_proved`, `erdos_719_codim_three_proved`, `erdos_719_codim_four_proved`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Correctness of Boundary Handling:**
  - Uses subtraction-free `Packing k P := ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card + 2 < k`, avoiding the `ℕ`-truncation bug at `k = 2` (`2 - 3 = 0`) flagged by Stage 1 blind reviewers.
  - Handles `k = 1` (`codim_one`, `2 ≤ r`), `k = 2` (`singleton_cover_bound`, `2 ≤ r`), `3 ≤ k ≤ r - 1` (`matching_k_cover_bound` + `mod_n_sum_partition_k_bound`), `(r, n) = (3, 6)` (`oneFactor_facts` + `permutation_averaging`), `(3, 7)` (`fano_facts`), and `(4, 8)` (`affine_facts`).
  - Direct comparison witness `witness r H C = H \ complHypergraph C` (`hypergraph_cover_bridge`) proves `D.card ≤ cliqueExtremalNumber` directly without computing `C(n, k, k - 1)`.
  - Proves exact frozen targets `Erdos719.erdos_719_codim_three_stmt` (`3 ≤ r`) and `Erdos719.erdos_719_codim_four_stmt` (`3 ≤ r`).
- **Scope Note (No Overclaim):** `erdos_719_cone_proved` quantifies `r + 1 ≤ n → n ≤ 2 * r - 1` (omitting the trivial `n ≤ r` case where `H` is vacuously `K_{r+1}^r`-free and `D = H`), which matches the note's stated range `r + 1 ≤ n ≤ 2r - 1` faithfully. Promotion into `formal/Erdos719/MainTheorem.lean` proves the unrestricted `Erdos719.erdos_719_le_two_r_sub_one_stmt` (`∀ r ≥ 2, ∀ n ≤ 2r - 1`) by splitting `n ≤ r` off directly.

---

## 2. Mathematical & LaTeX Audit (`erdos719_codim4.tex` & `references.bib`)

1. **Main Theorem & Proof (Sections 1–3):**
   - Complement bijection $S \mapsto \bar S$, packing criterion $|A \cup B| > k$ (equivalent to $|A \cap B| + 2 < k$), exact cost $|D| = |H| - r\nu(H)$, and direct witness $H^* = H \setminus \{\bar Q : Q \in \mathcal{C}\}$ (eq. (2)) are completely rigorous and match the Lean proof.
   - Codimension 1 ($n = r + 1$), codimension 2 ($n = r + 2$, $\lceil (r+2)/2 \rceil \le r$ for $r \ge 2$), greedy matching (eq. (3), $2 C_k(G) \le g + s \le g + t$), $\mathbb{Z}/n\mathbb{Z}$ sum-class partition ($g \le nt$), permutation averaging (eq. (4), $g d \le \binom{n}{k-1} t$), and the three design instances (`(3,6)` perfect matching $d=3$, `(3,7)` Fano $d=7$, `(4,8)` punctured $\mathbb{F}_3^2$ $d=8$) are verified line by line.
2. **Tables & Independent Numerical Checks (Sections 4–6):**
   - **Table 4 (`n = 7..12`):** Independently recomputed all 6 Schönheim counting bounds (`11, 14, 25, 30, 47, 57`), extremal numbers $\binom{n}{4} - C$ (`23, 56, 101, 180, 283, 438`), and SA slack identities $\Delta = m + rt - C$ (`1, 3, 4, 5, 7, 7`); all 6 rows match exactly.
   - **$n = 9$ sharp ratio:** 12 affine lines on 9 points give $12g \le \binom{9}{3} t = 84t \implies g \le 7t \implies C_4 \le 4t$. Exact.
   - **$n = 11$ explicit 17-triple packing (line 276) & Gallai matching argument (lines 283–297):** Verified programmatically that all 17 listed triples (`014 .. 579`) are valid distinct 3-subsets of $\{0,\dots,10\}$ with pairwise intersections $\le 1$, giving $g \le \lfloor 165t/17 \rfloor \le 10t$. Checked the component-additive induction + Gallai hypomatchable lemma ($M \triangle M'$ even alternating path from $z$ contradicting minimal unmatched distance $d(x, y)$): completely sound, yielding $g - q \le \lceil g/2 \rceil \le 5t$.
   - **Fractional comparison (Section 7):** Parker's integral bound via complementation and Wang's fractional pair-packing bound $\nu^*_{\mathrm{pair}} \le 2t$ (with $K_4^3$ attaining $\nu^*_{\mathrm{pair}} = 2$ vs $t = C_4 = 1$) are accurately stated and clearly distinguished from four-set covering.
3. **Citations & Zero Overclaims (`references.bib`):**
   - Verified all 9 bibliography entries (`EGP66`, `Bo76`, `Ch26` `PALOMAR-2026-12-04-000016`, `Yu26` Zenodo `24766617` / DOI `10.5281/zenodo.24766617`, `Par24` `arXiv:2406.06501`, `Wa26` `arXiv:2609.35836`, `M72` `1337isnot1337/solved-conjectures#72` commit `f52a94a852`, `Bloom`, `DM` PR `#9234`).
   - Transparently scopes prior art (`r = 3` no priority claim; `k = 4, r \in \{4, 5\}` and Lean 4 formalization beyond `n \le r + 2` novel per dated Dec 17 search; general `k \ge 5, n \ge 2r` open), separates finite computations from the Lean-proved theorem, and states `Lean status` accurately as pre-promotion at commit `33b4d82` (to be updated once `formal/Erdos719/{Lemmas,MainTheorem}.lean` lands on `main`).
