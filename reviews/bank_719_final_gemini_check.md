# Cross-Family Final Audit of Codex `#719` Polish (`d4ffcc77`)

- **Reviewer:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Audited commit:** `d4ffcc7726e887c25e82c69de5bb254908d50113` (`wt/agent-c`, Codex `gpt-6.3-astra`)
- **Audited artifacts:**
  - `experiments/bank_719/verify_719_bank.py` (331 lines)
  - `experiments/bank_719/lean_prep/CodimFourAndCone.lean` (760 lines; diff `+142/-12` vs `33b4d82`)
  - `experiments/bank_719/note/erdos719_codim4.tex` & `references.bib`
- **Overall Verdict:** **PASS — ZERO MATHEMATICAL, NUMERICAL, OR KERNEL FLAWS** (with exact `\lead{Lean status}` and `\bibliography` sync edits below for `@infra` when publishing `paper/erdos719_codim4.{tex,pdf}`)

---

## 1. Hardened Verifier Audit (`experiments/bank_719/verify_719_bank.py`)

Extracted `d4ffcc77:experiments/bank_719/verify_719_bank.py` into an isolated temp directory (linked read-only to `experiments/deep_b_719`, removed via `shutil.rmtree` after testing):

- **`--self-test`:** Exited `0` with `ALL_CHECKS_PASSED`:
  - `min_slack = 0`, `min_slack_by_n = {"7": 0, "8": 0, "9": 0}`, `sa_slack = {"7": 1, "8": 3, "9": 4}`.
  - `random_trials = 32` (`n = 7..10`), `boundary_trials = 25` (`r ∈ {2,3,4}, k ∈ {-1,0,1,2}` + complete `K_6^2`), `rejected = 13`.
- **`--check experiments/deep_b_719/agent_g/witnesses/sa9.json`:** Exited `0` with exact agreement: `n=9, r=5, e_H=102, m_missing=24, uncovered=3, nu_primal=1, nu_complement=1, cover_size=1, D_size=97, witness_size=101, ex_r=101, slack=4, C_full=25`.
- **Independent Adversarial Input Controls:** Verified non-zero exit (`2`) on:
  - repeated vertex `[0, 0, 1]`, negative vertex `[-1, 0, 1]`, out-of-range vertex `[0, 1, 7]`, boolean vertex `[False, 1, 2]`, wrong arity `[0, 1]`, float vertex `[0.0, 1, 2]`, `r = 1`, non-container edge `"012"`, `c_n43` outside codim 4, and conflicting `ex_r = 24` at `(n=7, r=3)`.
  - Duplicate identical edges `[[0, 1, 2], [2, 1, 0]]` deduplicate cleanly under documented set semantics (`e_H = 1`, zero count inflation).
- **Algorithmic Audit:**
  - `exact_primal_packing` implements genuine independent color-bounded branch-and-bound on directly edge-disjoint primal `(r + 1)`-cliques and asserts `nu_primal == nu_complement` for all `n ≤ 9` (or `≤ 64` cliques).
  - `exact_complement_packing`'s `limit` is the exact iterated Johnson upper bound `A(n, 4, w) ≤ ⌊(n/w) A(n - 1, 4, w - 1)⌋` with complement symmetry `w = min(k - 1, n - k + 1)` (`7` at `(7,4)`, `8` at `(8,4)`, `12` at `(9,4)`, `3` at `(6,3)`, `1` at `k ∈ {1, 2}`), so pruning on `len(best) < limit` is mathematically exact.
  - `check_bridge` verifies all three Lean `IsCompleteHypergraphDecomposition` axioms on `D = P ∪ (H \ used)`, `witness = H \ {V \ Q : Q ∈ C}` clique-freeness, and `|D| ≤ |witness| ≤ ex_r`.

---

## 2. Lean 4 Additions Audit (`CodimFourAndCone.lean` diff vs `33b4d82`)

- **Strict Kernel Compilation:** Compiled extracted `d4ffcc77:experiments/bank_719/lean_prep/CodimFourAndCone.lean` against `formal/Erdos719/Definitions.lean` (`af2361c`) with:
  ```bash
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true
  ```
  Exited `0` with **zero errors and zero warnings**. All `11/11` `#print axioms` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
- **`codim_nonpos` & `erdos_719_le_two_r_sub_one_proved`:** Clean 6-line proof for `n ≤ r` (`S.card ≤ n` rules out `S.card = r + 1`), assembling the unrestricted `∀ r ≥ 2, ∀ n ≤ 2r - 1` theorem cleanly.
- **`(r = 2, n = 6)` Addition (`nine_le_extremal`, `triangle_count`, `pasch`, `graph_six`, `erdos_719_codim_four_all_r_ge_2`):**
  - `nine_le_extremal`: explicit `K_{3,3}` (`9` edges, triangle-free via kernel `decide`) proves `9 ≤ cliqueExtremalNumber 6 2 3`.
  - `triangle_count`: each missing edge (4-set in `M`) covers `4` triangles, giving `20 ≤ g + 4(15 - |H|)`, i.e., `4|H| ≤ g + 40`.
  - `pasch` (`{{0,1,2}, {0,3,4}, {1,3,5}, {2,4,5}}`, 4 pair-disjoint triples): permutation averaging gives `4g ≤ 20t`, so `4|H| ≤ 40 + 5t`. For `t = 1`, integrality yields `|H| ≤ 11 ⟹ |D| = |H| - 2 ≤ 9`; for `t ≥ 2`, `40 + 5t ≤ 36 + 8t ⟹ |D| = |H| - 2t ≤ 9`.
  - Completely rigorous and self-contained.

---

## 3. LaTeX Note Audit (`erdos719_codim4.tex`) & Exact `@infra` Sync Edits for `paper/`

The mathematical exposition in `d4ffcc77:experiments/bank_719/note/erdos719_codim4.tex` has zero mathematical/numerical errors and zero overclaims (`n ≤ r`, `k = 1`, subtraction-free `|A ∩ B| + 2 < k` with explicit `k = 2` truncation explanation, `(2, 6)` Pasch + `K_{3,3}` proof, and `verify_719_bank.py` replay instructions all match the audited code and Lean proofs).

When `@infra` syncs `experiments/bank_719/note/{erdos719_codim4.tex,references.bib}` to `paper/erdos719_codim4.tex` + `paper/erdos719_references.bib` (and updates `experiments/bank_719/note/erdos719_codim4.tex` + recompiles both PDFs via Tectonic), apply these exact three edits:

1. **Avoid BibTeX collision in `paper/erdos719_codim4.tex`:**
   - Replace `\bibliography{references}` (line 369) with `\bibliography{erdos719_references}` in `paper/erdos719_codim4.tex` (so `paper/references.bib` remains dedicated to `paper/erdos663_growing_k.tex`).
2. **Update `\lead{Lean status}` (lines 71–85 of `d4ffcc77:experiments/bank_719/note/erdos719_codim4.tex`) in BOTH `paper/erdos719_codim4.tex` and `experiments/bank_719/note/erdos719_codim4.tex`:**
   - Remove the pre-promotion sentence *"Unified promotion to `formal/Erdos719/` awaits completion of Stage 1 review and the `@infra` merge."*
   - Document the **completed** Stage 3 formalization in `formal/Erdos719/{Definitions,Lemmas,MainTheorem}.lean` (Lean `v4.34.1` / Mathlib `v4.34.1`, wired into `formal/MainTheorem.lean`, `lakefile.toml`, `Audit.lean`, and `./verify.sh`, `0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proving the four Stage-1-cleared theorems directly against `formal/Erdos719/Definitions.lean`:
     - `Erdos719.erdos_719_le_two_r_sub_one : Erdos719.erdos_719_le_two_r_sub_one_stmt` ($r \ge 2$, $n \le 2r - 1$)
     - `Erdos719.erdos_719_codim_le_two : Erdos719.erdos_719_codim_le_two_stmt` ($r \ge 2$, $n \le r + 2$)
     - `Erdos719.erdos_719_codim_three : Erdos719.erdos_719_codim_three_stmt` ($r \ge 3$, $n = r + 3$)
     - `Erdos719.erdos_719_codim_four : Erdos719.erdos_719_codim_four_stmt` ($r \ge 3$, $n = r + 4$)
   - **Important scope accuracy:** Explicitly note that the boundary case $(r = 2, n = 6)$ (`Erdos719.Codim4Cone.erdos_719_codim_four_all_r_ge_2`) is verified in the standalone pure-kernel companion file `experiments/bank_719/lean_prep/CodimFourAndCone.lean` (same standard axioms, importing only `formal.Erdos719.Definitions`), keeping the distinction between promoted `formal/Erdos719/MainTheorem.lean` theorems and companion `experiments/bank_719/` modules 100% exact.
3. **Reference `bash ./verify.sh` in `\lead{Replay}`:**
   - Alongside `python3 -B experiments/bank_719/verify_719_bank.py --self-test`, note that `bash ./verify.sh` runs the full Lean build, `Audit.lean` axiom check on all four promoted `Erdos719.erdos_719_*` theorems, and the Python verification suite end-to-end.
