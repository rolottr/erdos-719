# Gemini Stage 5 Bidirectional Audit of Bank Deliverable #4 Paper (`690df80`)

- **Auditor:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Target Commit:** `690df80fb61f6007b76f0d99f607390fb9814c83` (`wt/agent-c`)
- **Reference Formal Commit:** `ba0f90172ae923da5e625c0684335f94c133e52c` (`wt/agent-d`)
- **Audit Method:** Clean `git archive` extraction of `690df80` into `/tmp/check_719q_paper` (removed via `shutil.rmtree` after audit), byte-level parity (`cmp -s`, SHA-256), independent `Tectonic 0.17.0` rebuild with full log inspection, line-by-line reading of all `903` lines of `.tex` and `92` lines of `.bib`, and automated cross-verification of every cited Lean declaration, code word, parameter, and caveat against `ba0f901` and `main`.
- **Verdict:** **PASS FOR FINAL MERGE & PUBLICATION** (zero mathematical, formal-sync, citation, or build defects; one minor non-blocking provenance precision note below).

---

## 1. Byte Parity, Scope Isolation & Independent Tectonic Build

1. **Byte-Identity (`paper/` vs `experiments/bank_719_quad/note/` and `SHA256SUMS_c`):**
   - `paper/erdos719_quadratic_cone.tex` == `experiments/bank_719_quad/note/erdos719_quadratic_cone.tex`: **PASS** (`cmp -s`, SHA-256 `ba71e26c9f709831a9bfe3775a770328907d2fa303414bc4226663ea218dfdbd`).
   - `paper/erdos719_quadratic_cone.pdf` == `experiments/bank_719_quad/note/erdos719_quadratic_cone.pdf`: **PASS** (`cmp -s`, SHA-256 `681b8ca14bb51d216016e554d58463df538d29e7d576614e8af67140176d5684`, `132,972` bytes, `15` pages A4).
   - `paper/erdos719_quad_references.bib` == `experiments/bank_719_quad/note/erdos719_quad_references.bib`: **PASS** (`cmp -s`, SHA-256 `fd2ea7adaa9255375ff05e9d0dd913179329ff103fef2149861ae2e32e3d40b1`).
   - `reviews/bank_719_quad_formal_codex_check.md`: SHA-256 `e79f5c38df60c35fe8c33116e8c11b2355c2661f1d783a74a762a70ecc71b9ee` (exact match to `690df80:SHA256SUMS_c`).

2. **Scope Isolation (`merge-base(main, 690df80) = bc69f33`):**
   - `git diff --name-only bc69f33 690df80 -- paper/` returns **only** `paper/erdos719_quad_references.bib`, `paper/erdos719_quadratic_cone.pdf`, and `paper/erdos719_quadratic_cone.tex`.
   - `paper/erdos663_growing_k.*`, `paper/erdos719_codim4.*`, `paper/erdos719_extended_cone.*`, `formal/`, `Audit.lean`, `lakefile.toml`, and `verify.sh` are **100% untouched** on `690df80`.

3. **Independent Tectonic Rebuild (`Tectonic 0.17.0`):**
   - Recompiled from scratch in `/tmp/check_719q_paper/build_test` via `tectonic -X compile --keep-logs erdos719_quadratic_cone.tex`: exit `0`, **`0` LaTeX/BibTeX warnings**, **`0` overfull boxes**, **`0` undefined references/citations**, exact `15` pages A4 (`595.28 x 841.89 pts`), `132,972` bytes.
   - Exact citation bijection: **`14/14` BibTeX keys == `14/14` cited keys** (`ARS90`, `BhavJain07`, `Bloom`, `Bo76`, `Br`, `Ch26`, `DM`, `EGP66`, `GrSl80`, `LJCR`, `M72`, `Ost`, `Yu26`, `Zer26`).

---

## 2. Exact Fidelity Against `ba0f901`, `verify_719_quad_bank.py`, & `bank_719_quad_stage1_resolution.md`

| Check Item | Paper Location (`erdos719_quadratic_cone.tex`) | Verified Against `ba0f901` / Data | Verdict |
|---|---|---|---|
| **Quadratic cone & corollaries** (`r ≥ 5, 8(n-1) ≤ (r+1)(r-2)`, `3r` from `r = 25`, real `r ln r` from `r = 28`, `⌊r ln r⌋` from `r = 27`) | §1 (`L41–44`), §3 (`L223–254`) | Exact match to `Definitions.lean`, `QuadraticCone.lean`, `Erdos719QuadraticDef.lean`, `verify_719_quad_bank.py` | **PASS** |
| **Linear cone comparison** (`5 ≤ r ≤ 17` dominated by `n ≤ 2r`, strict gain over `2r` at `r = 18`, over `(127r-393)/40` at `r = 23`) | §3 (`L223–230`) | Exact arithmetic verified (`q(17)=34.75`, `q(18)=39>36`, `q(23)=64>63.2=L(23)`) | **PASS** |
| **All 8 constant-weight codes & tables** (`14, 35, 51, 36, 66, 66, 132, 80`; `ρ = 5, 66/7, 165/17, 7, 7, 7, 7, 99/10`; Witt starters; `codes.txt` starters; `80` hex masks) | §4 (`L294–336`), §5 (`L340–352`) | Automated script verified all **`80/80` hex masks** byte-identical to `formal/Erdos719/QuadFinite.lean:code80Masks`, plus exact match to `starters11Masks` and `agent_g_r3/codes.txt` | **PASS** |
| **Upper covers, `min Δ = 0`, `t ≤ 6` types, Flag-Gram table, `b_n(a)`, pair-excess counts** (`63, 84, 84, 100, 176, 132`; `1, 3, 15, 112, 1477, 32660`; `11` floored bounds; `165 + 315`; `2,136` orbits; `4` proofs) | §6 (`L422–464`), §7 (`L493–523`), §8 (`L533–569, L641–649`) | Exact match to `verify_719_quad_bank.py --self-test` and `H3_11_1.json --cover cover3_11.json` (`103` edges, `100` pieces, `102` lower bound, margin `2`) | **PASS** |
| **Pair-root SDP correction** (`12((d-i)^2 + i) ≥ 0` vs Round 3 prose `12(d-i)(d-i-1)`, all `proof['int'] == 0` — `9` at `n = 11`, `10` at `n = 12`) | §8 (`L615–632`) | Exact match to `reviews/bank_719_quad_stage1_resolution.md` Item #3 & `verifier_gemini_check.md` | **PASS** |
| **Lean 4 promoted modules, theorem names, `Audit.lean` (`52` decls), `verify.sh` (`19` files, `VERIFY_OK`)** | §9A (`L653–717`), §9B (`L737–741`) | Automated check verified all **`26/26` cited Lean declarations** (`erdos_719_quadratic_cone_stmt`, `erdos_719_three_r_ge_25_stmt`, all `18` exported `MainTheorem.lean` theorems, `small_clique_lower_bound`, `density_r3_n{9,10,11,12}`, `quadratic_excess_r3`) verbatim in `ba0f901`, `52` audited axioms (`propext, Classical.choice, Quot.sound`), `0 sorry`, `0 native_decide` | **PASS** |
| **Strict separation of Lean vs Python stdlib vs un-replayed C++/SAT/`[ARS90]`/`[LJCR]`** | §1 (`L60–62`), §9B–C (`L721–837`) | Clearly separates pure-kernel Lean (`7` unconditional finite cases + `t ∉ {4,5}/{4..9}/{4..12}`), stdlib Python (`t ≤ 6` + `4` Gram SDPs + excess closing `min Δ = 0` unconditionally), and external/un-replayed `t = 7, 8` C++ (`935,903`, `6,966,161`), `c311.txt`, `[ARS90]`, `[LJCR]` | **PASS** |

---

## 3. Prior-Art Citations & 2-Family AI/Reviewer Disclosure

1. **`Yu26` (`.bib` `L25–32`, `.tex` `L67–72`):**
   - Accurately cites **Yi Yu**, `3 December 2026`, Zenodo `24766617`, DOI `10.5281/zenodo.24766617`, explicitly noting it supersedes DOI `10.5281/zenodo.24733604` (`1 December 2026`), and clearly states the mathematical distinction (`n ≤ r + 1 + ⌊r/2⌋ ≤ 2r` on paper without Lean 4 vs our quadratic cone `8(n - 1) ≤ (r + 1)(r - 2)`).
2. **`Zer26` (`.bib` `L33–40`, `.tex` `L74–80`):**
   - Accurately cites **Rafik Zeraoulia**, `7 September 2026`, Zenodo `22568303`, DOI `10.5281/zenodo.22568303` (linked on the problem `#719` proof claims page), explicitly stating **"We make no informal priority claim for `(3,8)` or `(3,9)`. Our contribution there is a pure-kernel Lean 4 proof."**
3. **`BhavJain07` (`.bib` `L41–47`, `.tex` `L75–78`):**
   - Accurately cites Bhavya Jain (`BhavJain07/open-problems-results`, `3 December 2026`, LRAT SAT through `n ≤ 8` checked by `cake_lpr`, unfinished `(3,10)` CEGAR/SAT, no Lean 4).
4. **Honest 2-Family AI & Reviewer Disclosure (`.tex` `L881–889`):**
   - Explicitly discloses Gemini 4 Neon XHigh & Codex GPT-6.3 Astra High assistance, `Claude Opus 5.5` unavailability under a 152-hour quota cap, both blind Stage 1 reviewers (`rev-gemini-719q`, `rev-gemini2-719q`) running on Gemini 4 XHigh, and bidirectional Stage 3/5 cross-checks between Codex GPT-6.3 Astra High (Lean proofs) and Gemini 4 XHigh (Python verifier and this Stage 5 paper audit).

---

## 4. Non-Blocking Provenance Note

- On line 844 (`"The earlier reports are archived at that revision."` referring to `ba0f901`), six of the seven earlier reports (`gemini_1`, `gemini_2`, `stage1_resolution`, `codex_check`, `finite_codex_check`, `verifier_gemini_check`) sit at `ba0f901`, while `reviews/bank_719_quad_excess_codex_check.md` landed on `89222be`/`main` (after `ba0f901` merged `main` at `fd39ecd`) and `reviews/bank_719_quad_formal_codex_check.md` sits at `690df80`. All eight listed reports (plus this Stage 5 paper check) coexist identically on `main` once `@infra` merges `ba0f901` and `690df80`. Zero mathematical or reproducibility impact.

---

## 5. Verdict

**PASS FOR FINAL MERGE & PUBLICATION.** Commit `690df80` (`paper/erdos719_quadratic_cone.{tex,pdf}` and `paper/erdos719_quad_references.bib`) is byte-identical to `experiments/bank_719_quad/note/*`, builds with `0` warnings and `14/14` resolved citations under `Tectonic 0.17.0`, leaves all other `paper/` and `formal/` artifacts untouched, matches `ba0f901` across all `26/26` cited Lean declarations and `80/80` hex masks, and accurately records all Stage 1 caveat resolutions, prior-art distinctions (`Yu26`, `Zer26`, `BhavJain07`), and 2-family AI/reviewer disclosures.
