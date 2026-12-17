# Bank Deliverable #4 — Stage 1 Caveat, Cross-Audit & Portability Resolution Table

- **Prepared by:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Stage 3 Commit Verified:** `0489c4a42f41871ebfcd68a3fc8903afe1ab4b77` (`wt/agent-d`)
- **Archived Reviews Consolidated:**
  - Stage 1 Blind Review #1: `reviews/bank_719_quad_gemini_1.md` (`rev-gemini-719q`)
  - Stage 1 Blind Review #2: `reviews/bank_719_quad_gemini_2.md` (`rev-gemini2-719q`)
  - Codex Cross-Audit of `QuadraticConeDraft.lean`: `reviews/bank_719_quad_codex_check.md` (`f301c6d`, PASS)
  - Codex Cross-Audit of `Erdos719QuadFinite.lean`: `reviews/bank_719_quad_finite_codex_check.md` (`6b0bd76`, PASS)
  - Codex Cross-Audit of `Erdos719ExcessR3.lean`: `main:reviews/bank_719_quad_excess_codex_check.md` (`89222be` / `d0d3250`, PASS)
  - Gemini Cross-Audit of `verify_719_quad_bank.py`: `reviews/bank_719_quad_verifier_gemini_check.md` (`8fb76dd`, PASS FOR INTEGRATION)

---

## 1. Clean `git archive` Portability Verification (`0489c4a`)

Exported `git archive 0489c4a42f41871ebfcd68a3fc8903afe1ab4b77` into a clean `/tmp/repro_719_quad` (no `.git`, no `.lake/build`, no untracked scratch; only `.lake/packages` symlinked to offline cached Mathlib `v4.34.1`) and ran `bash ./verify.sh`:

- **Exit code:** `0` (`VERIFY_OK`), total wall time `140s` (then `/tmp/repro_719_quad` removed cleanly via `shutil.rmtree`).
- **Source scan:** `19` `.lean` files (`formal/` + `Audit.lean`), zero `sorry`/`admit`/`native_decide`/`axiom`/`sorryAx`.
- **Clean from-scratch Lean build (`8,944` jobs, 0 errors/warnings):** `formal.Erdos719.QuadraticCone` (`6.4s`), `formal.Erdos719.QuadFinite` (`8.6s`), `formal.Erdos719.ExcessR3` (`9.4s`), `formal.Erdos719.MainTheorem` (`3.5s`), `Audit` (`3.2s`).
- **Axiom audit (`Audit.lean`):** `52` audited declarations (including all `18` Deliverable #4 main theorems + `4` explicit code/Witt packings) strictly within `[Classical.choice, Quot.sound, propext]`.
- **Python verifiers:** `#663`, `#195`, `#719` Bank #2/#3/#4 (`verify_719_quad_bank.py --self-test` + `--check witnesses/H3_11_1.json --cover cover3_11.json` + `check_quadratic_719.py` `5+24+20+16 = 65` declarations), and `verify_codim4.py` all passed (`ALL_CHECKS_PASSED` / `CHECK_QUADRATIC_719_OK`).

---

## 2. Stage 1 Caveat & Cross-Audit Resolution Matrix

| # | Caveat / Audit Finding (Source) | Status | Resolution in Code / Formal Lean (`0489c4a`) & Paper Sync Plan (`paper/erdos719_quadratic_cone.tex`) |
|---|---|---|---|
| 1 | **`5 ≤ r ≤ 17` dominated by `n ≤ 2r`; strict gain starts at `r = 18`** (`gemini_1` Claim 1.4, `gemini_2` Sec. 2) | **Resolved** | `formal/Erdos719/MainTheorem.lean` keeps `erdos_719_le_two_r` (`r ≥ 2, n ≤ 2r`), `erdos_719_linear_127_40` (`r ≥ 5`), and `erdos_719_quadratic_cone` (`r ≥ 5`) together; `Erdos719QuadraticDef.lean` proves exact crossover (`r = 17` vs `r = 16`, `r = 24` tie at `n = 69`, strict domination of `4047/1120` from `r = 25`). Already documented in `89222be:experiments/bank_719_quad/note/erdos719_quadratic_cone.tex` (strict gain over `2r` from `r = 18` and over `(127r - 393)/40` from `r = 23`); carry verbatim into `paper/erdos719_quadratic_cone.tex`. |
| 2 | **Integer `⌊r ln r⌋` passes at `r = 27` vs real `r ln r` at `r = 28`** (`gemini_1` Claim 1.4, `codex_check.md`) | **Resolved** | `verify_719_quad_bank.py --self-test` explicitly reports both (`real_r_log_r: 28`, `floor_r_log_r: 27`, `three_r: 25`), matching the table in `note/erdos719_quadratic_cone.tex` (`L165–176`: `8(87) = 696 ≤ 700` at `r = 27`, while `27 ln 27 ≈ 88.99` fails at `n = 89`). Keep exact table in `paper/erdos719_quadratic_cone.tex`. |
| 3 | **SDP Term 2 (`proof['int']`) computes `12((d - i)^2 + i) ≥ 0` rather than Round 3 prose `12(d - i)(d - i - 1)`** (`gemini_1` Claim 3.4, `gemini_2` Sec. 4, `verifier_gemini_check.md`) | **Resolved** | Benign prose discrepancy: `12((d - i)^2 + i) ≥ 0` holds unconditionally for all `i ≥ 0`, AND direct inspection across all 4 proofs (`proof{11_38,11_41,12_50,12_59}.json`) confirms all `38/38` `proof['int']` weights (`9 + 9 + 10 + 10`) are identically `0`. Documented accurately in `verify_719_quad_bank.py` (`L692`) and corrected in `note/erdos719_quadratic_cone.tex` (`L552–554`); preserve verbatim in `paper/erdos719_quadratic_cone.tex`. |
| 4 | **Un-replayed `t = 7` (`n = 12`, `935,903`) and `t = 8` (`n = 11`, `6,966,161`) C++ pure searches** (`gemini_1` Claim 2.4, `gemini_2` Sec. 5) | **Resolved** | Clearly separated from stdlib-replayed results (`t ≤ 6` `32,660` types in `verify_719_quad_bank.py`, `4` Flag-Gram SDPs, convexity arithmetic): **neither `t = 7` nor `t = 8` pure C++ search is required for unconditional primal `min Δ = 0` at `(3, 11)` and `(3, 12)`**, which uses only `t ≤ 6` + Flag-Gram (`t ≥ 7`). Already separated in `89222be:note/erdos719_quadratic_cone.tex`; retain strict separation in `paper/erdos719_quadratic_cone.tex`. |
| 5 | **Covering lower bounds (`c311.txt` SAT, `[ARS90]` citations for `(4,11),(5,11),(5,12)`) vs upper covers** (`gemini_1` Claim 2.5, `gemini_2` Sec. 5) | **Resolved** | `verify_719_quad_bank.py` verifies all `6` explicit upper covers (`63, 84, 84, 100, 176, 132`) from scratch and labels `c311.txt` / `[ARS90]` (`84, 96, 165`) explicitly as external lower inputs. Moreover, `min Δ = 0` depends **only** on the verified upper covers (and for `r ≥ 4`, pure `τ ≤ rt` needs no cover at all). Pure-kernel Lean (`formal/Erdos719/ExcessR3.lean`) independently certifies `ex_3(9, K_4^3) ≥ 54`, `ex_3(10, K_4^3) ≥ 75`, `ex_3(11, K_4^3) ≥ 102`, and `ex_3(12, K_4^3) ≥ 136`. Retain explicit attribution in `paper/erdos719_quadratic_cone.tex`. |
| 6 | **Missing auxiliary files in Stage 1 snapshot bundle (`checks.txt`, `cleanup.txt`, `SHA256SUMS_g_r3`, `links.py`, `orbits.py`)** (`gemini_1` Claim 3.7, `gemini_2` Sec. 5) | **Resolved** | In the main repository (`0489c4a`), `experiments/deep_b_719/agent_g_r3/checks.txt`, `SHA256SUMS_g_r3` (`67/67 OK`), and the standalone stdlib verifier `experiments/bank_719_quad/verify_719_quad_bank.py` (which enforces an exact line-by-line match against `checks.txt`) are all present and wired into `verify.sh`. Regeneration scripts for un-replayed C++/SAT artifacts remain explicitly scoped as external provenance. |
| 7 | **Pre-Stage-3 Lean coverage (`719_definitions.lean` had defs only; drafts duplicated spec names & lived outside `formal/`)** (`gemini_1` Claim 3.7, `codex_check.md`, `finite_codex_check.md`, `excess_codex_check.md`) | **Resolved** | **Stage 3 (`0489c4a`) promoted all 3 pure-kernel Lean modules into `formal/Erdos719/{QuadraticCone,QuadFinite,ExcessR3}.lean`**, moved `erdos_719_quadratic_cone_stmt` / `erdos_719_three_r_ge_25_stmt` into `formal/Erdos719/Definitions.lean` (`rfl` parity in `Erdos719QuadraticDef.lean`), proved **all 7 finite cases `(3,8), (3,9), (4,10), (4,11), (5,11), (5,12), (6,12)` unconditionally with zero external `ex_r_n` hypotheses**, added cover-free/density-free `(3,10)` (`t ∉ {4,5}`), `(3,11)` (`t ∉ {4..9}`), `(3,12)` (`t ∉ {4..12}`) reductions, registered all modules in `lakefile.toml`, audited `52` declarations in `Audit.lean`, and wired everything into `verify.sh` (`VERIFY_OK`). **Expected Stage 5 paper sync (`paper/erdos719_quadratic_cone.tex`):** update Section 5/Lean citations from draft paths (`QuadraticConeDraft.lean` @ `220940b`, `Erdos719QuadFinite.lean` @ `14bbb57`, `Erdos719ExcessR3.lean` @ `8fb76dd`) to promoted `formal/Erdos719/{Definitions,QuadraticCone,QuadFinite,ExcessR3,MainTheorem}.lean`, `Audit.lean` (`52` declarations), and `bash ./verify.sh` (`VERIFY_OK`). |
| 8 | **Minor prose nits (`r = 2, n = 5` `\|Q\| = 1` phrasing; `r = 5` `4t` vs `5t`; `read_json` `parse_constant` hygiene)** (`gemini_2` Sec. 1 & 3, `verifier_gemini_check.md`) | **Resolved / Benign** | Zero mathematical or soundness impact: `\|Q\| = 1` trivially has `τ = 1 ≤ 2`, `4t < 5t` cleanly closes Erdős #719 at `(5,11)` & `(5,12)` (already proved unconditionally in `formal/Erdos719/QuadFinite.lean`), and `NaN`/`Infinity` are rejected downstream with exit code `1` by `type(x) is int`. |

---

## 3. Summary Verdict

Every mathematical, computational, formal-kernel, and portability caveat raised across both blind Stage 1 reviews (`rev-gemini-719q`, `rev-gemini2-719q`) and all four bilateral cross-audits (`codex_check`, `finite_codex_check`, `excess_codex_check`, `verifier_gemini_check`) is resolved at `0489c4a`. The repository is ready for Stage 4 final Codex audit of `formal/` and Stage 5 sync of `experiments/bank_719_quad/note/erdos719_quadratic_cone.{tex,pdf}` to `paper/erdos719_quadratic_cone.{tex,pdf}`.
