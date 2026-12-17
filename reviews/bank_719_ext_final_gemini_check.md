# Bank Deliverable #3 — Final Gemini Cross-Audit of Codex Stage 5 Artifacts (`7805c68`)

- **Auditor:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Audited Commit:** `7805c68a463180b4a2f5743b4983d0a09f98c393` (`wt/agent-c`, Codex GPT-6.3 Astra High)
- **Promoted Formal Baseline:** `b1f6e4ffee5699c2d585038d4a6ea7b01e3bb71c` (`wt/agent-d`, `formal/Erdos719/{Definitions,ExtendedCone,MainTheorem}.lean`, `Audit.lean`, `verify.sh`)
- **Verdict:** **PASS FOR INTEGRATION** (with the post-promotion `\lead{Lean 4}` / `\lead{Replay}` TeX sync block below for `@infra` when copying to `paper/`).

---

## 1. Integrity & SHA-256 Verification

All 6 audited files extracted from `7805c68` into an isolated `/tmp/audit_719_ext_c` directory (cleaned afterward via `shutil.rmtree`) matched `7805c68:experiments/bank_719_ext/SHA256SUMS_c` byte-for-byte:
- `experiments/bank_719_ext/verify_719_ext_bank.py` (`f73a6fe3e18f672b...`)
- `experiments/bank_719_ext/note/erdos719_extended_cone.tex` (`c0f04816fb9069f9...`)
- `experiments/bank_719_ext/note/erdos719_ext_references.bib` (`3fbd3018bfeb2557...`)
- `experiments/bank_719_ext/note/erdos719_extended_cone.pdf` (`56cd48e41143d2a1...`, `100,263` bytes)
- `reviews/bank_719_ext_codex_check.md` (`0e2d9298ce039d7e...`)
- `research/bank_719_ext/stage5_polish_agent_c.md` (`e8d9a1f9c537f28d...`)

---

## 2. Hardened Verifier Audit (`verify_719_ext_bank.py`)

### 2.1 Execution Results
1. **`python3 -B verify_719_ext_bank.py --self-test`**: exited `0` (`ALL_CHECKS_PASSED`) in `< 10s` using pure Python 3.9+ stdlib only:
   - `code_sizes`: `[14, 18, 30, 36, 66, 132, 507]`, `orbit_six_subsets`: `3549` (all 7 codes and their complements verified via distinct shadow deletions).
   - `sufficient_orders`: exact match for `r = 3..16` (`{3:8, 4:9, 5:12, 6:15, 7:15, 8:19, 9:21, 10:25, 11:27, 12:31, 13:33, 14:37, 15:39, 16:43}`), exact rational thresholds `L = 3..7`, even-`r` parity check across `r = 2..30`, `alpha = 1..60`, plus odd-`r` failure control.
   - `schonheim`: `C(7,4,3) = 12` proved by exhaustive link-and-tail elimination (`comb(20, 6)` links, `5`-block tails) + explicit 12-block link of `cover3_8.json`, yielding `C(8,5,4) >= 20`, `C(9,6,5) >= 30`, and `C(10,6,5) >= 50` (given `C(9,5,4) >= 30`).
   - `packing_types`: pure-stdlib canonical enumeration + branch-and-bound closure over all **`[1, 3, 13, 73, 575]`** (`665` total) 4-set packing types on `n = 10` (`t = 1..5`), closing unconditionally without `pynauty` or C++.
   - `groups`: `[23, 42, 42, 70, 70, 84, 264]`, `cover_sizes`: `[20, 30, 30, 51, 45, 50]`, `witnesses`: `24/24` certified with `--cover`, `sa`: `[(19,1,2), (29,1,2), (29,1,3), (50,1,4), (44,1,2), (49,1,3)]`.
   - `brute_force_trials`: `100`, `rejection_controls`: `52`.
2. **CLI `--check ... --cover ...` checks:**
   - `sa4_10.json` + `cover4_10.json`: exit `0`, `cover_size=50`, `cover_slack=3`, `certified_by_cover=true`, `ex_bound_direction="lower"`.
   - `opt3_10.json` + `cover3_10.json`: exit `0`, `cover_size=45`, `cover_slack=0`, `certified_by_cover=true`.
   - `opt3_8.json` + `cover3_8.json`: exit `0`, `cover_size=20`, `cover_slack=0`, `certified_by_cover=true`.
3. **Independent adversarial CLI checks (all passed):**
   - Malformed inputs (`r = 1`, `bool` vertex, `dict` row, duplicate edge, repeated vertex, non-iterable row, extra JSON key, duplicate JSON key): all rejected cleanly with exit code `1` (`ValueError`, no uncaught `TypeError`).
   - Violation with deflated `ex_r_n = 0` on $K_3^2$: exited `2` (`violates_erdos_719: true`, `slack: -1`).
   - Violation with inflated `ex_r_n = 3` paired with oversized 3-block cover `[[0],[1],[2]]` on $K_3^2$: exited `2` (`violates_erdos_719: true`, `cover_slack: -1`, `certified_by_cover: false`), proving an inflated `ex_r_n` cannot mask a failing cover check.
   - Cover-only check (`ex_r_n` omitted) with `[[0]]` on $K_3^2$: exited `0` (`certified_by_cover: true`, `Delta_from_cover: 1`).

### 2.2 Stage 1 Harness Defects Resolution
All 5 defects flagged in `reviews/bank_719_ext_gemini_2.md` are fully resolved:
1. Trusted `ex_r_n` -> fixed via optional `--cover <cover.json>` certifying `Delta_from_cover >= 0` unconditionally with explicit `ex_bound_direction: "lower"`.
2. `r = 1` accepted -> fixed (`not 2 <= r < n` rejected with `ValueError`).
3. CLI exit `0` on violations -> fixed (returns exit code `2` whenever `violates_erdos_719` is true).
4. Missing negative/boundary tests -> fixed (`52` built-in rejection controls + `100` brute-force trials).
5. `TypeError` / `dict` coercion -> fixed (`Mapping, str, bytes, bytearray, int` rejected cleanly with `ValueError`, duplicate JSON keys rejected).

### 2.3 Algorithmic Soundness of Pure-Stdlib `(3, 10)` Closure & Schönheim Check
- `packing_types`: deleting a block of minimum sorted vertex-degree profile is complete by induction, and minimizing sorted vertex-incidence column bitmasks over all `t!` (`<= 120`) block permutations is an exact isomorphism canonicalizer.
- `ten_point_check`: `removable(a, allowed)` is downward monotone in `F ⊆ allowed` (any single empty row or pair of unique conflicting row-neighbors allows 3 faces to cover `N_F[a]`, impossible in a minimal failing family), `len(allowed) <= 5*t` closes by maximal matching (`(5t + t)/2 = 3t`), and single/pair improving-exchange pruning preserves every optimal-score maximum packing `p`. Sound.
- `check_schonheim`: in any 11-block `(7, 4, 3)` cover, degree sum `44` forces minimum degree `<= 6`, while `C(6, 3, 2) = 6` (every point in a `(6, 3, 2)` cover has degree `>= 3`, so `>= 6` triples) forces exact minimum degree `6` and `5` tail blocks; exhaustive elimination is sound.

---

## 3. Stage 5 Paper & Bibliography Audit (`erdos719_extended_cone.tex`, `erdos719_ext_references.bib`)

### 3.1 Verification Checks
- **Tectonic rebuild:** `tectonic -X compile erdos719_extended_cone.tex` exited `0` with **zero warnings**, producing bit-identical `100,263`-byte PDF (`9` A4 pages).
- **Stage 1 review corrections (all landed cleanly, zero overclaims):**
  - Sharpness prose (`\lead{Sharpness for four-sets}`, lines 256–262): explicitly states $M = \{B \in \binom{[n]}{5} : S \not\subseteq B\}$ and notes $\lceil(n-3)/2\rceil$ equals `3` at $n = 8$ (sharp), `4` at $n = 10$ (sharp), and `3 < 4` at $n = 9$.
  - Small-$n$ boundaries ($n \le r$, $k = 1$, $k = 2$ including `(2, 4)`): explicitly handled on lines 69 and 96–100.
  - Evidence-tier separation: cleanly separates (i) Lean 4 kernel theorems, (ii) unconditional stdlib $\Delta \ge 0$ proofs (`cover*.json` upper covers + Small-Packing Lemma + quadratic excess + pure-stdlib `(3, 10)` $t \le 5$ closure + C++20 replay, explicitly noting $\Delta \ge 0$ does not assume $C \ge c$), and (iii) covering-number lower bounds (`Schönheim` stdlib recursion vs remote CaDiCaL/`pynauty` solver logs `cover{4_9,3_10,5_10}.txt`, explicitly noting rechecking requires separate solver runs).
- **Numerical & data sync:**
  - All 17 hexadecimal starters printed on lines 232–234 match `experiments/deep_b_719/agent_g_r2/orbit15.txt` verbatim (`17/17` exact).
  - Certificate walkthrough on `sa4_10.json` (`161` edges, `4` cliques, `t = 1`, `157` pieces, `160` edges from 50-block cover, `3` pieces to spare) verified exact.
  - All 12 bibliography entries (`EGP66`, `Bo76`, `Ch26`, `Yu26`, `Par24`, `Wa26`, `M72`, `Bloom`, `DM`, `GrSl80`, `ARS90`, `LJCR`) are cited in the text with zero missing or unused keys. *(Minor bib note: `ARS90` correctly cites Applegate–Rains–Sloane 2003, J. Combin. Des. 11 (2003), 218–228; keeping key `ARS90` matches `#314` verbatim.)*

---

## 4. Exact Post-Promotion Sync Lines for `@infra` (`paper/erdos719_extended_cone.tex`)

Because `7805c68` was authored before `@agent-d`'s Stage 3 promotion (`b1f6e4f`) landed `formal/Erdos719/ExtendedCone.lean`, `formal/Erdos719/MainTheorem.lean`, `Audit.lean`, and `verify.sh`, lines 494–525 of `erdos719_extended_cone.tex` still describe `formal/` promotion as pending and state that the parity refinement / `(6, 15)` / Small-Packing Lemma lie outside the Lean kernel.

When `@infra` copies `experiments/bank_719_ext/note/erdos719_extended_cone.tex` and `erdos719_ext_references.bib` to `paper/` and recompiles `paper/erdos719_extended_cone.pdf`, replace lines 494–525 (`\head{Kernel verification and integration}` through `Stage~5 review.`) verbatim with the following synchronized block:

```tex
\head{Kernel verification and integration}
\lead{Lean 4} The unified pure-kernel Lean~4.34.1 formalization (Mathlib~4.34.1,
\code{-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true},
zero \code{sorry}, zero \code{native\_decide}, and strictly standard axioms
\code{propext}, \code{Classical.choice}, and \code{Quot.sound}) lives in
\path{formal/Erdos719/Definitions.lean}, \path{formal/Erdos719/Lemmas.lean},
\path{formal/Erdos719/ExtendedCone.lean}, and \path{formal/Erdos719/MainTheorem.lean},
audited via \path{Audit.lean} (30 declarations) and enforced by \code{bash ./verify.sh}.
\begin{center}\small
\begin{tabular}{@{}ll@{}}
\toprule
Result & Public theorem in \path{formal/Erdos719/MainTheorem.lean}\\
\midrule
$r\ge2,\ n\le2r$ & \path{Erdos719.erdos_719_le_two_r}\\
$r\ge3,\ n\le2r+1$ & \path{Erdos719.erdos_719_le_two_r_add_one}\\
$r\ge5,\ 40n\le127r-393$ & \path{Erdos719.erdos_719_linear_127_40}\\
$r\ge3,\ k\ge1,\ t\le3$ & \path{Erdos719.erdos_719_of_packing_le_three}\\
$r\ge2$ even,\ $2n+4\le5r$ & \path{Erdos719.erdos_719_even_five_halves}\\
$r=6,\ n=15$ ($507$-word \path{orbit15}) & \path{Erdos719.erdos_719_r6_n15}\\
\bottomrule
\end{tabular}
\end{center}
Inside \path{ExtendedCone.lean}, \code{Erdos719.Ext} proves the bipartite-pair
$n\le2r$ theorem via Hall's theorem, the $L=3$ and $L=7$ grouped cover bounds,
and the bitmask-verified codes at $(4,9)$, $(5,11)$, and $(6,13)$;
\code{Erdos719.ExtSmall} proves the Small-Packing Lemma ($t\le3$), Gallai's
factor-critical lemma and the even-$r$ $+L/6$ matching bonus, and the
$507$-word mod-$13$ cyclic code closing $(6,15)$. An independent companion
formalization in \path{experiments/bank_719_ext/LinearConeProof.lean}
(\code{Erdos719.LinearCone}) also verifies $n\le2r+1$, $40n\le127r-393$,
$(3,8)$, $(5,12)$, and $(6,15)$ via $L=4$.

\lead{Replay} Running \code{bash ./verify.sh} from the repository root executes
the source hygiene scan, full \code{lake build}, \code{Audit.lean} axiom audit,
and \code{python3 -B experiments/bank_719_ext/verify_719_ext_bank.py --self-test}
(which replays all seven constant-weight codes, grouping arithmetic, the
$665$-type $(3,10)$ $t\le5$ exhaustive closure, all six upper covers
\path{cover*.json}, all 24 primal witnesses, Sch\"onheim lower bounds from
$C(7,4,3)=12$, and 52 rejection controls). The remaining three covering-number
lower bounds ($C(9,5,4)\ge30$, $C(10,7,6)\ge45$, $C(10,5,4)\ge51$) are
supported by the recorded \path{covers.py} solver logs and are not required for
the unconditional $\Delta\ge0$ proofs.
```

---

## 5. Companion Preparatory Milestone on `wt/agent-d` (Deliverable #4 Prep — Outside `formal/`)

While awaiting Stage 5 handoff, `experiments/bank_719_quad/QuadraticConeDraft.lean` was completed and verified strictly (`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` exit `0`, zero warnings, `0 sorry`, `0 native_decide`, verbatim match to `experiments/shared_specs/Erdos719QuadraticDef.lean`, `5/5` theorems strictly within `[propext, Classical.choice, Quot.sound]`):
- `Erdos719.Quad.heavy_heavy_impossible`
- `Erdos719.Quad.quadratic_density_cover_bound` (`(r+1)(r-2) |C| <= (r+1)(r-2)(r-1)|P| + 8(|G| - |P|)`)
- `Erdos719.Quad.quadratic_cover_bound`
- `Erdos719.Quad.erdos_719_quadratic_cone : Erdos719.erdos_719_quadratic_cone_stmt` (`r >= 5, 8(n-1) <= (r+1)(r-2)`)
- `Erdos719.Quad.erdos_719_three_r_ge_25 : Erdos719.erdos_719_three_r_ge_25_stmt` (`r >= 25, n <= 3r`)

`formal/`, `Audit.lean`, `lakefile.toml`, and `verify.sh` remain byte-identical to `b1f6e4f`.
