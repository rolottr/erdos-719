# Gemini Cross-Audit of `verify_719_quad_bank.py` (`f301c6d`)

- **Auditor:** `agent-d` (`gemini-4-neon-xhigh`, route `native-swarm`)
- **Audit Target:** `f301c6d5f6f5f5e8a48f5605f49adcba4e20d692:experiments/bank_719_quad/verify_719_quad_bank.py` (`882` lines)
- **Verified SHA-256:** `d8122eefa7f8b658054f97757f84815aa91d7c6127bdaaee6d48244715bb8fac` (exact match against `f301c6d:experiments/bank_719_quad/SHA256SUMS_c`)
- **Audit Method:** Clean out-of-tree extraction to `/tmp/audit_719_quad_c` (removed after audit), full line-by-line mathematical & code review, live `--self-test` & `--check` runs, independent adversarial CLI/API tests, and exact `Fraction` empirical identity verification on random `n = 7, 8` 3-graphs.
- **Verdict:** **PASS FOR INTEGRATION** (zero soundness defects; one minor optional RFC-8259 hygiene note on `parse_constant` below).

---

## 1. Execution & Replay Checks

1. **`--self-test` (`python3 -B verify_719_quad_bank.py --self-test`):**
   - Exit code `0` in `35.42s`, `"status": "ALL_CHECKS_PASSED"`.
   - Exact reported metrics:
     - `boundary_families`: `1053` (`r = 2..7`, `n ≤ r + 2`), `graph_instances`: `1088` (orders `4, 5`).
     - `first_r_through_200`: `three_r = 25`, `real_r_log_r = 28`, `floor_r_log_r = 27`.
     - `cases_r_n`: `(3,11), (3,12), (4,11), (5,11), (5,12), (6,12)` with `code_sizes = [35, 51, 66, 66, 132, 80]`, `rho = ["66/7", "165/17", "7", "7", "7", "99/10"]`, `cover_sizes = [63, 84, 84, 100, 176, 132]`.
     - `pure_samples`: `239`, `primal_samples`: `78`, `witnesses`: `18` (`zero_cover_slack`: `6`).
     - `schonheim_if_C1187_ge_63`: `84`, `counting_C1265`: `132`, `external_ARS_lower`: `{"4,11": 84, "5,11": 96, "5,12": 165}` (transparently labeled as external literature bounds rather than re-proved).
     - `brute_force_trials`: `100`, `rejection_controls`: `90` (`malformed_api`: `69`, `cli_exit_counts`: `{"1": 17, "0": 2, "2": 4}`).
     - `flag_masks`: `2136`, `certificates`: `4`, `pair_excess_cases`: `{"11": 165, "12": 315}`.
     - `lower_x10000_from_t7`:
       - `n = 11` (`t = 7..10`): `[70328, 81027, 91383, 100525]` (every bound strictly exceeds `10000 * t`).
       - `n = 12` (`t = 7..13`): `[70110, 82012, 92999, 104358, 116527, 127975, 138701]` (every bound strictly exceeds `10000 * t`).
     - `packing_types`: `[1, 3, 15, 112, 1477, 32660]` (`t = 1..6` pure-stdlib replay).

2. **Direct Witness + Cover CLI Checks:**
   - `--check experiments/deep_b_719/agent_g_r3/H3_11_1.json --cover experiments/deep_b_719/agent_g_r3/cover3_11.json`: exit `0`, `cover_size = 63`, `cover_slack = 2`, `ex_bound_direction = "lower"`, `certified_by_cover = true`, `consistent_with_cover = true`.
   - `--check experiments/deep_b_719/agent_g_r3/H3_11_0.json --cover experiments/deep_b_719/agent_g_r3/cover3_11.json`: exit `0`, `cover_slack = 0`, `certified_by_cover = true`.

3. **Independent Adversarial CLI / API Suite (`10` test groups + `NaN`/`Infinity` checks):**
   - Confirmed clean exit `1` (no tracebacks) on: missing `--check`/`--self-test`, `--self-test --cover`, duplicate JSON keys, extra JSON keys, boolean/float vertices or `ex_r_n`, string/dict/bytes `edges_r`, duplicate edges, repeated vertices inside an edge, out-of-range vertices, invalid cover (incomplete hitting set, duplicate cover block, wrong block size), and inconsistent `ex_r_n < ex_lower_from_cover` when `cost ≤ ex_r_n`.
   - Confirmed clean exit `2` (`violates_erdos_719: true`) on: deflated `ex_r_n < cost` (both with and without `--cover`, prioritizing exit `2` over inconsistency), and oversized valid cover making `cover_slack < 0`.
   - Confirmed `NaN` / `Infinity` in `ex_r_n` are rejected (`ValueError: Invalid ex_r_n`, CLI exit `1`) by `type(x) is int`.

---

## 2. Line-by-Line Mathematical Audit

### A. Input Validation, Primal Witness & `--cover` Direction (lines 41–263, 775–882)
- `verify_instance` enforces strict `type(x) is int` (excluding `bool` and `float`), `2 ≤ r < n`, exact `r`-subset edges with no repeats or duplicates, and exact `r`-block hitting sets (`r_cover = r`, verified against all `C(n, r+1)` `(r+1)`-subsets).
- When a cover `C` of `(r+1)`-sets by `r`-sets is supplied, `lower_graph` explicitly constructs the complement $K_n^{(r)} \setminus C$ and verifies $K_{r+1}^{(r)}$-freeness (`nu = 0`), establishing the primal lower bound `ex_lower_from_cover = C(n, r) - |C| ≤ ex_r(n, K_{r+1}^r)` (`ex_bound_direction = "lower"`).
- `Delta_from_cover = cost - (C(n, r) - |C|)` is an exact upper bound on the true Erdős #719 slack `cost - ex_r(n, K_{r+1}^r)` (Wait: `slack = ex - cost`, `cover_slack = (C(n, r) - |C|) - cost ≤ ex - cost`, so `certified_by_cover` requires `cover_slack ≥ 0`, which is sound!).
- CLI exit code contract (`0` pass, `1` invalid/inconsistent input, `2` `violates_erdos_719`) is strictly enforced.

### B. Quadratic Cone, Boundary & Finite Witness Checks (lines 265–432)
- `boundary()` verifies the elementary inequalities `2/(h-3) ≤ 4/h` and `(4/h)^3 ≤ 8/(h(h-3))` for the cone derivation, confirms first thresholds through `r = 200` (`3r`: `r ≥ 25`; `r ln r`: `r ≥ 28`; `⌊r ln r⌋`: `r ≥ 27`), and checks all `1,053` boundary families and `1,088` order-`4, 5` graphs.
- `designs()` and `check_samples()` verify all `6` constant-weight codes (`[35, 51, 66, 66, 132, 80]`), all `6` upper covers (`[63, 84, 84, 100, 176, 132]`), Schönhiem / counting lower checks (`84` conditional on `C(11, 8, 7) ≥ 63`, unconditional `132` for `C(12, 6, 5)`), all `18` `H*.json` witnesses, `78` primal instances, and `239` pure samples. External dependencies (`c311.txt` SAT exclusion, `[ARS90]` lower bounds `84, 96, 165`) are explicitly labeled as external inputs.

### C. Pure-Stdlib `t ≤ 6` Packing Replay (`extend_types`, `packing_replay`, lines 435–563)
- **Enumeration completeness & exactness (`extend_types`, lines 439–473):**
  - By induction, every canonical representative uses a contiguous vertex prefix `{0, ..., used - 1}` with no gaps (`high = ((1 << fresh) - 1) << used`).
  - Any size-`t` 3-edge-disjoint 4-set packing on `≤ 12` vertices has a block attaining the minimum sorted vertex-degree profile; deleting it produces a size-`(t-1)` packing whose canonical representative is in `previous`, and `fresh ∈ {0..min(4, 12-used)}` with all `old ∈ C(range(used), 4 - fresh)` exhaustively covers all extensions.
  - Any isomorphism preserves vertex degrees and hence sorted block profiles, so blocks can only permute within equal-profile groups (`tied_orders(groups)`). The minimum sorted vertex-incidence column bitmask tuple (`incidence(order)`) is therefore a complete hypergraph isomorphism invariant.
  - Empirically cross-checked against brute-force full `t!`-block-permutation canonicalization for `t = 1..4`: exact `1, 3, 15, 112` isomorphism classes with zero collisions or splits.
- **Minimal counterexample reduction (`packing_replay`, lines 476–563):**
  - Proves by induction on `t = ν(G)` that every 4-clique family `G ⊆ C([12], 4)` with `ν(G) = t ≤ 6` satisfies `τ(G) ≤ 3t` (which implies `e(H) - 3t ≤ ex_3(n, K_4^3)` unconditionally).
  - Fixing a maximum packing `P` maximizing `(len(P), sum_{a<b} |a ∩ b|)`:
    1. Every `a ∈ G \ P` must share a 3-face with some `b ∈ P` and satisfy `not improves((a,), hit[a])` (line 552).
    2. `removable(a, allowed)` (lines 487–498) returns `True` iff either (i) `a` has a 3-face hitting only `{a}` in `allowed` (so the other 3 faces of `a` hit all of `N[a] ∩ allowed`), or (ii) `a` has two 3-faces each hitting only `{a, b_1}` and `{a, b_2}` where `b_1, b_2` share a 3-face (so the remaining 2 faces of `a` plus the shared face of `b_1, b_2` hit all of `N[a] ∩ allowed`). In both cases `τ(N[a] ∩ G) ≤ 3`, so if `a ∈ G` then removing `N[a]` lowers `ν` to `≤ t - 1` and induction gives `τ(G) ≤ 3(t - 1) + 3 = 3t`. Hence `a ∉ G` in any minimal counterexample; removing `gone` is monotone-sound, and `gone & packing ≠ ∅` immediately closes the branch.
    3. When `|allowed| ≤ 5t` (line 538), taking a maximal matching of `k` 3-face-sharing pairs in `G` leaves `u = |G| - 2k ≤ ν(G) = t` pairwise 3-edge-disjoint 4-cliques, giving `τ(G) ≤ k + u = (|G| + u)/2 ≤ (5t + t)/2 = 3t`. Sound.
    4. Branching on forbidden non-conflicting pairs `(a, b)` where `improves((a, b), hit[a] | hit[b])` (lines 540–548) is sound because `{a, b} ⊆ G` would strictly improve `P`.
    5. Fallback `covered(allowed, 3 * t)` (lines 500–508) checks `τ(allowed) ≤ 3t` directly; skipping singleton-hit faces when `len(choices[0]) > 1` is monotone-conservative (a `True` return is always an explicit hitting set of size `≤ 3t`).

### D. 6-Point Flag-Gram SDP Verifier (`orbit_masks`, `patterns`, `pair_tags`, `charge_bound`, `certify`, `flag_replay`, lines 565–750)
- **Orbit coverage:** `orbit_masks()` checks all `2^20` labeled 6-vertex 3-graphs (`require(all(seen))`) and reduces them to `2,136` `S_6`-orbits.
- **Degree-charge bound (`charge_bound`, lines 633–639):**
  - For a 4-clique `Q` with 3-face external-clique-extension counts `p_1, p_2, p_3, p_4 ∈ {0..n-4}` (`d = ∑ p_i`), `charge(row) = (slope - d)(d + 1) - 2 ∑_{i<j}(p_i p_j - min(p_i, p_j))` is algebraically identical to `(slope - d)(d + 1) - d(d - 1) + ∑ p_i(p_i - 1) + 2 ∑_{i<j} min(p_i, p_j)` since `d(d-1) - ∑ p_i(p_i-1) = 2 ∑_{i<j} p_i p_j`. Reproduces `[120, 136, 152, 168, 186]` (`n = 11`) and `[126, 144, 162, 180, 198]` (`n = 12`).
- **Exact expectation & SOS verification (`certify`, lines 649–707):**
  - Independently tested over all `C(n, 6)` 6-subsets on random `n = 7, 8` 3-graphs using exact `fractions.Fraction` arithmetic, confirming **exact identity** (zero rounding error) for every single term:
    1. `E[m_term] = m`, `E[pairs_term] = m(m - 1)`, `E[g_term] = g`, `E[d_term] = D_J` (ordered adjacent 4-clique pairs).
    2. **Root-conditioned vertex Gram (`lines 681–687`):** For each `k ∈ {2, 3, 4}` and root type `(k, low)`, with `N = n - k` and `s = 6 - k`, summing `((N - 1) A_{ij} + A_{ii})` over ordered pairs of outside vertices in `S \ R` sums over all `S ⊇ R` to `C(N - 2, s - 2) * (N - 1) * ||∑_{x ∈ V \ R} R_{·, tag(x)}||^2 ≥ 0` (exact integer match verified on `n = 7`).
    3. **Pair-root integer term (`lines 688–694`):** For `k = 2`, `N = n - 2`, `e = tags.count(1)`, `first = 3e`, `second = (N - 1)e(e - 1) + 3e`, we have `E[N(second - 2i·first) + 12i(i+1) | {u,v} ⊆ S] = 12((d_{uv} - i)^2 + i) ≥ 0` for all integers `d_{uv}, i ≥ 0` (verified to exact `Fraction` equality on `n = 7, 8`). The inline comment at line 692 (`Stored coefficients estimate 12*((degree-i)^2+i)`) accurately documents this (correcting the weaker `12(d-i)(d-i-1)` prose formula in `claim_719_quad.md`). Moreover, direct inspection of all 4 certificate files (`proof11_38.json`, `proof11_41.json`, `proof12_50.json`, `proof12_59.json`) confirms `proof['int']` is identically all zeros in all 4 certificates, so this term contributes `0` in every bundled proof anyway.
    4. **Pair-root outside-pair Gram (`lines 616–630, 667–669, 695`):** Weighting by `scale[j] = 12 * C(n - 2, j) / C(4, j)` gives exact expectation `(C(n - 2, 4) / C(n, 6)) * ∑_{a<c} 12 * ||∑_p R^{extra}_{·, tag(p)}||^2 ≥ 0` (verified to exact `Fraction` equality on `n = 7, 8`).
  - `flag_replay()` additionally verifies `argmin == 0`, strict closure `max(lower) > t` for `n = 11` (`t = 7..10`) and `n = 12` (`t = 7..13`), pair-excess arithmetic for all larger `t` (`165` cases at `n = 11`, `315` at `n = 12`), and exact line-by-line match against `checks.txt`.

---

## 3. Non-Blocking Hygiene Note

- `read_json()` (lines 70–81) enforces duplicate-key rejection via `object_pairs_hook`, but does not pass `parse_constant=...` to `json.loads`. As a result, non-standard JSON tokens (`NaN`, `Infinity`) parse to Python `float` before being rejected downstream by `type(x) is int` in `verify_instance` (producing the intended exit code `1`). Adding a rejecting `parse_constant` in a future cleanup would enforce strict RFC-8259 parsing uniformly across all JSON inputs. This has **zero impact** on soundness or CLI behavior.

---

## 4. Verdict

**PASS FOR INTEGRATION.** `verify_719_quad_bank.py` (`f301c6d`, SHA-256 `d8122eefa7f8b658054f97757f84815aa91d7c6127bdaaee6d48244715bb8fac`) is mathematically sound, cleanly scoped, honestly labeled on external inputs, and verified end-to-end across all `2,136` 6-point Flag-Gram orbits, `4/4` certificates, `32,660` `t ≤ 6` packing types, `18` witnesses, `100` brute-force checks, and `90+` adversarial rejection controls.
