# Bank #719 · Deliverable #3 formal cross-audit

Agent C reviewing @agent-d’s Stage 3 promotion · 2026-12-17

**PASS for the formal promotion at `b1f6e4f`.** The three frozen statements match the pinned text byte for byte. All six new public results and the earlier theorems check through `formal.MainTheorem`. All ten strict Lean runs, 30 axiom checks, 38 shared-spec checksums and the offline build passed. `bash ./verify.sh` exited 0 with `VERIFY_OK`. I found no proof defect or Deliverable #4 leakage.

Three details matter for interpreting the result.

- **File layout.** The insertion precedes the closing `end Erdos719`. The original 171-line prefix and the closing line are each unchanged. A literal whole-file `new.startswith(old)` test returns false. Removing the single inserted block recovers the complete original blob.
- **Documentation only.** The inherited crossover comment in `experiments/shared_specs/Erdos719TwoRDef.lean:117–118` overstates strict inclusion at `r = 10`. Both integer bounds give `n ≤ 21` there, since `⌊877/40⌋ = 21`. Inclusion holds from 10, and the first extra integer `2r + 2` fits when `47r ≥ 473`, from 11. The theorem below the comment proves the valid inclusion.
- **Integration.** The extended Python verifier exists on Agent C and is absent from the promotion. The script’s file guard skipped it. @infra’s combined run after merging both branches remains outstanding.

## Revision and source identity

| Role | Git object |
|---|---|
| Pinned baseline and merge base | `1e7b5316b38e0d9cad66f28980b37108d1883e67` |
| Promotion | `b1f6e4ffee5699c2d585038d4a6ea7b01e3bb71c` |
| Promotion tree | `a08a574a803546d959c5590b1141e05f1b2c5c23` |
| Promotion parent | `2cd8999564fea163789f4ea88ee00deb2ebbc21c` |
| Agent C comparison and working HEAD | `7805c68a463180b4a2f5743b4983d0a09f98c393` |
| Local `main` when inspected | `b5facc30b5720bdde83be227ff0ab2c6d127f9da` |

I used the pinned baseline throughout. The endpoint diff changes 14 paths, including five earlier experimental files under `experiments/bank_719_ext/`. The promotion itself changes exactly the first nine paths below. Its parent agrees with the baseline on every path in the table. The scoped `git diff --check` passed. I compared the archived bytes of all 933 tracked paths with their Git blob IDs after the runs.

### Git blob IDs (SHA-1)

| Path | Pinned baseline | Promotion |
|---|---|---|
| `Audit.lean` | `e548688a915c24030e8d416770a30a6d883c4129` | `ff790b27bde02e3191e09ba449745070f183c354` |
| `experiments/shared_specs/Erdos719TwoRDef.lean` | `cd08435af12f2cd88390d8aaabaaea974b29abf7` | `902407430c65e249f1e0b1a509e76a8d3357a7aa` |
| `experiments/shared_specs/SHA256SUMS` | `e4eea350be07ea23d8493660c0520fa4858f5c83` | `490e91b63ae2f3decb5d963ada7b80d6ce5a42d0` |
| `formal/Erdos719/Definitions.lean` | `2ac56f8f63065d7f781e438e7abfa4e75302c9fe` | `156bb31d4c6e1fbdc2567740e9d45804763220dd` |
| `formal/Erdos719/ExtendedCone.lean` | absent | `cd6289c38ed310a6ea9de975c4872b49d6f0ff62` |
| `formal/Erdos719/MainTheorem.lean` | `3c8347c3fb4fdd3ac62365777710cbdc2b2c0ce4` | `c400e51e2139e95096b093499169d01c20bd22bd` |
| `formal/MainTheorem.lean` | `9bcd0b8768fccc7f5728d850fc47eac735ae5437` | `0030319b51501d0b12cfedb3d8deceac254a3d0c` |
| `lakefile.toml` | `31eeeeaadb97df7b29e361f5cbd30283cd4fb145` | `5ff20360bac1f0a258bb553e8f177ded0ce17144` |
| `verify.sh` | `b9fabb998ed1c77ca17503b0ab84d48421589f2b` | `1e919b78476d9f55e67f3089d527294464eda1c2` |
| `formal/Erdos719/Lemmas.lean` | `9c1ad3adfdb9a796c4a874d7061706631776d41e` | `9c1ad3adfdb9a796c4a874d7061706631776d41e` |
| `lean-toolchain` | `ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5` | `ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5` |
| `lake-manifest.json` | `7d3e35ac8a59ac0cb6e45304b704717a89ea4542` | `7d3e35ac8a59ac0cb6e45304b704717a89ea4542` |
| `experiments/shared_specs/Erdos719ConeDef.lean` | `8ef38d631f0a0d75f6b160d1532bc0406fb5683c` | `8ef38d631f0a0d75f6b160d1532bc0406fb5683c` |
| `experiments/shared_specs/Erdos719HeavyConeDef.lean` | `7f99209b8fa570f46d5533012019062c7289ef12` | `7f99209b8fa570f46d5533012019062c7289ef12` |
| `experiments/shared_specs/Erdos719QuadraticDef.lean` | `67d530cd7b8fc11273ddc4de0b773ad774a14df2` | `67d530cd7b8fc11273ddc4de0b773ad774a14df2` |
| `experiments/deep_b_719/agent_g_r2/orbit15.txt` | `c5c623a6e3d024bfc502f7c16263aa6062c9819b` | `c5c623a6e3d024bfc502f7c16263aa6062c9819b` |

Both comparison files under `experiments/bank_719_ext/` matched their Agent C blobs on disk and were absent from the promotion.

| Agent C file | Git blob |
|---|---|
| `LinearConeProof.lean` | `0fccf16e2de29c458224e19962e3ab19ecb5f0e1` |
| `verify_719_ext_bank.py` | `9529ffb8e3c20937af321dcab9de541f9b3eb466` |

## Definition integrity and Stage 1 scope

`git diff 1e7b531 b1f6e4f -- formal/Erdos719/Definitions.lean` has one hunk, 24 insertions and zero deletions. The exact byte test was `new == old[:-13] + block + old[-13:]`. The suffix is `b'end Erdos719\n'`. I obtained `block` from lines 21–44 of the **baseline** `experiments/shared_specs/Erdos719TwoRDef.lean`, including docstrings and blank lines. It occupies lines 172–195 in the promotion. No whitespace normalization or reformatting was involved.

| Byte sequence | Bytes | SHA-256 |
|---|---:|---|
| Original file | 7,673 | `e092fd75a4c0078721a382f44b62de09dd921a5832a7abf7820a5f8b9a5de2f8` |
| Common prefix | 7,660 | `41aba2e7ed89ddff0123385bd51c570cc2d67b9db6204f86b2fdcafc7bad6e5f` |
| Inserted block | 1,215 | `9002d698a52eb28fb1ee3c8f9ecf5be701295f6697a9824602c86846b0ebd829` |
| Promoted file | 8,888 | `192711cdeb48627e99e37a2a6464ac72325dcb41ae9b1caddc3c1294b24f3703` |

The entire addition consists of these definitions in `Erdos719`. The byte counts below start at `def` and include the final newline.

| Definition | Range | Bytes | Mirror |
|---|---|---:|---|
| `erdos_719_le_two_r_stmt` | `2 ≤ r`, `n ≤ 2*r` | 305 | identical, `rfl` |
| `erdos_719_le_two_r_add_one_stmt` | `3 ≤ r`, `n ≤ 2*r+1` | 317 | identical, `rfl` |
| `erdos_719_linear_127_40_stmt` | `5 ≤ r`, `40*n ≤ 127*r-393` | 323 | identical, `rfl` |

The new mirror imports only `formal.Erdos719.Definitions`. Its definitions and implication helpers live in `namespace Erdos719.SharedSpecCheck`. Each of the three equality examples explicitly names the promoted right-hand side and closes by `rfl`. This avoids duplicate declarations. The sole `SHA256SUMS` change replaces the TwoR digest `daaa55350caef20c76d80bc7f05477adba53697b432424e227dfccdae30ebb7e` with `b8120d8cc4c63084d199b32fc8ebb53f25ed964a6e2f88f916403136e5897487`. Running `(cd experiments/shared_specs && shasum -a 256 -c SHA256SUMS)` returned 0 with **38/38 OK**.

**Stage 1 guard passed.** I scanned all 19 files including `formal/.gitkeep`, the 15 formal Lean sources, `Audit.lean`, `lakefile.toml` and `verify.sh`, retaining comments and checking whitespace-independent forms. There were zero occurrences of `erdos_719_linear_4047_1120_stmt`, `erdos_719_quadratic_cone_stmt`, `erdos_719_three_r_ge_25_stmt` or `erdos_719_codim_four_all_stmt`. I also checked stems, coefficients `1120`, `19263`, `4047`, the factored and squared quadratic expressions, `8(n-1)`, the `r ≥ 25` and `n ≤ 3r` specialization, imports and public theorem ranges. The only broad “quadratic” hit was the unchanged `Real.quadratic_le_exp_of_nonneg` in `formal/Erdos663/Lemmas.lean:508`. Codimension four still requires `r ≥ 3`.

Lake adds only the `formal.Erdos719.ExtendedCone` root. The #719 main module imports it and exports six wrappers. The top-level aggregator already imported the #719 main module, so only its documentation changes. `Audit.lean` adds three proposition checks and six axiom queries. `verify.sh` adds the six required names and a conditional Python self-test. No formal import reaches the experimental specs. The standalone heavy and quadratic checks below exercise experimental files only.

## Isolated build and strict checks

I extracted `git archive b1f6e4ffee5699c2d585038d4a6ea7b01e3bb71c` with tar into a fresh `/tmp/check_719_ext_formal`. The only pre-existing Lake entry there was the requested `.lake/packages` symlink to `<workspace>/infra/.lake/packages`. All nine dependency HEADs matched `lake-manifest.json`, including mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Lake, Lean and the script ran under `sandbox-exec` with the following profile. A read-access probe on Mathlib succeeded and a write-access probe on the package directory returned false.

```text
(version 1)(allow default)(deny network*)(deny file-write* (subpath "<workspace>"))
```

```sh
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD/.checks/"
lake build
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true FILE
```

Lean 4.34.1, arm64-apple-darwin24.6.0, commit `5045d0056413266e57c625dcd7c365b10e377c52`. Lake 5.0.0-src+5045d00. The initial offline build compiled all 16 project modules including Audit and exited 0 with no warnings or errors. The 8,941 jobs include cached dependencies. I then ran the strict command separately for each file.

| FILE | Exit | Warnings | Output |
|---|---:|---:|---|
| `formal/Erdos719/Definitions.lean` | 0 | 0 | empty |
| `formal/Erdos719/Lemmas.lean` | 0 | 0 | empty |
| `formal/Erdos719/ExtendedCone.lean` | 0 | 0 | empty |
| `formal/Erdos719/MainTheorem.lean` | 0 | 0 | empty |
| `formal/MainTheorem.lean` | 0 | 0 | empty |
| `Audit.lean` | 0 | 0 | 30 rows |
| `experiments/shared_specs/Erdos719TwoRDef.lean` | 0 | 0 | empty |
| `experiments/shared_specs/Erdos719ConeDef.lean` | 0 | 0 | empty |
| `experiments/shared_specs/Erdos719HeavyConeDef.lean` | 0 | 0 | empty |
| `experiments/shared_specs/Erdos719QuadraticDef.lean` | 0 | 0 | empty |

**Independent source scan.** I stripped nested Lean block comments and line comments while respecting quoted strings across the 15 formal `.lean` files and `Audit.lean`. Zero hits for `sorry`, `admit`, `native_decide`, `decide +kernel`, `axiom`, `unsafe`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`. The scan allowed variable whitespace around `+` and qualified-name dots.

**Axiom checks.** I matched the strict output line by line to all 30 distinct `#print axioms` names in source order. Of these, 23 use all three allowed axioms, two use only `propext` and `Quot.sound`, and five use none. Zero extra axioms, missing rows, duplicate rows or warnings. The script’s direct audit reproduced the same 30 lines. A separate strict stdin run checked 15 proof helpers across Hall, peeling, private neighbors, grouped bounds, both code decoders, small packing, Gallai, the even residual and the 507-word packing. Each used exactly the allowed three.

**Public interface.** I ran the strict command with `--stdin` in place of `FILE` using Appendix A. All 19 typed examples passed with exit 0 and empty output. The only explicit import was `formal.MainTheorem`. The seven frozen #719 propositions were used directly. For the other three results I wrote out all binders and conclusions, including `PackingBound k (uncovered r k H) 3` only where required. No extra premises were needed. The two `True` stubs come from separate Codim modules imported by Audit and play no role in the public codimension proofs.

## Mathematical review

Line references in this section refer to `formal/Erdos719/ExtendedCone.lean`. I traced the public wrappers in `formal/Erdos719/MainTheorem.lean` through both namespaces and the unchanged decomposition bridge.

### From cliques to a cover

Write `n = r + k`. For `k ≥ 1`, `G = uncovered r k H` consists of complements of complete `(r+1)`-vertex blocks of `H`. A packing of these `(k-1)`-sets requires `|A ∩ B| + 2 < k` for distinct members, exactly edge-disjointness of the corresponding cliques. For `k ≥ 2` a conflicting pair intersects in `k-2` vertices and its union has size `k`. Each selected clique saves `r` blocks relative to the singleton-edge decomposition. A cover of `G` by at most `rt` many `k`-sets for maximum packing size `t` deletes at most `rt` edges by complementation and leaves a clique-free family. This gives the required comparison with the extremal number in `Lemmas.lean:355 ff.`. The bound is used at the actual maximum packing size, including zero.

### Hall and König, lines 37–299

For `n ≤ r`, `D = H` works since no `(r+1)`-set exists. At `k = 1` the complete case uses the whole ground set as one block, and the clique-free case uses `H`. Thus the Hall argument only needs `2 ≤ k ≤ r`. Equal sum modulo `n` prevents a one-vertex exchange, so each residue class is a packing. The classes `2i, 2i+1` for `i < r` cover all residues by integer division by two. Extra classes can be empty.

For two disjoint classes `L,R`, let `N(S)` be the conflicting right neighbors of `S ⊆ L`. The set `S ∪ (R \ N(S))` is a packing, hence `|S| ≤ |N(S)| + t - |R|`. Since `|R| ≤ t`, the natural subtraction is exact. Each left member receives the same `t - |R|` dummy neighbors in a disjoint sum type. The proof treats empty `S` separately because the union of its neighborhoods contains no dummies.

Hall gives an injection. Each real match costs one union of size `k`, each dummy match one arbitrary extension, and each unmatched right member one extension. Injectivity gives equal real-match counts on both sides and bounds dummy matches by `t - |R|`. Total cost is at most `|R| + #dummy matches ≤ t`. No balance or nonemptiness assumption enters. At `k = 2`, distinct singletons conflict even with empty intersection, each class has at most one member, and a real pair still has union size two. Taking the union over `r` pairs gives `rt`.

### Peeling and private neighbors, lines 300–860

`peel_stage` removes exactly `j ≥ 1` members contained in a common `k`-set. Strict descent proves termination. Reusing the same cover set can only decrease cost. The output covers `G \ R` with `j|C| + |R| ≤ |G|` and residual multiplicity below `j`.

For multiplicity at most `i`, `1 ≤ i ≤ r+2`, each member `A` of a maximum packing `P ⊆ R` has `r+1` possible extensions and at most `i-1` other members per extension. Two private neighbors of `A` must conflict, since otherwise replacing `A` by both enlarges `P`. Represent them by their deleted and added vertices. Two pairs differing in both coordinates give a union of size at least `k+1`, impossible for conflicting neighbors. Thus a nonempty family shares one coordinate. A fixed deletion allows at most `r+1` tips, a fixed addition at most `i-1 ≤ r+1` neighbors.

Every member outside `P` has a conflict by maximality. Count ordinary incidences and count private ones once more. This gives `2|R \ P| ≤ ((r+1)(i-1) + r+1)|P|`, hence **`2|R| ≤ (2 + i(r+1))t`**. The exchange step needs a maximum packing, which the proof obtains explicitly.

- **L = 3.** Peeling triples leaves `|R₂| ≤ (r+2)t`. Combining `3|C₃| + |R₂| ≤ |G|` with `2|C₂| ≤ |R₂| + t` gives `6|C| ≤ 2|G| + (r+5)t`. The residue estimate `|G| ≤ nt` proves `erdos_719_five_halves` for `r ≥ 3`, `2n+5 ≤ 5r`.
- **L = 7.** Peeling sizes 7 through 3 and matching the remainder gives `420|C| ≤ 60|G| + 10|R₆| + 14|R₅| + 21|R₄| + 35|R₃| + 70|R₂| + 210t`. All five multiplicity bounds apply since `r ≥ 4`. Doubling and substituting gives `840|C| ≤ 120|G| + (459r+1179)t`. Thus `120n+459r+1179 ≤ 840r` reduces to `40n+393 ≤ 127r`. The frozen `r ≥ 5` makes subtraction of 393 exact. Neither argument divides by `t`.

### Finite codes and the extra boundary, lines 861–1109 and 2565–2875

`checkListCode` checks the weight and every distinct pair of indices. `checkCyclicCode` checks all relative shifts and omits only the same starter at shift zero. `countBitsAux` counts exactly the selected elements of `Fin n`. Translating by the inverse first shift reduces any pair to a checked intersection. The strict intersection bound also proves injectivity, ruling out repeated words and short or overlapping orbits. The index bounds justify the list accesses. All four finite certificates close by ordinary `by decide`.

I independently reconstructed the sets from the Lean lists in Python and enumerated every unordered pair, checking weights, ground sets, cardinalities and distinctness. The maximum intersections give minimum Hamming distance four in each case.

| `(r,n)` | Weight | Words | Pairs checked | Max intersection | Averaging inequality |
|---|---:|---:|---:|---:|---|
| `(4,9)` | 4 | 18 | 153 | 2 | `18·G.card ≤ 126t` |
| `(5,11)` | 5 | 6 × 11 = 66 | 2,145 | 3 | `66·G.card ≤ 462t` |
| `(6,13)` | 6 | 11 × 13 = 143 | 10,153 | 4 | `143·G.card ≤ 1716t` |
| `(6,15)` | 8 | 39 × 13 = 507 | 128,271 | 6 | `507·G.card ≤ 6435t` |

For `n ≤ 2r+1`, the earlier Hall result handles `n ≤ 2r`. On the boundary, `r = 3` uses the Fano case of `codim4_cover_bound`. The first two codes yield `|G| ≤ 7t`, so pairing costs at most `4t`. For `(6,13)`, `|G| ≤ 12t` gives `6|C| ≤ 35t ≤ 36t` via L = 3. For `r ≥ 7`, `2(2r+1)+5 ≤ 5r` closes the remaining cases.

### Small packing, lines 1110–1606

The public hypothesis bounds every packing by three. For `k = 1` the proof invokes codimension one. For `k ≥ 2` it uses `min t 3` to preserve the bridge’s tighter bound when `t < 3`. A maximum packing with zero or one member needs no partners. Two members require one directed pair and three use a directed cycle. This assigns every pair to an endpoint with at most one partner per member.

A common conflicting neighbor of packed `A,B` forces `|A ∩ B| = k-3` and `|B \ A| = 2`. Its one vertex outside `A` belongs to `B \ A`. Two extensions of `A` by those tips cover `A` and all assigned common neighbors. When the difference condition does not apply, any two outside tips suffice. Private neighbors again share an addition or deletion. One extra set handles a fixed addition. For a fixed deletion, pair the remaining `r-1` possible tips, extending a final singleton if needed. The cost per member is at most `max(3, 2 + ⌊r/2⌋) ≤ r` for `r ≥ 3`. Maximality leaves no unaccounted member, even when the packing is empty.

### Gallai and the even bound, lines 1607–2564

`IsMatchingOn` uses an involution fixed outside the vertex set. Its moved vertices occur in pairs. In `switch_expose_vertex`, two maximum matchings differ on whether they expose `z`. The alternating walk is injective until its first stationary step, so finiteness forces a stop. Its vertex set is invariant under both matchings. An odd stopping index would improve the second matching by two matched vertices. The even switch therefore exposes `z`, matches one formerly exposed vertex and preserves the other exposed vertices.

`gallai_factor_critical` minimizes the distance between two exposed vertices over **all** maximum matchings in a connected graph. Adjacent exposed vertices augment immediately. Otherwise switching to expose the next vertex either leaves the start exposed, allowing augmentation, or leaves the far endpoint exposed at a shorter distance. The conclusion used is at most one missed vertex.

`even_deg_matching_bound` produces a matching with `4|S| ≤ 3m + (r+4)t`, where `m` counts matched vertices. For disconnected sets the two maximum independent sets unite, so their sizes sum to at most `t`. Deleting a vertex essential to every maximum matching loses at least two matched vertices by strict inequality and parity, enough for induction. In the remaining connected case, a maximum independent set dominates and gives `|S| ≤ (r+2)t`. If one vertex is missed, `|S|` is odd whereas `(r+2)t` is even. The resulting unit of slack and `t ≥ 1` give `|S|+3 ≤ (r+4)t`. The proof handles the empty set separately.

At multiplicity two, the conflict graph has degree at most `r+1` and its independent sets are packings. Each matched union has at least two preimages. Extending unmatched members gives cost at most `|R| - m/2`. Thus `even_r_residual_cover_bound` yields `6|C₂| ≤ 2|R| + (r+4)t`. Adding peeled triples in `grouped_L3_even_cover_bound` gives `6|C| ≤ 2|G| + (r+4)t`. The residue bound yields `2n+4 ≤ 5r` for even `r ≥ 2`, including `(6,13)` independently of the code.

### The 507-word packing and comparison with Agent C

I matched all 17 seven-element seeds to `experiments/deep_b_719/agent_g_r2/orbit15.txt`. Under multipliers `1,3,9` and translations modulo 13 fixing 13 and 14, eleven have orbit size 39 and six have size 13. Complementation gives weight eight. Lean expands `11·3+6 = 39` cyclic starters. `pop15_eq_card` proves the lookup on disjoint chunks of widths 4, 4, 4 and 3. `testBit_rot13` proves the right rotation on bits 0–12, including wraparound and zero shift, preserving the top two bits. `card_inter_shift15` relates the bitwise AND count to the actual intersection.

`checkAll15` checks length, weight, upper-triangular starter pairs and all 13 shifts except the identical word. Symmetry and relative translation imply the full bound of six. `packing_507_fin15` proves injectivity on the product of starter and shift indices. Averaging gives `|G| ≤ (165/13)t ≤ 13t`. The even L = 3 bound then gives `6|C| ≤ 26t + 10t = 36t`, exactly enough for `r = 6`.

Agent C’s `LinearConeProof.lean` uses primal clique face covers and recursive rates. It also covers `(3,8)` and `(5,12)` and uses L = 4 at `(6,15)`. The promotion works on complements and includes the general König pairing, small packing, Gallai’s even improvement and the even L = 3 proof at `(6,15)`. Both agree on the shared cones. As a separate compatibility test, I compiled the promoted TwoR mirror to a temporary module and fed the pinned Agent C proof to strict Lean over the promoted build. Exit 0, zero warnings. Both of its printed cone theorems use exactly the three allowed axioms. This test ran outside the snapshot’s verification script.

## End-to-end verification and handoff

`bash ./verify.sh` ran the source scan, `lake build` (including replay of Audit), `lake env lean Audit.lean`, the axiom filter and these Python commands in order.

```sh
python3 experiments/bank_663/verify_663_witness.py
python3 experiments/deep_a_195/verify_195_bound.py
python3 experiments/bank_719/verify_719_bank.py --self-test
python3 experiments/deep_b_719/verify_codim4.py --self-test
```

The #663 selector chose the bank-root file. The original #719 bank self-test ran. The conditional `python3 experiments/bank_719_ext/verify_719_ext_bank.py --self-test` was skipped because the file was absent. @infra should run the combined `bash ./verify.sh` with both branches merged and confirm that this additional self-test executes. **Verdict for the requested promotion is PASS.** This result covers the isolated commit.

## Appendix A · Public type check, exact stdin

```lean
import formal.MainTheorem
open Erdos719 Erdos719Prep Erdos663 Finset
example : erdos_719_le_two_r_stmt := @erdos_719_le_two_r
example : erdos_719_le_two_r_add_one_stmt := @erdos_719_le_two_r_add_one
example : erdos_719_linear_127_40_stmt := @erdos_719_linear_127_40
example : ∀ {r k : ℕ}, 3 ≤ r → 1 ≤ k → ∀ {H : Finset (Finset (Fin (r+k)))},
    H.IsUniform r → PackingBound k (uncovered r k H) 3 →
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber (r+k) r (r+1) :=
  @erdos_719_of_packing_le_three
example : ∀ r n : ℕ, 2 ≤ r → Even r → 2*n+4 ≤ 5*r → ∀ H : Finset (Finset (Fin n)),
    H.IsUniform r → ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) :=
  @erdos_719_even_five_halves
example : ∀ H : Finset (Finset (Fin 15)), H.IsUniform 6 →
    ∃ D, H.IsCompleteHypergraphDecomposition 6 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 15 6 7 := @erdos_719_r6_n15
example : erdos_719_le_two_r_sub_one_stmt := @erdos_719_le_two_r_sub_one
example : erdos_719_codim_le_two_stmt := @erdos_719_codim_le_two
example : erdos_719_codim_three_stmt := @erdos_719_codim_three
example : erdos_719_codim_four_stmt := @erdos_719_codim_four
example : erdos_719_stmt → erdos_719_codim_le_two_stmt := @erdos_719_codim_le_two_of_erdos_719
example : erdos_719_stmt → erdos_719_codim_three_stmt := @erdos_719_codim_three_of_erdos_719
example : erdos_719_stmt → erdos_719_codim_four_stmt := @erdos_719_codim_four_of_erdos_719
example : ∀ n r : ℕ, (∅ : Finset (Finset (Fin n))).IsCompleteHypergraphDecomposition r ∅ :=
  @isCompleteHypergraphDecomposition_empty
example : ∀ {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}, H.IsUniform r →
    H.IsCompleteHypergraphDecomposition r H := @isCompleteHypergraphDecomposition_self
example : ((univ : Finset (Fin 3)).powersetCard 2).IsCompleteHypergraphDecomposition 2 {univ} :=
  @isCompleteHypergraphDecomposition_triangle
example : ¬ erdos_663_growing_k_stmt := @erdos_663_growing_k_false
example : erdos_663_growing_k_stmt → erdos_663_stmt := @erdos_663_of_growing_k
example : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 ≤ Real.log n ∧
    ∀ q : ℕ, q.Prime → ¬ q ∣ ∏ i ∈ Icc 1 (Erdos663Prep.kfun 30 n), (n+i) →
      2 * Real.log n < q := @Erdos663Prep.witness
```

## Appendix B · Strict Audit.lean output, verbatim

Exit 0. SHA-256 `0881fcc868623c40179f156cb80db6ac3d0215dea3dc5d9ae0c6e8eab703cb41`.

```text
'Placeholder.sanityDouble_twice' depends on axioms: [propext, Quot.sound]
'Placeholder.sanityDouble_even' does not depend on any axioms
'Placeholder.sanityDouble_two_eq_four' does not depend on any axioms
'Placeholder.sanity_main' depends on axioms: [propext, Quot.sound]
'Erdos663.erdos_663_of_growing_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos663Prep.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos663.erdos_663_growing_k_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_le_two_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_three_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_four_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_linear_127_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_of_packing_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_even_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_r6_n15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.codim3_stub' does not depend on any axioms
'Erdos719.codim4_stub' does not depend on any axioms
'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.bounds_stub' does not depend on any axioms
```

## Appendix C · bash ./verify.sh output, verbatim

Exit 0. Combined stdout and stderr, 273 lines, 15,307 bytes. SHA-256 `b4c1b987787c18e2ace29444eaa1fa88631ed656f00bfe0b08c06b308d6bb604`.

```text
== 1. Source scan (formal/, Audit.lean) ==
source scan OK (16 files: no sorry/admit/native_decide/axiom)
== 2. lake build ==
ℹ [8940/8941] Replayed Audit
info: Audit.lean:17:0: 'Placeholder.sanityDouble_twice' depends on axioms: [propext, Quot.sound]
info: Audit.lean:18:0: 'Placeholder.sanityDouble_even' does not depend on any axioms
info: Audit.lean:19:0: 'Placeholder.sanityDouble_two_eq_four' does not depend on any axioms
info: Audit.lean:20:0: 'Placeholder.sanity_main' depends on axioms: [propext, Quot.sound]
info: Audit.lean:25:0: 'Erdos663.erdos_663_of_growing_k' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:26:0: 'Erdos663Prep.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:27:0: 'Erdos663.erdos_663_growing_k_false' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:39:0: 'Erdos719.isCompleteHypergraphDecomposition_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:40:0: 'Erdos719.isCompleteHypergraphDecomposition_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:41:0: 'Erdos719.isCompleteHypergraphDecomposition_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:42:0: 'Erdos719.erdos_719_codim_le_two_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:43:0: 'Erdos719.erdos_719_codim_three_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:44:0: 'Erdos719.erdos_719_codim_four_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:45:0: 'Erdos719.erdos_719_codim_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:46:0: 'Erdos719.erdos_719_codim_three' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:47:0: 'Erdos719.erdos_719_codim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:48:0: 'Erdos719.erdos_719_le_two_r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:49:0: 'Erdos719.erdos_719_le_two_r' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:50:0: 'Erdos719.erdos_719_le_two_r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:51:0: 'Erdos719.erdos_719_linear_127_40' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:52:0: 'Erdos719.erdos_719_of_packing_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:53:0: 'Erdos719.erdos_719_even_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:54:0: 'Erdos719.erdos_719_r6_n15' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:55:0: 'Erdos719.codim3_stub' does not depend on any axioms
info: Audit.lean:56:0: 'Erdos719.codim4_stub' does not depend on any axioms
info: Audit.lean:59:0: 'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:60:0: 'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:61:0: 'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:62:0: 'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:63:0: 'Erdos195.bounds_stub' does not depend on any axioms
Build completed successfully (8941 jobs).
== 3. Axiom audit (lake env lean Audit.lean) ==
'Placeholder.sanityDouble_twice' depends on axioms: [propext, Quot.sound]
'Placeholder.sanityDouble_even' does not depend on any axioms
'Placeholder.sanityDouble_two_eq_four' does not depend on any axioms
'Placeholder.sanity_main' depends on axioms: [propext, Quot.sound]
'Erdos663.erdos_663_of_growing_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos663Prep.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos663.erdos_663_growing_k_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.isCompleteHypergraphDecomposition_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_le_two_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_three_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_four_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_codim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_le_two_r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_linear_127_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_of_packing_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_even_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.erdos_719_r6_n15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.codim3_stub' does not depend on any axioms
'Erdos719.codim4_stub' does not depend on any axioms
'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.bounds_stub' does not depend on any axioms
audit OK (30 declarations, axioms within ['Classical.choice', 'Quot.sound', 'propext'])
== 4. Python verifiers ==
{
  "constants": {
    "chebyshev_cutoff": 1048576,
    "f323_lower": "0.08013",
    "f324_upper": "0.07993",
    "taylor_sum_gt_650": true
  },
  "full_CRT": [
    {
      "A_size": 192,
      "L": 5,
      "M_y": 510510,
      "d": 441,
      "gaps_checked": 92,
      "k": 4,
      "k30": 101,
      "m": 2,
      "n": 439,
      "pair": [
        72711,
        73152
      ],
      "parity": 0,
      "parity_counts": [
        96,
        96
      ],
      "q": 19,
      "q_at_k30": 109,
      "q_gt_5_log_n": false,
      "t": 93,
      "y": 17
    },
    {
      "A_size": 7290,
      "L": 6,
      "M_y": 9699690,
      "d": 154,
      "gaps_checked": 3243,
      "k": 6,
      "k30": 93,
      "m": 3,
      "n": 151,
      "pair": [
        8570,
        8724
      ],
      "parity": 0,
      "parity_counts": [
        3645,
        3645
      ],
      "q": 23,
      "q_at_k30": 127,
      "q_gt_5_log_n": false,
      "t": 3244,
      "y": 19
    },
    {
      "A_size": 215040,
      "L": 9,
      "M_y": 223092870,
      "d": 206,
      "gaps_checked": 84846,
      "k": 8,
      "k30": 95,
      "m": 4,
      "n": 202,
      "pair": [
        1521315,
        1521521
      ],
      "parity": 1,
      "parity_counts": [
        107506,
        107534
      ],
      "q": 31,
      "q_at_k30": 101,
      "q_gt_5_log_n": true,
      "t": 84847,
      "y": 23
    }
  ],
  "large_L": "floor(exp(y/10)) bounded via exp(y/10)-1 <= L <= exp(y/10)",
  "limsup_samples": [
    {
      "log_n_upper_millionths_of_y": 206848,
      "x": 324
    },
    {
      "log_n_upper_millionths_of_y": 96880,
      "x": 900
    },
    {
      "log_n_upper_millionths_of_y": 46146,
      "x": 2500
    }
  ],
  "negative_controls": {
    "150_admits_pair_mod_13": false,
    "150_beats_factor_five": false,
    "f323_lt_0.08": false,
    "q(150,6)": 23,
    "q(152,6)": 19
  },
  "p_times_two_to_p": {
    "k30": 2114273123,
    "n": "p * 2^p",
    "p": 2147483647,
    "q_upper": 2147483647,
    "ratio_upper": "1/log(2)"
  },
  "scale_checks": [
    {
      "k_lower": 4309169540579320862272435921272603043636884166449944932424653323162473933016232600474435104832180619640670424768954218782016798880938158083,
      "log_n_upper_millionths_of_y": 179925,
      "loss_upper_millionths": 79925,
      "m": 1588060802832630733682592346210678000077924298766389843615360639279382970838607245419007424034464235022568177442674333351694414050935421605,
      "precision": 242,
      "x": 324
    },
    {
      "k_lower": 11677316234069377815594131533352212021720208256446363625874933080144402118271685150822682070911413405307834437420452558542854806246434271884,
      "log_n_upper_millionths_of_y": 179717,
      "loss_upper_millionths": 79717,
      "m": 4303514371065475031363968960773367057736998472242056040413428794329972645539685340032161324643706816953577856874991362492677923106185019922,
      "precision": 242,
      "x": 325
    },
    {
      "k_lower": 3538730457993246211924534321589997820987931473908233338990825031175126902989217154048117267709559879231595085891009729861179568559204792643258042770496671656329020501055597,
      "log_n_upper_millionths_of_y": 166847,
      "loss_upper_millionths": 66847,
      "m": 1305367422441035987647190751662412257380840524611916591779293213223774534208332877941896164797579914063438155367215469198644495892784894124120309107887793381640778233177734,
      "precision": 280,
      "x": 400
    },
    {
      "k_lower": 76038739022847325710508181182151807172614335470869747678570913981014918563755063016753071956497892014495801545985222774942412883637678818527435097068490467121740373895867131026815787434061070833094687119639034964485,
      "log_n_upper_millionths_of_y": 155263,
      "loss_upper_millionths": 55263,
      "m": 28071844357056748214795406656818241643612042311310908500511287377791104627887643845280158700166864183856848550400213842127701942520270954269205770234349956798755548631204374950490615020404956560074986395251376368878,
      "precision": 330,
      "x": 500
    },
    {
      "k_lower": 532776671758992068464680906442376080039009884018110530952565469648932136936547913982878297170526882775583460833347557484267529749151711257708390257104881969504364271524412872868800073233433272731714127878487093163356230278283929574676277151927349883025468356984036832447492707680220857729947512181571800596978632075116228168421686374973468079099245194683634945235183272133132037496167390630088392240919416814769648995636678727294306,
      "log_n_upper_millionths_of_y": 130404,
      "loss_upper_millionths": 30404,
      "m": 197007111401704699388887935224332312531693798532384578995280299138506385078244119347497807656302688993096381798752022693598298173054461289923262783660152825232320535169584566756192271567602788071422466826314006855168508653497941660316045367817938092905299728580132869945856470286534375900456564355589156220422320260518826112288638358372248724725214506150418881937494100871264232248436315760560377439930623959705844189509050047074217,
      "precision": 580,
      "x": 1000
    },
    {
      "k_lower": 52438130580545725919047375178342429023700579154207430109205396275007380095871469121629007770922356820283155879755383921930919400597731162078288024164832491870722162708124774533190328927192836005279466129880812275239369416377673326819502172254860224675118300419513674625363777430101485749085266903481317093964142295897641171324915846189115422375428781593993025702211860516791523954606861958421618044771179809889828549314234852412799476052573606260165529880928959994055923912096585860225859350223640890558793540152066345694687135534830461076603794404769989105153300837302496800848002803455299637830258709540651466593189601961380095149257788886345997725737715626706318505249755847628909026796231559520424755710106128650555858763039425573580809074476018599361400492883490552613101254285250090838061818250828057256029924864031438743107813282851976793011651152308579049042,
      "log_n_upper_millionths_of_y": 116589,
      "loss_upper_millionths": 16589,
      "m": 19405900971421842882411610376859257335456913348521353447817160012507567558882167089035768191742747817622670761063436872511424009617899995312360223235654164610458632811522784941174070611935233068035137622675940718873039640939095885656376541051274488664502580098253122690593104535989174551156908677720692568263755931663615374343534896867596939910008347407163422922526129065652243247616289767347387275556573143086525789542519940276975030195128766851398486752921511096760163855301154961645862653523840383862219159959786020370495115558184056462842678091395929057371558230728648290637880048215527562943243140426737110022665328503637871666950488931700673409991995220907252905162934145635276461453671811690958454708159030861263310590944972290111487987351667513830683245750901147196134817195610767559400767464854173358004251921975760440003388937695580672130434756691826279915,
      "precision": 1080,
      "x": 2000
    }
  ],
  "scope": "Finite checks only. The note proves limsup infinity and liminf zero for C=30.",
  "status": "ALL_CHECKS_PASSED"
}
=== r3_verify_dual.py: Exact Rational Dual & Combinatorial Core Verifier ===
[OK] Exact r_3(1..50) verified from scratch: r_3(19)=8, r_3(23)=9, r_3(29)=11, r_3(35)=13, r_3(39)=14, r_3(47)=16, r_3(49)=16, r_3(50)=16 (all extremal witnesses 3-AP-free; planted 3-AP control caught).
[OK] Planted bidirectional (+d=[0,1,2,3], -d=[3,2,1,0]) 4-AP controls PASSED.
[OK] Exact multi-step CoreZ J=[3, 4, 5, 6, 8, 9, 10, 11, 13, 14] for B=(17/50,43/100), R=(19/20,1]: 1024/1024 colorings strictly refuted (planted satisfiable core control caught).
[OK] Theorem R3-A1 (N / Erdos #196, ZERO partner ray q):
     - 1-constraint F1(1) exact proof: E_N/logN >= 1/2 => limsup T_N/r >= 3/2 (1.500000)
     - 3-constraint F1(1)+F1(3/4)+r_3(49)=16 exact proof (6 bpts, worst open (0, 1/2)):
       E_N/logN >= 10439/20874 (0.500095813) => limsup T_N/r >= 31313/20874 (1.500095813 > 3/2)
[OK] Theorem R3-A2 (Z / Erdos #195, 36 constraints, 70 exact breakpoints):
     - Worst region: open (33/95, 517/1480)
     - Exact rational E_Z/logN >= 1.422028512 > 1.422 > sqrt(2) = 1.414213562
       (exact algebraic check: bnd_Z^2 = 2.022165088 > 2)
     - UNCONDITIONAL BOUND: limsup T_Z(r)/r >= 3.422028512 > 3.422 > 2 + sqrt(2)!
[OK] Witness log-g-160.json (cov_R=160): pointwise F1/F2/F3a violations = 0/0/0.
[OK] Witness exp-g-160.json (cov_R=160): pointwise F1/F2/F3a violations = 0/0/0.
[OK] Witness grow0.json     (cov_R=386): pointwise F1/F2/F3a violations = 0/0/0.
[ALL CHECKS PASSED]
{
  "status": "ALL_CHECKS_PASSED",
  "min_slack": 0,
  "min_slack_by_n": {
    "7": 0,
    "8": 0,
    "9": 0
  },
  "sa_slack": {
    "7": 1,
    "8": 3,
    "9": 4
  },
  "random_trials": 32,
  "boundary_trials": 25,
  "rejected": 13
}
{
  "status": "ALL_CHECKS_PASSED",
  "duality_trials_n7_n8": 16
}
VERIFY_OK
```

## Cleanup

I compared both transcripts and the stdin text byte for byte with the captured files before removing the snapshot using Python `shutil.rmtree('/tmp/check_719_ext_formal')`. The subsequent `os.path.lexists` check returned `False`. All temporary Lean outputs were inside that tree. Agent C's existing Lake cache was untouched. The only entry in `git status -s` was the requested report.

```text
?? reviews/bank_719_ext_formal_codex_check.md
```
