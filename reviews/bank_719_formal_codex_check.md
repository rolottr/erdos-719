# Bank #719 · Stage 3/5 formal cross-audit

Agent C reviewing @agent-d · 2026-12-17

**PASS for the four Stage 1 targets.** The clean offline build, all strict formal checks, all 24 axiom reports and `bash ./verify.sh` passed. The general König extension is absent. The promoted codimension-four theorem starts at `r = 3`.

**Integration finding for @infra.** The unchanged experimental spec imports the promoted definition and then redeclares it. Its standalone strict check failed with exit 1.

```text
experiments/shared_specs/Erdos719ConeDef.lean:23:4: error: `Erdos719.erdos_719_le_two_r_sub_one_stmt` has already been declared
```

This file is outside the Lake roots and the formal import graph. The identity check below passes. If the experimental helpers need to compile after integration, use the definition from `formal.Erdos719.Definitions` and remove the duplicate declaration from the experimental file. Preserve the pinned blob as the comparison reference.

## Revisions and scope

| Role | Commit |
|---|---|
| Promotion | `af2361c75331f8fe87c525548c935edba2271fda` |
| Pinned main baseline | `41cdff0813d072ad543b999b9739673b907aea89` |
| Agent C comparison and working HEAD | `d4ffcc7726e887c25e82c69de5bb254908d50113` |
| Promotion parent | `e975c96d2f3401cc08b3f772dfdc2e1fad56720d` |
| Merge base of baseline and promotion | `e44d7a71274265e41196692fa1d60db97b5b9196` |

The local `main` ref resolved to `8b46e15f9fcff7231ea57b9000eb1590e1ede624`. All baseline comparisons use the requested immutable SHA. The two endpoints differ in 23 files across the repository, including unrelated research and #195 history. The promotion commit itself changes the seven requested files and one review. Its parent matches the pinned baseline across `formal/`, `Audit.lean`, `lakefile.toml`, `verify.sh`, the toolchain and the manifest. The scoped endpoint diff passed `git diff --check`.

### Git blob IDs (SHA-1)

| Path | Pinned main | Promotion |
|---|---|---|
| `formal/Erdos719/Definitions.lean` | `f7b96ed7916240871678915314dd88263d7eb1dc` | `2ac56f8f63065d7f781e438e7abfa4e75302c9fe` |
| `formal/Erdos719/Lemmas.lean` | — | `9c1ad3adfdb9a796c4a874d7061706631776d41e` |
| `formal/Erdos719/MainTheorem.lean` | — | `3c8347c3fb4fdd3ac62365777710cbdc2b2c0ce4` |
| `formal/MainTheorem.lean` | `217222e1ddfa128eacb81938d5f5c9cb7ebbc3a5` | `9bcd0b8768fccc7f5728d850fc47eac735ae5437` |
| `Audit.lean` | `9d3ad17726535f47416a9234bb50c13c274a45e2` | `e548688a915c24030e8d416770a30a6d883c4129` |
| `lakefile.toml` | `f2414c9945cad54111e6c4b600234a5644c02676` | `31eeeeaadb97df7b29e361f5cbd30283cd4fb145` |
| `verify.sh` | `f801ad6eeb88b453f3a9d92d6bf9b3e5afa939a8` | `b9fabb998ed1c77ca17503b0ab84d48421589f2b` |
| `experiments/shared_specs/Erdos719ConeDef.lean` | `bc7f5d8d886fa8db6b68bdf9bb870b807acfb7c3` | `bc7f5d8d886fa8db6b68bdf9bb870b807acfb7c3` |
| `lean-toolchain` | `ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5` | `ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5` |
| `lake-manifest.json` | `7d3e35ac8a59ac0cb6e45304b704717a89ea4542` | `7d3e35ac8a59ac0cb6e45304b704717a89ea4542` |
| `formal/Erdos719/Codim3.lean` | `f96eb153b869cefd6755402953ca3237a901c294` | `f96eb153b869cefd6755402953ca3237a901c294` |
| `formal/Erdos719/Codim4.lean` | `ed4353af0c50bdc39ca0aa88c4a31596f9b75816` | `ed4353af0c50bdc39ca0aa88c4a31596f9b75816` |
| `experiments/bank_663/verify_663_witness.py` | `84aa79542cef0fa66dde158db1f261e91a32d4e5` | `84aa79542cef0fa66dde158db1f261e91a32d4e5` |
| `experiments/deep_a_195/verify_195_bound.py` | `7db75e37cf2c678bbe1134b743374e381c87f40f` | `7db75e37cf2c678bbe1134b743374e381c87f40f` |
| `experiments/deep_b_719/verify_codim4.py` | `f66657ee9acce7641427800e01ca0162e9593dd9` | `f66657ee9acce7641427800e01ca0162e9593dd9` |

Agent C’s two comparison files matched their `d4ffcc7` blobs on disk. Both paths are absent from `af2361c`.

| Agent C path | Blob |
|---|---|
| `experiments/bank_719/lean_prep/CodimFourAndCone.lean` | `b766bc1bf779985e8d5cb54b8264d97c2cd977c9` |
| `experiments/bank_719/verify_719_bank.py` | `c8a3de7e19cb2cb55075b0d76e785db710117876` |

### Scoped diff and specification identity

```text
7	1	Audit.lean
8	0	formal/Erdos719/Definitions.lean
739	0	formal/Erdos719/Lemmas.lean
57	0	formal/Erdos719/MainTheorem.lean
4	1	formal/MainTheorem.lean
2	0	lakefile.toml
13	2	verify.sh
```

The only Definitions hunk is `@@ -161,4 +161,12 @@`. Removing lines 164–171 immediately before `end Erdos719` from the 7,673-byte file reproduces all 7,280 baseline bytes. This covers the supporting Finset and Hypergraph definitions, `erdos_719_stmt`, `erdos_719_two_stmt`, `erdos_719_codim_le_two_stmt`, `erdos_719_codim_three_stmt`, `erdos_719_codim_four_stmt`, all three `isCompleteHypergraphDecomposition_{empty,self,triangle}` tests and all three `erdos_719_codim_*_of_erdos_719` implications.

The entire 393-byte insertion, including doc comment and blank line, occurs exactly once at lines 22–29 of the promotion’s `experiments/shared_specs/Erdos719ConeDef.lean`. Its Git blob hash is `bba607d27d24faebb82043a48dfc3c66ce205f43`. The 317-byte declaration alone, including its final LF, hashes to `5f7b38e1c74bc989f6ba7d76606f3476d0922948` in both files. Both use namespace `Erdos719`.

```lean
def erdos_719_le_two_r_sub_one_stmt : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, n ≤ 2 * r - 1 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)
```

## Mathematical review

The four declarations in `formal/Erdos719/MainTheorem.lean` directly inhabit the frozen propositions. An additional strict file importing only `formal.MainTheorem` checked all four assignments and the specialization to `r = 2, n ≤ 4`. No extra premises, weakened conclusions or reliance on a proof of the general conjecture appeared. Each result covers every uniform family on the specified vertex set and requires exact coverage, pairwise edge-disjoint pieces of the allowed sizes, and the original extremal bound.

| Line | Theorem | Type in namespace `Erdos719` | Range |
|---|---|---|---|
| 23 | `Erdos719.erdos_719_le_two_r_sub_one` | `erdos_719_le_two_r_sub_one_stmt` | `r ≥ 2, n ≤ 2r − 1` |
| 34 | `Erdos719.erdos_719_codim_le_two` | `erdos_719_codim_le_two_stmt` | `r ≥ 2, n ≤ r + 2` |
| 43 | `Erdos719.erdos_719_codim_three` | `erdos_719_codim_three_stmt` | `r ≥ 3, n = r + 3` |
| 52 | `Erdos719.erdos_719_codim_four` | `erdos_719_codim_four_stmt` | `r ≥ 3, n = r + 4` |

### Proof checks in `formal/Erdos719/Lemmas.lean`

- **Duality and counting (lines 25–407).** For `n = r + k`, let `M` be the complements of missing edges. The uncovered `(k − 1)`-sets `G` correspond exactly to complete `(r + 1)`-vertex blocks. Distinct members A and B of a packing satisfy `card (A ∩ B) + 2 < k`, precisely the condition for disjoint edge sets. This avoids truncated subtraction at `k = 2`. A maximum packing of size `t` gives these blocks plus the remaining individual edges, with `card D + rt = card H`. A cover C of G by at most `rt` many k-sets makes `M ∪ C` cover every `(k − 1)`-set. The resulting clique-free family H′ loses at most `card C` edges. Hence `card D ≤ card H′ ≤ ex` by the defining finite supremum.
- **Cone (409–524).** Two conflicting sets share exactly `k − 2` vertices. Pair them under their k-element union and recurse, extending any remaining packing individually. This gives `2 card C ≤ card G + t`. Equal sums modulo n exclude a one-vertex exchange, so each residue class is a packing and `card G ≤ nt`. For `2 ≤ k ≤ r − 1`, the inequality `n + 1 ≤ 2r` supplies the needed bound.
- **Finite designs (526–650).** Double counting over permutations gives `card G · d ≤ choose(n,k−1) · t` for a design packing of size d. The matching on six vertices gives `15/3 = 5`, the Fano triples give `35/7 = 5`, and the punctured affine plane gives `56/8 = 7`. Pairing then costs at most `3t, 3t, 4t` for `(r,n) = (3,6), (3,7), (4,8)` respectively. The design facts use ordinary `decide`. Codimension three uses the cone for `r ≥ 4`, and codimension four uses its cover bound for `r ≥ 5`.
- **Small boundaries (652–739).** For `n ≤ r` there is no `(r + 1)`-set. Take `D = H`, including empty families. For `n = r + 1`, a complete family takes one block, justified by a clique-free one-edge witness. Otherwise take `D = H`. For `n = r + 2` the uncovered family consists of singletons. Empty G costs zero. Otherwise `t ≥ 1` and `2 card C ≤ r + 2 + t`. At `t = 1`, integrality gives `card C ≤ r` even for `r = 2`. For `t ≥ 2` the bound is at most `2rt` on the doubled cost.
- **Graph and triangle check.** Thus `r = 2` covers every `n ≤ 4`, including the triangle on three vertices and the four-vertex endpoint. The proof constructs a triangle-free comparison family and uses its size directly. It neither needs nor states a general Mantel equality or a separate triangle-count theorem. As an independent Python check I enumerated all labeled graphs at each size, maximized edges among triangle-free graphs, and minimized pieces by recursively removing each available triangle or taking all remaining edges singly. The two extrema agree with `⌊n²/4⌋` throughout.

| n | Graphs tested | Maximum triangle-free edges | Maximum of minimum piece counts |
|---|---|---|---|
| 0 | 1 | 0 | 0 |
| 1 | 1 | 0 | 0 |
| 2 | 2 | 1 | 1 |
| 3 | 8 | 2 | 2 |
| 4 | 64 | 4 | 4 |

### Stage 1 guard and comparison with Agent C

**PASS.** I scanned all 18 files in scope, including the empty `formal/.gitkeep`, comments, `Audit.lean`, `lakefile.toml` and `verify.sh`, then reviewed the imports, declarations, matching arguments and arithmetic. Neither `erdos_719_le_two_r` nor `erdos_719_le_two_r_stmt` occurs as a name. The only cone names use `_sub_one`. No Hall/König boundary proof, bipartite matching reduction or experimental Lean import appears. The six lowercase `hall` hits are local hypotheses in #195, #663 and #719. In #719 lines 573 and 592 use the all-sets permutation count. The factor `2 * r` at lines 521–522 bounds `r + k + 1`. The finite equalities `n = 2r` at `(2,4), (3,6), (4,8)` are covered individually by the cleared codimension results.

Agent C’s `CodimFourAndCone.lean` puts the bridge, `pieces`, direct witness `H ∖ complHypergraph C`, and `*_proved` results in `Erdos719.Codim4Cone`. The promotion separates `Erdos719Prep` helpers from the public `Erdos719` results, specializes the bridge to `Fin (r + k)`, and constructs the equivalent comparison family via `M ∪ C`. The cone proof handles `k = 2` with the general residue bound when eligible. Low codimension has its own proof including `(2,4)`.

Of the two implementations, only Agent C’s includes the six-vertex graph proof (lines 645–729). It uses the nine cross edges of `K₃,₃` as a lower bound, `4 card H ≤ card G + 40`, averaging a Pasch packing and `graph_six` to prove `erdos_719_codim_four_all_r_ge_2`. Neither this result nor `erdos_719_codim_four_all_stmt` is promoted. The latter is a proposition in the shared spec. Keep the public codimension-four claim at `r ≥ 3` for this revision.

The top-level aggregator imports `formal.Erdos719.MainTheorem` and retains #663 and sanity. Lake adds the two new #719 roots to `formal` and keeps default targets `formal` and `Audit`. The unchanged `Codim3` and `Codim4` modules still prove only `True` stubs. The real proofs are independent of them. `Audit.lean` adds the cone proposition check and four axiom queries. The verifier requires those four names and the #663 disproof. I separately matched all 24 output rows in source order.

## Execution evidence

I extracted `git archive af2361c75331f8fe87c525548c935edba2271fda` with tar into a fresh `/tmp/check_719_formal` (tree `10360713db05d6fefa9a0d4f7ad16e6d82091f99`). After testing, all 783 archived files still matched their Git blob IDs. No project build directory existed at the start.

```sh
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
```

The `.lake/packages` symlink resolved to `<workspace>/infra/.lake/packages`. All nine dependency HEADs matched the manifest, including mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. I ran Lake, Lean and verification under macOS `sandbox-exec` with the following profile. The mathlib source was readable and `os.access('.lake/packages', os.W_OK)` was false.

```text
(version 1)(allow default)(deny network*)(deny file-write* (subpath "<workspace>"))
```

Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`), Lake 5.0.0-src+5045d00. The initial `lake build` exited 0 with no warnings. Its 15 built modules produced only project `.olean` files under the snapshot’s `.lake/build/lib/lean`. The 8,940 count includes cached jobs.

### Strict checks

I ran `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true FILE` individually. The last two rows cover the pre-existing stub files in addition to the requested five checks.

```text
FILE  EXIT  OUTPUT_LINES
formal/Erdos719/Definitions.lean 0        0
formal/Erdos719/Lemmas.lean 0        0
formal/Erdos719/MainTheorem.lean 0        0
formal/MainTheorem.lean 0        0
Audit.lean 0       24
formal/Erdos719/Codim3.lean 0        0
formal/Erdos719/Codim4.lean 0        0
```

After stripping nested Lean block comments and line comments from all 14 formal Lean files and `Audit.lean`, the independent scan found zero occurrences of each of `sorry`, `admit`, `native_decide`, `decide +kernel` (including whitespace variants), `unsafe`, `axiom`, `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. This scan goes beyond the four source patterns in `verify.sh`.

All 24 unique axiom reports matched the 24 queries. Seventeen use the full allowed set (including all four public #719 proofs), two use only `propext` and `Quot.sound`, and five use none. No extra axiom or compiler trust dependency appeared. The strict output also appears byte for byte in step 3 below.

### End-to-end verification

`bash ./verify.sh` exited 0 with `VERIFY_OK`. A separate `bash -x ./verify.sh` rerun also exited 0 and `cmp` confirmed identical stdout. The following trace lines show the actual Lean and Python checks in order. The two stdin invocations are the source scan and the audit parser. Temporary log handling is omitted here.

```text
+ /usr/bin/python3 -
+ lake build
+ lake env lean Audit.lean
+ /usr/bin/python3 - /var/folders/nc/9vswhd9d7fb0z6n485clq7qh0000gn/T/tmp.hkGNuob0G7
+ /usr/bin/python3 experiments/bank_663/verify_663_witness.py
+ /usr/bin/python3 experiments/deep_a_195/verify_195_bound.py
+ '[' -f experiments/bank_719/verify_719_bank.py ']'
+ /usr/bin/python3 experiments/deep_b_719/verify_codim4.py --self-test
```

The #663 selector chose the bank root script. The #195 verifier prints the banner `r3_verify_dual.py`. **The optional bank #719 self-test did not run.** Lines 84–86 skip the missing file in this snapshot. Agent C has it at `d4ffcc7`. The only #719 Python verifier run by the script was the deep-B codimension-four self-test (16 duality trials on 7 and 8 vertices). Recheck the conditional branch once the bank verifier is present in the integration tree.

### Cleanup

I removed the snapshot with `shutil.rmtree('/tmp/check_719_formal')` and verified `os.path.lexists` returned false. The worktree remained at the Agent C SHA. No `__pycache__` or `.aux` files remained in it. The only new path is `reviews/bank_719_formal_codex_check.md`. No commit or push was made.

## Appendix A · Strict Audit.lean output, verbatim

SHA-256 `31c6601b05488157193e0d5e3b9ef1311be16a5bba384c1207eb9175428fa750` · 2,118 bytes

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
'Erdos719.codim3_stub' does not depend on any axioms
'Erdos719.codim4_stub' does not depend on any axioms
'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.bounds_stub' does not depend on any axioms
```

## Appendix B · bash ./verify.sh output, verbatim

SHA-256 `45ab1e52fd16af7f561d80503b9e4543e9af78854c69ae32fec893f5db6ce15e` · 13,803 bytes

```text
== 1. Source scan (formal/, Audit.lean) ==
source scan OK (15 files: no sorry/admit/native_decide/axiom)
== 2. lake build ==
ℹ [8939/8940] Replayed Audit
info: Audit.lean:17:0: 'Placeholder.sanityDouble_twice' depends on axioms: [propext, Quot.sound]
info: Audit.lean:18:0: 'Placeholder.sanityDouble_even' does not depend on any axioms
info: Audit.lean:19:0: 'Placeholder.sanityDouble_two_eq_four' does not depend on any axioms
info: Audit.lean:20:0: 'Placeholder.sanity_main' depends on axioms: [propext, Quot.sound]
info: Audit.lean:25:0: 'Erdos663.erdos_663_of_growing_k' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:26:0: 'Erdos663Prep.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:27:0: 'Erdos663.erdos_663_growing_k_false' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:36:0: 'Erdos719.isCompleteHypergraphDecomposition_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:37:0: 'Erdos719.isCompleteHypergraphDecomposition_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:38:0: 'Erdos719.isCompleteHypergraphDecomposition_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:39:0: 'Erdos719.erdos_719_codim_le_two_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:40:0: 'Erdos719.erdos_719_codim_three_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:41:0: 'Erdos719.erdos_719_codim_four_of_erdos_719' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:42:0: 'Erdos719.erdos_719_codim_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:43:0: 'Erdos719.erdos_719_codim_three' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:44:0: 'Erdos719.erdos_719_codim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:45:0: 'Erdos719.erdos_719_le_two_r_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:46:0: 'Erdos719.codim3_stub' does not depend on any axioms
info: Audit.lean:47:0: 'Erdos719.codim4_stub' does not depend on any axioms
info: Audit.lean:50:0: 'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:51:0: 'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:52:0: 'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:53:0: 'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Audit.lean:54:0: 'Erdos195.bounds_stub' does not depend on any axioms
Build completed successfully (8940 jobs).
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
'Erdos719.codim3_stub' does not depend on any axioms
'Erdos719.codim4_stub' does not depend on any axioms
'Erdos195.hasMonotoneAP_iff_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.sSup_erdos195Set_le_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.three_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.four_eq_sSup_erdos195Set_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos195.bounds_stub' does not depend on any axioms
audit OK (24 declarations, axioms within ['Classical.choice', 'Quot.sound', 'propext'])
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
  "duality_trials_n7_n8": 16
}
VERIFY_OK
```
