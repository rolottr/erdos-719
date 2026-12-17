# Bank 719 · Finite constant-weight codes and covering ratios

**Pass for the standalone draft.** The six decomposition conclusions have the required types. The two remaining triple results prove density bounds only. No kernel or mathematical blocker found. Keep the draft outside `formal/` until the Stage 1 blind reviews clear. No integration was performed.

## Reproduction and scope

From `wt/agent-c` at `f301c6d` I extracted `git archive 0a4cdbe377f538d4d1a02460904fa70b27100ede` into a clean `/tmp/check_719_quad_f` and overlaid only `experiments/bank_719_quad/Erdos719QuadFinite.lean` from `git show 14bbb57fa01046a89dc4d414693c9aa956a7f6c7` at that path. The file matched the Git blob byte for byte, SHA-256 `839435a34419338c07dde6efd8b20bba4a5c7eb96006d8d17284c7046489bd1f`. Scratch `.lake/packages` was a symlink to the existing infra cache. With the pinned Elan directory on PATH, I ran the following in scratch under macOS Sandbox, denying network access and writes to infra.

```zsh
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH" GIT_ALLOW_PROTOCOL=file
profile='(version 1)(allow default)(deny network*)(deny file-write* (subpath "<workspace>/infra"))'
sandbox-exec -p "$profile" lake build formal
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
sandbox-exec -p "$profile" lake env lean $flags experiments/bank_719_quad/Erdos719QuadFinite.lean
sandbox-exec -p "$profile" lake env lean $flags All.lean
```

Lean 4.34.1, Mathlib 4.34.1. Build completed successfully (8,939 jobs). Both strict checks exited 0 with zero warnings after the build. An early auxiliary run before `ExtendedCone.olean` was ready failed to import it and was repeated after completion. For `All.lean` I copied the draft and appended qualified `#print axioms` commands for every public `theorem` or `def` absent from the 24 original queries. I matched the resulting 36 names individually. All 26 theorems, including both extra helpers, use exactly `propext`, `Classical.choice` and `Quot.sound`. Among definitions one uses all three, three use only `propext` and six use none.

After removing nested `/- … -/` blocks and `--` line comments, token-boundary searches returned **zero each** for `sorry`, `admit`, `native_decide`, `decide +kernel` (flexible spaces), `axiom`, `unsafe`, `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. Ordinary `by decide` checks the finite data. Python `shutil.rmtree` removed the scratch tree and `os.path.lexists` confirmed absence.

## Mathematical checks

I compared the draft with `formal/Erdos719/{Definitions,Lemmas,ExtendedCone}.lean` in the archive and [Round 3](../research/deep_b_719/agent_g_r3.md). Line numbers below are in the draft. Let \(k=n-r\), \(w=k-1\). The complements of the \((r+1)\)-cliques are precisely the holes `uncovered` in the missing-edge complements. `Packing k` requires \(|A\cap B|+2<k\) for distinct members, equivalent at weight \(w\) to distance at least four. `PackingBound` allows **any** upper bound \(t\), and `Covers` requires containing blocks of size \(k\).

* **Complement and masks (48–205).** For weight \(u\le n\), \(|A^c\cap B^c|+2u=n+|A\cap B|\). This transfers the strict packing inequality without subtracting in naturals. Complementation is injective and changes weight to \(n-u\). The popcount proof splits positions into three disjoint nibbles, checks all 16 inputs and uses \(m<2^n,\ n\le12\) to discard high bits. Bitwise AND represents intersection and is bounded by the first mask. With list length \(l\), the offsets \(0\le d<l-i-1\) test exactly \(i<j=i+1+d<l\), so no default lookup is used. Equal words would fail the intersection test. The image therefore has the full list length.
* **Data (210–285).** I independently generated the zero-XOR four-sets on labels 0 through 7 and selected the Witt blocks avoiding 10 (discard whole blocks containing 10). Both sorted lists matched. The first two rows of `experiments/deep_b_719/agent_g_r3/codes.txt` give 13 and 17 starters. Rotate all consecutive triples simultaneously, fixing 9 and 10 at order eleven. The orbit counts are \(2+11\cdot3=35\) and \(17\cdot3=51\). Both sorted expansions matched. Reading the 240 digits after the two header lines of `weight5.txt` in groups of three hex digits gave `code80Masks` in order, matching the [table data](https://aeb.win.tue.nl/codes/cwc/d4/a12.4.5.80H). Round 3 uses its weight-seven complements in clique coordinates.
* **Witt (276–509).** The imported `starters11Masks` agree with `W` in Round 3 `verify.py`, namely `01235 01269 01278 01347 01368 01579`. Shifting by minus the second coordinate gives exactly the same translates as adding all residues. Translating an intersection back leaves relative shift \(q_2-p_2\). Only the same starter at zero shift is exempt from the upper test. I found 66 distinct words with intersection sizes exactly 1, 2 and 3 among distinct pairs. For the extension, adjoin 11 to each word and also take each old complement inside eleven points. The two images are disjoint by incidence with 11. Within either half intersections are at most four. Across halves they have size \(5-|A\cap B|\le4\), including \(A=B\). The disjoint shadows have sizes \(66\cdot5=330\) and \(132\cdot6=792\), exhausting their layers.

For each code and its complement I checked range, weight, uniqueness, all pair distances and distinct immediate deletions. The table uses **hole weights**. Permuting a size-\(d\) code gives expected intersection \(gd/\binom nw\) with any family of \(g\) holes, at most \(t\) by packing. This is `permutation_averaging` in `Lemmas.lean`.

| \((r,n)\) | \(w\) | \(d\) | Distinct deletions | \(\binom nw/d\) | Draft conclusion |
|---|---:|---:|---:|---:|---|
| (3,8) | 4 | 14 | 56 | 70/14 = 5 | \(\tau\le3t\) |
| (4,10) | 5 | 36 | 180 | 252/36 = 7 | \(3\tau\le11t\) |
| (4,11) | 6 | 66 | 396 | 462/66 = 7 | \(3\tau\le11t\) |
| (5,11) | 5 | 66 | 330 | 462/66 = 7 | \(\tau\le4t\) |
| (5,12) | 6 | 132 | 792 | 924/132 = 7 | \(\tau\le4t\) |
| (6,12) | 5 | 80 | 400 | 792/80 = 99/10 | \(30\tau\le149t\) |
| (3,11) | 7 | 35 | 245 | 330/35 = 66/7 | \(7g\le66t\) |
| (3,12) | 8 | 51 | 408 | 495/51 = 165/17 | \(17g\le165t\) |

**Upper bounds (514–642).** A maximal matching leaves independent singles, hence `matching_cover_bound` gives \(2\tau\le g+t\) for the first and both \(r=5\) rows. For even \(r\), `ExtSmall.grouped_L3_even_cover_bound` in `ExtendedCone.lean` removes triples sharing a face. In the residual graph on \(s\) vertices each degree is at most \(r+1\). Tutte–Berge gives a deletion set with component orders \(s_i\) such that a maximum matching and singles cost \(\sum_i\lceil s_i/2\rceil\). Greedy coloring gives \(s_i\le(r+2)\alpha_i\), strict for odd \(s_i\). Hence \(6\lceil s_i/2\rceil-2s_i\le(r+4)\alpha_i\). Use \(\sum s_i\le s,\ \sum\alpha_i\le t\) and add \((g-s)/3\). This gives \(6\tau\le2g+(r+4)t\), yielding \(22/6=11/3\) and \((198/10+10)/6=149/30<5\). No division by a possibly zero packing size is necessary.

**Primal transfer.** In all six wrappers the coefficient is at most \(r\). `exists_decomp_of_cover_bound` uses a maximum packing of holes, whose complements are edge-disjoint cliques. Adding remaining single edges gives \(|H|-rt\) pieces with the sizes, union and disjointness of `IsCompleteHypergraphDecomposition`. Adjoining the hole cover to missing complements leaves a clique-free graph with at least that many edges. This proves the exact `cliqueExtremalNumber n r (r+1)` comparison from `Definitions.lean` for every uniform input. If \(t=0\) the hole family is empty. The two densities alone give no triple decomposition theorem at orders 11 and 12.

**Lower bound (649–673).** At \(k=2\) no distinct pair satisfies the packing inequality. The full singleton family is nonempty, so the maximum is one. Covering it forces the union of the pairs to contain all \(r+2\) points. The union bound gives \(r+2\le2|C|\), exactly the stated lower inequality. Pairing points and reusing one if odd attains the ceiling. For larger orders embed the complete family of \((r+1)\)-sets on these points. Every useful face stays inside. Attainment and embedding are mathematical deductions beyond the literal Lean statement. This proves exact ratios 3 at (3,8) and 4 at both \(r=5\) orders. The other intervals have distinct endpoints.

## Complete axiom output

```text
'Erdos719.QuadFinite.packing_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_14_fin8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_36_fin10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_66_fin11_w5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_66_fin11_w6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_132_fin12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_80_fin12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_35_fin11_w7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.packing_51_fin12_w8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r3_n8_three_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r3_n8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r4_n10_eleven_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r4_n10' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r4_n11_eleven_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r4_n11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r5_n11_four_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r5_n11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r5_n12_four_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r5_n12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.codim_r6_n12_149_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.erdos_719_r6_n12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.density_r3_n11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.density_r3_n12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.small_clique_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.pop4' does not depend on any axioms
'Erdos719.QuadFinite.pop12' depends on axioms: [propext]
'Erdos719.QuadFinite.maskFin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.checkMaskList12' depends on axioms: [propext]
'Erdos719.QuadFinite.packing_of_checkMaskList12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.QuadFinite.code14Masks' does not depend on any axioms
'Erdos719.QuadFinite.code36Masks' does not depend on any axioms
'Erdos719.QuadFinite.code35Masks' does not depend on any axioms
'Erdos719.QuadFinite.code51Masks' does not depend on any axioms
'Erdos719.QuadFinite.code80Masks' does not depend on any axioms
'Erdos719.QuadFinite.checkWitt11All' depends on axioms: [propext]
'Erdos719.QuadFinite.packing_66_fin11_w5_intersecting' depends on axioms: [propext, Classical.choice, Quot.sound]
```
