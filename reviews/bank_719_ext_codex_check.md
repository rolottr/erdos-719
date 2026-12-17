# Erdős 719 · Independent Stage 3 cross-audit

**Pass for integration.** I found no statement mismatch, proof gap or additional
axiom in the pinned source. This checks standalone proofs. The public exports
and the unified repository audit remain pending.

## Evidence

I extracted `experiments/bank_719_ext/Erdos719TwoRLemmas.lean` by
`git show` from `e2cfa64384ec24b109cd75c7e67fc22e5da4bbda` into a fresh
`/tmp/check_719_ext_d/`. The source SHA-256 was
`ecf905c8a416a4270a5fec2969bf5d7384448f460472f570c1b413da8f2368ca`.
I used the shared Elan installation on `wt/agent-c` at `08fac50`
(descendant of `17c4822`).

* The unmodified file passed `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, exit 0. The 12 original printouts all had precisely the three standard axioms.
* The text from the first mirrored definition through the third body matched the shared source byte for byte after stripping outer whitespace. I compiled `experiments/shared_specs/Erdos719TwoRDef.lean` with the same flags to a matching module tree under the temporary root, prepended that root to Lake's `LEAN_PATH`, and confirmed its resolution with `lean --deps`. I replaced section 0 with the shared import and checked these assignments without unfolding, coercion lemmas or further hypotheses. The second strict build exited 0.

```lean
example : Erdos719.erdos_719_le_two_r_stmt := Erdos719.Ext.erdos_719_le_two_r
example : Erdos719.erdos_719_le_two_r_add_one_stmt := Erdos719.Ext.erdos_719_le_two_r_add_one
example : Erdos719.erdos_719_linear_127_40_stmt := Erdos719.Ext.erdos_719_linear_127_40
```

* After stripping nested block comments and line comments the scan found zero occurrences of `sorry`, `admit`, `native_decide`, `decide +kernel`, `axiom`, `unsafe`, `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`.
* I replaced the print list with one `#print axioms` per theorem or lemma, including private declarations inside the namespace. I matched all 25 names in source order and checked each dependency list against the whitelist. Only the three concrete code checks use just `propext`. Here is the full output, including Lean's line wrapping.

```text
'_private._stdin.0.Erdos719.Ext.shared_k_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.extend_subsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.bipartite_pair_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.two_r_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.erdos_719_le_two_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.peel_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.pair_star_or_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.private_neighbor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.grouped_L3_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.grouped_L7_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.erdos_719_five_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.erdos_719_linear_127_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.countBitsAux_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.card_fin_filter_eq_countBitsAux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.Erdos719.Ext.card_maskToFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.card_inter_shift_maskToFinset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erdos719.Ext.packing_of_checkListCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.packing_of_checkCyclicCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.Erdos719.Ext.code9_ok' depends on axioms: [propext]
'_private._stdin.0.Erdos719.Ext.starters11_ok' depends on axioms: [propext]
'_private._stdin.0.Erdos719.Ext.starters13_ok' depends on axioms: [propext]
'Erdos719.Ext.codim_r4_n9_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.codim_r5_n11_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.codim_r6_n13_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Ext.erdos_719_le_two_r_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mathematical checks

**Boundary and bridge (lines 66–332).** For n ≤ r no clique exists, and the proof uses the existing trivial case. For n = r+1 it uses codimension one, so the sole possible hole is the empty set and no negative intersection threshold is needed. For k = n−r ≥ 2 the complement of each clique is a (k−1)-set outside the shadow of the missing-edge complements. Two distinct conflicts have intersection exactly k−2, hence union of size k. Packing and hitting therefore have the right meaning for the imported decomposition bridge. At k = 2 every two singletons conflict. A nonempty family needs at most ⌈(r+2)/2⌉ ≤ r blocks, with equality 2 on the full (2,4) example.

**Hall implements the König cost.** For a pair of disjoint independent classes L,R and S ⊆ L, the independent set S ∪ (R ∖ N(S)) gives |S| ≤ |N(S)| + t − |R|. The proof first obtains |R| ≤ t. Tagging t−|R| dummy neighbors by the other summand keeps them disjoint from real neighbors. The empty S is handled separately. Hall's injection matches at least |L|+|R|−t real pairs. A real pair uses its union, a dummy match or unused right member any extension to size k. The total is at most t even if unions coincide. Empty, unbalanced and edgeless pairs need no special positivity assumption. Residues 2i and 2i+1 for i < r exhaust the classes by integer division, including padding when n < 2r. The union bound costs rt.

**Grouping (334–891).** Strong induction removes exactly j members in a common block, leaving multiplicity below j and charging at most one block even on repeated choices. Every residual packing inherits the original bound. For multiplicity i, each (k−1)-set has r+1 extensions and at most (r+1)(i−1) neighbors. Two nonadjacent private neighbors could replace their unique neighbor in a maximum packing P. Their exchange coordinates therefore agree in one coordinate throughout the private clique. In these dual coordinates fixed deletion gives ≤ r+1 choices and fixed insertion gives ≤ i−1. For i ≤ r+2 both are ≤ r+1. Counting incidences plus one extra charge per private neighbor yields 2|R| ≤ (2+i(r+1))|P|. This includes empty residuals.

The matching finish gives 6|C| ≤ 2g+(r+5)t for L = 3. For L = 7 the coefficients on g and the residual sizes 6 through 2 at scale 420 are 60,10,14,21,35,70, with 210t left over. Substitution gives 840|C| ≤ 120g+(459r+1179)t. The helper needs only r ≥ 4 since i ≤ 6. The target uses r ≥ 5, so natural subtraction is safe. With g ≤ nt the threshold becomes 120n+1179 ≤ 381r. Neither proof divides by t.

**Finite checks (893–1135).** The bit counter is related to finset cardinality on the first n positions. The list test compares distinct indices. The cyclic test compares every relative shift except equal starter at shift zero. Separation forces injectivity, ruling out short or overlapping orbits. Ordinary kernel `decide` checks the masks. The 18 words at (4,9) and 66 at (5,11) give density 7. At (6,13), 11 starters give 143 words of weight six, so 1716/143 = 12 and 6|C| ≤ 35t ≤ 36t by L = 3. At (3,7) the imported codimension-four bound uses Fano lines. For r ≥ 7, 2(2r+1)+5 ≤ 5r. These exhaust the extra order beyond 2r.

## Comparison and promotion

I reran `python3 -B experiments/bank_719_ext/check_linear_cone.py`. Direct and fresh modular builds passed, including all 31 public theorem axiom checks. The companion `Erdos719.LinearCone` proof works on primal faces with a reusable rate recurrence. It obtains the same L = 3,7 coefficients and both larger targets. Its small-order split uses the old 2r−1 theorem. It also proves (3,8), (5,12) and (6,15), the last using 507 weight-eight words and **L = 4** (165/13 ≤ 77/6), independently of the parity improvement. The pinned `Erdos719.Ext` proof supplies the uniform König argument including r = 2 and works directly on holes.

For promotion, place the three specifications once in Definitions and keep common bridges in Lemmas. Use the direct Hall proof and one grouping implementation in ExtendedCone, retaining the L = 4 rate and extra finite cases. Move dependencies on the old MainTheorem below the new public wrappers to avoid an import cycle. Expose the three unqualified-in-`Erdos719` theorem names in MainTheorem, then audit the unified imports, public types and axioms with `bash ./verify.sh`. No protected source or other worktree was changed. The temporary tree was removed with Python and its absence checked.
