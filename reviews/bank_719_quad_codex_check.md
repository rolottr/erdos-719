# Bank 719 · Quadratic cone cross-audit

**Pass.** The proof at `220940b44f9345d18cf3dc47f5b1076417a0f85c` establishes both shared propositions with the stated hypotheses. I found no mathematical or kernel blocker. The draft duplicates the specification names, so a combined module should import the shared spec and omit Section 0, as tested below.

## Source and kernel checks

From `wt/agent-c` at `a2724b9`, I used only the Git object for agent D. The 1,224-line source had SHA-256 `8781509cd8f44b4f7cae054f2f6fe71ebc0569dd51771f64bc362fe4f92e5c7d`. Lean 4.34.1 (5045d005) accepted the unedited file in 6.388 s, the shared spec in 4.556 s and the import variant in 5.594 s, all with warnings fatal.

```zsh
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH"
D=/tmp/check_719_quad_d
mkdir -p "$D/experiments/shared_specs"
git show 220940b44f9345d18cf3dc47f5b1076417a0f85c:experiments/bank_719_quad/QuadraticConeDraft.lean > "$D/QuadraticConeDraft.lean"
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lake env lean $flags "$D/QuadraticConeDraft.lean"
lake env lean $flags -o "$D/experiments/shared_specs/Erdos719QuadraticDef.olean" experiments/shared_specs/Erdos719QuadraticDef.lean
```

The draft block from the first target docstring through the second definition, including whitespace, occurs verbatim in `experiments/shared_specs/Erdos719QuadraticDef.lean`. For `Shared.lean` I prepended `import experiments.shared_specs.Erdos719QuadraticDef`, removed Section 0 up to the Quad namespace and expanded the five diagnostics to all 19 lemmas and theorems. For each target I appended an equality of its imported Prop with the copied literal draft body proved by `rfl`, an `example` assigning the Quad theorem directly to the imported type, and an explicitly ascribed `#check`. The two original formal imports remained. Running inside the scratch directory under `lake env sh` with `LEAN_PATH="$PWD:$LEAN_PATH"`, `lean --deps Shared.lean` resolved the spec to `/tmp/check_719_quad_d/experiments/shared_specs/Erdos719QuadraticDef.olean`, both formal imports to this checkout's `.lake/build/lib/lean/formal/Erdos719/`, and Init to the pinned toolchain. The second strict compile accepted all four examples.

A nested block and line comment stripper followed by token-boundary searches found zero occurrences of each of `sorry`, `admit`, `native_decide`, `decide +kernel` (including spacing variants), `axiom`, `unsafe`, `sorryAx`, `Lean.ofReduceBool` and `Lean.trustCompiler`. Ordinary `by decide` proves small binomial identities. All five direct axiom lines were identical to the public lines below. Full import-run diagnostics follow.

```text
'_private.Shared.0.Erdos719.Quad.conflict_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.shared_k_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.conflict_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.not_conflict_of_diff_row_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Shared.0.Erdos719.Quad.pair_star_or_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.pair_cover_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.card_powersetCard_filter_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Shared.0.Erdos719.Quad.mul_choose_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.light_filter_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.heavy_filter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.piFinset_card_bound_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.piFinset_card_bound_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.mem_privOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Quad.heavy_heavy_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Shared.0.Erdos719.Quad.priv_light_or_heavy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Quad.quadratic_density_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Quad.quadratic_cover_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Quad.erdos_719_quadratic_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Quad.erdos_719_three_r_ge_25' depends on axioms: [propext, Classical.choice, Quot.sound]
Erdos719.Quad.erdos_719_quadratic_cone : Erdos719.erdos_719_quadratic_cone_stmt
Erdos719.Quad.erdos_719_three_r_ge_25 : Erdos719.erdos_719_three_r_ge_25_stmt
```

## Mathematical review against Round 3, Attempt 5

Line numbers refer to the extracted draft. Write \(n=r+k, h=r+1, g=|G|, t=|P|\). Complementation sends the note's \(h\)-sets to \((k-1)\)-sets and a hitting face to a containing \(k\)-block. This reverses containment and exchanges addition and deletion.

* **Coordinates and classification (61–226, 395–402, 621–724).** Distinct conflicting sets meet in exactly \(k-2\) points. Relative to complementary block \(A\), the neighbor is \((A-\{x\})\cup\{a\}\) with row \(a\notin A\) and column \(x\in A\). Differing in both gives intersection at most \(k-3\). Two distinct columns already imply \(k\ge3\), so truncated subtraction is safe. Two independent private neighbors could replace their unique neighbor in a **maximum** packing. Thus all private coordinates agree pairwise in a row or column. Once two rows differ, their common column is forced for the rest. Up to three private neighbors, including none, the image of their rows is an admissible banned set. Even four or more in one row are light. Only a failure to fit in three rows forces the heavy column with at least four distinct members.
* **Two heavy endpoints (408–615).** The hypothesis identifies the entire packing neighborhood of \(Q\) as \(\{A,B\}\). Avoiding the special columns means both erased-column labels remain in \(Q\) in complement coordinates. At each endpoint only the private member on the same row can then conflict with \(Q\). Choose \(A'\) off this row. Privacy gives \(|A'\cap B|\le k-3\). Below equality a one-point change cannot reach conflict. At equality the added row at \(B\) must lie in the two-element difference \(A'\setminus B\). Its fixed column therefore yields at most two further exclusions. At most three exclusions leave at least one of the four or more candidates at \(B\). Privacy and the exact neighborhood distinguish all three replacements and protect the retained packing. The draft checks pairwise independence and cardinality \(t+1\) explicitly. This exchange would fail with an unaccounted third neighbor.
* **Local choices (228–394, 730–900).** Each packed block has \(h\) available row labels before bans. Light choices omit two among \(s\ge h-3\) eligible rows. A banned row is never omitted. Other rows occur in \(\binom{s-1}{1}\) choices out of \(\binom{s}{2}\). Heavy choices omit four of all \(h\), with frequency \(4/h\). Pairing the four omitted rows after erasing the special column adds at most two blocks, covering that **whole** column, including nonprivate members. The induction handles an odd singleton too. At least one retained row covers the packed block itself. Both costs are at most \(h-2=r-1\). At \(r=5,h=6\), the minimum light pool is three, giving three choices, while heavy has 15 choices and retains two rows. The two frequency bounds coincide at \(2/3\). The density lemma still applies even though the cone then only allows \(n\le3\).
* **Survival (around 900–1090).** The nonempty product \(\Omega=\mathrm{Fintype.piFinset}\,\mathrm{Choices}\) has cardinality the product of the local counts. Survival implies omission at every adjacent coordinate. It need not be equivalent, since another face could help. The two product lemmas factor out distinct constrained coordinates and leave the other factors unchanged. Zero neighbors contradict maximality and one means private, already covered. With exactly two, two heavy endpoints cannot survive by the preceding exchange. Otherwise \(2/(h-3)\cdot4/h=8/[h(h-3)]\), since \(2/(h-3)\le4/h\) for \(h\ge6\). With **at least three**, restrict to three distinct neighbors. The cube suffices since \(h^2-8(h-3)=(h-4)^2+8>0\). Using the cube at two neighbors would be invalid, and \((4/h)^2\) exceeds the target for \(h>6\).
* **Summation and density (1090–1190).** Summing the survival indicators in both orders over \(G\setminus P\) and \(\Omega\) yields an outcome with \(h(h-3)|U|\le8(g-t)\). Extending each survivor by one point is possible since \(k\le n\). Images and unions can only decrease the charged cost. This proves `quadratic_density_cover_bound` with \(h(h-3)|C|\le h(h-3)(h-2)t+8(g-t)\). For \(t=0\), a singleton packing would contradict maximal size unless \(G\) is empty. No division by \(t\) occurs. In `quadratic_cover_bound`, residue classes pack because a single exchange changes the sum modulo \(n\). Thus \(g-t\le(n-1)t\), the cone absorbs the excess, and the positive factor \(h(h-3)\) cancels. An arbitrary packing upper bound can replace the actual maximum at the end.
* **Primal targets (1194–1216).** For \(n\le r\) the imported lemma uses the self-decomposition, including \(n=0\). For \(k=1\) the only possible clique is the universe. A full graph takes one piece, otherwise the graph is already clique-free. The dual empty face requires one singleton block in a full cover. For \(k\ge2\), `exists_decomp_of_cover_bound` uses complementary holes, packs edge-disjoint cliques and leaves singleton edges for \(|D|=e-rt\). Adjoining the hole cover to missing complements gives a clique-free \(H'\) with at least \(e-rt\) edges, independently of the singleton remainder. Finally at \(n=3r\) the cone margin is \(r^2-25r+6\), equal to \(m^2+25m+6\) at \(r=25+m\). Monotonicity covers smaller orders including zero. At \((24,72)\), \(568>550\). This is sharp for the inclusion, with no claim of failure of the conjecture.

The linear and logarithmic ranges are sufficient for the quadratic inequality in the stated regimes. The reverse implication fails already at \(r=28,n=95\). The real endpoint \(27\log 27\) exceeds 88.5 while its floor is 88 and passes. The log comparison and the finite triple certificates are separate from the two Lean targets.
