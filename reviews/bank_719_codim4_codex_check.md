# Bank 719 · independent codimension-four check

17 December 2026 · Agent C · Lean 4.34.1 · worktree base `33b4d82`

**Pass.** The proof in `b6b6ec18e2bfa8707ad33ebcb945ed182024d8c8:experiments/deep_b_719/Codim4Draft.lean` proves the exact repository proposition for every `r ≥ 3`. The unified proof in `experiments/bank_719/lean_prep/CodimFourAndCone.lean` proves that proposition and separately handles the graph endpoint. Neither proof depends on numerical covering tables.

## Source and statement identity

I read the Git object directly. The extracted file had SHA-256 `513098527c62b2a4505b111185c17802a5210d0eda89a19e766c9186a61afe69`. I used the following commands at the repository root.

```zsh
export ELAN_HOME=<workspace>/_tools/elan
export PATH="$ELAN_HOME/bin:$PATH"
mkdir /tmp/check_719_e
git show b6b6ec1:experiments/deep_b_719/Codim4Draft.lean > /tmp/check_719_e/Codim4Draft.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true /tmp/check_719_e/Codim4Draft.lean
```

The original file exited 0 with no diagnostics. I compared the six declaration texts in Section 0 to `formal/Erdos719/Definitions.lean`. Each complete declaration occurs there verbatim, including binders and bodies. They are `Finset.IsUniform`, `Finset.ContainsCompleteHypergraph`, `Finset.IsCompleteHypergraphDecomposition`, `Hypergraph.extremalNumber`, `Hypergraph.cliqueExtremalNumber` and `Erdos719.erdos_719_codim_four_stmt`. Section 0 copies a subset of the module. Documentation and other declarations differ.

For an independent type check, I retained the draft from the Section 1 heading through its end, prefixed it with `import formal.Erdos719.Definitions` and appended the following checks. I also ran them on a copy of the complete standalone draft.

```lean
#check Erdos719.Codim4.erdos_719_codim_four
example : Erdos719.erdos_719_codim_four_stmt := Erdos719.Codim4.erdos_719_codim_four
#print axioms Erdos719.Codim4.erdos_719_codim_four
#print axioms Erdos719.Codim4.pair_intersecting_cover_le
```

Both versions exited 0 under the same strict flags with identical output.

```text
Erdos719.Codim4.erdos_719_codim_four : Erdos719.erdos_719_codim_four_stmt
'Erdos719.Codim4.erdos_719_codim_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Codim4.pair_intersecting_cover_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The explicit type ascription uses the imported constant directly. The local theorem `Erdos719.Codim4Cone.erdos_719_codim_four_proved` also declares that exact type. Both quantify over every uniform family on `Fin (r + 4)` for `3 ≤ r`, require all three decomposition clauses, and compare the number of pieces with the same finite supremum forbidding an `(r + 1)`-clique. No equivalence lemma, extra packing hypothesis or numerical value of the supremum is needed.

## Proof comparison

| Step | Draft · `Erdos719.Codim4` | Unified file · `Erdos719.Codim4Cone` |
|---|---|---|
| Duality | `mem_uncovTriples_iff` and `disjoint_powersetCard_compl_iff` use finset complements and triples sharing at most one vertex. | `mem_uncovered` and `clique_packing_iff` work for all positive codimensions. The test `(A ∩ B).card + 2 < k` specializes to the same predicate at four and correctly excludes distinct singletons at two. |
| Decomposition | `exists_decomp_of_packing_and_cover` complements the packed triples, adds leftover edges and filters the full edge family against the missing blocks and cover. | `packing_decomposition` isolates the identity `D.card + r * P.card = H.card`. The bridge separately returns clique-freeness and both witness inequalities. |
| Cost | `exists_matching_cover_bound` uses strong induction and the maximum packing cardinal. | `matching_k_cover_bound` works with any packing upper bound and any applicable block size. Both pair conflicting sets, then extend the packing left over. |
| Large orders | `card_le_mul_maxPairPacking` uses sums in `ZMod n`. | `mod_n_sum_partition_k_bound` takes natural sums modulo the order. The same cancellation works throughout the cone. |
| Small orders | `card_mul_design_le_choose_mul_packing` counts permutations for triple designs. | `permutation_averaging` works for general set size. It also handles the perfect matching in codimension three and the four triples on six vertices. |

In each proof the matching estimate gives twice the cover size at most the family size plus the packing number. At orders seven and eight the designs have sizes seven and eight among 35 and 56 triples. Averaging bounds the family by five and seven times the packing number, respectively. For orders at least nine the residue bound suffices since `n + 1 ≤ 2 * (n - 4)`. These estimates pay for the cover in the bridge.

Section 2 of the draft gives a useful separate proof for pair-intersecting families via a pair-star or a single four-set. The final theorem calls the general matching and averaging argument without using this classification. The unified file instead includes the unrestricted cone, codimension three and the six-vertex graph proof. At six it counts missing triangles, averages a fixed packing and compares the decomposition to the nine edges of a balanced bipartite graph. It makes no claim here about a cover bound for arbitrary triple families on six vertices.

## Kernel and promotion

The strict unified run exited 0 with no warnings. Its eleven reports all gave `[propext, Classical.choice, Quot.sound]`, including

```text
'Erdos719.Codim4Cone.erdos_719_codim_four_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos719.Codim4Cone.erdos_719_codim_four_all_r_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A scan excluding comments found zero uses of `sorry`, `admit`, `native_decide`, `decide +kernel` or new axioms in either proof. The draft mentions the first and third terms in its header. Its ordinary decisions check finite design data and small cardinalities. The unified file limits decisions to fixed examples.

I recommend the unified file for promotion after Stage 1 and the `@infra` merge. It already imports the shared definitions and centralizes the bridge. The imported draft is an independent fallback for the original codimension-four target. If its classification is wanted separately, retain the shared import and omit the mirrored Section 0 to avoid redeclarations. I removed the scratch directory with Python `shutil.rmtree`. No promotion or edits to the other worktrees were made.
