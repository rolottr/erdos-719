module

public import Solution

/-!
# Axiom audit

`lake env lean Audit.lean` prints the axioms used by every public theorem of this repository.
`verify.sh` checks that the output lists only `propext`, `Classical.choice` and `Quot.sound`.
-/

-- Statements (type-check only)
example : Prop := Erdos719.erdos_719_stmt
example : Prop := Erdos719.erdos_719_two_stmt
example : Prop := Erdos719.erdos_719_codim_le_two_stmt
example : Prop := Erdos719.erdos_719_codim_three_stmt
example : Prop := Erdos719.erdos_719_codim_four_stmt
example : Prop := Erdos719.erdos_719_le_two_r_sub_one_stmt
example : Prop := Erdos719.erdos_719_le_two_r_stmt
example : Prop := Erdos719.erdos_719_le_two_r_add_one_stmt
example : Prop := Erdos719.erdos_719_linear_127_40_stmt
example : Prop := Erdos719.erdos_719_quadratic_cone_stmt
example : Prop := Erdos719.erdos_719_three_r_ge_25_stmt

-- Sanity checks on the definitions and trivial implications
#print axioms Erdos719.isCompleteHypergraphDecomposition_empty
#print axioms Erdos719.isCompleteHypergraphDecomposition_self
#print axioms Erdos719.isCompleteHypergraphDecomposition_triangle
#print axioms Erdos719.erdos_719_codim_le_two_of_erdos_719
#print axioms Erdos719.erdos_719_codim_three_of_erdos_719
#print axioms Erdos719.erdos_719_codim_four_of_erdos_719

-- Independent codimension-4 proof for all r ≥ 2 (Erdos719/CodimFourCone.lean)
#print axioms Erdos719.Codim4Cone.erdos_719_codim_four_all_r_ge_2
#print axioms Erdos719.Codim4Cone.erdos_719_le_two_r_sub_one_proved
#print axioms Erdos719.Codim4Cone.erdos_719_codim_three_proved
#print axioms Erdos719.Codim4Cone.erdos_719_codim_four_proved

-- Headline theorems (Erdos719/MainTheorem.lean)
#print axioms Erdos719.erdos_719_le_two_r_sub_one
#print axioms Erdos719.erdos_719_le_two_r
#print axioms Erdos719.erdos_719_le_two_r_add_one
#print axioms Erdos719.erdos_719_linear_127_40
#print axioms Erdos719.erdos_719_codim_le_two
#print axioms Erdos719.erdos_719_codim_three
#print axioms Erdos719.erdos_719_codim_four
#print axioms Erdos719.erdos_719_of_packing_le_three
#print axioms Erdos719.erdos_719_even_five_halves
#print axioms Erdos719.erdos_719_r6_n15
#print axioms Erdos719.erdos_719_quadratic_cone
#print axioms Erdos719.erdos_719_three_r_ge_25
#print axioms Erdos719.quadratic_implies_linear_4047_1120_ge_24
#print axioms Erdos719.erdos_719_linear_4047_1120_ge_24
#print axioms Erdos719.erdos_719_r3_n8
#print axioms Erdos719.erdos_719_r3_n9
#print axioms Erdos719.erdos_719_r4_n10
#print axioms Erdos719.erdos_719_r4_n11
#print axioms Erdos719.erdos_719_r5_n11
#print axioms Erdos719.erdos_719_r5_n12
#print axioms Erdos719.erdos_719_r6_n12
#print axioms Erdos719.cliqueExtremalNumber_9_3_4_ge_54
#print axioms Erdos719.cliqueExtremalNumber_10_3_4_ge_75
#print axioms Erdos719.cliqueExtremalNumber_11_3_4_ge_102
#print axioms Erdos719.cliqueExtremalNumber_12_3_4_ge_136
#print axioms Erdos719.erdos_719_r3_n10_of_t_not_4_5
#print axioms Erdos719.erdos_719_r3_n11_of_t_not_4_to_9
#print axioms Erdos719.erdos_719_r3_n12_of_t_not_4_to_12

-- Explicit finite packings used by the finite closures
#print axioms Erdos719.QuadFinite.packing_132_fin12
#print axioms Erdos719.QuadFinite.packing_80_fin12
#print axioms Erdos719.QuadFinite.packing_35_fin11_w7
#print axioms Erdos719.QuadFinite.packing_51_fin12_w8

-- Registry declarations compared by `comparator.json` (Solution.lean)
#print axioms Erdos719.erdos_719.variants.le_two_r
#print axioms Erdos719.erdos_719.variants.le_two_r_add_one
#print axioms Erdos719.erdos_719.variants.linear_127_40
#print axioms Erdos719.erdos_719.variants.quadratic
#print axioms Erdos719.erdos_719.variants.three_r
