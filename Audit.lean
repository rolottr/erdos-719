module

public import Solution
public import Erdos719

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
example : Prop := Erdos719.erdos_719_universal_d0_three_cone_stmt
example : Prop := Erdos719.erdos_719_three_r_ge_eight_stmt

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


-- Version 2: cone 2n + 3r ≤ r² + 10, n ≤ 3r for r ≥ 8, (6,14), (7, n ≤ 19), r = 2 (MainTheorem.lean)
#print axioms Erdos719.erdos_719_universal_d0_three_cone
#print axioms Erdos719.erdos_719_three_r_ge_eight
#print axioms Erdos719.erdos_719_r6_n14
#print axioms Erdos719.erdos_719_r7_le_19
#print axioms Erdos719.erdos_719_two
#print axioms Erdos719.erdos_719_r2_n5
#print axioms Erdos719.erdos_719_r2_n6

-- Version 2: cubic range (CubicCone.lean); the last two are corollaries of erdos_719_cubic_0081_ge_70
#print axioms Erdos719.erdos_719_cubic_0081_ge_70
#print axioms Erdos719.erdos_719_cubic_0092_ge_80
#print axioms Erdos719.erdos_719_cubic_0107_ge_100
#print axioms Erdos719.erdos_719_cubic_0154_ge_200
#print axioms Erdos719.erdos_719_cubic_0212_ge_1000
#print axioms Erdos719.erdos_719_cubic_0226_ge_10000
#print axioms Erdos719.erdos_719_cubic_0235_ge_1000000
#print axioms Erdos719.erdos_719_quadratic_055_ge_70
#print axioms Erdos719.erdos_719_r2_log_r_ge_70

-- Version 2: r = 6, 7, 8 and n ≤ 3r for r ≥ 6 (SmallThreeR.lean); the pure_* theorems state the covering inequality τ ≤ r ν, not #719
#print axioms Erdos719.SmallThreeR.erdos_719_r6_le_18
#print axioms Erdos719.SmallThreeR.erdos_719_r7_le_21
#print axioms Erdos719.SmallThreeR.erdos_719_r8_le_27
#print axioms Erdos719.SmallThreeR.erdos_719_three_r_ge_six
#print axioms Erdos719.SmallThreeR.erdos_719_pure_r6_n18
#print axioms Erdos719.SmallThreeR.erdos_719_pure_r7_n21
#print axioms Erdos719.SmallThreeR.erdos_719_pure_r8_n27

-- Version 2: (r, n) = (4, 12) (R4N12.lean)
#print axioms Erdos719.erdos_719_r4_n12

-- Version 2: n ≤ 3r for all r ≥ 2 except (4,12), (5,13), (5,14), (5,15) (Coverage.lean)
#print axioms Erdos719.Coverage.coverage_three_r
#print axioms Erdos719.Coverage.coverage_three_r_except_r5

-- Version 2.2: r = 5 and n ≤ 15 (R5Reduction.lean, R5N15.lean); erdos_719_pure_r5_n15 is the covering inequality
#print axioms Erdos719.R5N15.priceBound_all
#print axioms Erdos719.erdos_719_pure_r5_n15
#print axioms Erdos719.erdos_719_r5_le_15
#print axioms Erdos719.erdos_719_r5_n13
#print axioms Erdos719.erdos_719_r5_n14
#print axioms Erdos719.erdos_719_r5_n15

-- Version 2.2: n ≤ 3r for every r ≥ 2, no exception (Coverage.lean)
#print axioms Erdos719.Coverage.coverage_three_r_all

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

-- Cubic and quartic ranges
#print axioms Erdos719.erdos_719_four_r_ge_ten
#print axioms Erdos719.erdos_719_cubic_01048_ge_20
#print axioms Erdos719.erdos_719_cubic_0093_ge_20
#print axioms Erdos719.erdos_719_cubic_01071_ge_58
#print axioms Erdos719.erdos_719_cubic_01235_ge_83
#print axioms Erdos719.erdos_719_cubic_01482_ge_137
#print axioms Erdos719.erdos_719_cubic_01500_ge_150
#print axioms Erdos719.erdos_719_quadratic_050_ge_50
#print axioms Erdos719.erdos_719_quadratic_060_ge_58
#print axioms Erdos719.erdos_719_quadratic_100_ge_83
#print axioms Erdos719.erdos_719_quadratic_200_ge_137
#print axioms Erdos719.erdos_719_cubic_025_ge_300
#print axioms Erdos719.erdos_719_cubic_053_ge_500
#print axioms Erdos719.erdos_719_cubic_100_ge_1000
#print axioms Erdos719.erdos_719_cubic_150_ge_3000
#print axioms Erdos719.erdos_719_cubic_200_ge_10000
#print axioms Erdos719.erdos_719_quartic_001_ge_2500
#print axioms Erdos719.erdos_719_quartic_015_ge_10000
#print axioms Erdos719.erdos_719_quartic_050_ge_50000
#print axioms Erdos719.erdos_719_quartic_125_ge_1000000

-- Polynomial ranges
#print axioms Erdos719.erdos_719_degree_cone
#print axioms Erdos719.erdos_719_superpoly
#print axioms Erdos719.superPolyExp_unbounded
#print axioms Erdos719.erdos_719_all_poly_degrees

#print axioms Erdos719.erdos_719_r3_n10_from_middle
#print axioms Erdos719.Ten.primal_dual
#print axioms Erdos719.Ten.toPack
#print axioms Erdos719.Ten.primal_bound
#print axioms Erdos719.Ten.block_density
#print axioms Erdos719.Ten.shadow_incidence
#print axioms Erdos719.Ten.small_support_of_dense_links
#print axioms Erdos719.Ten.density_eight
#print axioms Erdos719.Ten.middle_from_link_peel
#print axioms Erdos719.TenLink.leaf
#print axioms Erdos719.TenLink.step
#print axioms Erdos719.TenLink.peel_of_charge
#print axioms Erdos719.TenLink.charge_of_seven
#print axioms Erdos719.erdos_719_r3_n10_of_t_4_5
#print axioms Erdos719.erdos_719_r3_n10
#print axioms Erdos719.RankThreeClosing.block_size
#print axioms Erdos719.RankThreeClosing.shadow_sub
#print axioms Erdos719.RankThreeClosing.second_extension
#print axioms Erdos719.RankThreeClosing.free_core_bound
#print axioms Erdos719.RankThreeClosing.pack_lift
#print axioms Erdos719.RankThreeClosing.template_average
#print axioms Erdos719.RankThreeClosing.packing_cover
#print axioms Erdos719.RankThreeClosing.decompose
#print axioms Erdos719.RankThreeClosing.blocking_lemma_imp_erdos_719_r3
#print axioms Erdos719.RankThreeClosing.hall_link_peel
#print axioms Erdos719.RankThreeClosing.deg_two_shared_tip_peel
#print axioms Erdos719.RankThreeClosing.prepaid_block_discharge
#print axioms Erdos719.RankThreeClosing.sparse_block_discharge
#print axioms Erdos719.RankThreeClosing.active_shadow_discharge
#print axioms Erdos719.RankThreeClosing.minimum_template
#print axioms Erdos719.RankThreeClosing.residual_imp_erdos_719_r3
#print axioms Erdos719.RankThreeClosing.maximum_hits_block
#print axioms Erdos719.RankThreeClosing.exterior_projects
#print axioms Erdos719.RankThreeClosing.exterior_link_second
#print axioms Erdos719.RankThreeClosing.link_vertex_cover_peel
#print axioms Erdos719.erdos_719_quasipoly_cone
#print axioms Erdos719.erdos_719_quasipoly
#print axioms Erdos719.quasiPolyExp_linear_log
#print axioms Erdos719.erdos_719_pure_quasipoly
