module

public import Erdos719.Definitions
public import Erdos719.SharperCubic
public import Erdos719.TenTheorem
public import Erdos719.QuasiPoly
public import Erdos719.SuperPoly
public import Erdos719.Lemmas
public import Erdos719.ExtendedCone
public import Erdos719.QuadraticCone
public import Erdos719.QuadFinite
public import Erdos719.ExcessR3
public import Erdos719.ThreeRGe8
public import Erdos719.GraphCaseR2

/-!
# Main Theorems — Erdős Problem #719

Pure-kernel proofs (Mathlib `v4.37.0`, zero `sorry`, zero `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) directly against the frozen specifications in
`Erdos719/Definitions.lean`:

- Cone, codimension and extended-cone regimes: `erdos_719_{le_two_r_sub_one,le_two_r,le_two_r_add_one,linear_127_40,codim_le_two,codim_three,codim_four,of_packing_le_three,even_five_halves,r6_n15}`
- Quadratic pure-covering cone and finite closures:
  - `Erdos719.erdos_719_quadratic_cone : erdos_719_quadratic_cone_stmt` (`r ≥ 5`, `8(n - 1) ≤ (r + 1)(r - 2)`)
  - `Erdos719.erdos_719_three_r_ge_25 : erdos_719_three_r_ge_25_stmt` (`r ≥ 25`, `n ≤ 3r`)
  - `Erdos719.quadratic_implies_linear_4047_1120_ge_24` & `Erdos719.erdos_719_linear_4047_1120_ge_24`
  - Unconditional finite closures: `erdos_719_{r3_n8,r3_n9,r4_n10,r4_n11,r5_n11,r5_n12,r6_n12}`
  - Pure-kernel `r = 3` extremal lower bounds: `cliqueExtremalNumber_{9_3_4_ge_54,10_3_4_ge_75,11_3_4_ge_102,12_3_4_ge_136}`
  - Cover-free & density-free reductions: `erdos_719_{r3_n10_of_t_not_4_5,r3_n11_of_t_not_4_to_9,r3_n12_of_t_not_4_to_12}`
-/

@[expose] public section

namespace Erdos719

open Erdos719Prep

/-- **Cone regime (`r ≥ 2`, `n ≤ 2r - 1`):** splits `n ≤ r` (`D = H`) and `n = r + 1` (`k = 1`)
directly, and closes `2 ≤ k ≤ r - 1` via `(k - 2)`-disjoint matching + `ℤ/nℤ` sum-residue classes. -/
theorem erdos_719_le_two_r_sub_one : erdos_719_le_two_r_sub_one_stmt := by
  intro r hr n hn H hH
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    exact cone_cover_bound (by omega) (by omega) (uncovered_isUniform H) ht

/-- **Extended cone regime (`r ≥ 2`, `n ≤ 2r`):** closes the `n = 2r` boundary via Hall/König
on paired `ℤ/nℤ` residue classes. -/
theorem erdos_719_le_two_r : erdos_719_le_two_r_stmt :=
  Erdos719.Ext.erdos_719_le_two_r

/-- **Extended cone regime (`r ≥ 3`, `n ≤ 2r + 1`):** combines `n ≤ 2r`, Fano at `(3, 7)`,
pure-kernel bitmask-verified codes at `(4, 9)`, `(5, 11)`, and `(6, 13)` (+ `L = 3`), and
`L = 3` modular grouping for all `r ≥ 7`. -/
theorem erdos_719_le_two_r_add_one : erdos_719_le_two_r_add_one_stmt :=
  Erdos719.Ext.erdos_719_le_two_r_add_one

/-- **Super-`2r` linear cone (`r ≥ 5`, `40n ≤ 127r - 393`):** proved via `L = 7` grouped
face-packing and private-neighbor bounds. -/
theorem erdos_719_linear_127_40 : erdos_719_linear_127_40_stmt :=
  Erdos719.Ext.erdos_719_linear_127_40

/-- **Low-codimension regime (`r ≥ 2`, `n ≤ r + 2`):** covers `n ≤ r`, `n = r + 1`, and
`n = r + 2` (including `(r = 2, n = 4)`). -/
theorem erdos_719_codim_le_two : erdos_719_codim_le_two_stmt := by
  intro r hr n hn H hH
  rcases show n ≤ r ∨ n = r + 1 ∨ n = r + 2 by omega with hle | rfl | rfl
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · exact erdos_719_codim_two r hr H hH

/-- **Codimension-3 regime (`r ≥ 3`, `n = r + 3`):** handles `r = 3` (`n = 6`) via permutation
averaging on a perfect matching of `K_6`, and `r ≥ 4` via `erdos_719_le_two_r_sub_one`. -/
theorem erdos_719_codim_three : erdos_719_codim_three_stmt := by
  intro r hr H hH
  rcases show r = 3 ∨ 4 ≤ r by omega with rfl | hr4
  · refine exists_decomp_of_cover_bound (r := 3) (k := 3) (by omega) hH fun t ht ↦ ?_
    exact codim3_r3_cover_bound (uncovered_isUniform H) ht
  · exact erdos_719_le_two_r_sub_one r (by omega) (r + 3) (by omega) H hH

/-- **Codimension-4 regime (`r ≥ 3`, `n = r + 4`):** handles `r = 3` (`n = 7`) via Fano lines,
`r = 4` (`n = 8`) via punctured `𝔽₃²`, and `r ≥ 5` (`n ≥ 9`) via `ℤ/nℤ` sum-residue partition. -/
theorem erdos_719_codim_four : erdos_719_codim_four_stmt := by
  intro r hr H hH
  refine exists_decomp_of_cover_bound (k := 4) (by omega) hH fun t ht ↦ ?_
  exact codim4_cover_bound hr (uncovered_isUniform H) ht

/-- **Small-Packing Lemma (`r ≥ 3`, `k ≥ 1`, `t ≤ 3`):** Erdős #719 holds whenever the
clique-packing number is at most `3`. -/
theorem erdos_719_of_packing_le_three {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    (ht3 : PackingBound k (uncovered r k H) 3) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) :=
  Erdos719.ExtSmall.erdos_719_of_packing_le_three hr hk hH ht3

/-- **Even-`r` modular sufficiency (`r ≥ 2` even, `2n + 4 ≤ 5r`):** via Gallai's factor-critical
lemma and the `+ L/6` matching bonus on multiplicity-`≤ 2` residuals. -/
theorem erdos_719_even_five_halves (r n : ℕ) (hr : 2 ≤ r) (heven : Even r)
    (hn : 2 * n + 4 ≤ 5 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  Erdos719.ExtSmall.erdos_719_even_five_halves r n hr heven hn H hH

/-- **Pure-kernel `(r = 6, n = 15)` closure:** combines the `507`-word weight-8 distance-4 code
(`39` mod-13 cyclic orbits) with `grouped_L3_even_cover_bound`. -/
theorem erdos_719_r6_n15 (H : Finset (Finset (Fin 15))) (hH : H.IsUniform 6) :
    ∃ D : Finset (Finset (Fin 15)),
      H.IsCompleteHypergraphDecomposition 6 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 15 6 7 :=
  Erdos719.ExtSmall.erdos_719_r6_n15 H hH

/-! ### Quadratic Pure-Covering Cone & Finite Closures -/

/-- **Quadratic pure-covering cone (`r ≥ 5`, `8 * (n - 1) ≤ (r + 1) * (r - 2)`):** pure-kernel
finite double-counting over `Fintype.piFinset`. -/
theorem erdos_719_quadratic_cone : erdos_719_quadratic_cone_stmt :=
  Erdos719.Quad.erdos_719_quadratic_cone

/-- **Linear `n ≤ 3 * r` regime (`r ≥ 25`):** specialization of the quadratic pure-covering cone. -/
theorem erdos_719_three_r_ge_25 : erdos_719_three_r_ge_25_stmt :=
  Erdos719.Quad.erdos_719_three_r_ge_25

/-- Crossover bridge: `erdos_719_quadratic_cone_stmt` subsumes `1120 * n + 19263 ≤ 4047 * r`
for all `r ≥ 24`. -/
theorem quadratic_implies_linear_4047_1120_ge_24 (h : erdos_719_quadratic_cone_stmt) :
    ∀ r : ℕ, 24 ≤ r → ∀ n : ℕ, 1120 * n + 19263 ≤ 4047 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  Erdos719.Quad.quadratic_implies_linear_4047_1120_ge_24 h

/-- Heavy-private linear cone (`r ≥ 24`, `1120 * n + 19263 ≤ 4047 * r`). -/
theorem erdos_719_linear_4047_1120_ge_24 :
    ∀ r : ℕ, 24 ≤ r → ∀ n : ℕ, 1120 * n + 19263 ≤ 4047 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  Erdos719.Quad.erdos_719_linear_4047_1120_ge_24

/-- Unconditional closure of Erdős #719 at `(r = 3, n = 8)`. -/
theorem erdos_719_r3_n8 (H : Finset (Finset (Fin 8))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 8)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 8 3 4 :=
  Erdos719.QuadFinite.erdos_719_r3_n8 H hH

/-- Unconditional closure of Erdős #719 at `(r = 3, n = 9)`. -/
theorem erdos_719_r3_n9 (H : Finset (Finset (Fin 9))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 9)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 9 3 4 :=
  Erdos719.ExcessR3.erdos_719_r3_n9 H hH

/-- Unconditional closure of Erdős #719 at `(r = 4, n = 10)`. -/
theorem erdos_719_r4_n10 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 4) :
    ∃ D : Finset (Finset (Fin 10)),
      H.IsCompleteHypergraphDecomposition 4 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 10 4 5 :=
  Erdos719.QuadFinite.erdos_719_r4_n10 H hH

/-- Unconditional closure of Erdős #719 at `(r = 4, n = 11)`. -/
theorem erdos_719_r4_n11 (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 4) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 4 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 4 5 :=
  Erdos719.QuadFinite.erdos_719_r4_n11 H hH

/-- Unconditional closure of Erdős #719 at `(r = 5, n = 11)`. -/
theorem erdos_719_r5_n11 (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 5) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 5 6 :=
  Erdos719.QuadFinite.erdos_719_r5_n11 H hH

/-- Unconditional closure of Erdős #719 at `(r = 5, n = 12)`. -/
theorem erdos_719_r5_n12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 5) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 5 6 :=
  Erdos719.QuadFinite.erdos_719_r5_n12 H hH

/-- Unconditional closure of Erdős #719 at `(r = 6, n = 12)`. -/
theorem erdos_719_r6_n12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 6) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 6 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 6 7 :=
  Erdos719.QuadFinite.erdos_719_r6_n12 H hH

/-- Pure-kernel extremal lower bound `54 ≤ ex_3(9, K_4^3)`. -/
theorem cliqueExtremalNumber_9_3_4_ge_54 : 54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4 :=
  Erdos719.ExcessR3.cliqueExtremalNumber_9_3_4_ge_54

/-- Pure-kernel extremal lower bound `75 ≤ ex_3(10, K_4^3)`. -/
theorem cliqueExtremalNumber_10_3_4_ge_75 : 75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4 :=
  Erdos719.ExcessR3.cliqueExtremalNumber_10_3_4_ge_75

/-- Pure-kernel extremal lower bound `102 ≤ ex_3(11, K_4^3)`. -/
theorem cliqueExtremalNumber_11_3_4_ge_102 : 102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4 :=
  Erdos719.ExcessR3.cliqueExtremalNumber_11_3_4_ge_102

/-- Pure-kernel extremal lower bound `136 ≤ ex_3(12, K_4^3)`. -/
theorem cliqueExtremalNumber_12_3_4_ge_136 : 136 ≤ Hypergraph.cliqueExtremalNumber 12 3 4 :=
  Erdos719.ExcessR3.cliqueExtremalNumber_12_3_4_ge_136

/-- Cover-free and density-free `(3, 10)` closure outside `t ∈ {4, 5}`. -/
theorem erdos_719_r3_n10_of_t_not_4_5 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3)
    (ht : PackingBound 7 (uncovered 3 7 H) 3 ∨ ¬ PackingBound 7 (uncovered 3 7 H) 5) :
    ∃ D : Finset (Finset (Fin 10)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 :=
  Erdos719.ExcessR3.erdos_719_r3_n10_of_t_not_4_5 H hH ht

/-- Cover-free and density-free `(3, 11)` closure outside `t ∈ {4..9}`. -/
theorem erdos_719_r3_n11_of_t_not_4_to_9 (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (ht : PackingBound 8 (uncovered 3 8 H) 3 ∨ ¬ PackingBound 8 (uncovered 3 8 H) 9) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 :=
  Erdos719.ExcessR3.erdos_719_r3_n11_of_t_not_4_to_9 H hH ht

/-- Cover-free and density-free `(3, 12)` closure outside `t ∈ {4..12}`. -/
theorem erdos_719_r3_n12_of_t_not_4_to_12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 3)
    (ht : PackingBound 9 (uncovered 3 9 H) 3 ∨ ¬ PackingBound 9 (uncovered 3 9 H) 12) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 :=
  Erdos719.ExcessR3.erdos_719_r3_n12_of_t_not_4_to_12 H hH ht

/-! ### Version 2: cone `2n + 3r ≤ r² + 10` (`r ≥ 4`), `n ≤ 3r` (`r ≥ 8`), and the graph case (`r = 2`) -/

/-- **Cone `2 * n + 3 * r ≤ r ^ 2 + 10` (`r ≥ 4`):**
Proves the Erdős #719 decomposition bound through a hitting set on `cliquesOf n r H` and a
Caro–Wei bound with one dummy edge (`Erdos719/ThreeRGe8.lean`). -/
theorem erdos_719_universal_d0_three_cone : erdos_719_universal_d0_three_cone_stmt :=
  Erdos719.ThreeRGe8.erdos_719_universal_d0_three_cone

/-- **Primal Linear Regime `n ≤ 3 * r` (`r ≥ 8`):**
Direct corollary of `erdos_719_universal_d0_three_cone`. -/
theorem erdos_719_three_r_ge_eight : erdos_719_three_r_ge_eight_stmt :=
  Erdos719.ThreeRGe8.erdos_719_three_r_ge_eight

/-- Unconditional closure of Erdős #719 at `(r = 6, n = 14)` (`2*14 + 3*6 = 46 = 6^2 + 10`). -/
theorem erdos_719_r6_n14 (H : Finset (Finset (Fin 14))) (hH : H.IsUniform 6) :
    ∃ D : Finset (Finset (Fin 14)),
      H.IsCompleteHypergraphDecomposition 6 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 14 6 7 :=
  Erdos719.ThreeRGe8.erdos_719_universal_d0_three_cone 6 (by omega) 14 (by omega) H hH

/-- Unconditional closure of Erdős #719 at `r = 7`, all `n ≤ 19` (`2*19 + 3*7 = 59 = 7^2 + 10`). -/
theorem erdos_719_r7_le_19 (n : ℕ) (hn : n ≤ 19) (H : Finset (Finset (Fin n))) (hH : H.IsUniform 7) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 7 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 7 8 :=
  Erdos719.ThreeRGe8.erdos_719_universal_d0_three_cone 7 (by omega) n (by omega) H hH

/-- **Graph case (`r = 2`, all `n : ℕ`, Erdős–Goodman–Pósa 1966):** a classical theorem, first
formalised in Lean by Ying Chen (https://github.com/yingchen066/lhd-extremal-graphs-lean); this is an
independent formalisation.
Every `2`-uniform hypergraph on `n` vertices decomposes into at most
`⌊n² / 4⌋ ≤ Hypergraph.cliqueExtremalNumber n 2 3` edge-disjoint edges and triangles. -/
theorem erdos_719_two : erdos_719_two_stmt :=
  Erdos719.GraphCaseR2.erdos_719_two

/-- Unconditional closure of Erdős #719 at `(r = 2, n = 5)`. -/
theorem erdos_719_r2_n5 (H : Finset (Finset (Fin 5))) (hH : H.IsUniform 2) :
    ∃ D : Finset (Finset (Fin 5)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 5 2 3 :=
  Erdos719.GraphCaseR2.erdos_719_r2_n5 H hH

/-- Unconditional closure of Erdős #719 at `(r = 2, n = 6)`. -/
theorem erdos_719_r2_n6 (H : Finset (Finset (Fin 6))) (hH : H.IsUniform 2) :
    ∃ D : Finset (Finset (Fin 6)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 6 2 3 :=
  Erdos719.GraphCaseR2.erdos_719_r2_n6 H hH

end Erdos719
