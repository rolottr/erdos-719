module

public import Erdos719.MainTheorem
public import Erdos719.SmallThreeR
public import Erdos719.R4N12
public import Erdos719.R5N15

/-!
# Coverage of `n ≤ 3r`

`coverage_three_r`: for every `r ≥ 2` and every `n ≤ 3r`, Erdős Problem #719 holds at `(r, n)`,
except at the four pairs `(4, 12)`, `(5, 13)`, `(5, 14)`, `(5, 15)`. The proof is a case split over
the theorems of `MainTheorem.lean` and `SmallThreeR.lean`.

`coverage_three_r_except_r5` adds `erdos_719_r4_n12` (`R4N12.lean`): every `r ≥ 2` and `n ≤ 3r`
except the three pairs `(5, 13)`, `(5, 14)`, `(5, 15)`, which no Lean theorem of this repository
covered before version 2.2.

`coverage_three_r_all` adds `erdos_719_r5_n13`, `erdos_719_r5_n14` and `erdos_719_r5_n15`
(`R5N15.lean`): Erdős #719 holds at every `(r, n)` with `r ≥ 2` and `n ≤ 3r`, with no exception.
-/

@[expose] public section

namespace Erdos719.Coverage

/-- Erdős #719 at a fixed pair `(r, n)`: the body of `Erdos719.erdos_719_stmt`. -/
def S719 (r n : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
    H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- `S719` is exactly the body of `Erdos719.erdos_719_stmt`. -/
theorem erdos_719_stmt_iff : Erdos719.erdos_719_stmt ↔ ∀ r, 2 ≤ r → ∀ n, S719 r n := Iff.rfl

/-- `2 ≤ r ≤ 5`. -/
theorem coverage_le_five (r n : ℕ) (hr : 2 ≤ r) (hr5 : r ≤ 5) (hn : n ≤ 3 * r)
    (h4 : ¬ (r = 4 ∧ n = 12)) (h5 : ¬ (r = 5 ∧ 13 ≤ n)) : S719 r n := by
  rcases (show r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl
  · exact Erdos719.erdos_719_two n
  · rcases (show n ≤ 7 ∨ n = 8 ∨ n = 9 by omega) with h | rfl | rfl
    · exact Erdos719.erdos_719_le_two_r_add_one 3 le_rfl n (by omega)
    · exact Erdos719.erdos_719_r3_n8
    · exact Erdos719.erdos_719_r3_n9
  · rcases (show n ≤ 9 ∨ n = 10 ∨ n = 11 by omega) with h | rfl | rfl
    · exact Erdos719.erdos_719_le_two_r_add_one 4 (by norm_num) n (by omega)
    · exact Erdos719.erdos_719_r4_n10
    · exact Erdos719.erdos_719_r4_n11
  · rcases (show n ≤ 11 ∨ n = 12 by omega) with h | rfl
    · exact Erdos719.erdos_719_le_two_r_add_one 5 (by norm_num) n (by omega)
    · exact Erdos719.erdos_719_r5_n12

/-- Every `(r, n)` with `r ≥ 2` and `n ≤ 3r` is covered, except `(4, 12)`, `(5, 13)`, `(5, 14)`,
`(5, 15)`. -/
theorem coverage_three_r (r n : ℕ) (hr : 2 ≤ r) (hn : n ≤ 3 * r)
    (h4 : ¬ (r = 4 ∧ n = 12)) (h5 : ¬ (r = 5 ∧ 13 ≤ n)) : S719 r n := by
  rcases (show r ≤ 5 ∨ r = 6 ∨ r = 7 ∨ 8 ≤ r by omega) with h | rfl | rfl | h8
  · exact coverage_le_five r n hr h hn h4 h5
  · exact Erdos719.SmallThreeR.erdos_719_three_r_ge_six 6 le_rfl n hn
  · exact Erdos719.SmallThreeR.erdos_719_three_r_ge_six 7 (by norm_num) n hn
  · exact Erdos719.erdos_719_three_r_ge_eight r h8 n hn

/-- Every `(r, n)` with `r ≥ 2` and `n ≤ 3r` is covered, except `(5, 13)`, `(5, 14)`, `(5, 15)`. -/
theorem coverage_three_r_except_r5 (r n : ℕ) (hr : 2 ≤ r) (hn : n ≤ 3 * r)
    (h5 : ¬ (r = 5 ∧ 13 ≤ n)) : S719 r n := by
  by_cases h4 : r = 4 ∧ n = 12
  · obtain ⟨rfl, rfl⟩ := h4
    exact Erdos719.erdos_719_r4_n12
  · exact coverage_three_r r n hr hn h4 h5

/-- Erdős #719 at every `(r, n)` with `r ≥ 2` and `n ≤ 3r`, with no exception. -/
theorem coverage_three_r_all (r n : ℕ) (hr : 2 ≤ r) (hn : n ≤ 3 * r) : S719 r n := by
  by_cases h5 : r = 5 ∧ 13 ≤ n
  · obtain ⟨rfl, h13⟩ := h5
    exact Erdos719.erdos_719_r5_le_15 n (by omega)
  · exact coverage_three_r_except_r5 r n hr hn h5

end Erdos719.Coverage
