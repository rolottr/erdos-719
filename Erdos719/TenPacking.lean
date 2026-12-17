module

public import Erdos719.ExcessR3

@[expose] public section

namespace Erdos719

open Erdos719Prep Finset

abbrev TenDecomposition (H : Finset (Finset (Fin 10))) : Prop :=
  ∃ D : Finset (Finset (Fin 10)), H.IsCompleteHypergraphDecomposition 3 D ∧
    D.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4

theorem erdos_719_r3_n10_from_middle
    (middle : ∀ H : Finset (Finset (Fin 10)), H.IsUniform 3 →
      ¬ PackingBound 7 (uncovered 3 7 H) 3 → PackingBound 7 (uncovered 3 7 H) 5 →
      TenDecomposition H)
    (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3) : TenDecomposition H := by
  by_cases h3 : PackingBound 7 (uncovered 3 7 H) 3
  · exact ExcessR3.erdos_719_r3_n10_of_t_not_4_5 H hH (Or.inl h3)
  by_cases h5 : PackingBound 7 (uncovered 3 7 H) 5
  · exact middle H hH h3 h5
  exact ExcessR3.erdos_719_r3_n10_of_t_not_4_5 H hH (Or.inr h5)

#print axioms erdos_719_r3_n10_from_middle

end Erdos719
