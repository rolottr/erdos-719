module

public import Erdos719

/-!
# Solution: Erdős Problem #719 in bounded ranges of `(r, n)`

Proves the five declarations stated in `Challenge.lean`. Each proof applies a theorem of
`Erdos719/MainTheorem.lean` whose statement (an `Erdos719.*_stmt` proposition from
`Erdos719/Definitions.lean`) is the same proposition with the quantifiers written as `∀` instead
of binders. The definitions `Finset.IsUniform`, `Finset.ContainsCompleteHypergraph`,
`Finset.IsCompleteHypergraphDecomposition`, `Hypergraph.extremalNumber` and
`Hypergraph.cliqueExtremalNumber` come from `Erdos719/Definitions.lean`, whose text is the same
as in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos719

theorem erdos_719.variants.le_two_r (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n ≤ 2 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_le_two_r r hr n hn H hH

theorem erdos_719.variants.le_two_r_add_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ)
    (hn : n ≤ 2 * r + 1) (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_le_two_r_add_one r hr n hn H hH

theorem erdos_719.variants.linear_127_40 (r : ℕ) (hr : 5 ≤ r) (n : ℕ)
    (hn : 40 * n ≤ 127 * r - 393) (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_linear_127_40 r hr n hn H hH

theorem erdos_719.variants.quadratic (r : ℕ) (hr : 5 ≤ r) (n : ℕ)
    (hn : 8 * (n - 1) ≤ (r + 1) * (r - 2)) (H : Finset (Finset (Fin n)))
    (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_quadratic_cone r hr n hn H hH

theorem erdos_719.variants.three_r (r : ℕ) (hr : 25 ≤ r) (n : ℕ) (hn : n ≤ 3 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_three_r_ge_25 r hr n hn H hH

end Erdos719
