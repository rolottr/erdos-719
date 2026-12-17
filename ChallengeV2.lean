module

public import Mathlib

/-!
# Challenge: Erdős Problem #719 in bounded ranges of `(r, n)`

Erdős Problem #719 ([erdosproblems.com/719](https://www.erdosproblems.com/719)) asks, for
`r ≥ 2`, whether the edges of every `r`-uniform hypergraph `H` on `n` labelled vertices can be
partitioned into at most `ex_r(n; K_{r+1}^r)` pieces, each piece either a single edge (a copy of
`K_r^r`) or all `r + 1` edges of a copy of `K_{r+1}^r`. Here `ex_r(n; K_{r+1}^r)` is the largest
number of `r`-edges on `n` vertices containing no copy of `K_{r+1}^r`. The full problem is open
and is not claimed here.

The version 2 results cover every rank `r ≥ 2` and order `n ≤ 3r`, an explicit quadratic cone,
four cubic and four quartic ranges, and every fixed polynomial degree at sufficiently large rank.
The definitions of uniformity, decomposition and the extremal number follow
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean).
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- `H.IsUniform r`: every edge of the hypergraph `H` has exactly `r` vertices.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- `H.ContainsCompleteHypergraph r k`: some set `S` of `k` vertices has all of its `r`-subsets
in `H`, that is, `H` contains a copy of the complete `r`-uniform hypergraph `K_k^r`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

/-- `H.IsCompleteHypergraphDecomposition r D`: the vertex sets `S ∈ D` each have `r` or `r + 1`
elements, the `r`-subsets of the sets in `D` together are exactly the edges of `H`, and two
distinct sets of `D` share no `r`-subset. So the edges of `H` are partitioned into pieces that
are single edges (`K_r^r`) or copies of `K_{r+1}^r`, one piece per element of `D`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsCompleteHypergraphDecomposition (H : Finset (Finset V)) (r : ℕ)
    (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

end Finset

namespace Hypergraph

open scoped Classical in
/-- `extremalNumber n r P`: the largest number of edges of a family of `r`-subsets of `Fin n`
that satisfies `P`. The value is zero if no family is admissible.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- `cliqueExtremalNumber n r k = ex_r(n; K_k^r)`: the largest number of `r`-subsets of `Fin n`
in a family containing no copy of `K_k^r`. Erdős #719 uses `k = r + 1`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos719

namespace Coverage

/-- Erdős #719 at a fixed pair `(r, n)`: the body of `Erdos719.erdos_719_stmt`. -/
def S719 (r n : ℕ) : Prop :=
  ∀ H : Finset (Finset (Fin n)), H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
    H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Erdős #719 at every `(r, n)` with `r ≥ 2` and `n ≤ 3r`, with no exception. -/
theorem coverage_three_r_all (r n : ℕ) (hr : 2 ≤ r) (hn : n ≤ 3 * r) : S719 r n := by
  sorry

end Coverage

/-- The rank threshold (128m²)ᵐ for degree parameter m. -/
def superPolyThreshold (m : ℕ) : ℕ :=
  (128 * m ^ 2) ^ m

/-- For m ≥ 3 and r ≥ (128m²)ᵐ, the decomposition bound holds up to n ≤ ⌊r/4⌋^(m+1). -/
theorem erdos_719_degree_cone :
    ∀ m : ℕ, 3 ≤ m → ∀ r : ℕ, superPolyThreshold m ≤ r →
    ∀ n : ℕ, n ≤ (r / 4) ^ (m + 1) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- For every fixed natural degree d and all sufficiently large ranks r, the decomposition bound holds for every n ≤ r^d. -/
theorem erdos_719_all_poly_degrees :
    ∀ d : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ n : ℕ, n ≤ r ^ d →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 150 ≤ r and 100000 n ≤ 1500 r³. -/
theorem erdos_719_cubic_01500_ge_150 :
    ∀ r : ℕ, 150 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1500 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 300 ≤ r and 1000 n ≤ 25 r³. -/
theorem erdos_719_cubic_025_ge_300 :
    ∀ r : ℕ, 300 ≤ r → ∀ n : ℕ, 1000 * n ≤ 25 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 500 ≤ r and 1000 n ≤ 53 r³. -/
theorem erdos_719_cubic_053_ge_500 :
    ∀ r : ℕ, 500 ≤ r → ∀ n : ℕ, 1000 * n ≤ 53 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 1000 ≤ r and 10 n ≤ r³. -/
theorem erdos_719_cubic_100_ge_1000 :
    ∀ r : ℕ, 1000 ≤ r → ∀ n : ℕ, 10 * n ≤ r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 2500 ≤ r and 1000 n ≤ r⁴. -/
theorem erdos_719_quartic_001_ge_2500 :
    ∀ r : ℕ, 2500 ≤ r → ∀ n : ℕ, 1000 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 10000 ≤ r and 1000 n ≤ 15 r⁴. -/
theorem erdos_719_quartic_015_ge_10000 :
    ∀ r : ℕ, 10000 ≤ r → ∀ n : ℕ, 1000 * n ≤ 15 * r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 50000 ≤ r and 20 n ≤ r⁴. -/
theorem erdos_719_quartic_050_ge_50000 :
    ∀ r : ℕ, 50000 ≤ r → ∀ n : ℕ, 20 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős problem #719 holds whenever 1000000 ≤ r and 8 n ≤ r⁴. -/
theorem erdos_719_quartic_125_ge_1000000 :
    ∀ r : ℕ, 1000000 ≤ r → ∀ n : ℕ, 8 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Universal `d₀ = 3` primal quadratic cone `2 * n + 3 * r ≤ r ^ 2 + 10` (`r ≥ 4`) of
Erdős Problem 719. -/
def erdos_719_universal_d0_three_cone_stmt : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ n : ℕ, 2 * n + 3 * r ≤ r ^ 2 + 10 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- **Cone `2 * n + 3 * r ≤ r ^ 2 + 10` (`r ≥ 4`):**
Proves the Erdős #719 decomposition bound through a hitting set on `cliquesOf n r H` and a
Caro–Wei bound with one dummy edge (`Erdos719/ThreeRGe8.lean`). -/
theorem erdos_719_universal_d0_three_cone : erdos_719_universal_d0_three_cone_stmt := by
  sorry

end Erdos719
