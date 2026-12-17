module

public import Mathlib

/-!
# Pre-Solution Formal Specification of Erdős Problem #719

Pure-Mathlib (`v4.37.0`) specification matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/719.lean` and
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`) verbatim without external
`FormalConjecturesUtil` dependencies, zero `sorry`, and zero `native_decide`.

*References:*
- [erdosproblems.com/719](https://www.erdosproblems.com/719)
- [EGP66] P. Erdős, A. W. Goodman, and L. Pósa, *The representation of a graph by set
  intersections*, Canad. J. Math. **18** (1966), 106–112.
- [Bo76] B. Bollobás, *On complete subgraphs of different orders*, Math. Proc. Cambridge Philos.
  Soc. **79** (1976), 19–24.
- [Ch26] Y. Chen, *Formalized Results on Written on the Wall II, Erdős Problems 561 and 719,
  Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4* (2026),
  PALOMAR-2026-12-04-000016.
-/

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

/-- Partition into complete `r`-graphs with either `r` or `r + 1` vertices.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
def IsCompleteHypergraphDecomposition (H : Finset (Finset V)) (r : ℕ)
    (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

omit [DecidableEq V] in
@[simp] theorem isUniform_empty (r : ℕ) : (∅ : Finset (Finset V)).IsUniform r := by
  simp [IsUniform]

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos719

/-- Let $r \geq 2$, and let $\mathrm{ex}_r(n; K_{r+1}^r)$ be the maximum number of $r$-edges that
can be placed on $n$ vertices without forming a $K_{r+1}^r$ (the $r$-uniform complete graph on
$r + 1$ vertices). Is every $r$-hypergraph $G$ on $n$ vertices the union of at most
$\mathrm{ex}_r(n; K_{r+1}^r)$ many copies of $K_r^r$ and $K_{r+1}^r$, no two of which share a
$K_r^r$?
(Matches `Erdos719.erdos_719` from `FormalConjectures/ErdosProblems/719.lean` verbatim.) -/
def erdos_719_stmt : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- The graph case ($r = 2$) of Erdős Problem 719 [EGP66], [Bo76], [Ch26].
(Matches `Erdos719.erdos_719.variants.two` verbatim.) -/
def erdos_719_two_stmt : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H.IsUniform 2 →
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n 2 3

/-- The low-codimension regime $n \leq r + 2$ across all uniformities $r \geq 2$ [Ch26].
(Matches `Erdos719.erdos_719.variants.codim_le_two` verbatim.) -/
def erdos_719_codim_le_two_stmt : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (n : ℕ), n ≤ r + 2 →
    ∀ (H : Finset (Finset (Fin n))), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Codimension-3 specialization ($n = r + 3$, $r \geq 3$) of Erdős Problem 719. -/
def erdos_719_codim_three_stmt : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (H : Finset (Finset (Fin (r + 3)))), H.IsUniform r →
    ∃ D : Finset (Finset (Fin (r + 3))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + 3) r (r + 1)

/-- Codimension-4 specialization ($n = r + 4$, $r \geq 3$) of Erdős Problem 719. -/
def erdos_719_codim_four_stmt : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ (H : Finset (Finset (Fin (r + 4)))), H.IsUniform r →
    ∃ D : Finset (Finset (Fin (r + 4))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + 4) r (r + 1)

/-! ### Pure-Kernel Specification Unit Tests -/

theorem isCompleteHypergraphDecomposition_empty (n r : ℕ) :
    (∅ : Finset (Finset (Fin n))).IsCompleteHypergraphDecomposition r ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS; simp at hS
  · simp
  · intro S hS; simp at hS

theorem isCompleteHypergraphDecomposition_self {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r : ℕ} (hH : H.IsUniform r) :
    H.IsCompleteHypergraphDecomposition r H := by
  refine ⟨fun S hS ↦ Or.inl (hH S hS), ?_, ?_⟩
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    constructor
    · intro he
      exact ⟨e, he, Finset.Subset.refl e, hH e he⟩
    · rintro ⟨S, hS, hsub, hcard⟩
      have heq : e = S := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hH S hS])
      rwa [heq]
  · intro S hS T hT hne
    rw [Finset.disjoint_left]
    intro e heS heT
    obtain ⟨hsubS, hcard⟩ := Finset.mem_powersetCard.mp heS
    obtain ⟨hsubT, _⟩ := Finset.mem_powersetCard.mp heT
    have h1 : e = S := Finset.eq_of_subset_of_card_le hsubS (by rw [hcard, hH S hS])
    have h2 : e = T := Finset.eq_of_subset_of_card_le hsubT (by rw [hcard, hH T hT])
    exact hne (h1.symm.trans h2)

theorem isCompleteHypergraphDecomposition_triangle :
    ((Finset.univ : Finset (Fin 3)).powersetCard 2).IsCompleteHypergraphDecomposition 2
      {Finset.univ} := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rw [Finset.mem_singleton.mp hS]
    right
    simp
  · simp
  · intro S hS T hT hne
    exact False.elim (hne ((Finset.mem_singleton.mp hS).trans (Finset.mem_singleton.mp hT).symm))

theorem erdos_719_codim_le_two_of_erdos_719 (h : erdos_719_stmt) :
    erdos_719_codim_le_two_stmt :=
  fun r hr n _ H hH ↦ h r hr n H hH

theorem erdos_719_codim_three_of_erdos_719 (h : erdos_719_stmt) :
    erdos_719_codim_three_stmt :=
  fun r hr H hH ↦ h r (by omega) (r + 3) H hH

theorem erdos_719_codim_four_of_erdos_719 (h : erdos_719_stmt) :
    erdos_719_codim_four_stmt :=
  fun r hr H hH ↦ h r (by omega) (r + 4) H hH

/-- The cone regime $n \leq 2r - 1$ ($r \geq 2$) of Erdős Problem 719. -/
def erdos_719_le_two_r_sub_one_stmt : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, n ≤ 2 * r - 1 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Extended linear-cone regime $n \leq 2r$ ($r \geq 2$) of Erdős Problem 719. -/
def erdos_719_le_two_r_stmt : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, n ≤ 2 * r →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Extended linear-cone regime $n \leq 2r + 1$ ($r \geq 3$) of Erdős Problem 719. -/
def erdos_719_le_two_r_add_one_stmt : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n : ℕ, n ≤ 2 * r + 1 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Super-`2r` linear-cone regime $40 n \leq 127 r - 393$ ($r \geq 5$) of Erdős Problem 719. -/
def erdos_719_linear_127_40_stmt : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n : ℕ, 40 * n ≤ 127 * r - 393 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Quadratic pure-covering cone $8(n - 1) \leq (r + 1)(r - 2)$ ($r \geq 5$) of
Erdős Problem 719. -/
def erdos_719_quadratic_cone_stmt : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n : ℕ, 8 * (n - 1) ≤ (r + 1) * (r - 2) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- The `n ≤ 3 * r` linear regime for all `r ≥ 25` of Erdős Problem 719. -/
def erdos_719_three_r_ge_25_stmt : Prop :=
  ∀ r : ℕ, 25 ≤ r → ∀ n : ℕ, n ≤ 3 * r →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- Universal `d₀ = 3` primal quadratic cone `2 * n + 3 * r ≤ r ^ 2 + 10` (`r ≥ 4`) of
Erdős Problem 719. -/
def erdos_719_universal_d0_three_cone_stmt : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ n : ℕ, 2 * n + 3 * r ≤ r ^ 2 + 10 →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

/-- The `n ≤ 3 * r` linear regime for all `r ≥ 8` of Erdős Problem 719 (primal decomposition bound). -/
def erdos_719_three_r_ge_eight_stmt : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∀ n : ℕ, n ≤ 3 * r →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

end Erdos719
