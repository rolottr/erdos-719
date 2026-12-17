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

This file states five solved cases. Each one keeps the conclusion of `Erdos719.erdos_719` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean)
unchanged and only restricts `r` and `n`:

| Declaration | Range |
|---|---|
| `erdos_719.variants.le_two_r` | `r ≥ 2`, `n ≤ 2r` |
| `erdos_719.variants.le_two_r_add_one` | `r ≥ 3`, `n ≤ 2r + 1` |
| `erdos_719.variants.linear_127_40` | `r ≥ 5`, `40n ≤ 127r − 393` |
| `erdos_719.variants.quadratic` | `r ≥ 5`, `8(n − 1) ≤ (r + 1)(r − 2)` |
| `erdos_719.variants.three_r` | `r ≥ 25`, `n ≤ 3r` (a corollary of the quadratic range) |

The five definitions below are copied word for word from
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean` at the same formal-conjectures
commit, so that this file depends on Mathlib only. The copy was checked by a textual comparison,
not by a Lean proof, since this project does not import formal-conjectures.

Vertices are `Fin n`, edges are `Finset (Fin n)`, and a hypergraph is a `Finset` of edges.
A decomposition `D` is a `Finset` of vertex sets `S`, each of size `r` or `r + 1`; the piece
attached to `S` is the set of all `r`-subsets of `S` (one edge when `|S| = r`, a copy of
`K_{r+1}^r` when `|S| = r + 1`).

*References:*
- T. F. Bloom, [Erdős Problem #719](https://www.erdosproblems.com/719).
- [EGP66] P. Erdős, A. W. Goodman and L. Pósa, *The representation of a graph by set
  intersections*, Canad. J. Math. **18** (1966), 106–112 (the graph case `r = 2`).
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

/-- Erdős Problem #719 holds for all `r ≥ 2` and `n ≤ 2r`: every `r`-uniform hypergraph `H` on
`Fin n` has a decomposition into single edges and copies of `K_{r+1}^r`, no two sharing an edge,
with at most `ex_r(n; K_{r+1}^r)` pieces. For `r ≥ 3` this is contained in
`erdos_719.variants.le_two_r_add_one`; the extra case `r = 2`, `n ≤ 4` is classical [EGP66]. -/
theorem erdos_719.variants.le_two_r (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : n ≤ 2 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős Problem #719 holds for all `r ≥ 3` and `n ≤ 2r + 1`. -/
theorem erdos_719.variants.le_two_r_add_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ)
    (hn : n ≤ 2 * r + 1) (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős Problem #719 holds for all `r ≥ 5` and `40n ≤ 127r − 393`. The subtraction is in `ℕ`,
but `127r ≥ 635 > 393` for `r ≥ 5`, so it never truncates. The range exceeds `n ≤ 2r + 1` from
`r = 11` on and grows like `3.175 r`. -/
theorem erdos_719.variants.linear_127_40 (r : ℕ) (hr : 5 ≤ r) (n : ℕ)
    (hn : 40 * n ≤ 127 * r - 393) (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős Problem #719 holds for all `r ≥ 5` and `8(n − 1) ≤ (r + 1)(r − 2)`, a range of order
`r² / 8`. The subtractions are in `ℕ`: `r − 2` never truncates for `r ≥ 5`, and `n − 1 = 0` at
`n = 0` only adds the trivial case `n = 0`. For small `r` the range is weak (only `n ≤ 3` at
`r = 5`); it first goes beyond `n ≤ 2r + 1` at `r = 18`. -/
theorem erdos_719.variants.quadratic (r : ℕ) (hr : 5 ≤ r) (n : ℕ)
    (hn : 8 * (n - 1) ≤ (r + 1) * (r - 2)) (H : Finset (Finset (Fin n)))
    (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

/-- Erdős Problem #719 holds for all `r ≥ 25` and `n ≤ 3r`. This is a corollary of
`erdos_719.variants.quadratic`, since `8(3r − 1) ≤ (r + 1)(r − 2)` for `r ≥ 25`. It is not
claimed for `r ≤ 24`. -/
theorem erdos_719.variants.three_r (r : ℕ) (hr : 25 ≤ r) (n : ℕ) (hn : n ≤ 3 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  sorry

end Erdos719
