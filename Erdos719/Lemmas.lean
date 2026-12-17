module

public import Erdos719.Definitions

/-!
# Erdős Problem #719 — Supporting Lemmas

Pure-kernel Lean 4 (`v4.37.0` / Mathlib `v4.37.0`; axioms `[propext, Classical.choice, Quot.sound]`
only; zero `sorry`, zero `native_decide`) infrastructure supporting the
`Erdos719/MainTheorem.lean` proofs:

1. Complement duality on `Finset (Fin n)` (`complSet`, `complHypergraph`, `missingCompl`,
   exact clique/covering equivalence, and `r`-edge-disjointness ↔ `(A ∩ B).card + 2 < k`).
2. Master complement-duality decomposition bridge (`exists_decomp_of_cover_bound`), constructing
   `D = K ∪ (H \ E_K)` and the `K_{r+1}^r`-free comparison witness `H' = univ.powersetCard r \ compl (M ∪ C)`.
3. Generalized `(k - 2)`-disjoint matching cover (`2 * C.card ≤ G.card + t`) and `ℤ/nℤ` sum-residue
   partition (`G.card ≤ n * t`), closing the entire cone `2 ≤ k ≤ r - 1` (`r + 2 ≤ n ≤ 2r - 1`).
4. Explicit finite-design / boundary cases: `n ≤ r`, `k = 1`, `k = 2` (including `r = 2, n = 4`),
   `K_6` 1-factorization (`r = 3, n = 6`), Fano plane (`r = 3, n = 7`), and punctured affine
   plane `𝔽₃² \ {0}` (`r = 4, n = 8`).
-/

@[expose] public section

namespace Erdos719Prep

open Finset

/-! ## 1. Complement Duality on `Fin n` -/

/-- Complement of a subset `S ⊆ Fin n` inside `Finset.univ`. -/
def complSet {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ S

@[simp] theorem mem_complSet {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ complSet S ↔ x ∉ S := by
  simp [complSet]

@[simp] theorem complSet_complSet {n : ℕ} (S : Finset (Fin n)) :
    complSet (complSet S) = S := by
  ext x
  simp [complSet]

theorem complSet_involutive (n : ℕ) : Function.Involutive (complSet (n := n)) :=
  complSet_complSet

theorem complSet_injective (n : ℕ) : Function.Injective (complSet (n := n)) :=
  (complSet_involutive n).injective

theorem complSet_card {n : ℕ} (S : Finset (Fin n)) :
    (complSet S).card = n - S.card := by
  rw [complSet, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

theorem complSet_subset_iff {n : ℕ} {A B : Finset (Fin n)} :
    A ⊆ B ↔ complSet B ⊆ complSet A := by
  constructor
  · intro h x hx
    simp only [mem_complSet] at hx ⊢
    exact fun hA ↦ hx (h hA)
  · intro h x hx
    by_contra hB
    exact (mem_complSet.mp (h (mem_complSet.mpr hB))) hx

theorem complSet_inter {n : ℕ} (A B : Finset (Fin n)) :
    complSet (A ∩ B) = complSet A ∪ complSet B := by
  ext x; simp [complSet]; tauto

/-- Edge-wise complement of a hypergraph `H` on `Fin n`: `{univ \ e | e ∈ H}`. -/
def complHypergraph {n : ℕ} (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  H.image complSet

@[simp] theorem mem_complHypergraph {n : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} :
    e ∈ complHypergraph H ↔ complSet e ∈ H := by
  simp only [complHypergraph, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro h
    exact ⟨complSet e, h, complSet_complSet e⟩

@[simp] theorem complHypergraph_card {n : ℕ} (H : Finset (Finset (Fin n))) :
    (complHypergraph H).card = H.card :=
  Finset.card_image_of_injective H (complSet_injective n)

theorem complHypergraph_isUniform_iff {n r : ℕ} (hr : r ≤ n) (H : Finset (Finset (Fin n))) :
    H.IsUniform r ↔ (complHypergraph H).IsUniform (n - r) := by
  constructor
  · intro hH e he
    have hc := hH (complSet e) (mem_complHypergraph.mp he)
    have hle : e.card ≤ n := by simpa using Finset.card_le_univ e
    rw [complSet_card] at hc
    omega
  · intro hC e he
    have he' : complSet e ∈ complHypergraph H := by simpa using he
    have hc := hC (complSet e) he'
    have hle : e.card ≤ n := by simpa using Finset.card_le_univ e
    rw [complSet_card] at hc
    omega

/-- The `(n - r)`-uniform missing-edge complement hypergraph `M` of an `r`-uniform hypergraph
`H` on `Fin n`: an `(n - r)`-set `e` lies in `M` iff `univ \ e ∉ H`. -/
def missingCompl (n r : ℕ) (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (n - r) \ complHypergraph H

theorem missingCompl_isUniform (n r : ℕ) (H : Finset (Finset (Fin n))) :
    (missingCompl n r H).IsUniform (n - r) := by
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2

theorem mem_missingCompl_iff {n r : ℕ} {H : Finset (Finset (Fin n))} {e : Finset (Fin n)} :
    e ∈ missingCompl n r H ↔ e.card = n - r ∧ complSet e ∉ H := by
  simp [missingCompl, Finset.mem_sdiff, Finset.mem_powersetCard]

theorem card_add_card_missingCompl {n r : ℕ} (hr : r ≤ n) {H : Finset (Finset (Fin n))}
    (hH : H.IsUniform r) :
    H.card + (missingCompl n r H).card = n.choose (n - r) := by
  have hsub : complHypergraph H ⊆ (Finset.univ : Finset (Fin n)).powersetCard (n - r) := by
    intro e he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ e, (complHypergraph_isUniform_iff hr H).mp hH e he⟩
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, complHypergraph_card] at hsd
  change (missingCompl n r H).card + H.card = n.choose (n - r) at hsd
  omega

theorem powersetCard_subset_iff_missingCompl_avoids {n r : ℕ} (hr : r + 1 ≤ n)
    {H : Finset (Finset (Fin n))} {S : Finset (Fin n)} (hS : S.card = r + 1) :
    S.powersetCard r ⊆ H ↔ ∀ e ∈ missingCompl n r H, ¬ complSet S ⊆ e := by
  constructor
  · intro hsub e he hTe
    obtain ⟨hecard, henot⟩ := mem_missingCompl_iff.mp he
    have hcomp_sub : complSet e ⊆ S := by
      have hTe' : complSet S ⊆ complSet (complSet e) := by simpa using hTe
      exact complSet_subset_iff.mpr hTe'
    have hcomp_card : (complSet e).card = r := by
      rw [complSet_card, hecard]; omega
    exact henot (hsub (Finset.mem_powersetCard.mpr ⟨hcomp_sub, hcomp_card⟩))
  · intro havoid f hf
    obtain ⟨hfS, hfcard⟩ := Finset.mem_powersetCard.mp hf
    by_contra hfnot
    have hcf_mem : complSet f ∈ missingCompl n r H := by
      rw [mem_missingCompl_iff]
      refine ⟨by rw [complSet_card, hfcard], by simpa using hfnot⟩
    exact havoid (complSet f) hcf_mem (complSet_subset_iff.mp hfS)

theorem containsCompleteHypergraph_iff_missingCompl {n r : ℕ} (hr : r + 1 ≤ n)
    (H : Finset (Finset (Fin n))) :
    H.ContainsCompleteHypergraph r (r + 1) ↔
      ∃ T : Finset (Fin n), T.card = n - (r + 1) ∧ ∀ e ∈ missingCompl n r H, ¬ T ⊆ e := by
  constructor
  · rintro ⟨S, hS, hsub⟩
    refine ⟨complSet S, by rw [complSet_card, hS], ?_⟩
    exact (powersetCard_subset_iff_missingCompl_avoids hr hS).mp hsub
  · rintro ⟨T, hT, havoid⟩
    have hScard : (complSet T).card = r + 1 := by
      rw [complSet_card, hT]; omega
    refine ⟨complSet T, hScard, ?_⟩
    rw [powersetCard_subset_iff_missingCompl_avoids hr hScard]
    simpa using havoid

theorem not_containsCompleteHypergraph_iff_covering {n r : ℕ} (hr : r + 1 ≤ n)
    (H : Finset (Finset (Fin n))) :
    ¬ H.ContainsCompleteHypergraph r (r + 1) ↔
      ∀ T : Finset (Fin n), T.card = n - (r + 1) → ∃ e ∈ missingCompl n r H, T ⊆ e := by
  rw [containsCompleteHypergraph_iff_missingCompl hr H]
  push Not
  rfl

theorem disjoint_powersetCard_iff_card_inter_lt {V : Type*} [DecidableEq V]
    (S₁ S₂ : Finset V) (r : ℕ) :
    Disjoint (S₁.powersetCard r) (S₂.powersetCard r) ↔ (S₁ ∩ S₂).card < r := by
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    by_contra hge
    push Not at hge
    obtain ⟨f, hfsub, hfcard⟩ := Finset.exists_subset_card_eq hge
    have h1 : f ∈ S₁.powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨hfsub.trans Finset.inter_subset_left, hfcard⟩
    have h2 : f ∈ S₂.powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨hfsub.trans Finset.inter_subset_right, hfcard⟩
    exact hdisj h1 h2
  · intro hlt f hf1 hf2
    obtain ⟨hsub1, hcard⟩ := Finset.mem_powersetCard.mp hf1
    obtain ⟨hsub2, _⟩ := Finset.mem_powersetCard.mp hf2
    have hle : f.card ≤ (S₁ ∩ S₂).card := Finset.card_le_card (Finset.subset_inter hsub1 hsub2)
    omega

theorem card_inter_add_complSet {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    (S₁ ∩ S₂).card + (complSet S₁).card + (complSet S₂).card =
      n + (complSet S₁ ∩ complSet S₂).card := by
  have hu := Finset.card_union_add_card_inter (complSet S₁) (complSet S₂)
  rw [← complSet_inter, complSet_card] at hu
  have hle : (S₁ ∩ S₂).card ≤ n := by simpa using Finset.card_le_univ (S₁ ∩ S₂)
  omega

theorem disjoint_powersetCard_iff_complSet_inter_lt {r k : ℕ}
    {S₁ S₂ : Finset (Fin (r + k))} (h1 : S₁.card = r + 1) (h2 : S₂.card = r + 1) :
    Disjoint (S₁.powersetCard r) (S₂.powersetCard r) ↔
      (complSet S₁ ∩ complSet S₂).card + 2 < k := by
  rw [disjoint_powersetCard_iff_card_inter_lt]
  have hid := card_inter_add_complSet S₁ S₂
  rw [complSet_card, complSet_card, h1, h2] at hid
  omega

/-! ## 2. Master Complement-Duality Decomposition Bridge -/

/-- Subtraction-free `(k - 2)`-disjointness for `(k - 1)`-sets: `(A ∩ B).card + 2 < k`.
Exact even at `k = 2` (where it forces `P.card ≤ 1`), vertex-disjointness at `k = 3`,
and pair-disjointness (`≤ 1`) at `k = 4`. -/
def Packing {n : ℕ} (k : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card + 2 < k

/-- Every `k`-packing `P ⊆ G` has size at most `t`. -/
def PackingBound {n : ℕ} (k : ℕ) (G : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  ∀ P ⊆ G, Packing k P → P.card ≤ t

/-- `C` is a family of `k`-sets covering every member of `G`. -/
def Covers {n : ℕ} (k : ℕ) (C G : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ C, Q.card = k) ∧ ∀ A ∈ G, ∃ Q ∈ C, A ⊆ Q

/-- The `(k - 1)`-uniform family of subsets of `Fin (r + k)` uncovered by `missingCompl (r + k) r H`. -/
def uncovered (r k : ℕ) (H : Finset (Finset (Fin (r + k)))) :
    Finset (Finset (Fin (r + k))) :=
  ((univ : Finset (Fin (r + k))).powersetCard (k - 1)).filter
    fun T ↦ ∀ e ∈ missingCompl (r + k) r H, ¬ T ⊆ e

theorem mem_uncovered_iff {r k : ℕ} {H : Finset (Finset (Fin (r + k)))}
    {T : Finset (Fin (r + k))} :
    T ∈ uncovered r k H ↔
      T.card = k - 1 ∧ ∀ e ∈ missingCompl (r + k) r H, ¬ T ⊆ e := by
  simp [uncovered, mem_filter, mem_powersetCard]

theorem uncovered_isUniform {r k : ℕ} (H : Finset (Finset (Fin (r + k)))) :
    ∀ T ∈ uncovered r k H, T.card = k - 1 :=
  fun _ hT ↦ (mem_uncovered_iff.mp hT).1

theorem exists_max_packing {n : ℕ} (k : ℕ) (G : Finset (Finset (Fin n))) :
    ∃ P ⊆ G, Packing k P ∧ PackingBound k G P.card := by
  classical
  let S := G.powerset.filter (Packing k)
  have hne : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset G), ?_⟩⟩
    intro A hA; simp at hA
  obtain ⟨P, hPS, hmax⟩ := exists_max_image S Finset.card hne
  obtain ⟨hPG, hPpack⟩ := mem_filter.mp hPS
  refine ⟨P, mem_powerset.mp hPG, hPpack, fun Q hQG hQpack ↦ ?_⟩
  exact hmax Q (mem_filter.mpr ⟨mem_powerset.mpr hQG, hQpack⟩)

open scoped Classical in
theorem card_le_extremalNumber {n r : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    {H' : Finset (Finset (Fin n))} (hH' : H'.IsUniform r) (hP : P H') :
    H'.card ≤ Hypergraph.extremalNumber n r P := by
  unfold Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ?_, hP⟩)
  intro e he
  exact mem_powersetCard.mpr ⟨subset_univ e, hH' e he⟩

theorem card_le_cliqueExtremalNumber {n r : ℕ} {H' : Finset (Finset (Fin n))}
    (hH' : H'.IsUniform r) (hfree : ¬ H'.ContainsCompleteHypergraph r (r + 1)) :
    H'.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  card_le_extremalNumber hH' hfree

private theorem powersetCard_self_eq_singleton {V : Type*} [DecidableEq V]
    {e : Finset V} {r : ℕ} (he : e.card = r) : e.powersetCard r = {e} := by
  ext f
  simp only [mem_powersetCard, mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    exact eq_of_subset_of_card_le hsub (by omega)
  · rintro rfl
    exact ⟨Subset.refl _, he⟩

theorem decomposition_of_packing {r k : ℕ} (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    {P : Finset (Finset (Fin (r + k)))} (hPG : P ⊆ uncovered r k H) (hP : Packing k P) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧ D.card + r * P.card = H.card := by
  let K : Finset (Finset (Fin (r + k))) := P.image complSet
  have hKcard : K.card = P.card := card_image_of_injective P (complSet_injective (r + k))
  have hKsize : ∀ S ∈ K, S.card = r + 1 := by
    intro S hS
    obtain ⟨T, hTP, rfl⟩ := mem_image.mp hS
    have hTcard := (mem_uncovered_iff.mp (hPG hTP)).1
    rw [complSet_card, hTcard]
    omega
  have hKsub : ∀ S ∈ K, S.powersetCard r ⊆ H := by
    intro S hS
    obtain ⟨T, hTP, rfl⟩ := mem_image.mp hS
    have hT := mem_uncovered_iff.mp (hPG hTP)
    have hScard : (complSet T).card = r + 1 := by rw [complSet_card, hT.1]; omega
    rw [powersetCard_subset_iff_missingCompl_avoids (by omega) hScard, complSet_complSet]
    exact hT.2
  have hKdisj : (K : Set (Finset (Fin (r + k)))).Pairwise
      fun S₁ S₂ ↦ Disjoint (S₁.powersetCard r) (S₂.powersetCard r) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [disjoint_powersetCard_iff_complSet_inter_lt (hKsize S₁ hS₁) (hKsize S₂ hS₂)]
    obtain ⟨T₁, hT₁, rfl⟩ := mem_image.mp hS₁
    obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp hS₂
    rw [complSet_complSet, complSet_complSet]
    exact hP T₁ hT₁ T₂ hT₂ (fun h ↦ hne (congrArg complSet h))
  let EK : Finset (Finset (Fin (r + k))) := K.biUnion fun S ↦ S.powersetCard r
  have hEKsub : EK ⊆ H := by
    intro e he
    obtain ⟨S, hSK, heS⟩ := mem_biUnion.mp he
    exact hKsub S hSK heS
  have hEKcard : EK.card = (r + 1) * P.card := by
    rw [card_biUnion hKdisj]
    have hconst : ∀ S ∈ K, (S.powersetCard r).card = r + 1 := by
      intro S hS
      rw [card_powersetCard, hKsize S hS, Nat.choose_succ_self_right]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, hKcard, Nat.mul_comm]
  let H0 : Finset (Finset (Fin (r + k))) := H \ EK
  have hH0card : H0.card + EK.card = H.card := card_sdiff_add_card_eq_card hEKsub
  have hdisjKH0 : Disjoint K H0 := by
    rw [disjoint_left]
    intro S hSK hSH0
    have h1 := hKsize S hSK
    have h2 := hH S (mem_sdiff.mp hSH0).1
    omega
  refine ⟨K ∪ H0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_union.mp hS with hSK | hSH0
    · exact Or.inr (hKsize S hSK)
    · exact Or.inl (hH S (mem_sdiff.mp hSH0).1)
  · rw [union_biUnion]
    have hH0bi : H0.biUnion (fun S ↦ S.powersetCard r) = H0 := by
      ext e
      simp only [mem_biUnion]
      constructor
      · rintro ⟨S, hSH0, heS⟩
        rw [powersetCard_self_eq_singleton (hH S (mem_sdiff.mp hSH0).1), mem_singleton] at heS
        exact heS ▸ hSH0
      · intro heH0
        refine ⟨e, heH0, ?_⟩
        rw [powersetCard_self_eq_singleton (hH e (mem_sdiff.mp heH0).1)]
        exact mem_singleton_self e
    rw [hH0bi]
    exact (union_sdiff_of_subset hEKsub).symm
  · intro S hS T hT hne
    rcases mem_union.mp hS with hSK | hSH0 <;> rcases mem_union.mp hT with hTK | hTH0
    · exact hKdisj hSK hTK hne
    · rw [powersetCard_self_eq_singleton (hH T (mem_sdiff.mp hTH0).1), disjoint_singleton_right]
      intro hTS
      exact (mem_sdiff.mp hTH0).2 (mem_biUnion.mpr ⟨S, hSK, hTS⟩)
    · rw [powersetCard_self_eq_singleton (hH S (mem_sdiff.mp hSH0).1), disjoint_singleton_left]
      intro hST
      exact (mem_sdiff.mp hSH0).2 (mem_biUnion.mpr ⟨T, hTK, hST⟩)
    · rw [powersetCard_self_eq_singleton (hH S (mem_sdiff.mp hSH0).1),
          powersetCard_self_eq_singleton (hH T (mem_sdiff.mp hTH0).1),
          disjoint_singleton]
      exact hne
  · rw [card_union_of_disjoint hdisjKH0, hKcard]
    have : (r + 1) * P.card = P.card + r * P.card := by ring
    omega

/-- **Master Complement-Duality Bridge:** a cover bound `C.card ≤ r * t` on `uncovered r k H`
yields a complete-hypergraph decomposition of `H` of size at most `cliqueExtremalNumber (r + k) r (r + 1)`. -/
theorem exists_decomp_of_cover_bound {r k : ℕ} (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    (hcover : ∀ t : ℕ, PackingBound k (uncovered r k H) t →
      ∃ C, Covers k C (uncovered r k H) ∧ C.card ≤ r * t) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) := by
  obtain ⟨P, hPG, hPpack, hPbound⟩ := exists_max_packing k (uncovered r k H)
  obtain ⟨D, hDdecomp, hDcard⟩ := decomposition_of_packing hk hH hPG hPpack
  obtain ⟨C, ⟨hCunif, hCcov⟩, hCcard⟩ := hcover P.card hPbound
  let M := missingCompl (r + k) r H
  let M' := M ∪ C
  have hM'unif : M'.IsUniform k := by
    intro e he
    rcases mem_union.mp he with heM | heC
    · have h := missingCompl_isUniform (r + k) r H e heM
      omega
    · exact hCunif e heC
  let H' : Finset (Finset (Fin (r + k))) :=
    (univ : Finset (Fin (r + k))).powersetCard r \ complHypergraph M'
  have hH'unif : H'.IsUniform r :=
    fun e he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hmissingH' : missingCompl (r + k) r H' = M' := by
    ext e
    rw [mem_missingCompl_iff]
    simp only [H', mem_sdiff, mem_powersetCard, subset_univ, true_and, mem_complHypergraph,
      complSet_complSet]
    constructor
    · rintro ⟨hecard, hnot⟩
      have hce : (complSet e).card = r := by rw [complSet_card, hecard]; omega
      tauto
    · intro heM'
      have hek : e.card = k := hM'unif e heM'
      refine ⟨by omega, fun h ↦ h.2 heM'⟩
  have hH'free : ¬ H'.ContainsCompleteHypergraph r (r + 1) := by
    rw [not_containsCompleteHypergraph_iff_covering (by omega) H', hmissingH']
    intro T hTcard
    have hTk : T.card = k - 1 := by omega
    by_cases hcovM : ∃ e ∈ M, T ⊆ e
    · obtain ⟨e, heM, hTe⟩ := hcovM
      exact ⟨e, mem_union_left C heM, hTe⟩
    · push Not at hcovM
      have hTG : T ∈ uncovered r k H := mem_uncovered_iff.mpr ⟨hTk, hcovM⟩
      obtain ⟨Q, hQC, hTQ⟩ := hCcov T hTG
      exact ⟨Q, mem_union_right M hQC, hTQ⟩
  have hH'le : H'.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) :=
    card_le_cliqueExtremalNumber hH'unif hH'free
  have hcntH := card_add_card_missingCompl (n := r + k) (r := r) (by omega) hH
  have hcntH' := card_add_card_missingCompl (n := r + k) (r := r) (by omega) hH'unif
  rw [hmissingH'] at hcntH'
  have hM'le : M'.card ≤ (missingCompl (r + k) r H).card + C.card := card_union_le M C
  refine ⟨D, hDdecomp, ?_⟩
  omega

/-! ## 3. Generalized `(k - 2)`-Disjoint Matching & `ℤ/nℤ` Sum-Residue Partition (`k ≥ 2`) -/

private lemma shared_k_sub_two {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (hne : A ≠ B)
    (h : ¬ (A ∩ B).card + 2 < k) : (A ∩ B).card = k - 2 := by
  by_contra h2
  have hge : k - 1 ≤ (A ∩ B).card := by omega
  have ea := eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)
  have eb := eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)
  exact hne (ea.symm.trans eb)

private lemma extend_subsets {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {G : Finset (Finset (Fin n))} (hG : ∀ A ∈ G, A.card = k - 1) :
    ∃ C, Covers k C G ∧ C.card ≤ G.card := by
  have extend (A : G) : ∃ Q : Finset (Fin n), A.val ⊆ Q ∧ Q.card = k := by
    obtain ⟨Q, hQ, _, hkQ⟩ := exists_subsuperset_card_eq (subset_univ A.val)
      (show A.val.card ≤ k by rw [hG _ A.property]; omega) (by simpa using hkn)
    exact ⟨Q, hQ, hkQ⟩
  choose f hf hkQ using extend
  refine ⟨G.attach.image f, ⟨?_, ?_⟩, card_image_le.trans card_attach.le⟩
  · intro Q hQ
    obtain ⟨A, _, rfl⟩ := mem_image.mp hQ
    exact hkQ A
  · intro A hA
    exact ⟨f ⟨A, hA⟩, mem_image_of_mem f (mem_attach _ _), hf ⟨A, hA⟩⟩

theorem matching_cover_bound {n k t : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {G : Finset (Finset (Fin n))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ 2 * C.card ≤ G.card + t := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : Packing k G
    · obtain ⟨C, hC, hc⟩ := extend_subsets hk hkn hG
      have := ht G (Subset.refl _) h
      exact ⟨C, hC, by omega⟩
    unfold Packing at h
    push Not at h
    obtain ⟨A, ha, B, hb, hne, hab⟩ := h
    have hu : (A ∪ B).card = k := by
      have hi := shared_k_sub_two hk (hG A ha) (hG B hb) hne (not_lt.mpr hab)
      have := card_union_add_card_inter A B
      rw [hG A ha, hG B hb, hi] at this
      omega
    let R := (G.erase A).erase B
    have hb' : B ∈ G.erase A := mem_erase.mpr ⟨hne.symm, hb⟩
    have hr : R ⊂ G := (erase_ssubset hb').trans (erase_ssubset ha)
    have hcard : R.card + 2 = G.card := by
      unfold R
      rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hb', card_erase_add_one ha]
    obtain ⟨C, ⟨hkC, hcov⟩, hc⟩ := ih R hr (fun T hT ↦ hG T (hr.1 hT))
      (fun P hp ↦ ht P (hp.trans hr.1))
    refine ⟨insert (A ∪ B) C, ⟨?_, ?_⟩, ?_⟩
    · intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact hu
      · exact hkC Q hQ
    · intro T hT
      by_cases hA : T = A
      · subst T
        exact ⟨_, mem_insert_self _ _, subset_union_left⟩
      by_cases hB : T = B
      · subst T
        exact ⟨_, mem_insert_self _ _, subset_union_right⟩
      obtain ⟨Q, hQ, hsub⟩ := hcov T (mem_erase.mpr ⟨hB, mem_erase.mpr ⟨hA, hT⟩⟩)
      exact ⟨Q, mem_insert_of_mem hQ, hsub⟩
    · have := card_insert_le (A ∪ B) C
      omega

def residue {n : ℕ} (A : Finset (Fin n)) : ℕ := (∑ x ∈ A, x.val) % n

theorem residue_class_packing {n k : ℕ} (hk : 2 ≤ k)
    {G : Finset (Finset (Fin n))} (hG : ∀ A ∈ G, A.card = k - 1) (s : ℕ) :
    Packing k (G.filter fun A ↦ residue A = s) := by
  intro A hA B hB hne
  obtain ⟨ha, hra⟩ := mem_filter.mp hA
  obtain ⟨hb, hrb⟩ := mem_filter.mp hB
  by_contra h
  have hi := shared_k_sub_two hk (hG A ha) (hG B hb) hne h
  have hia : A ∩ B ⊆ A := inter_subset_left
  have hib : A ∩ B ⊆ B := inter_subset_right
  obtain ⟨a, ea⟩ := card_eq_one.mp (show (A \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset hia, hG A ha, hi]; omega)
  obtain ⟨b, eb⟩ := card_eq_one.mp (show (B \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset hib, hG B hb, hi]; omega)
  have he : (∑ x ∈ A, x.val) ≡ (∑ x ∈ B, x.val) [MOD n] := hra.trans hrb.symm
  rw [← sum_sdiff hia, ← sum_sdiff hib, ea, eb, sum_singleton, sum_singleton] at he
  have e : a = b := Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt
    a.isLt b.isLt)
  apply hne
  calc A = A \ (A ∩ B) ∪ (A ∩ B) := (sdiff_union_of_subset hia).symm
    _ = B \ (A ∩ B) ∪ (A ∩ B) := by rw [ea, eb, e]
    _ = B := sdiff_union_of_subset hib

theorem residue_card_bound {n k t : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    {G : Finset (Finset (Fin n))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) : G.card ≤ n * t := by
  have hm : Set.MapsTo residue (G : Set (Finset (Fin n))) (range n) :=
    fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hn)
  rw [card_eq_sum_card_fiberwise hm]
  simpa using sum_le_card_nsmul (range n)
    (fun s ↦ (G.filter fun A ↦ residue A = s).card) t
    (fun s _ ↦ ht _ (filter_subset _ _) (residue_class_packing hk hG s))

theorem cone_cover_bound {r k t : ℕ} (hk2 : 2 ≤ k) (hkr : k ≤ r - 1)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ C.card ≤ r * t := by
  have hg := residue_card_bound hk2 (by omega) hG ht
  have hgt : G.card + t ≤ 2 * (r * t) := calc
    G.card + t ≤ (r + k) * t + t := Nat.add_le_add_right hg _
    _ = (r + k + 1) * t := (Nat.succ_mul _ _).symm
    _ ≤ (2 * r) * t := Nat.mul_le_mul_right t (by omega)
    _ = 2 * (r * t) := Nat.mul_assoc 2 r t
  obtain ⟨C, hC, hc⟩ := matching_cover_bound hk2 (by omega) hG ht
  exact ⟨C, hC, by omega⟩

/-! ## 4. Permutation Averaging and Finite Designs (Fano `n = 7`, Affine `n = 8`, `K_6`) -/

section Averaging

private def hits {n : ℕ} (D : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if A.map π.toEmbedding ∈ D then 1 else 0

private lemma hits_eq {n : ℕ} (D : Finset (Finset (Fin n))) {A B : Finset (Fin n)}
    (h : A.card = B.card) : hits D A = hits D B := by
  obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B h
  unfold hits
  simp only [map_map]
  exact (Equiv.sum_comp (Equiv.mulRight σ)
    (fun π : Equiv.Perm (Fin n) ↦ if A.map π.toEmbedding ∈ D then (1 : ℕ) else 0)).symm

private lemma count_hits {n k : ℕ} {G : Finset (Finset (Fin n))}
    (hG : ∀ A ∈ G, A.card = k - 1) (D : Finset (Finset (Fin n)))
    {R : Finset (Fin n)} (hr : R.card = k - 1) :
    G.card * hits D R = ∑ π : Equiv.Perm (Fin n),
      (G.filter fun A ↦ A.map π.toEmbedding ∈ D).card := by
  calc G.card * hits D R = ∑ A ∈ G, hits D A :=
        (sum_const_nat fun A ha ↦ hits_eq D ((hG A ha).trans hr.symm)).symm
    _ = _ := by
      unfold hits
      rw [sum_comm]
      exact sum_congr rfl fun π _ ↦ (card_filter _ _).symm

private lemma all_sets_hits {n k : ℕ} {D : Finset (Finset (Fin n))}
    (hD : ∀ A ∈ D, A.card = k - 1) (π : Equiv.Perm (Fin n)) :
    (((univ : Finset (Fin n)).powersetCard (k - 1)).filter
      fun A ↦ A.map π.toEmbedding ∈ D).card = D.card := by
  refine card_bij (fun A _ ↦ A.map π.toEmbedding) (fun _ ha ↦ (mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ map_injective _ h) ?_
  intro B hb
  have he : (B.map π.symm.toEmbedding).map π.toEmbedding = B := by
    ext x
    simp
  refine ⟨B.map π.symm.toEmbedding, mem_filter.mpr ⟨?_, he.symm ▸ hb⟩, he⟩
  exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (hD _ hb)⟩

theorem permutation_averaging {n k t : ℕ} {G D : Finset (Finset (Fin n))}
    (hG : ∀ A ∈ G, A.card = k - 1) (ht : PackingBound k G t)
    (hD : ∀ A ∈ D, A.card = k - 1) (hp : Packing k D) :
    G.card * D.card ≤ n.choose (k - 1) * t := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨R, hR⟩
  · simp
  let m := Fintype.card (Equiv.Perm (Fin n))
  have hall : n.choose (k - 1) * hits D R = m * D.card := by
    have hu : ∀ A ∈ (univ : Finset (Fin n)).powersetCard (k - 1), A.card = k - 1 :=
      fun _ ha ↦ (mem_powersetCard.mp ha).2
    simpa [card_powersetCard, m] using
      (count_hits hu D (hD _ hR)).trans (sum_const_nat fun π _ ↦ all_sets_hits hD π)
  have hg : G.card * hits D R ≤ m * t := by
    rw [count_hits hG D (hD _ hR)]
    have hf (π : Equiv.Perm (Fin n)) :
        (G.filter fun A ↦ A.map π.toEmbedding ∈ D).card ≤ t := by
      apply ht _ (filter_subset _ _)
      intro A ha B hb hne
      have h := hp _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
        (fun e ↦ hne (map_injective _ e))
      rwa [← map_inter, card_map] at h
    simpa [m] using sum_le_card_nsmul univ
      (fun π : Equiv.Perm (Fin n) ↦ (G.filter fun A ↦ A.map π.toEmbedding ∈ D).card) t
      (fun π _ ↦ hf π)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m from Fintype.card_pos)
  calc m * (G.card * D.card) = G.card * (m * D.card) := by ring
    _ = n.choose (k - 1) * (G.card * hits D R) := by rw [← hall]; ring
    _ ≤ n.choose (k - 1) * (m * t) := Nat.mul_le_mul_left _ hg
    _ = m * (n.choose (k - 1) * t) := by ring

end Averaging

/-- Perfect matching on `Fin 6` (size 3). -/
def oneFactor6 : Finset (Finset (Fin 6)) :=
  {{0, 1}, {2, 3}, {4, 5}}

/-- Fano lines (`𝔽₂³ \ {0}`, 7 pair-disjoint triples on `Fin 7`). -/
def fano7 : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- Affine lines avoiding the origin in `𝔽₃²` (8 pair-disjoint triples on `Fin 8`). -/
def affine8 : Finset (Finset (Fin 8)) :=
  {{0, 2, 7}, {0, 3, 6}, {0, 4, 5}, {1, 2, 6}, {1, 3, 5}, {1, 4, 7}, {2, 3, 4}, {5, 6, 7}}

theorem oneFactor6_facts :
    oneFactor6.card = 3 ∧ (∀ A ∈ oneFactor6, A.card = 2) ∧ Packing 3 oneFactor6 := by
  unfold Packing
  decide

set_option maxRecDepth 4096 in
theorem fano7_facts :
    fano7.card = 7 ∧ (∀ A ∈ fano7, A.card = 3) ∧ Packing 4 fano7 := by
  unfold Packing
  decide

set_option maxRecDepth 4096 in
theorem affine8_facts :
    affine8.card = 8 ∧ (∀ A ∈ affine8, A.card = 3) ∧ Packing 4 affine8 := by
  unfold Packing
  decide

theorem codim3_r3_cover_bound {t : ℕ} {G : Finset (Finset (Fin 6))}
    (hG : ∀ A ∈ G, A.card = 2) (ht : PackingBound 3 G t) :
    ∃ C, Covers 3 C G ∧ C.card ≤ 3 * t := by
  obtain ⟨hd, hu, hp⟩ := oneFactor6_facts
  have hg := permutation_averaging hG ht hu hp
  rw [hd, show Nat.choose 6 2 = 15 by decide] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 3) (by decide) (by decide) hG ht
  exact ⟨C, hC, by omega⟩

theorem codim4_cover_bound {r t : ℕ} (hr : 3 ≤ r) {G : Finset (Finset (Fin (r + 4)))}
    (hG : ∀ A ∈ G, A.card = 3) (ht : PackingBound 4 G t) :
    ∃ C, Covers 4 C G ∧ C.card ≤ r * t := by
  rcases show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega with rfl | rfl | hr5
  · obtain ⟨hd, hu, hp⟩ := fano7_facts
    have hg := permutation_averaging hG ht hu hp
    rw [hd, show Nat.choose 7 3 = 35 by decide] at hg
    obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 4) (by decide) (by decide) hG ht
    exact ⟨C, hC, by omega⟩
  · obtain ⟨hd, hu, hp⟩ := affine8_facts
    have hg := permutation_averaging hG ht hu hp
    rw [hd, show Nat.choose 8 3 = 56 by decide] at hg
    obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 4) (by decide) (by decide) hG ht
    exact ⟨C, hC, by omega⟩
  · exact cone_cover_bound (k := 4) (by omega) (by omega) hG ht

/-! ## 5. Low-Codimension Boundary Cases (`n ≤ r`, `k = 1`, `k = 2`) -/

theorem erdos_719_le_r (r n : ℕ) (hn : n ≤ r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  have hfree : ¬ H.ContainsCompleteHypergraph r (r + 1) := by
    rintro ⟨S, hScard, _⟩
    have hle : S.card ≤ n := by simpa using card_le_univ S
    omega
  exact ⟨H, Erdos719.isCompleteHypergraphDecomposition_self hH,
    card_le_cliqueExtremalNumber hH hfree⟩

theorem erdos_719_codim_one (r : ℕ) (hr : 1 ≤ r)
    (H : Finset (Finset (Fin (r + 1)))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin (r + 1))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + 1) r (r + 1) := by
  by_cases hcomp : H.ContainsCompleteHypergraph r (r + 1)
  · obtain ⟨S, hScard, hSsub⟩ := hcomp
    have hSuniv : S = univ := eq_univ_of_card S (by simpa using hScard)
    subst hSuniv
    have hHfull : H = (univ : Finset (Fin (r + 1))).powersetCard r := by
      refine Subset.antisymm ?_ hSsub
      intro e he
      exact mem_powersetCard.mpr ⟨subset_univ e, hH e he⟩
    refine ⟨{univ}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro T hT
      rw [mem_singleton.mp hT]
      exact Or.inr (by simp)
    · rw [hHfull, singleton_biUnion]
    · intro T₁ hT₁ T₂ hT₂ hne
      exact False.elim (hne ((mem_singleton.mp hT₁).trans (mem_singleton.mp hT₂).symm))
    · let e0 : Finset (Fin (r + 1)) := univ.erase ⟨0, by omega⟩
      have he0card : e0.card = r := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      let H' : Finset (Finset (Fin (r + 1))) := {e0}
      have hH'unif : H'.IsUniform r := by
        intro e he
        rw [mem_singleton.mp he]
        exact he0card
      have hH'free : ¬ H'.ContainsCompleteHypergraph r (r + 1) := by
        rintro ⟨T, hTcard, hTsub⟩
        have hTuniv : T = univ := eq_univ_of_card T (by simpa using hTcard)
        subst hTuniv
        have hle := card_le_card hTsub
        rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_succ_self_right,
          card_singleton] at hle
        omega
      have hle := card_le_cliqueExtremalNumber hH'unif hH'free
      simpa [H'] using hle
  · exact ⟨H, Erdos719.isCompleteHypergraphDecomposition_self hH,
      card_le_cliqueExtremalNumber hH hcomp⟩

theorem erdos_719_codim_two (r : ℕ) (hr : 2 ≤ r)
    (H : Finset (Finset (Fin (r + 2)))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin (r + 2))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + 2) r (r + 1) := by
  refine exists_decomp_of_cover_bound (k := 2) (by omega) hH fun t ht ↦ ?_
  have hG := uncovered_isUniform (r := r) (k := 2) H
  by_cases hempty : (uncovered r 2 H) = ∅
  · refine ⟨∅, ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp [hempty] at h⟩, by simp⟩
  · have hGpos : (uncovered r 2 H).Nonempty := ne_empty_iff_nonempty.mp hempty
    obtain ⟨A0, hA0⟩ := hGpos
    have ht1 : 1 ≤ t := by
      have hpack : Packing 2 ({A0} : Finset (Finset (Fin (r + 2)))) := by
        intro A hA B hB hne
        exact False.elim (hne ((mem_singleton.mp hA).trans (mem_singleton.mp hB).symm))
      have hsub : ({A0} : Finset (Finset (Fin (r + 2)))) ⊆ uncovered r 2 H :=
        singleton_subset_iff.mpr hA0
      simpa using ht _ hsub hpack
    have hcard_le : (uncovered r 2 H).card ≤ r + 2 := by
      have hsub : uncovered r 2 H ⊆ (univ : Finset (Fin (r + 2))).powersetCard 1 :=
        filter_subset _ _
      have h := card_le_card hsub
      rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_one_right] at h
      exact h
    obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 2) (by omega) (by omega) hG ht
    have hle : C.card ≤ r * t := by
      rcases show t = 1 ∨ 2 ≤ t by omega with rfl | ht2
      · omega
      · nlinarith
    exact ⟨C, hC, hle⟩

end Erdos719Prep
