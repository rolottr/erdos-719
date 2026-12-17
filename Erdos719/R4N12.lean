module

public import Erdos719.Definitions

/-!
# Erdős Problem #719 at `(r, n) = (4, 12)`

`Erdos719.erdos_719_r4_n12` proves the statement of Erdős #719 at `r = 4`, `n = 12`, with no
hypothesis besides `4`-uniformity. The file imports only `Erdos719.Definitions` and contains its
own copies, specialised to this case, of the complement duality, the packing-to-decomposition
bridges, permutation averaging, the triple-excess bound and an explicit packing on `Fin 12`
(the general versions are in `Erdos719/Lemmas.lean`, `Erdos719/ExtendedCone.lean`,
`Erdos719/QuadFinite.lean` and `Erdos719/ExcessR3.lean`). Finite checks use `decide +kernel`
(kernel evaluation, no extra axiom).
-/
@[expose] public section

namespace Erdos719.R4N12
open Finset
/-! ## 1. Complement Duality on `Fin n` -/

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

def Packing {n : ℕ} (k : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card + 2 < k

def PackingBound {n : ℕ} (k : ℕ) (G : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  ∀ P ⊆ G, Packing k P → P.card ≤ t

def Covers {n : ℕ} (k : ℕ) (C G : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ C, Q.card = k) ∧ ∀ A ∈ G, ∃ Q ∈ C, A ⊆ Q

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
theorem packing_compl {n w : ℕ} (hwn : w ≤ n) {D : Finset (Finset (Fin n))}
    (hDu : ∀ A ∈ D, A.card = w) (hDp : Packing (w + 1) D) :
    (D.image complSet).card = D.card ∧
    (∀ A ∈ D.image complSet, A.card = n - w) ∧
    Packing (n - w + 1) (D.image complSet) := by
  refine ⟨card_image_of_injective D (complSet_injective n), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hAD, rfl⟩ := mem_image.mp hB
    rw [complSet_card, hDu A hAD]
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    have hAne : A₁ ≠ A₂ := fun h ↦ hne (congrArg complSet h)
    have hp := hDp A₁ hA₁ A₂ hA₂ hAne
    have hid := card_inter_add_complSet A₁ A₂
    rw [complSet_card, complSet_card, hDu A₁ hA₁, hDu A₂ hA₂] at hid
    omega

def pop4 (n : ℕ) : ℕ :=
  (155746543670344 >>> (n*3)) &&& 7

def pop12 (m : ℕ) : ℕ :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15)

def maskFin (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun x ↦ m.testBit x.val = true

lemma pop4_eq_card (x : ℕ) (hx : x < 16) :
    pop4 x = ((range 4).filter fun i ↦ x.testBit i = true).card := by
  interval_cases x <;> decide

lemma pop12_eq_card {n : ℕ} (hn : n ≤ 12) {m : ℕ} (hm : m < 1 <<< n) :
    pop12 m = (maskFin n m).card := by
  have hchunk (k : ℕ) :
      pop4 ((m >>> k) &&& 15) = ((range 4).filter fun i ↦ m.testBit (k + i) = true).card := by
    have hlt : (m >>> k) &&& 15 < 16 := by
      have := Nat.and_le_right (n := m >>> k) (m := 15); omega
    rw [pop4_eq_card _ hlt]
    refine congrArg card ?_
    ext i; simp only [mem_filter, mem_range, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hi, hmb, _⟩; exact ⟨hi, hmb⟩
    · rintro ⟨hi, hmb⟩
      have h15 : (15 : ℕ).testBit i = true := by interval_cases i <;> decide
      exact ⟨hi, hmb, h15⟩
  have hbi (k len : ℕ) :
      ((range len).filter fun i ↦ m.testBit (k + i) = true).card =
        ((Ico k (k + len)).filter fun j ↦ m.testBit j = true).card := by
    refine card_bij (fun i _ ↦ k + i) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro i hi
      obtain ⟨hir, hmb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hir; omega⟩, hmb⟩
    · intro j hj
      obtain ⟨hjr, hmb⟩ := mem_filter.mp hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hjr
      exact ⟨j - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.add_sub_cancel' h1]⟩,
        Nat.add_sub_cancel' h1⟩
  have hhi (j : ℕ) (hj : n ≤ j) : m.testBit j = false := by
    have hpow : m < 2 ^ j := by
      have h1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h2 : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      omega
    exact Nat.testBit_lt_two_pow hpow
  have h12 : ((range 12).filter fun j ↦ m.testBit j = true).card = (maskFin n m).card := by
    have hfilt : (range 12).filter (fun j ↦ m.testBit j = true) =
        (range n).filter (fun j ↦ m.testBit j = true) := by
      ext j; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨_, hmb⟩
        refine ⟨?_, hmb⟩
        by_contra hge
        have := hhi j (by omega)
        rw [this] at hmb; contradiction
      · rintro ⟨hjn, hmb⟩; exact ⟨by omega, hmb⟩
    rw [hfilt]
    refine card_bij (fun j hj ↦ ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro x hx; exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩, rfl⟩
  have hunion :
      (range 12).filter (fun j ↦ m.testBit j = true) =
        ((Ico 0 4).filter fun j ↦ m.testBit j = true) ∪
        (((Ico 4 8).filter fun j ↦ m.testBit j = true) ∪
         ((Ico 8 12).filter fun j ↦ m.testBit j = true)) := by
    ext j; simp only [mem_union, mem_filter, mem_range, mem_Ico]
    by_cases hmb : m.testBit j = true
    · simp only [hmb, and_true]; omega
    · simp [hmb]
  have hchunk0 : pop4 (m &&& 15) = ((range 4).filter fun i ↦ m.testBit (0 + i) = true).card := by
    simpa using hchunk 0
  unfold pop12
  rw [hchunk0, hchunk 4, hchunk 8, hbi 0 4, hbi 4 4, hbi 8 4, ← h12, hunion]
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · simp [Nat.add_assoc]
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_union, mem_filter, mem_Ico] at h1 h2; omega

def checkMaskList12 (n w : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m ↦ decide (m < 1 <<< n) && (pop12 m == w)) &&
  (List.range ms.length).all fun i ↦
    (List.range (ms.length - i - 1)).all fun d ↦
      decide (pop12 (ms[i]! &&& ms[i + 1 + d]!) + 2 ≤ w)

theorem packing_of_checkMaskList12 {n w : ℕ} (hn : n ≤ 12) (_hw : 1 ≤ w) (ms : List ℕ)
    (hchk : checkMaskList12 n w ms = true) :
    ∃ D : Finset (Finset (Fin n)),
      D.card = ms.length ∧ (∀ A ∈ D, A.card = w) ∧ Packing (w + 1) D := by
  simp only [checkMaskList12, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨hmeta, hpair⟩ := hchk
  let f : Fin ms.length → Finset (Fin n) := fun i ↦ maskFin n ms[i.val]
  have hlt (i : Fin ms.length) : ms[i.val] < 1 <<< n :=
    (hmeta ms[i.val] (List.getElem_mem i.isLt)).1
  have hpop (i : Fin ms.length) : pop12 ms[i.val] = w :=
    (hmeta ms[i.val] (List.getElem_mem i.isLt)).2
  have hfcard (i : Fin ms.length) : (f i).card = w := by
    dsimp only [f]; rw [← pop12_eq_card hn (hlt i), hpop i]
  have hfinter_lt {i j : Fin ms.length} (hij : i.val < j.val) :
      (f i ∩ f j).card + 2 < w + 1 := by
    have hd : j.val - i.val - 1 < ms.length - i.val - 1 := by omega
    have hp := hpair i.val i.isLt (j.val - i.val - 1) hd
    have hidx : i.val + 1 + (j.val - i.val - 1) = j.val := by omega
    rw [hidx] at hp
    have hle : pop12 (ms[i.val] &&& ms[j.val]) + 2 ≤ w := by
      simpa [List.getElem!_eq_getElem?_getD, i.isLt, j.isLt] using hp
    have hand_lt : ms[i.val] &&& ms[j.val] < 1 <<< n :=
      lt_of_le_of_lt (Nat.and_le_left (n := ms[i.val]) (m := ms[j.val])) (hlt i)
    have hinter_eq : f i ∩ f j = maskFin n (ms[i.val] &&& ms[j.val]) := by
      ext x; simp [f, maskFin, Nat.testBit_and, Bool.and_eq_true]
    rw [hinter_eq, ← pop12_eq_card hn hand_lt]
    omega
  have hfinter {i j : Fin ms.length} (hne : i ≠ j) : (f i ∩ f j).card + 2 < w + 1 := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt' | hgt'
    · exact hfinter_lt hlt'
    · rw [inter_comm]; exact hfinter_lt hgt'
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have h := hfinter hne
    rw [heq, inter_self, hfcard j] at h
    omega
  refine ⟨(univ : Finset (Fin ms.length)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  · intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hfcard i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun h ↦ hne (congrArg f h))

def code80Masks : List ℕ :=
  [87, 107, 155, 61, 182, 206, 241, 271, 405, 348, 370, 440, 484, 551, 817, 602, 620, 2705,
   681, 738, 790, 810, 709, 899, 908, 976, 1054, 1075, 1101, 1126, 1144, 1194, 1219, 1236,
   1305, 1377, 3460, 1426, 1480, 1547, 1617, 1670, 1688, 1952, 2094, 2137, 2204, 2258, 2280,
   2698, 2573, 3209, 2149, 2183, 2497, 3093, 3331, 2345, 2627, 1858, 3146, 2374, 3408, 2616,
   2466, 3248, 3848, 1588, 1797, 1324, 3617, 2912, 2644, 3776, 2724, 2356, 1189, 841, 2330,
   3602]

private theorem code80_ok : checkMaskList12 12 5 code80Masks = true := by decide +kernel
theorem packing_80_fin12 :
    ∃ D : Finset (Finset (Fin 12)), D.card = 80 ∧ (∀ A ∈ D, A.card = 5) ∧ Packing 6 D := by
  simpa [code80Masks] using packing_of_checkMaskList12 (n := 12) (w := 5) (by omega) (by omega) code80Masks code80_ok
private lemma five_set_local_bound (j : ℕ) (hj : j ≤ 5) :
    5 + 2 * j.choose 2 ≤ 5 * (if j = 0 then 1 else 0) + 5 * j := by
  interval_cases j <;> decide

private lemma linear_le_choose_two_add_one (d : ℕ) : d ≤ d.choose 2 + 1 := by
  rcases d with _ | _ | m
  · simp
  · simp
  · have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      have := Nat.mul_div_cancel' hdiv
      simpa [Nat.add_sub_cancel] using this
    nlinarith

theorem quadratic_excess_r4 {n : ℕ} (_hn : 5 ≤ n) {H : Finset (Finset (Fin n))} :
    let E_miss : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 4 \ H
    let Q_cliques : Finset (Finset (Fin n)) :=
      ((univ : Finset (Fin n)).powersetCard 5).filter fun Q ↦ Q.powersetCard 4 ⊆ H
    5 * Nat.choose n 5 + 8 * E_miss.card ≤
      5 * Q_cliques.card + 5 * (n - 4) * E_miss.card + 2 * Nat.choose n 3 := by
  intro E_miss Q_cliques
  let L2 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 3
  let L4 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 5
  have hE3 : ∀ e ∈ E_miss, e.card = 4 := fun e he ↦
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  let missIn (Q : Finset (Fin n)) : Finset (Finset (Fin n)) := Q.powersetCard 4 ∩ E_miss
  let degP (p : Finset (Fin n)) : Finset (Finset (Fin n)) := E_miss.filter fun e ↦ p ⊆ e
  -- 1. `Q ∈ Q_cliques ↔ (missIn Q).card = 0` for `Q ∈ L4`.
  have hzero_iff (Q : Finset (Fin n)) (hQ : Q ∈ L4) :
      (missIn Q).card = 0 ↔ Q ∈ Q_cliques := by
    rw [card_eq_zero]
    dsimp only [L4] at hQ
    simp only [missIn, Q_cliques, mem_filter, hQ, true_and, eq_empty_iff_forall_notMem, mem_inter,
      mem_sdiff, E_miss]
    constructor
    · intro h e heQ
      have he3 : e ∈ (univ : Finset (Fin n)).powersetCard 4 :=
        mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp heQ).2⟩
      by_contra henH
      exact h e ⟨heQ, he3, henH⟩
    · intro hsub e ⟨heQ, _, henH⟩
      exact henH (hsub heQ)
  -- 2. For every `Q ∈ L4`, `(missIn Q).card ≤ 5`.
  have hj_le4 (Q : Finset (Fin n)) (hQ : Q ∈ L4) : (missIn Q).card ≤ 5 := by
    calc (missIn Q).card ≤ (Q.powersetCard 4).card := card_le_card inter_subset_left
      _ = Q.card.choose 4 := card_powersetCard 4 Q
      _ = 5 := by rw [(mem_powersetCard.mp hQ).2]; rfl
  -- 3. Sum of `(missIn Q).card` over `Q ∈ L4` equals `(n - 4) * E_miss.card`.
  have hsum_j : ∑ Q ∈ L4, (missIn Q).card = (n - 4) * E_miss.card := by
    have h1 : ∑ Q ∈ L4, (missIn Q).card =
        ∑ e ∈ E_miss, (L4.filter fun Q ↦ e ⊆ Q).card := by
      have hrewrite : ∀ Q ∈ L4, (missIn Q).card = ∑ e ∈ E_miss, if e ⊆ Q then 1 else 0 := by
        intro Q _
        rw [← card_filter]
        refine congrArg card ?_
        ext e; simp only [missIn, mem_inter, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨heQ, _⟩, heE⟩; exact ⟨heE, heQ⟩
        · rintro ⟨heE, heQ⟩; exact ⟨⟨heQ, hE3 e heE⟩, heE⟩
      rw [sum_congr rfl hrewrite, sum_comm]
      exact sum_congr rfl fun e _ ↦ (card_filter _ _).symm
    have hfiber (e : Finset (Fin n)) (he : e ∈ E_miss) :
        (L4.filter fun Q ↦ e ⊆ Q).card = n - 4 := by
      have he3 : e.card = 4 := hE3 e he
      have hbij : (complSet e).card = (L4.filter fun Q ↦ e ⊆ Q).card := by
        refine card_bij (fun v _ ↦ insert v e) ?_ ?_ ?_
        · intro v hv
          have hvn : v ∉ e := mem_complSet.mp hv
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert v e⟩
          rw [card_insert_of_notMem hvn, he3]
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1n : v₁ ∉ e := mem_complSet.mp hv₁
          have hmem : v₁ ∈ insert v₂ e := heq ▸ mem_insert_self v₁ e
          rcases mem_insert.mp hmem with h | h
          · exact h
          · exact False.elim (h1n h)
        · intro Q hQ
          have hQ4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          have heQ : e ⊆ Q := (mem_filter.mp hQ).2
          have hQe : (Q \ e).card = 1 := by rw [card_sdiff_of_subset heQ, hQ4, he3]
          obtain ⟨v, hv⟩ := card_eq_one.mp hQe
          have hvQ : v ∈ Q := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
          have hvn : v ∉ e := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
          refine ⟨v, mem_complSet.mpr hvn, ?_⟩
          calc insert v e = {v} ∪ e := (singleton_union v e).symm
            _ = (Q \ e) ∪ e := by rw [hv]
            _ = Q := sdiff_union_of_subset heQ
      rw [← hbij, complSet_card, he3]
    rw [h1, sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  -- 4. Sum of `(degP p).card` over `p ∈ L2` equals `4 * E_miss.card`.
  have hsum_d : ∑ p ∈ L2, (degP p).card = 4 * E_miss.card := by
    have h1 : ∑ p ∈ L2, (degP p).card = ∑ e ∈ E_miss, (L2.filter fun p ↦ p ⊆ e).card := by
      simp only [degP, card_filter]
      rw [sum_comm]
    have hfiber (e : Finset (Fin n)) (he : e ∈ E_miss) :
        (L2.filter fun p ↦ p ⊆ e).card = 4 := by
      have heq : L2.filter (fun p ↦ p ⊆ e) = e.powersetCard 3 := by
        ext p; simp only [L2, mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
      rw [heq, card_powersetCard, hE3 e he]; rfl
    rw [h1, sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  -- 5. Exact pair-overlap bijection: `∑ Q ∈ L4, (missIn Q).card.choose 2 = ∑ p ∈ L2, (degP p).card.choose 2`.
  have hpair_eq : ∑ Q ∈ L4, (missIn Q).card.choose 2 = ∑ p ∈ L2, (degP p).card.choose 2 := by
    -- Both sides equal the cardinality of `Pairs := (E_miss.powersetCard 2).filter (fun S ↦ (S.biUnion id).card = 5)`

    let Pairs : Finset (Finset (Finset (Fin n))) :=
      (E_miss.powersetCard 2).filter fun S ↦ (S.biUnion id).card = 5
    have hLHS : ∑ Q ∈ L4, (missIn Q).card.choose 2 = Pairs.card := by
      have hcard_p (Q : Finset (Fin n)) :
          (missIn Q).card.choose 2 = ((missIn Q).powersetCard 2).card := (card_powersetCard 2 _).symm
      rw [sum_congr rfl fun Q _ ↦ hcard_p Q, ← card_biUnion]
      · refine congrArg card ?_
        ext S; simp only [Pairs, mem_biUnion, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨Q, hQL4, hSsub, hS2⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1m : e₁ ∈ missIn Q := hSsub (mem_insert_self _ _)
          have he2m : e₂ ∈ missIn Q := hSsub (mem_insert_of_mem (mem_singleton_self _))
          have he1Q : e₁ ⊆ Q := (mem_powersetCard.mp (mem_inter.mp he1m).1).1
          have he2Q : e₂ ⊆ Q := (mem_powersetCard.mp (mem_inter.mp he2m).1).1
          have he1E : e₁ ∈ E_miss := (mem_inter.mp he1m).2
          have he2E : e₂ ∈ E_miss := (mem_inter.mp he2m).2
          have hUsub : e₁ ∪ e₂ ⊆ Q := union_subset he1Q he2Q
          have hUcard : (e₁ ∪ e₂).card = 5 := by
            have hQ4 := (mem_powersetCard.mp hQL4).2
            have hle := card_le_card hUsub
            have hlt : 4 < (e₁ ∪ e₂).card := by
              by_contra hle3
              have h1eq : e₁ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_left (by rw [hE3 e₁ he1E]; omega)
              have h2eq : e₂ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_right (by rw [hE3 e₂ he2E]; omega)
              exact he12 (h1eq.trans h2eq.symm)
            omega
          refine ⟨⟨?_, card_pair he12⟩, ?_⟩
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by
              ext x; simp
            rwa [hbi]
        · rintro ⟨⟨hSE, hS2⟩, hU4⟩
          refine ⟨S.biUnion id, mem_powersetCard.mpr ⟨subset_univ _, hU4⟩, ?_, hS2⟩
          intro e heS
          refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_, hE3 e (hSE heS)⟩, hSE heS⟩
          intro x hx; exact mem_biUnion.mpr ⟨e, heS, hx⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨hS1sub, hS12⟩ := mem_powersetCard.mp hS1
        obtain ⟨hS2sub, _⟩ := mem_powersetCard.mp hS2
        obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS12
        have he1Q1 : e₁ ⊆ Q₁ := (mem_powersetCard.mp (mem_inter.mp (hS1sub (by simp))).1).1
        have he2Q1 : e₂ ⊆ Q₁ := (mem_powersetCard.mp (mem_inter.mp (hS1sub (by simp))).1).1
        have he1Q2 : e₁ ⊆ Q₂ := (mem_powersetCard.mp (mem_inter.mp (hS2sub (by simp))).1).1
        have he2Q2 : e₂ ⊆ Q₂ := (mem_powersetCard.mp (mem_inter.mp (hS2sub (by simp))).1).1
        have he1E : e₁ ∈ E_miss := (mem_inter.mp (hS1sub (by simp))).2
        have he2E : e₂ ∈ E_miss := (mem_inter.mp (hS1sub (by simp))).2
        have hUgt3 : 4 < (e₁ ∪ e₂).card := by
          by_contra hle3
          have h1eq : e₁ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_left (by rw [hE3 e₁ he1E]; omega)
          have h2eq : e₂ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_right (by rw [hE3 e₂ he2E]; omega)
          exact he12 (h1eq.trans h2eq.symm)
        have hQ1eq : e₁ ∪ e₂ = Q₁ := eq_of_subset_of_card_le (union_subset he1Q1 he2Q1)
          (by rw [(mem_powersetCard.mp hQ₁).2]; omega)
        have hQ2eq : e₁ ∪ e₂ = Q₂ := eq_of_subset_of_card_le (union_subset he1Q2 he2Q2)
          (by rw [(mem_powersetCard.mp hQ₂).2]; omega)
        exact hne (hQ1eq.symm.trans hQ2eq)
    have hRHS : ∑ p ∈ L2, (degP p).card.choose 2 = Pairs.card := by
      have hcard_p (p : Finset (Fin n)) :
          (degP p).card.choose 2 = ((degP p).powersetCard 2).card := (card_powersetCard 2 _).symm
      rw [sum_congr rfl fun p _ ↦ hcard_p p, ← card_biUnion]
      · refine congrArg card ?_
        ext S; simp only [Pairs, mem_biUnion, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨p, hpL2, hSsub, hS2⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1E : e₁ ∈ E_miss := (mem_filter.mp (hSsub (by simp))).1
          have he2E : e₂ ∈ E_miss := (mem_filter.mp (hSsub (by simp))).1
          have hp1 : p ⊆ e₁ := (mem_filter.mp (hSsub (by simp))).2
          have hp2 : p ⊆ e₂ := (mem_filter.mp (hSsub (by simp))).2
          have hp_le : 3 ≤ (e₁ ∩ e₂).card := by
            rw [← (mem_powersetCard.mp hpL2).2]; exact card_le_card (subset_inter hp1 hp2)
          have hlt3 : (e₁ ∩ e₂).card < 4 := by
            by_contra hge3
            have h1eq : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left (by rw [hE3 e₁ he1E]; omega)
            have h2eq : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right (by rw [hE3 e₂ he2E]; omega)
            exact he12 (h1eq.symm.trans h2eq)
          have hu := card_union_add_card_inter e₁ e₂
          rw [hE3 e₁ he1E, hE3 e₂ he2E] at hu
          refine ⟨⟨?_, card_pair he12⟩, ?_⟩
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by ext x; simp
            rw [hbi]; omega
        · rintro ⟨⟨hSE, hS2⟩, hU4⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1E : e₁ ∈ E_miss := hSE (by simp)
          have he2E : e₂ ∈ E_miss := hSE (by simp)
          have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by ext x; simp
          rw [hbi] at hU4
          have hu := card_union_add_card_inter e₁ e₂
          rw [hE3 e₁ he1E, hE3 e₂ he2E, hU4] at hu
          refine ⟨e₁ ∩ e₂, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, ?_, card_pair he12⟩
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨he1E, inter_subset_left⟩
          · exact mem_filter.mpr ⟨he2E, inter_subset_right⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨hS1sub, hS12⟩ := mem_powersetCard.mp hS1
        obtain ⟨hS2sub, _⟩ := mem_powersetCard.mp hS2
        obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS12
        have he1E : e₁ ∈ E_miss := (mem_filter.mp (hS1sub (by simp))).1
        have he2E : e₂ ∈ E_miss := (mem_filter.mp (hS1sub (by simp))).1
        have hp1 : p₁ ⊆ e₁ ∩ e₂ := subset_inter (mem_filter.mp (hS1sub (by simp))).2 (mem_filter.mp (hS1sub (by simp))).2
        have hp2 : p₂ ⊆ e₁ ∩ e₂ := subset_inter (mem_filter.mp (hS2sub (by simp))).2 (mem_filter.mp (hS2sub (by simp))).2
        have hlt3 : (e₁ ∩ e₂).card < 4 := by
          by_contra hge3
          have h1eq : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left (by rw [hE3 e₁ he1E]; omega)
          have h2eq : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right (by rw [hE3 e₂ he2E]; omega)
          exact he12 (h1eq.symm.trans h2eq)
        have h1eq : p₁ = e₁ ∩ e₂ := eq_of_subset_of_card_le hp1 (by rw [(mem_powersetCard.mp hp₁).2]; omega)
        have h2eq : p₂ = e₁ ∩ e₂ := eq_of_subset_of_card_le hp2 (by rw [(mem_powersetCard.mp hp₂).2]; omega)
        exact hne (h1eq.trans h2eq.symm)
    rw [hLHS, hRHS]
  -- 6. Combine the L4 local bound with the L2 convexity bound!
  have hL4_sum :
      5 * Nat.choose n 5 + 2 * ∑ Q ∈ L4, (missIn Q).card.choose 2 ≤
        5 * Q_cliques.card + 5 * (n - 4) * E_miss.card := by
    have hstep :
        ∑ Q ∈ L4, (5 + 2 * (missIn Q).card.choose 2) ≤
          ∑ Q ∈ L4, (5 * (if (missIn Q).card = 0 then 1 else 0) + 5 * (missIn Q).card) :=
      sum_le_sum fun Q hQ ↦ five_set_local_bound (missIn Q).card (hj_le4 Q hQ)
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      show L4.card = Nat.choose n 5 by simp [L4, card_powersetCard], mul_comm (Nat.choose n 5) 5, ← mul_sum,
      ← mul_sum, ← mul_sum, hsum_j, ← Nat.mul_assoc] at hstep
    have hcl : (∑ Q ∈ L4, if (missIn Q).card = 0 then 1 else 0) = Q_cliques.card := by
      have hcongr : (∑ Q ∈ L4, if (missIn Q).card = 0 then 1 else 0) =
          ∑ Q ∈ L4, if Q ∈ Q_cliques then 1 else 0 :=
        sum_congr rfl fun Q hQ ↦ by simp [hzero_iff Q hQ]
      rw [hcongr, ← card_filter]
      refine congrArg card ?_
      ext Q; simp only [mem_filter, Q_cliques]; tauto
    rwa [hcl] at hstep
  have hL2_sum : 4 * E_miss.card ≤ ∑ p ∈ L2, (degP p).card.choose 2 + Nat.choose n 3 := by
    have hstep : ∑ p ∈ L2, (degP p).card ≤ ∑ p ∈ L2, ((degP p).card.choose 2 + 1) :=
      sum_le_sum fun p _ ↦ linear_le_choose_two_add_one (degP p).card
    rw [hsum_d, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      show L2.card = Nat.choose n 3 by simp [L2, card_powersetCard]] at hstep
    exact hstep
  rw [hpair_eq] at hL4_sum
  omega
lemma card_uncovered_eq_cliques {k : ℕ} (hk : 1 ≤ k)
    (H : Finset (Finset (Fin (4 + k)))) :
    (uncovered 4 k H).card =
      (((univ : Finset (Fin (4 + k))).powersetCard 5).filter fun Q ↦ Q.powersetCard 4 ⊆ H).card := by
  refine card_bij (fun T _ ↦ complSet T) ?_ (fun _ _ _ _ h ↦ complSet_injective (4 + k) h) ?_
  · intro T hT
    obtain ⟨hTc, hTfree⟩ := mem_uncovered_iff.mp hT
    have hQ4 : (complSet T).card = 5 := by rw [complSet_card, hTc]; omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hQ4⟩, ?_⟩
    rw [powersetCard_subset_iff_missingCompl_avoids (by omega) hQ4, complSet_complSet]
    exact hTfree
  · intro Q hQ
    obtain ⟨hQ4', hQsub⟩ := mem_filter.mp hQ
    have hQ4 : Q.card = 5 := (mem_powersetCard.mp hQ4').2
    refine ⟨complSet Q, mem_uncovered_iff.mpr ⟨?_, ?_⟩, complSet_complSet Q⟩
    · rw [complSet_card, hQ4]; omega
    · rwa [powersetCard_subset_iff_missingCompl_avoids (by omega) hQ4] at hQsub
theorem erdos_719_of_ex_lower_and_slack {r k c : ℕ} (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    (hex : Nat.choose (r + k) r - c ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1))
    {P : Finset (Finset (Fin (r + k)))} (hPG : P ⊆ uncovered r k H) (hPpack : Packing k P)
    (hslack : c ≤ ((univ : Finset (Fin (r + k))).powersetCard r \ H).card + r * P.card) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) := by
  obtain ⟨D, hD, hDcard⟩ := decomposition_of_packing hk hH hPG hPpack
  have hHsub : H ⊆ (univ : Finset (Fin (r + k))).powersetCard r := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ e, hH e he⟩
  have hsplit := card_sdiff_add_card_eq_card hHsub
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsplit
  refine ⟨D, hD, ?_⟩
  omega
def finsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  S.fold (· ||| ·) 0 fun x ↦ 1 <<< x.val

private lemma testBit_finsetMask {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (finsetMask S).testBit j = true ↔ ∃ h : j < n, ⟨j, h⟩ ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [finsetMask]
  | @insert a S ha ih =>
    unfold finsetMask at ih ⊢
    rw [fold_insert ha, Nat.testBit_or, Bool.or_eq_true, ih]
    have h1 : (1 <<< a.val).testBit j = true ↔ a.val = j := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      simp [eq_comm]
    rw [h1]
    constructor
    · rintro (rfl | ⟨hj, hjS⟩)
      · exact ⟨a.isLt, mem_insert_self a S⟩
      · exact ⟨hj, mem_insert_of_mem hjS⟩
    · rintro ⟨hj, hmem⟩
      rcases mem_insert.mp hmem with h | h
      · left; exact (congrArg Fin.val h).symm
      · right; exact ⟨hj, h⟩

lemma finsetMask_lt {n : ℕ} (S : Finset (Fin n)) : finsetMask S < 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction S using Finset.induction_on with
  | empty => simp [finsetMask]
  | @insert a S ha ih =>
    unfold finsetMask at ih ⊢
    rw [fold_insert ha]
    have h1 : 1 <<< a.val < 2 ^ n := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) a.isLt
    exact Nat.or_lt_two_pow h1 ih

lemma maskFin_finsetMask {n : ℕ} (S : Finset (Fin n)) : maskFin n (finsetMask S) = S := by
  ext x
  simp only [maskFin, mem_filter, mem_univ, true_and, testBit_finsetMask]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.isLt, hx⟩⟩

def testCover (L : List ℕ) (i : ℕ) : Bool :=
  (List.range 64).all fun j ↦
    let m := i * 64 + j
    pop12 m != 5 || L.any (fun e ↦ decide (e < 4096) && pop12 e == 4 && (e &&& m) == e)

def blocks : List ℕ :=
    [1800, 720, 556, 263, 688, 2448, 142, 1808, 1169, 150, 3084, 2241, 900, 2098, 2070, 2148,
  3120, 1097, 1409, 156, 1045, 2090, 1059, 1632, 464, 2085, 1192, 2569, 2696, 3332, 1554, 1572,
  792, 1136, 2145, 1164, 2122, 3208, 547, 269, 1304, 533, 291, 1601, 1298, 1546, 649, 106, 54,
  674, 712, 585, 582, 401, 1068, 2577, 538, 92, 2181, 83, 2384, 1440, 1560, 624, 57, 2313, 2321,
  1094, 323, 282, 2117, 1313, 2817, 139, 197, 178, 2212, 1348, 216, 836, 308, 3112, 354, 3106,
  2073, 643, 1050, 3712, 3075, 960, 2244, 2434, 801, 2194, 326, 456, 2848, 2632, 165, 1172, 1290,
  15, 360, 1794, 3392, 337, 1541, 2316, 2580, 294, 3152, 786, 2104, 2626, 2209, 101, 1158, 225,
  424, 1218, 1569, 228, 1604, 2566, 778, 2272]

private theorem blocks_ok : (List.range 64).all (testCover blocks) = true := by decide +kernel

theorem ex12 : 369 ≤ Hypergraph.cliqueExtremalNumber 12 4 5 := by
  let M := (blocks.map (maskFin 12)).toFinset
  let H := (univ : Finset (Fin 12)).powersetCard 4 \ M
  have hu : H.IsUniform 4 := fun _ h ↦ (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  have hf : ¬ H.ContainsCompleteHypergraph 4 5 := by
    rintro ⟨Q,hQ,hsub⟩
    let m := finsetMask Q
    have hm : m < 4096 := finsetMask_lt Q
    have hp : pop12 m = 5 := by
      rw [pop12_eq_card (n := 12) (by decide) hm, maskFin_finsetMask, hQ]
    have h := blocks_ok
    simp only [testCover, List.all_eq_true, List.mem_range] at h
    specialize h (m / 64) (by omega) (m % 64) (by omega)
    rw [show m / 64 * 64 + m % 64 = m by omega, hp] at h
    simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨e,he,⟨hlt,hpop⟩,hand⟩ := h
    have hmem : maskFin 12 e ∈ H := by
      apply hsub
      refine mem_powersetCard.mpr ⟨?_, (pop12_eq_card (n := 12) (by decide) hlt).symm.trans hpop⟩
      conv_rhs => rw [← maskFin_finsetMask Q]
      intro x hx
      have hh : (e &&& m).testBit x.val = true := by rw [hand]; exact (mem_filter.mp hx).2
      rw [Nat.testBit_and, Bool.and_eq_true] at hh
      exact mem_filter.mpr ⟨mem_univ _,hh.2⟩
    exact (mem_sdiff.mp hmem).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
  apply le_trans _ (card_le_cliqueExtremalNumber hu hf)
  have hc : M.card ≤ 126 := List.toFinset_card_le _ |>.trans (by rw [List.length_map]; exact le_rfl)
  have h := card_sdiff_add_card_inter ((univ : Finset (Fin 12)).powersetCard 4) M
  have hi : ((univ : Finset (Fin 12)).powersetCard 4 ∩ M).card ≤ M.card := card_le_card inter_subset_right
  rw [card_powersetCard, card_univ, Fintype.card_fin, show Nat.choose 12 4 = 495 by rfl] at h
  unfold H
  omega

abbrev Word := Finset (Fin 12)
abbrev Family := Finset Word
/-! A pair has x = 5. For triples x is the least intersection among pairs
occurring in any packing triple. Every packing triple has at least two contacts. -/
def tri (x i j k : ℕ) : Bool :=
  decide (4 ≤ i ∨ 4 ≤ j ∨ 4 ≤ k ∨
    (x ≤ i ∧ x ≤ j ∧ x ≤ k ∧ (3 ≤ i ∨ 3 ≤ j) ∧ (3 ≤ i ∨ 3 ≤ k) ∧ (3 ≤ j ∨ 3 ≤ k)))
def quad (i j k l m n : ℕ) : Bool :=
  decide (4 ≤ i ∨ 4 ≤ j ∨ 4 ≤ k ∨ 4 ≤ l ∨ 4 ≤ m ∨ 4 ≤ n)
def dotM (a b : ℕ) := pop12 (a &&& b)
def compatible (x a b q z : ℕ) : Bool :=
  let i := dotM q z
  let j := dotM a q
  let k := dotM a z
  let l := dotM b q
  let m := dotM b z
  let n := dotM a b
  (x != 5 || decide (3 ≤ i ∧ 3 ≤ j ∧ 3 ≤ k ∧ 3 ≤ l ∧ 3 ≤ m ∧ 3 ≤ n)) &&
  tri x i j k && tri x i l m && tri x j l n && tri x k m n && quad i j k l m n

/-- Split on membership of one proposed word. Each leaf lists a cover. -/
inductive Tree where
  | leaf (faces : List ℕ)
  | splitAt (z : ℕ) (no yes : Tree)

def Tree.sizeOK (k : ℕ) : Tree → Bool
  | .leaf L => decide (L.length ≤ k) && L.all (fun e => decide (e < 4096) && pop12 e == 4)
  | .splitAt _ t u => t.sizeOK k && u.sizeOK k

def Tree.visit (x a b c q : ℕ) : Tree → Bool
  | .leaf L => L.any (fun e => (e &&& q) == e)
  | .splitAt z t u =>
    (q == z || t.visit x a b c q) &&
    (!(compatible x a b q z && compatible x a c q z && compatible x b c q z) ||
      u.visit x a b c q)

def check (x a b c : ℕ) (t : Tree) : Bool :=
  t.sizeOK (if x = 5 then 6 else 9) &&
  (List.range 64).all fun i => (List.range 64).all fun j =>
    let q := i * 64 + j
    pop12 q != 5 || !(compatible x a b q c) || t.visit x a b c q

def tree11 : Tree :=
 .splitAt 395 (.splitAt 397 (.splitAt 107 (.splitAt 109 (.splitAt 110 (.splitAt 403 (.splitAt 405 (.splitAt 410 (.splitAt 412 (.splitAt 115 (.splitAt 117 (.splitAt 118 (.splitAt 271 (.splitAt 143 (.splitAt 279 (.splitAt 151 (.splitAt 295 (.splitAt 551 (.splitAt 1063 (.leaf [39, 71, 27, 29, 153, 281])
 (.leaf [1031, 39, 57, 29, 153, 281]))
 (.leaf [519, 39, 57, 29, 153, 281]))
 (.leaf [263, 39, 57, 29, 153, 281]))
 (.leaf [281, 153, 23, 71, 39]))
 (.leaf [153, 23, 281, 71, 39]))
 (.leaf [281, 153, 135, 23, 71, 39]))
 (.leaf [153, 15, 263, 71, 39, 281]))
 (.leaf [102, 23, 89, 57, 153, 281]))
 (.leaf [102, 85, 23, 57, 89, 153, 281]))
 (.leaf [102, 83, 53, 23, 57, 89, 153, 281]))
 (.leaf [408, 114, 85, 29, 135, 263, 71, 39]))
 (.leaf [408, 116, 83, 27, 135, 263, 71, 39]))
 (.leaf [408, 277, 29, 15, 135, 114, 101, 39, 71]))
 (.leaf [401, 282, 27, 114, 101, 135, 263, 71, 39]))
 (.leaf [102, 401, 408, 15, 89, 57, 153, 281]))
 (.leaf [108, 101, 401, 408, 15, 89, 57, 153, 281]))
 (.splitAt 403 (.leaf [404, 408, 99, 108, 15, 89, 57, 153, 281])
 (.leaf [401, 282, 27, 99, 108, 15])))
 (.splitAt 107 (.splitAt 109 (.leaf [102, 113, 408, 269, 277, 29, 135, 71, 39])
 (.leaf [108, 101, 15, 29, 408, 389]))
 (.leaf [99, 108, 15, 29, 408, 389])))
 (.splitAt 107 (.splitAt 109 (.splitAt 110 (.leaf [393, 402, 116, 83, 27, 263, 135, 71, 39])
 (.leaf [102, 393, 402, 27, 15]))
 (.leaf [101, 78, 393, 402, 15, 27]))
 (.leaf [393, 402, 99, 108, 27, 15]))

theorem checked11 : check 1 409 103 31 tree11 = true := by decide +kernel
def tree21 : Tree :=
 .splitAt 1063 (.splitAt 295 (.splitAt 551 (.splitAt 2087 (.splitAt 569 (.splitAt 1081 (.splitAt 313 (.splitAt 2105 (.splitAt 186 (.splitAt 188 (.splitAt 110 (.splitAt 118 (.splitAt 62 (.splitAt 167 (.splitAt 199 (.leaf [15, 23, 101, 89, 99, 169, 177, 57, 153])
 (.leaf [71, 225, 153, 89, 43, 165, 135, 51, 29]))
 (.leaf [135, 71, 225, 153, 43, 165, 51, 29, 89]))
 (.leaf [60, 153, 23, 71, 43, 165, 105, 113, 163]))
 (.leaf [39, 60, 116, 169, 177, 83, 89, 27, 149]))
 (.leaf [102, 60, 177, 51, 105, 139, 141, 15, 89]))
 (.leaf [57, 156, 85, 99, 54, 108, 165, 135, 15]))
 (.leaf [184, 135, 27, 163, 53, 46, 105, 71, 114]))
 (.leaf [39, 57, 54, 108, 75, 113, 29, 86]))
 (.leaf [39, 57, 54, 108, 75, 113, 29, 86]))
 (.leaf [39, 60, 108, 116, 57, 75, 83, 29]))
 (.leaf [39, 60, 108, 116, 75, 113, 85, 27, 57]))
 (.leaf [39, 60, 27, 184, 169, 141, 177, 150, 57]))
 (.leaf [39, 60, 27, 184, 169, 141, 177, 150, 57]))
 (.leaf [39, 60, 27, 184, 169, 141, 177, 150, 57]))
 (.leaf [57, 184, 54, 15, 163, 165, 149, 154, 39])

theorem checked21 : check 2 185 103 31 tree21 = true := by decide +kernel
def tree22 : Tree :=
 .splitAt 397 (.splitAt 398 (.splitAt 109 (.splitAt 110 (.splitAt 403 (.splitAt 115 (.splitAt 419 (.splitAt 451 (.splitAt 355 (.splitAt 227 (.splitAt 391 (.splitAt 107 (.splitAt 279 (.splitAt 151 (.splitAt 551 (.splitAt 1063 (.splitAt 2087 (.splitAt 59 (.leaf [39, 71, 27, 15, 267, 139])
 (.leaf [71, 39, 27, 267, 139]))
 (.leaf [2055, 39, 27, 15, 267, 139]))
 (.leaf [1031, 39, 27, 15, 267, 139]))
 (.leaf [519, 39, 27, 15, 267, 139]))
 (.leaf [267, 139, 23, 71, 39]))
 (.leaf [267, 139, 23, 71, 39]))
 (.leaf [71, 23, 75, 43, 15, 267, 139]))
 (.leaf [267, 27, 99, 263, 135, 71, 15, 39]))
 (.leaf [195, 135, 23, 99, 27, 267, 139, 15]))
 (.leaf [99, 263, 23, 43, 15, 75, 139, 267]))
 (.leaf [27, 387, 75, 99, 71, 135, 39, 263, 15]))
 (.splitAt 551 (.leaf [15, 39, 27, 99, 291, 139, 387, 71, 23])
 (.leaf [387, 23, 139, 267, 43, 15, 39])))
 (.leaf [387, 23, 99, 43, 75, 267, 139]))
 (.splitAt 551 (.leaf [39, 387, 99, 27, 135, 263, 71])
 (.leaf [71, 387, 27, 263, 135, 39])))
 (.leaf [387, 102, 267, 43, 75, 139, 15]))
 (.leaf [387, 102, 105, 27, 267, 139, 15]))
 (.leaf [394, 106, 101, 263, 135, 71, 39, 15]))
 (.leaf [394, 389, 106, 101, 23, 39, 71, 15])

theorem checked22 : check 2 395 103 31 tree22 = true := by decide +kernel
def tree31 : Tree :=
 .leaf [78, 85, 27, 99, 45, 54, 120]

theorem checked31 : check 3 121 103 31 tree31 = true := by decide +kernel
def tree32 : Tree :=
 .splitAt 151 (.splitAt 179 (.splitAt 199 (.splitAt 155 (.splitAt 203 (.leaf [99, 23, 75, 45, 46, 43, 39, 15])
 (.leaf [108, 75, 163, 39, 83, 27, 15]))
 (.leaf [108, 83, 139, 99, 15, 51, 39]))
 (.leaf [172, 71, 163, 51, 75, 139, 15]))
 (.leaf [60, 71, 139, 163, 43, 83, 23, 39]))
 (.leaf [172, 139, 71, 163, 23, 99, 43, 39])

theorem checked32 : check 3 171 103 31 tree32 = true := by decide +kernel
def tree33 : Tree :=
 .splitAt 1287 (.leaf [263, 135, 23, 71, 39, 15])
 (.leaf [1031, 263, 71, 23, 39, 15])

theorem checked33 : check 3 391 103 31 tree33 = true := by decide +kernel
def tree53 : Tree :=
 .splitAt 59 (.splitAt 61 (.splitAt 62 (.splitAt 107 (.splitAt 109 (.splitAt 110 (.splitAt 91 (.splitAt 93 (.leaf [86, 113, 71, 23, 39, 15])
 (.leaf [39, 114, 85, 78, 30, 71]))
 (.leaf [39, 83, 116, 92, 15, 71]))
 (.leaf [90, 85, 102, 39, 15]))
 (.leaf [90, 108, 85, 39, 15]))
 (.leaf [99, 23, 90, 77, 46, 15]))
 (.leaf [86, 15, 46, 99, 101, 39]))
 (.splitAt 167 (.splitAt 551 (.splitAt 1063 (.splitAt 295 (.splitAt 2087 (.leaf [99, 46, 116, 77, 53, 23])
 (.leaf [39, 71, 60, 30]))
 (.leaf [39, 71, 60, 30]))
 (.leaf [71, 39, 60, 30]))
 (.leaf [71, 60, 23, 39]))
 (.leaf [71, 60, 23, 39])))
 (.splitAt 167 (.splitAt 551 (.splitAt 1063 (.splitAt 295 (.splitAt 2087 (.leaf [83, 101, 54, 106, 15, 57])
 (.leaf [39, 71, 58, 29]))
 (.leaf [39, 71, 58, 29]))
 (.leaf [71, 39, 58, 29]))
 (.leaf [71, 39, 58, 29]))
 (.leaf [71, 58, 53, 15, 39]))

theorem checked53 : check 5 31 31 103 tree53 = true := by decide +kernel


def Sol (G : Family) (k : ℕ) : Prop :=
  ∃ L : Family, L.card ≤ k ∧ (∀ A ∈ L, A.card = 4) ∧ ∀ Q ∈ G, ∃ A ∈ L, A ⊆ Q

def dot (A B : Word) := (A ∩ B).card
lemma dot_comm (A B : Word) : dot A B = dot B A := by simp [dot, inter_comm]
structure Valid (G : Family) (x : ℕ) : Prop where
  two : ∀ a ∈ G, ∀ b ∈ G, x = 5 → 3 ≤ dot a b
  three : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, tri x (dot a b) (dot c a) (dot c b) = true
  four : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ∀ d ∈ G,
    quad (dot c d) (dot a c) (dot a d) (dot b c) (dot b d) (dot a b) = true

lemma soundTree {R : ℕ → Prop} {x a b c k : ℕ}
    (hp : ∀ q, R q → ∀ z, R z → compatible x a b q z = true ∧
      compatible x a c q z = true ∧ compatible x b c q z = true)
    (t : Tree) (hs : t.sizeOK k = true) (hv : ∀ q, R q → t.visit x a b c q = true) :
    ∃ L : List ℕ, L.length ≤ k ∧ (∀ e ∈ L, e < 4096 ∧ pop12 e = 4) ∧
      ∀ q, R q → ∃ e ∈ L, e &&& q = e := by
  induction t with
  | leaf L =>
    simp only [Tree.sizeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at hs
    simp only [Tree.visit, List.any_eq_true, beq_iff_eq] at hv
    exact ⟨L, hs.1, hs.2, hv⟩
  | splitAt z t u ih jh =>
    simp only [Tree.sizeOK, Bool.and_eq_true] at hs
    by_cases hz : R z
    · apply jh hs.2
      intro q hq
      obtain ⟨h1,h2,h3⟩ := hp q hq z hz
      have hh := hv q hq
      rw [Tree.visit, h1,h2,h3] at hh
      simpa using (Bool.and_eq_true_iff.mp hh).2
    · apply ih hs.1
      intro q hq
      have hh := hv q hq
      rw [Tree.visit] at hh
      have hne : q ≠ z := fun e => hz (e ▸ hq)
      simpa [hne] using (Bool.and_eq_true_iff.mp hh).1

lemma dotMask {i j : ℕ} (hi : i < 4096) :
    dotM i j = dot (maskFin 12 i) (maskFin 12 j) := by
  unfold dotM dot
  rw [pop12_eq_card (n := 12) (by decide) (lt_of_le_of_lt Nat.and_le_left hi)]
  congr 1
  ext
  simp [maskFin,Nat.testBit_and]

lemma useTree {G : Family} {x a b c : ℕ} {t : Tree}
    (hu : G.IsUniform 5) (hv : Valid G x)
    (ha : a < 4096 ∧ maskFin 12 a ∈ G)
    (hb : b < 4096 ∧ maskFin 12 b ∈ G)
    (hc : c < 4096 ∧ maskFin 12 c ∈ G)
    (ht : check x a b c t = true) : Sol G (if x = 5 then 6 else 9) := by
  let R (q : ℕ) := q < 4096 ∧ maskFin 12 q ∈ G
  have hp : ∀ i, R i → ∀ j, R j → ∀ q, R q → ∀ z, R z → compatible x i j q z = true := by
    rintro i ⟨hi,hI⟩ j ⟨hj,hJ⟩ q ⟨hq,hQ⟩ z ⟨_,hZ⟩
    simp only [compatible, dotMask hi, dotMask hj, dotMask hq, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, hv.three _ hQ _ hZ _ hI⟩, hv.three _ hQ _ hZ _ hJ⟩, ?_⟩, ?_⟩,
      hv.four _ hI _ hJ _ hQ _ hZ⟩
    · by_cases hx : x = 5
      · exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true
          ⟨hv.two _ hQ _ hZ hx, hv.two _ hI _ hQ hx, hv.two _ hI _ hZ hx,
            hv.two _ hJ _ hQ hx, hv.two _ hJ _ hZ hx, hv.two _ hI _ hJ hx⟩))
      · simp [hx]
    · have h := hv.three _ hI _ hJ _ hQ
      rw [dot_comm _ (maskFin 12 q), dot_comm (maskFin 12 j) (maskFin 12 q)]
      simp only [tri, decide_eq_true_eq] at *
      omega
    · have h := hv.three _ hI _ hJ _ hZ
      rw [dot_comm _ (maskFin 12 z), dot_comm (maskFin 12 j) (maskFin 12 z)]
      simp only [tri, decide_eq_true_eq] at *
      omega
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht
  have hvisit (q : ℕ) (hq : R q) : t.visit x a b c q = true := by
    have hlt := hq.1
    have h := ht.2 (q / 64) (by omega) (q % 64) (by omega)
    have h5 := (pop12_eq_card (n := 12) (by decide) hlt).trans (hu _ hq.2)
    rw [show q / 64 * 64 + q % 64 = q by omega,h5,hp a ha b hb q hq c hc] at h
    simpa using h
  obtain ⟨L,hL,hU,hC⟩ := soundTree (R := R)
    (fun q hq z hz => ⟨hp a ha b hb q hq z hz,hp a ha c hc q hq z hz,hp b hb c hc q hq z hz⟩)
    t ht.1 hvisit
  refine ⟨(L.map (maskFin 12)).toFinset, (List.toFinset_card_le _).trans (by rwa [List.length_map]),?_,?_⟩
  · intro E hE
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact (pop12_eq_card (n := 12) (by decide) (hU e he).1).symm.trans (hU e he).2
  · intro Q hQ
    obtain ⟨e,he,hand⟩ := hC (finsetMask Q) ⟨finsetMask_lt Q,by rwa [maskFin_finsetMask]⟩
    refine ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),?_⟩
    conv_rhs => rw [← maskFin_finsetMask Q]
    intro v hv'
    have h : (e &&& finsetMask Q).testBit v.val = true := by rw [hand]; exact (mem_filter.mp hv').2
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact mem_filter.mpr ⟨mem_univ _,h.2⟩

/-! Match the eight Venn regions to transport the certificates. -/
def part (S A : Word) (b : Bool) := if b then S ∩ A else S \ A
lemma cut {S T A B : Word} (h : S.card = T.card) (hi : (S ∩ A).card = (T ∩ B).card)
    (b : Bool) : (part S A b).card = (part T B b).card := by
  have := card_inter_add_card_sdiff S A
  have := card_inter_add_card_sdiff T B
  cases b <;> simp only [part, Bool.false_eq_true, ↓reduceIte] <;> omega
lemma cut_inter (S A B : Word) (b : Bool) : part S A b ∩ B = part (S ∩ B) A b := by
  ext; cases b <;> simp [part] <;> tauto
def signature (A B C : Word) (v : Fin 12) : Bool × Bool × Bool :=
  (decide (v ∈ A), decide (v ∈ B), decide (v ∈ C))
lemma fiber (A B C : Word) (i j k : Bool) :
    Fintype.card {v // signature A B C v = (i,j,k)} =
    (part (part (part univ A i) B j) C k).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext
  cases i <;> cases j <;> cases k <;> simp [signature,part] <;> tauto

def shape (A B C : Word) :=
  (A.card,B.card,C.card,dot A B,dot A C,dot B C,(A ∩ B ∩ C).card)
lemma align {A B C D E F : Word} (h : shape A B C = shape D E F) :
    ∃ π : Equiv.Perm (Fin 12),
      A.map π.toEmbedding = D ∧ B.map π.toEmbedding = E ∧ C.map π.toEmbedding = F := by
  have hh (t : Bool × Bool × Bool) :
      Fintype.card {v // signature A B C v = t} = Fintype.card {v // signature D E F v = t} := by
    obtain ⟨i,j,k⟩ := t
    rw [fiber,fiber]
    simp only [shape,dot,Prod.mk.injEq] at h
    obtain ⟨ha,hb,hc,hab,hac,hbc,habc⟩ := h
    apply cut
    · apply cut
      · exact cut rfl (by simpa) i
      · rw [cut_inter,cut_inter,univ_inter,univ_inter]
        exact cut hb (by rw [inter_comm B,inter_comm E,hab]) i
    · rw [cut_inter _ B C,cut_inter _ E F]
      apply cut
      · rw [cut_inter,cut_inter,univ_inter,univ_inter]
        exact cut hc (by rw [inter_comm C,inter_comm F,hac]) i
      · rw [cut_inter,cut_inter,cut_inter,cut_inter,univ_inter,univ_inter]
        apply cut
        · rw [inter_comm C,inter_comm F,hbc]
        · simpa only [inter_assoc, inter_left_comm, inter_comm] using habc
  let e := fun t => Fintype.equivOfCardEq (hh t)
  let π := Equiv.ofFiberEquiv e
  have hp (v : Fin 12) : signature D E F (π v) = signature A B C v := Equiv.ofFiberEquiv_map e v
  simp only [signature,Prod.mk.injEq,decide_eq_decide] at hp
  refine ⟨π,?_,?_,?_⟩ <;> ext y <;> obtain ⟨v,rfl⟩ := π.surjective y <;>
    rw [show π v = π.toEmbedding v from rfl, mem_map'] <;> first
      | exact (hp v).1.symm
      | exact (hp v).2.1.symm
      | exact (hp v).2.2.symm

lemma useShape {G : Family} {x a b c : ℕ} {t : Tree} {A B C : Word}
    (hu : G.IsUniform 5) (hv : Valid G x) (hA : A ∈ G) (hB : B ∈ G) (hC : C ∈ G)
    (ht : check x a b c t = true) (hle : a < 4096 ∧ b < 4096 ∧ c < 4096)
    (he : shape A B C = shape (maskFin 12 a) (maskFin 12 b) (maskFin 12 c)) :
    Sol G (if x = 5 then 6 else 9) := by
  obtain ⟨π,ha,hb,hc⟩ := align he
  let G' := G.image (fun Q => Q.map π.toEmbedding)
  have hu' : G'.IsUniform 5 := by
    intro Q hQ
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hQ
    rw [card_map,hu X hX]
  have hv' : Valid G' x := by
    constructor
    · rintro _ h _ g
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      obtain ⟨V,hV,rfl⟩ := mem_image.mp g
      simpa only [dot,← map_inter,card_map] using hv.two U hU V hV
    · rintro _ h _ g _ f
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      obtain ⟨V,hV,rfl⟩ := mem_image.mp g
      obtain ⟨W,hW,rfl⟩ := mem_image.mp f
      simpa only [dot,← map_inter,card_map] using hv.three U hU V hV W hW
    · rintro _ h _ g _ f _ j
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      obtain ⟨V,hV,rfl⟩ := mem_image.mp g
      obtain ⟨W,hW,rfl⟩ := mem_image.mp f
      obtain ⟨Z,hZ,rfl⟩ := mem_image.mp j
      simpa only [dot,← map_inter,card_map] using hv.four U hU V hV W hW Z hZ
  obtain ⟨L,hL,hU,hcov⟩ := useTree hu' hv' ⟨hle.1,mem_image.mpr ⟨A,hA,ha⟩⟩
    ⟨hle.2.1,mem_image.mpr ⟨B,hB,hb⟩⟩ ⟨hle.2.2,mem_image.mpr ⟨C,hC,hc⟩⟩ ht
  refine ⟨L.image (fun Q => Q.map π.symm.toEmbedding),card_image_le.trans hL,?_,?_⟩
  · intro _ h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    rw [card_map,hU X hX]
  · intro Q hQ
    obtain ⟨X,hX,hs⟩ := hcov _ (mem_image_of_mem _ hQ)
    refine ⟨_,mem_image_of_mem _ hX,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_map.mp (hs hz)
    simpa using hw

variable {G : Family} {k : ℕ}

lemma Sol.mono {l : ℕ} (h : Sol G k) (hle : k ≤ l) : Sol G l := by
  obtain ⟨L,hl,hL,hc⟩ := h
  exact ⟨L,hl.trans hle,hL,hc⟩

lemma Sol.empty : Sol ∅ k :=
  ⟨∅,by simp,by simp,by simp⟩

lemma Sol.join {A B : Family} {l : ℕ} (ha : Sol A k) (hb : Sol B l)
    (h : ∀ X ∈ G, X ∈ A ∨ X ∈ B) : Sol G (k+l) := by
  obtain ⟨U,hu,hU,hc⟩ := ha
  obtain ⟨V,hv,hV,hd⟩ := hb
  refine ⟨U ∪ V,(card_union_le _ _).trans (Nat.add_le_add hu hv),?_,?_⟩
  · intro X hX
    exact (mem_union.mp hX).elim (hU X) (hV X)
  · intro X hX
    rcases h X hX with ha|hb
    · obtain ⟨Y,hY,hs⟩ := hc X ha
      exact ⟨Y,mem_union_left _ hY,hs⟩
    · obtain ⟨Y,hY,hs⟩ := hd X hb
      exact ⟨Y,mem_union_right _ hY,hs⟩

lemma solSmall (hu : G.IsUniform 5) (hc : G.card ≤ 6)
    (hp : ∀ A ∈ G, ∀ B ∈ G, 4 ≤ dot A B) : Sol G 3 := by
  have hd : (complHypergraph G).IsUniform 7 := (complHypergraph_isUniform_iff (by decide) G).mp hu
  have hb : PackingBound 8 (complHypergraph G) 1 := by
    intro P hP h
    apply card_le_one.mpr
    intro X hX Y hY
    by_contra hn
    have := h X hX Y hY hn
    have hh := hp _ (mem_complHypergraph.mp (hP hX)) _ (mem_complHypergraph.mp (hP hY))
    unfold dot at hh
    have he := card_inter_add_complSet X Y
    rw [complSet_card,complSet_card,hd X (hP hX),hd Y (hP hY)] at he
    omega
  obtain ⟨C,⟨hU,hC⟩,hle⟩ := matching_cover_bound (k := 8) (n := 12) (by decide) (by decide) hd hb
  rw [complHypergraph_card] at hle
  refine ⟨complHypergraph C,by rw [complHypergraph_card]; omega,?_,?_⟩
  · intro X hX
    have := hU _ (mem_complHypergraph.mp hX)
    rw [complSet_card] at this
    omega
  · intro X hX
    obtain ⟨Y,hY,hs⟩ := hC (complSet X) (by simpa)
    exact ⟨complSet Y,by simpa,by simpa using complSet_subset_iff.mp hs⟩

lemma boundInter {A B X : Word} (hA : dot A X ≥ 4) (hB : dot B X ≥ 4)
    (hne : ¬ X ⊆ A ∪ B) (hx : X.card = 5) : A ∩ B ⊆ X ∨ 4 < dot A B := by
  have hlt : ((A ∩ X) ∪ (B ∩ X)).card < X.card := by
    apply card_lt_card
    exact ⟨union_subset inter_subset_right inter_subset_right,
      fun h => hne (h.trans (union_subset_union inter_subset_left inter_subset_left))⟩
  have he := card_union_add_card_inter (A ∩ X) (B ∩ X)
  by_cases hs : A ∩ B ⊆ X
  · exact .inl hs
  right
  have hl : (A ∩ X ∩ (B ∩ X)).card < (A ∩ B).card := by
    apply card_lt_card
    exact ⟨inter_subset_inter inter_subset_left inter_subset_left,
      fun h => hs (h.trans (inter_subset_left.trans inter_subset_right))⟩
  unfold dot at *
  omega

lemma eqDot {A B : Word} (ha : A.card = 5) (hb : B.card = 5) (h : 4 < dot A B) : A = B := by
  unfold dot at h
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

lemma clique (hu : G.IsUniform 5) (hp : ∀ A ∈ G, ∀ B ∈ G, 4 ≤ dot A B) : Sol G 3 := by
  by_cases hs : G.card ≤ 6
  · exact solSmall hu hs hp
  obtain ⟨A,hA,B,hB,hn⟩ := one_lt_card.mp (show 1 < G.card by omega)
  have he : dot A B = 4 := le_antisymm (le_of_not_gt (fun h => hn (eqDot (hu A hA) (hu B hB) h)))
    (hp A hA B hB)
  have ex : ∃ X ∈ G, ¬ X ⊆ A ∪ B := by
    by_contra! h
    have hsub : G ⊆ (A ∪ B).powersetCard 5 := fun X hX => mem_powersetCard.mpr ⟨h X hX,hu X hX⟩
    have hc := card_le_card hsub
    have hc' := card_union_add_card_inter A B
    change dot A B = 4 at he
    unfold dot at he
    rw [hu A hA,hu B hB] at hc'
    rw [card_powersetCard,show (A ∪ B).card = 6 by omega,show Nat.choose 6 5 = 6 by rfl] at hc
    omega
  obtain ⟨X,hX,hx⟩ := ex
  have hcore := (boundInter (hp A hA X hX) (hp B hB X hX) hx (hu X hX)).resolve_right (by omega)
  refine ⟨{A ∩ B},by simp,fun Y hY => (mem_singleton.mp hY).symm ▸ he,?_⟩
  intro Y hY
  refine ⟨_,mem_singleton_self _,?_⟩
  by_cases hy : Y ⊆ A ∪ B
  · have hs : A ∩ B ⊆ X ∩ Y ∪ (A ∩ B) := subset_union_right
    have hlt := card_lt_card (show X ∩ Y ∪ (A ∩ B) ⊂ X from ⟨union_subset inter_subset_left hcore,
      fun h => hx (h.trans (union_subset (inter_subset_right.trans hy) (inter_subset_left.trans subset_union_left)))⟩)
    have hxy := hp X hX Y hY
    have := hu X hX
    unfold dot at hxy
    exact hs.trans ((eq_of_subset_of_card_le subset_union_left
      (by omega : (X ∩ Y ∪ (A ∩ B)).card ≤ (X ∩ Y).card)).symm.subset.trans inter_subset_right)
  · exact (boundInter (hp A hA Y hY) (hp B hB Y hY) hy (hu Y hY)).resolve_right (by omega)

def closeTo (G : Family) (A : Word) := G.filter (fun B => 4 ≤ dot A B)
def far (G : Family) (A : Word) := G.filter (fun B => dot A B < 4)
lemma separated {A B C : Word} (h : dot A B < 3) (ha : 4 ≤ dot A C)
    (hc : C.card = 5) : dot B C < 4 := by
  have he := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have := card_le_card (show (A ∩ C) ∪ (B ∩ C) ⊆ C from union_subset inter_subset_right inter_subset_right)
  have := card_le_card (show (A ∩ C) ∩ (B ∩ C) ⊆ A ∩ B from
    inter_subset_inter inter_subset_left inter_subset_left)
  unfold dot at *
  omega

lemma extend {A : Word} (hu : G.IsUniform 5) (ha : A ∈ G)
    (ht : PackingBound 6 G (k+1)) : PackingBound 6 (far G A) k := by
  intro P hP hp
  have hf (B) (hb : B ∈ P) : dot A B < 4 := (mem_filter.mp (hP hb)).2
  have hn : A ∉ P := by
    intro h
    simpa [dot,hu A ha] using hf A h
  have hsub : insert A P ⊆ G := insert_subset ha (hP.trans (filter_subset _ _))
  have hl := ht _ hsub (by
    intro B hB C hC hne
    rcases mem_insert.mp hB with rfl|hb <;> rcases mem_insert.mp hC with rfl|hc
    · exact False.elim (hne rfl)
    · have := hf _ hc; unfold dot at this; omega
    · have := hf _ hb; unfold dot at this; rw [inter_comm]; omega
    · exact hp _ hb _ hc hne)
  rw [card_insert_of_notMem hn] at hl
  omega

lemma peel {A : Word} {l : ℕ} (h₁ : Sol (closeTo G A) k) (h₂ : Sol (far G A) l) :
    Sol G (k+l) :=
  h₁.join h₂ fun X hX => (le_or_gt 4 (dot A X)).imp (fun h => mem_filter.mpr ⟨hX,h⟩)
    (fun h => mem_filter.mpr ⟨hX,h⟩)

lemma trivialClose {A : Word} (ha : A.card = 5) : Sol (closeTo G A) 5 := by
  refine ⟨A.powersetCard 4,by rw [card_powersetCard,ha]; decide,
    fun _ h => (mem_powersetCard.mp h).2,?_⟩
  intro X hx
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq (show 4 ≤ (A ∩ X).card from (mem_filter.mp hx).2)
  exact ⟨Y,mem_powersetCard.mpr ⟨hy.trans inter_subset_left,hc⟩,hy.trans inter_subset_right⟩

lemma packInsert {A : Word} {P : Family} (hp : Packing 6 P)
    (h : ∀ X ∈ P, dot A X < 4) : Packing 6 (insert A P) := by
  intro B hB C hC hne
  rcases mem_insert.mp hB with rfl|hb <;> rcases mem_insert.mp hC with rfl|hc
  · exact False.elim (hne rfl)
  · have := h _ hc; unfold dot at this; omega
  · have := h _ hb; unfold dot at this; rw [inter_comm]; omega
  · exact hp _ hb _ hc hne

lemma noTriple (ht : PackingBound 6 G 2) {A B C : Word} (ha : A ∈ G) (hb : B ∈ G)
    (hc : C ∈ G) (hab : dot A B < 4) (hac : dot A C < 4) (hbc : dot B C < 4)
    (hu : G.IsUniform 5) : False := by
  have hne (X Y : Word) (hX : X ∈ G) (h : dot X Y < 4) : X ≠ Y := by
    rintro rfl; simp [dot,hu X hX] at h
  have hh := ht {A,B,C} (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))) (packInsert
    (packInsert (by simp [Packing]) (by simpa using hbc)) (by simp [hab,hac]))
  rw [card_eq_three.mpr ⟨A,B,C,hne _ _ ha hab,hne _ _ ha hac,hne _ _ hb hbc,rfl⟩] at hh
  omega

lemma noQuad (ht : PackingBound 6 G 3) (hu : G.IsUniform 5)
    {A B C D : Word} (ha : A ∈ G) (hb : B ∈ G) (hc : C ∈ G) (hd : D ∈ G)
    (hab : dot A B < 4) (hac : dot A C < 4) (had : dot A D < 4)
    (hbc : dot B C < 4) (hbd : dot B D < 4) (hcd : dot C D < 4) : False :=
  noTriple (extend (k := 2) hu ha ht) (mem_filter.mpr ⟨hb,hab⟩)
    (mem_filter.mpr ⟨hc,hac⟩) (mem_filter.mpr ⟨hd,had⟩) hbc hbd hcd
    (fun _ h => hu _ (mem_filter.mp h).1)

lemma reserveTwo (hu : G.IsUniform 5) (ht : PackingBound 6 G 2) : Sol G 6 := by
  by_cases hh : ∀ A ∈ G, ∀ B ∈ G, 4 ≤ dot A B
  · exact (clique hu hh).mono (by decide)
  push Not at hh
  obtain ⟨A,hA,B,hB,hAB⟩ := hh
  by_cases hl : ∀ X ∈ G, ∀ Y ∈ G, 3 ≤ dot X Y
  · have hv : Valid G 5 := by
      constructor
      · exact fun a ha b hb _ => hl a ha b hb
      · intro a ha b hb c hc
        have hn := noTriple ht hc ha hb
        simp only [tri,decide_eq_true_eq]
        by_contra! h
        exact hn h.2.1 h.2.2.1 h.1 hu
      · intro a ha b hb c hc d hd
        simp only [quad,decide_eq_true_eq]
        by_contra! h
        exact noTriple ht ha hc hd h.2.1 h.2.2.1 h.1 hu
    apply useShape hu hv hA hA hB checked53 (by decide)
    have h : dot A B = 3 := by have := hl A hA B hB; omega
    unfold dot at h
    simp only [shape,dot,inter_self,hu A hA,hu B hB,h]
    decide
  push Not at hl
  obtain ⟨U,hU,V,hV,hUV⟩ := hl
  apply peel (k := 3) (l := 3) (A := U)
  · apply clique (fun _ h => hu _ (mem_filter.mp h).1)
    intro X hX Y hY
    obtain ⟨hx,hi⟩ := mem_filter.mp hX
    obtain ⟨hy,hj⟩ := mem_filter.mp hY
    exact le_of_not_gt fun h => noTriple ht hV hx hy (separated hUV hi (hu X hx))
      (separated hUV hj (hu Y hy)) h hu
  · apply clique (fun _ h => hu _ (mem_filter.mp h).1)
    intro X hX Y hY
    obtain ⟨hx,hi⟩ := mem_filter.mp hX
    obtain ⟨hy,hj⟩ := mem_filter.mp hY
    exact le_of_not_gt fun h => noTriple ht hU hx hy hi hj h hu

/-- The first pair of a packing triple meets in i points. -/
def occurrence (G : Family) (i : ℕ) :=
  ∃ A ∈ G, ∃ B ∈ G, ∃ C ∈ G, dot A B = i ∧ i < 4 ∧ dot A C < 4 ∧ dot B C < 4

lemma reserveThree (hu : G.IsUniform 5) (ht : PackingBound 6 G 3) : Sol G 9 := by
  classical
  by_cases he : ∃ i, occurrence G i
  case neg =>
    apply Sol.mono (k := 6) _ (by decide)
    apply reserveTwo hu
    intro P hP hp
    by_contra! h
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show 3 ≤ P.card by omega)
    obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
    have ha := hS (mem_insert_self _ _)
    have hb := hS (mem_insert_of_mem (mem_insert_self _ _))
    have hd := hS (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hh := hp _ ha _ hb hab
    have hi := hp _ ha _ hd hac
    have hj := hp _ hb _ hd hbc
    exact he ⟨_,A,hP ha,B,hP hb,C,hP hd,rfl,by unfold dot; omega,
      by unfold dot; omega,by unfold dot; omega⟩
  let x := Nat.find he
  obtain ⟨A,hA,B,hB,C,hC,hAB,hx,hAC,hBC⟩ := Nat.find_spec he
  change dot A B = x at hAB
  change x < 4 at hx
  by_cases hs : ∃ U ∈ G, ∃ V ∈ G, ∃ W ∈ G, dot U V < 3 ∧ dot U W < 3 ∧ dot V W < 4
  · obtain ⟨U,hU,V,hV,W,hW,hUV,hUW,hVW⟩ := hs
    apply peel (k := 3) (l := 6) (A := U)
    · apply clique (fun _ h => hu _ (mem_filter.mp h).1)
      intro X hX Y hY
      obtain ⟨hi,hi'⟩ := mem_filter.mp hX
      obtain ⟨hj,hj'⟩ := mem_filter.mp hY
      exact le_of_not_gt fun h => noQuad ht hu hV hW hi hj hVW
        (separated hUV hi' (hu X hi)) (separated hUV hj' (hu Y hj))
        (separated hUW hi' (hu X hi)) (separated hUW hj' (hu Y hj)) h
    · exact reserveTwo (fun _ h => hu _ (mem_filter.mp h).1) (extend hu hU ht)
  have hv : Valid G x := by
    constructor
    · intros; omega
    · intro a ha b hb c hc
      simp only [tri,decide_eq_true_eq]
      by_cases h : 4 ≤ dot a b ∨ 4 ≤ dot c a ∨ 4 ≤ dot c b
      · tauto
      push Not at h
      obtain ⟨i,j,k⟩ := h
      have j' := (dot_comm a c).trans_lt j
      have k' := (dot_comm b c).trans_lt k
      have i' := (dot_comm b a).trans_lt i
      exact .inr (.inr (.inr ⟨Nat.find_min' he ⟨a,ha,b,hb,c,hc,rfl,i,j',k'⟩,
        Nat.find_min' he ⟨c,hc,a,ha,b,hb,rfl,j,k,i⟩,
        Nat.find_min' he ⟨c,hc,b,hb,a,ha,rfl,k,j,i'⟩,
        by by_contra! hh; exact hs ⟨a,ha,b,hb,c,hc,hh.1,(dot_comm a c).trans_lt hh.2,k'⟩,
        by by_contra! hh; exact hs ⟨b,hb,a,ha,c,hc,(dot_comm b a).trans_lt hh.1,(dot_comm b c).trans_lt hh.2,j'⟩,
        by by_contra! hh; exact hs ⟨c,hc,a,ha,b,hb,hh.1,hh.2,i⟩⟩))
    · intro a ha b hb c hc d hd
      simp only [quad,decide_eq_true_eq]
      by_contra! h
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
      exact noQuad ht hu ha hb hc hd h6 h2 h3 h4 h5 h1
  have hh := hv.three A hA B hB C hC
  rw [dot_comm C A,dot_comm C B] at hh
  simp only [tri,decide_eq_true_eq] at hh
  have hi : dot A C = 3 := by omega
  have hj : dot B C = 3 := by omega
  have hl : 1 ≤ (A ∩ B ∩ C).card := by
    have h1 := card_union_add_card_inter (A ∩ C) (B ∩ C)
    have h2 := card_le_card (show (A ∩ C) ∪ (B ∩ C) ⊆ C from union_subset inter_subset_right inter_subset_right)
    rw [show A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C by ext; simp] at h1
    rw [hu C hC] at h2
    unfold dot at hi hj
    omega
  have hl' : (A ∩ B ∩ C).card ≤ x := (card_le_card inter_subset_left).trans hAB.le
  have hshape : shape A B C = (5,5,5,x,3,3,(A ∩ B ∩ C).card) := by
    rw [shape,hu A hA,hu B hB,hu C hC,hAB,hi,hj]
  have cases' : (x = 1 ∧ (A ∩ B ∩ C).card = 1) ∨ (x = 2 ∧ (A ∩ B ∩ C).card = 1) ∨
      (x = 2 ∧ (A ∩ B ∩ C).card = 2) ∨ (x = 3 ∧ (A ∩ B ∩ C).card = 1) ∨
      (x = 3 ∧ (A ∩ B ∩ C).card = 2) ∨ (x = 3 ∧ (A ∩ B ∩ C).card = 3) := by omega
  rcases cases' with ⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩|⟨h,l⟩ <;> rw [h] at hv hshape
  · apply useShape hu hv hA hB hC checked11 (by decide)
    rw [hshape,l]
    decide
  · apply useShape hu hv hA hB hC checked21 (by decide)
    rw [hshape,l]
    decide
  · apply useShape hu hv hA hB hC checked22 (by decide)
    rw [hshape,l]
    decide
  · apply useShape hu hv hA hB hC checked31 (by decide)
    rw [hshape,l]
    decide
  · apply useShape hu hv hA hB hC checked32 (by decide)
    rw [hshape,l]
    decide
  · apply useShape hu hv hA hB hC checked33 (by decide)
    rw [hshape,l]
    decide


/-- Delete k closed neighborhoods and use the nine-face reserve. -/
lemma sixStep {G : Family} (hu : G.IsUniform 5) {k : ℕ}
    (ht : PackingBound 6 G (3+k)) : Sol G (9+5*k) := by
  induction k generalizing G with
  | zero => exact reserveThree hu ht
  | succ k ih =>
    rcases G.eq_empty_or_nonempty with rfl|⟨A,hA⟩
    · exact Sol.empty
    · exact (peel (trivialClose (hu A hA))
        (ih (G := far G A) (fun _ h => hu _ (mem_filter.mp h).1)
          (extend hu hA ht))).mono (by omega)

theorem pureSix {G : Family} (hu : G.IsUniform 5) {t : ℕ}
    (ht : PackingBound 6 G t) (hle : t ≤ 6) : Sol G (4*t) := by
  by_cases h : 3 ≤ t
  · have hb : PackingBound 6 G (3 + (t - 3)) := by rwa [show 3 + (t - 3) = t by omega]
    exact (sixStep hu hb).mono (by omega)
  interval_cases t
  · have he : G = ∅ := by
      by_contra! hne
      obtain ⟨A,hA⟩ := hne
      have := ht {A} (singleton_subset_iff.mpr hA) (by simp [Packing])
      simp at this
    rw [he]; exact Sol.empty
  · apply Sol.mono (k := 3) _ (by decide)
    apply clique hu
    intro A hA B hB
    by_contra! hlt
    have hn : A ≠ B := by rintro rfl; simp [dot,hu A hA] at hlt
    have hh := ht {A,B} (insert_subset hA (singleton_subset_iff.mpr hB))
      (packInsert (by simp [Packing]) (by simpa using hlt))
    rw [card_pair hn] at hh
    omega
  · exact (reserveTwo hu ht).mono (by decide)

theorem dualSix {G : Family} (hu : G.IsUniform 7) {t : ℕ}
    (ht : PackingBound 8 G t) (hle : t ≤ 6) : ∃ C, Covers 8 C G ∧ C.card ≤ 4*t := by
  have hd : (complHypergraph G).IsUniform 5 :=
    (complHypergraph_isUniform_iff (by decide) G).mp hu
  have hb : PackingBound 6 (complHypergraph G) t := by
    intro P hP hp
    obtain ⟨he,_,hk⟩ := packing_compl (w := 5) (n := 12) (D := P) (by decide)
      (fun A h => hd A (hP h)) hp
    rw [← he]
    apply ht _ _ hk
    intro X hX
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
    exact mem_complHypergraph.mp (hP hA)
  obtain ⟨L,hL,hU,hC⟩ := pureSix hd hb hle
  refine ⟨complHypergraph L,⟨?_,?_⟩,by rwa [complHypergraph_card]⟩
  · intro X hX
    have := hU _ (mem_complHypergraph.mp hX)
    rw [complSet_card] at this
    omega
  · intro X hX
    obtain ⟨Y,hY,hs⟩ := hC (complSet X) (by simpa)
    exact ⟨complSet Y,by simpa,by simpa using complSet_subset_iff.mp hs⟩

/-- The quadratic bound already contradicts the code bound above six. -/
lemma largeArithmetic {m g t : ℕ} (ht : ¬ t ≤ 6) (hg : g * 80 ≤ 792 * t)
    (hq : 5 * 792 + 8 * m ≤ 5 * g + 5 * 8 * m + 2 * 220) : 126 ≤ m + 4*t := by omega
end Erdos719.R4N12
namespace Erdos719
open Finset R4N12
/-- Erdős #719 at `(r, n) = (4, 12)`: every `4`-uniform hypergraph `H` on `Fin 12` has a
decomposition into single edges and copies of `K_5^4`, no two sharing a `4`-edge, with at most
`Hypergraph.cliqueExtremalNumber 12 4 5` pieces. -/
theorem erdos_719_r4_n12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 4) :
    ∃ D, H.IsCompleteHypergraphDecomposition 4 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 12 4 5 := by
  obtain ⟨P,hP,hp,ht⟩ := exists_max_packing 8 (uncovered 4 8 H)
  have hu : (uncovered 4 8 H).IsUniform 7 := uncovered_isUniform (r := 4) (k := 8) H
  by_cases hs : P.card ≤ 6
  · apply exists_decomp_of_cover_bound (r := 4) (k := 8) (by decide) hH
    intro t h
    obtain ⟨C,hC,hc⟩ := dualSix hu ht hs
    exact ⟨C,hC,hc.trans (Nat.mul_le_mul_left _ (h P hP hp))⟩
  apply erdos_719_of_ex_lower_and_slack (r := 4) (k := 8) (c := 126) (by decide) hH (by change 369 ≤ _; exact ex12) hP hp
  obtain ⟨D,hD,hU,hK⟩ := packing_80_fin12
  obtain ⟨he,hdu,hdp⟩ := packing_compl (w := 5) (n := 12) (by decide) hU hK
  have hg := permutation_averaging (n := 12) (k := 8) hu ht hdu hdp
  rw [he,hD,show Nat.choose 12 (8-1) = 792 by rfl] at hg
  have hq := quadratic_excess_r4 (n := 12) (H := H) (by decide)
  dsimp only at hq
  rw [show Nat.choose 12 5 = 792 by rfl,show Nat.choose 12 3 = 220 by rfl,
    ← card_uncovered_eq_cliques (k := 8) (by decide) H] at hq
  exact largeArithmetic (m := _) (g := (uncovered 4 8 H).card) (t := P.card) hs hg hq
end Erdos719
