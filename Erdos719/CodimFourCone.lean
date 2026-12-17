module

public import Erdos719.Definitions

/-!
# Erdős 719 via covers of clique complements

A self-contained proof of the cone `n ≤ 2r - 1` and of the codimension-4 case `n = r + 4`
for all `r ≥ 2` (including the graph case `r = 2`, `n = 6`). It imports only
`Erdos719.Definitions` and repeats the complement lemmas it needs, so it can be checked
independently of `Erdos719.Lemmas`.
-/

@[expose] public section

namespace Erdos719.Codim4Cone

open Finset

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
    exact fun hA => hx (h hA)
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

/-- The `(n - r)`-uniform **missing-edge complement hypergraph** `M` of an `r`-uniform hypergraph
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

/-- Exact clique duality: an `(r + 1)`-set `S` spans `K_{r+1}^r ⊆ H` iff its `(n - (r + 1))`-element
complement `complSet S` is contained in NO edge of `missingCompl n r H`. -/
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

/-- Two sets `S₁, S₂` share no `r`-subset iff `(S₁ ∩ S₂).card < r`. -/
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

/-- Exact complement intersection identity:
`(S₁ ∩ S₂).card + (complSet S₁).card + (complSet S₂).card = n + (complSet S₁ ∩ complSet S₂).card`. -/
theorem card_inter_add_complSet {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    (S₁ ∩ S₂).card + (complSet S₁).card + (complSet S₂).card =
      n + (complSet S₁ ∩ complSet S₂).card := by
  have hu := Finset.card_union_add_card_inter (complSet S₁) (complSet S₂)
  rw [← complSet_inter, complSet_card] at hu
  have hle : (S₁ ∩ S₂).card ≤ n := by
    have := Finset.card_le_univ (S₁ ∩ S₂)
    simpa using this
  omega

variable {n t k : ℕ} {G : Finset (Finset (Fin n))}

/-- Complementary cliques must have intersection smaller than r.
Use addition to keep the threshold exact even for singleton complements. -/
def Packing (k : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).card + 2 < k

def PackingBound (k : ℕ) (G : Finset (Finset (Fin n))) (t : ℕ) : Prop :=
  ∀ P ⊆ G, Packing k P → P.card ≤ t

def Covers (k : ℕ) (C G : Finset (Finset (Fin n))) : Prop :=
  (∀ Q ∈ C, Q.card = k) ∧ ∀ A ∈ G, ∃ Q ∈ C, A ⊆ Q

private lemma common_core {A B : Finset (Fin n)} (ha : A.card = k - 1) (hb : B.card = k - 1)
    (hne : A ≠ B) (h : ¬ (A ∩ B).card + 2 < k) : (A ∩ B).card + 2 = k := by
  by_contra h2
  have ea := eq_of_subset_of_card_le inter_subset_left (show A.card ≤ (A ∩ B).card by omega)
  have eb := eq_of_subset_of_card_le inter_subset_right (show B.card ≤ (A ∩ B).card by omega)
  exact hne (ea.symm.trans eb)

private lemma extend_sets (hn : k ≤ n) (hG : ∀ A ∈ G, A.card = k - 1) :
    ∃ C, Covers k C G ∧ C.card ≤ G.card := by
  have extend (A : G) : ∃ Q : Finset (Fin n), A.val ⊆ Q ∧ Q.card = k := by
    obtain ⟨Q, hQ, _, hk⟩ := exists_subsuperset_card_eq (subset_univ A.val)
      (show A.val.card ≤ k by rw [hG _ A.property]; omega) (by simpa using hn)
    exact ⟨Q, hQ, hk⟩
  choose f hf hk using extend
  refine ⟨G.attach.image f, ⟨?_, ?_⟩, card_image_le.trans card_attach.le⟩
  · intro Q hQ
    obtain ⟨A, _, rfl⟩ := mem_image.mp hQ
    exact hk A
  · intro A hA
    exact ⟨f ⟨A, hA⟩, mem_image_of_mem f (mem_attach _ _), hf ⟨A, hA⟩⟩

/-- Cover two sets at a time until the remainder is a packing. -/
theorem matching_k_cover_bound (hn : k ≤ n) (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) : ∃ C, Covers k C G ∧ 2 * C.card ≤ G.card + t := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : Packing k G
    · obtain ⟨C, hC, hc⟩ := extend_sets hn hG
      have := ht G (Subset.refl _) h
      exact ⟨C, hC, by omega⟩
    unfold Packing at h
    push Not at h
    obtain ⟨A, ha, B, hb, hne, hab⟩ := h
    have hu : (A ∪ B).card = k := by
      have hi := common_core (hG A ha) (hG B hb) hne (not_lt.mpr hab)
      have := card_union_add_card_inter A B
      rw [hG A ha, hG B hb] at this
      omega
    let R := (G.erase A).erase B
    have hb' : B ∈ G.erase A := mem_erase.mpr ⟨hne.symm, hb⟩
    have hr : R ⊂ G := (erase_ssubset hb').trans (erase_ssubset ha)
    have hcard : R.card + 2 = G.card := by
      unfold R
      rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hb', card_erase_add_one ha]
    obtain ⟨C, ⟨hk, hcov⟩, hc⟩ := ih R hr (fun T hT ↦ hG T (hr.1 hT))
      (fun P hp ↦ ht P (hp.trans hr.1))
    refine ⟨insert (A ∪ B) C, ⟨?_, ?_⟩, ?_⟩
    · intro Q hQ
      rcases mem_insert.mp hQ with rfl | hQ
      · exact hu
      · exact hk Q hQ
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

def residue (A : Finset (Fin n)) : ℕ := (∑ x ∈ A, x.val) % n

/-- After cancelling a common core, congruence determines the remaining vertex. -/
theorem residue_class_packing (hG : ∀ A ∈ G, A.card = k - 1) (r : ℕ) :
    Packing k (G.filter fun A ↦ residue A = r) := by
  intro A hA B hB hne
  obtain ⟨ha, hra⟩ := mem_filter.mp hA
  obtain ⟨hb, hrb⟩ := mem_filter.mp hB
  by_contra h
  have hi := common_core (hG A ha) (hG B hb) hne h
  have hia : A ∩ B ⊆ A := inter_subset_left
  have hib : A ∩ B ⊆ B := inter_subset_right
  obtain ⟨a, ea⟩ := card_eq_one.mp (show (A \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset hia, hG A ha]; omega)
  obtain ⟨b, eb⟩ := card_eq_one.mp (show (B \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset hib, hG B hb]; omega)
  have he : (∑ x ∈ A, x.val) ≡ (∑ x ∈ B, x.val) [MOD n] := hra.trans hrb.symm
  rw [← sum_sdiff hia, ← sum_sdiff hib, ea, eb, sum_singleton, sum_singleton] at he
  have e : a = b := Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt
    a.isLt b.isLt)
  apply hne
  calc A = A \ (A ∩ B) ∪ (A ∩ B) := (sdiff_union_of_subset hia).symm
    _ = B \ (A ∩ B) ∪ (A ∩ B) := by rw [ea, eb, e]
    _ = B := sdiff_union_of_subset hib

theorem mod_n_sum_partition_k_bound (hn : 0 < n) (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) : G.card ≤ n * t := by
  have hm : Set.MapsTo residue (G : Set (Finset (Fin n))) (range n) :=
    fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hn)
  rw [card_eq_sum_card_fiberwise hm]
  simpa using sum_le_card_nsmul (range n) (fun r ↦ (G.filter fun A ↦ residue A = r).card) t
    (fun r _ ↦ ht _ (filter_subset _ _) (residue_class_packing hG r))

section Averaging

variable {D : Finset (Finset (Fin n))}

/-- Count permutations taking a given set into the fixed design. -/
private def hits (D : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if A.map π.toEmbedding ∈ D then 1 else 0

private lemma hits_eq (D : Finset (Finset (Fin n))) {A B : Finset (Fin n)}
    (h : A.card = B.card) : hits D A = hits D B := by
  obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B h
  unfold hits
  simp only [map_map]
  exact (Equiv.sum_comp (Equiv.mulRight σ)
    (fun π : Equiv.Perm (Fin n) ↦ if A.map π.toEmbedding ∈ D then (1 : ℕ) else 0)).symm

/-- Count incidences first by sets, then by permutations. -/
private lemma count_hits (hG : ∀ A ∈ G, A.card = k - 1) (D : Finset (Finset (Fin n)))
    {R : Finset (Fin n)} (hr : R.card = k - 1) :
    G.card * hits D R = ∑ π : Equiv.Perm (Fin n),
      (G.filter fun A ↦ A.map π.toEmbedding ∈ D).card := by
  calc G.card * hits D R = ∑ A ∈ G, hits D A :=
        (sum_const_nat fun A ha ↦ hits_eq D ((hG A ha).trans hr.symm)).symm
    _ = _ := by
      unfold hits
      rw [sum_comm]
      exact sum_congr rfl fun π _ ↦ (card_filter _ _).symm

private lemma all_sets_hits (hD : ∀ A ∈ D, A.card = k - 1) (π : Equiv.Perm (Fin n)) :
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

/-- Every permutation pulls the design back to a packing. Transitivity makes
the number of hits independent of the set, so the common factor cancels. -/
theorem permutation_averaging (hG : ∀ A ∈ G, A.card = k - 1) (ht : PackingBound k G t)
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

/-- Fano lines, labeling each nonzero binary vector by its value minus one. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- Affine lines avoiding the origin in the ternary plane. Vertex `i` represents
the two base-three digits of `i + 1`. -/
def affine : Finset (Finset (Fin 8)) :=
  {{0, 2, 7}, {0, 3, 6}, {0, 4, 5}, {1, 2, 6}, {1, 3, 5}, {1, 4, 7}, {2, 3, 4}, {5, 6, 7}}


def oneFactor : Finset (Finset (Fin 6)) := {{0, 1}, {2, 3}, {4, 5}}

theorem oneFactor_facts :
    oneFactor.card = 3 ∧ (∀ A ∈ oneFactor, A.card = 2) ∧ Packing 3 oneFactor := by
  unfold Packing
  decide

set_option maxRecDepth 4096 in
theorem fano_facts : fano.card = 7 ∧ (∀ A ∈ fano, A.card = 3) ∧ Packing 4 fano := by
  unfold Packing
  decide

set_option maxRecDepth 4096 in
theorem affine_facts : affine.card = 8 ∧ (∀ A ∈ affine, A.card = 3) ∧ Packing 4 affine := by
  unfold Packing
  decide

variable {r : ℕ} {H P C : Finset (Finset (Fin n))}

def uncovered (r : ℕ) (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard (n - (r + 1))).filter
    fun T ↦ ∀ Q ∈ missingCompl n r H, ¬ T ⊆ Q

theorem mem_uncovered {T : Finset (Fin n)} (hn : r + 1 ≤ n) :
    T ∈ uncovered r H ↔ (complSet T).card = r + 1 ∧ (complSet T).powersetCard r ⊆ H := by
  simp only [uncovered, mem_filter, mem_powersetCard, subset_univ, true_and]
  have hl : T.card ≤ n := by simpa using card_le_univ T
  have he : T.card = n - (r + 1) ↔ (complSet T).card = r + 1 := by
    rw [complSet_card]
    omega
  rw [he]
  refine and_congr_right fun h ↦ ?_
  rw [powersetCard_subset_iff_missingCompl_avoids hn h, complSet_complSet]

theorem packing_duality {S T : Finset (Fin n)} (hn : n = r + k)
    (hs : S.card = r + 1) (ht : T.card = r + 1) :
    Disjoint (S.powersetCard r) (T.powersetCard r) ↔
      (complSet S ∩ complSet T).card + 2 < k := by
  rw [disjoint_powersetCard_iff_card_inter_lt]
  have hi := card_inter_add_complSet S T
  have hl : S.card ≤ n := by simpa using card_le_univ S
  rw [complSet_card, complSet_card, hs, ht] at hi
  omega

def CliquePacking (r : ℕ) (H P : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ P, S.card = r + 1 ∧ S.powersetCard r ⊆ H) ∧
  (P : Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ S.powersetCard r)

theorem clique_packing_iff (hk : 1 ≤ k) (hn : n = r + k) :
    CliquePacking r H P ↔ complHypergraph P ⊆ uncovered r H ∧ Packing k (complHypergraph P) := by
  have hnr : r + 1 ≤ n := by omega
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · intro T ht
      exact (mem_uncovered hnr).mpr (hc _ (mem_complHypergraph.mp ht))
    · intro A ha B hb hne
      have ha' := mem_complHypergraph.mp ha
      have hb' := mem_complHypergraph.mp hb
      have h := (packing_duality hn (hc _ ha').1 (hc _ hb').1).mp
        (hd ha' hb' ((complSet_injective n).ne hne))
      simpa only [complSet_complSet] using h
  · rintro ⟨hu, hp⟩
    have hm (S) (hs : S ∈ P) : complSet S ∈ complHypergraph P := mem_image_of_mem _ hs
    have hc (S) (hs : S ∈ P) : S.card = r + 1 ∧ S.powersetCard r ⊆ H := by
      simpa only [complSet_complSet] using (mem_uncovered hnr).mp (hu (hm S hs))
    refine ⟨hc, ?_⟩
    intro S hs T ht hne
    exact (packing_duality hn (hc S hs).1 (hc T ht).1).mpr
      (hp _ (hm S hs) _ (hm T ht) ((complSet_injective n).ne hne))

private lemma packing_of_complements (hk : 1 ≤ k) (hn : n = r + k)
    (hs : G ⊆ uncovered r H) (hp : Packing k G) :
    CliquePacking r H (complHypergraph G) := by
  apply (clique_packing_iff hk hn).mpr
  rw [show complHypergraph (complHypergraph G) = G by ext; simp]
  exact ⟨hs, hp⟩

def pieces (r : ℕ) (H P : Finset (Finset (Fin n))) :=
  P ∪ (H \ P.biUnion (fun S ↦ S.powersetCard r))

theorem packing_decomposition (hH : H.IsUniform r) (hp : CliquePacking r H P) :
    H.IsCompleteHypergraphDecomposition r (pieces r H P) ∧
      (pieces r H P).card + r * P.card = H.card := by
  let E := P.biUnion (fun S ↦ S.powersetCard r)
  let R := H \ E
  have he : E ⊆ H := by
    intro e h
    obtain ⟨S, hs, hse⟩ := mem_biUnion.mp h
    exact (hp.1 S hs).2 hse
  have hr : R.IsUniform r := fun S hs ↦ hH S (mem_sdiff.mp hs).1
  have hd : Disjoint P R := by
    refine disjoint_left.mpr fun S hs ht ↦ ?_
    have := (hp.1 S hs).1
    have := hr S ht
    omega
  have hself := isCompleteHypergraphDecomposition_self hr
  have cross (S) (hs : S ∈ P) (T) (ht : T ∈ R) :
      Disjoint (S.powersetCard r) (T.powersetCard r) := by
    refine disjoint_left.mpr fun e hes het ↦ ?_
    have het' := mem_powersetCard.mp het
    have eq := eq_of_subset_of_card_le het'.1 (by rw [hr T ht, het'.2])
    exact (mem_sdiff.mp ht).2 (eq ▸ (show e ∈ E from mem_biUnion.mpr ⟨S, hs, hes⟩))
  change H.IsCompleteHypergraphDecomposition r (P ∪ R) ∧ (P ∪ R).card + r * P.card = H.card
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hs
    exact (mem_union.mp hs).elim (fun h ↦ Or.inr (hp.1 S h).1) (fun h ↦ Or.inl (hr S h))
  · rw [union_biUnion, ← hself.2.1]
    exact (union_sdiff_of_subset he).symm
  · intro S hs T ht hne
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact hp.2 hs ht hne
    · exact cross S hs T ht
    · exact (cross T ht S hs).symm
    · exact hself.2.2 hs ht hne
  · have hc : E.card = P.card * (r + 1) := by
      rw [card_biUnion hp.2]
      exact sum_const_nat fun S hs ↦ by
        rw [card_powersetCard, (hp.1 S hs).1, Nat.choose_succ_self_right]
    rw [card_union_of_disjoint hd, ← card_sdiff_add_card_eq_card he, hc]
    unfold R
    ring

def witness (r : ℕ) (H C : Finset (Finset (Fin n))) :=
  (univ : Finset (Fin n)).powersetCard r \ complHypergraph (missingCompl n r H ∪ C)

theorem free_le_extremal (hH : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r (r + 1)) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  classical
  suffices ∀ p : Finset (Finset (Fin n)) → Prop, p H →
      H.card ≤ Hypergraph.extremalNumber n r p from this _ hf
  intro p h
  unfold Hypergraph.extremalNumber
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ _, hH e he⟩, h⟩)

/-- The comparison needs only a packing large enough to pay for the cover. -/
theorem hypergraph_cover_bridge (hn : r + 1 ≤ n) (hH : H.IsUniform r)
    (hp : CliquePacking r H P) (hc : Covers (n - r) C (uncovered r H))
    (hb : C.card ≤ r * P.card) :
    H.IsCompleteHypergraphDecomposition r (pieces r H P) ∧
    ¬ (witness r H C).ContainsCompleteHypergraph r (r + 1) ∧
    (pieces r H P).card ≤ (witness r H C).card ∧
    (witness r H C).card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  have hw : witness r H C = H \ complHypergraph C := by
    ext e
    simp only [witness, mem_sdiff, mem_powersetCard, subset_univ, true_and,
      mem_complHypergraph, mem_union, mem_missingCompl_iff, complSet_complSet, complSet_card]
    by_cases h : e.card = r
    · simp [h]
    · simp [h, show e ∉ H from fun he ↦ h (hH e he)]
  rw [hw]
  have hf : ¬ (H \ complHypergraph C).ContainsCompleteHypergraph r (r + 1) := by
    rintro ⟨S, hs, hsub⟩
    have hu : complSet S ∈ uncovered r H := by
      rw [mem_uncovered hn, complSet_complSet]
      exact ⟨hs, hsub.trans sdiff_subset⟩
    obtain ⟨Q, hq, hsq⟩ := hc.2 _ hu
    have hs' : complSet Q ⊆ S := complSet_subset_iff.mpr (by simpa using hsq)
    have hq' : (complSet Q).card = r := by rw [complSet_card, hc.1 _ hq]; omega
    exact (mem_sdiff.mp (hsub (mem_powersetCard.mpr ⟨hs', hq'⟩))).2 (mem_image_of_mem _ hq)
  obtain ⟨hd, he⟩ := packing_decomposition hH hp
  refine ⟨hd, hf, ?_, free_le_extremal (fun e h ↦ hH e (mem_sdiff.mp h).1) hf⟩
  have hi := card_le_card (inter_subset_left (s₁ := complHypergraph C) (s₂ := H))
  rw [complHypergraph_card] at hi
  rw [card_sdiff]
  omega

theorem maximum_packing (k : ℕ) (G : Finset (Finset (Fin n))) :
    ∃ B ⊆ G, Packing k B ∧ PackingBound k G B.card := by
  classical
  let L := G.powerset.filter (Packing k)
  have he : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Packing]⟩
  obtain ⟨B, hb, hm⟩ := exists_max_image L card ⟨_, he⟩
  obtain ⟨hs, hp⟩ := mem_filter.mp hb
  exact ⟨B, mem_powerset.mp hs, hp, fun A ha h ↦ hm A (mem_filter.mpr ⟨mem_powerset.mpr ha, h⟩)⟩

theorem of_cover_bound (hk : 1 ≤ k) (hn : n = r + k) (hH : H.IsUniform r)
    (bound : ∀ (G : Finset (Finset (Fin n))) (t : ℕ), G.IsUniform (k - 1) →
      PackingBound k G t → ∃ C, Covers k C G ∧ C.card ≤ r * t) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  obtain ⟨B, hs, hp, ht⟩ := maximum_packing k (uncovered r H)
  have hu : (uncovered r H).IsUniform (k - 1) := by
    intro T h
    rw [(mem_powersetCard.mp (mem_filter.mp h).1).2]
    omega
  obtain ⟨C, hc, hb⟩ := bound _ _ hu ht
  have hP := packing_of_complements hk hn hs hp
  obtain ⟨hd, _, h₁, h₂⟩ := hypergraph_cover_bridge (by omega) hH hP
    (C := C) (by rwa [show n - r = k by omega]) (by rwa [complHypergraph_card])
  exact ⟨_, hd, h₁.trans h₂⟩

theorem codim_nonpos (hn : n ≤ r) (hH : H.IsUniform r) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  refine ⟨H, isCompleteHypergraphDecomposition_self hH, free_le_extremal hH ?_⟩
  rintro ⟨S, hs, _⟩
  have : S.card ≤ n := by simpa using card_le_univ S
  omega

theorem codim_one (hr : 2 ≤ r) (hn : n = r + 1) (hH : H.IsUniform r) :
    ∃ D, H.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  have hu : (univ : Finset (Fin n)).card = r + 1 := by simp [hn]
  have hall (S : Finset (Fin n)) (hs : S.card = r + 1) : S = univ :=
    eq_univ_of_card S (by simp [hs, hn])
  let U := (univ : Finset (Fin n)).powersetCard r
  by_cases hf : H.ContainsCompleteHypergraph r (r + 1)
  · obtain ⟨S, hs, hsub⟩ := hf
    rw [hall _ hs] at hsub
    have he : H = U := Subset.antisymm
      (fun e h ↦ mem_powersetCard.mpr ⟨subset_univ _, hH e h⟩) hsub
    have hc : U.card = r + 1 := by
      unfold U
      rw [card_powersetCard, hu, Nat.choose_succ_self_right]
    obtain ⟨e, he'⟩ := card_pos.mp (show 0 < U.card by omega)
    have hfree : ¬ (U.erase e).ContainsCompleteHypergraph r (r + 1) := by
      rintro ⟨T, ht, h⟩
      rw [hall _ ht] at h
      exact notMem_erase _ _ (h he')
    have hsize : (U.erase e).card = r := by
      have := card_erase_add_one he'
      omega
    refine ⟨{univ}, ⟨?_, ?_, ?_⟩, le_trans ?_ (free_le_extremal
      (fun _ h ↦ (mem_powersetCard.mp (mem_erase.mp h).2).2) hfree)⟩
    · simp [hu]
    · simpa only [singleton_biUnion] using he
    · intro A ha B hb hne
      exact (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
    · rw [card_singleton, hsize]
      omega
  · exact ⟨H, isCompleteHypergraphDecomposition_self hH, free_le_extremal hH hf⟩

/-- Distinct singleton complements always give cliques sharing an r-edge.
Peel them in pairs, leaving at most one singleton. -/
theorem singleton_cover_bound (hr : 2 ≤ r) (hn : n = r + 2) (hu : G.IsUniform 1)
    (ht : PackingBound 2 G t) : ∃ C, Covers 2 C G ∧ C.card ≤ r * t := by
  have h1 : PackingBound 2 G 1 := by
    intro B _ hp
    refine card_le_one.mpr fun A ha D hd ↦ ?_
    by_contra hne
    have := hp A ha D hd hne
    omega
  obtain ⟨C, hc, hb⟩ := matching_k_cover_bound (k := 2) (by omega) hu h1
  refine ⟨C, hc, ?_⟩
  by_cases hz : t = 0
  · have := mod_n_sum_partition_k_bound (k := 2) (by omega) hu ht
    rw [hz, mul_zero] at this
    omega
  · have hg := mod_n_sum_partition_k_bound (k := 2) (by omega) hu h1
    have := Nat.mul_le_mul_left r (show 1 ≤ t by omega)
    rw [mul_one] at this hg
    omega

theorem erdos_719_cone_proved :
    ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, r + 1 ≤ n → n ≤ 2 * r - 1 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hlo hhi H hH
  rcases show n = r + 1 ∨ n = r + 2 ∨ r + 3 ≤ n by omega with h | h | h
  · exact codim_one hr h hH
  · exact of_cover_bound (by omega) h hH (fun _ _ ↦ singleton_cover_bound hr h)
  apply of_cover_bound (k := n - r) (by omega) (by omega) hH
  intro G t hu ht
  obtain ⟨C, hc, hb⟩ := matching_k_cover_bound (by omega) hu ht
  have hg := mod_n_sum_partition_k_bound (by omega) hu ht
  have hmul := Nat.mul_le_mul_right t (show n + 1 ≤ 2 * r by omega)
  rw [Nat.succ_mul, Nat.mul_assoc] at hmul
  exact ⟨C, hc, by omega⟩

theorem erdos_719_le_two_r_sub_one_proved :
    ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, n ≤ 2 * r - 1 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  by_cases h : n ≤ r
  · exact codim_nonpos h hH
  · exact erdos_719_cone_proved r hr n (by omega) hn H hH

theorem erdos_719_codim_three_proved : Erdos719.erdos_719_codim_three_stmt := by
  intro r hr H hH
  by_cases h : r = 3
  · subst r
    apply of_cover_bound (k := 3) (by omega) rfl hH
    intro G t hu ht
    obtain ⟨hd, hdU, hp⟩ := oneFactor_facts
    have hg := permutation_averaging hu ht hdU hp
    rw [hd, show Nat.choose (3 + 3) (3 - 1) = 15 by rfl] at hg
    obtain ⟨C, hc, hb⟩ := matching_k_cover_bound (by omega) hu ht
    exact ⟨C, hc, by omega⟩
  · exact erdos_719_cone_proved r (by omega) _ (by omega) (by omega) H hH

theorem erdos_719_codim_four_proved : Erdos719.erdos_719_codim_four_stmt := by
  intro r hr H hH
  rcases show r = 3 ∨ r = 4 ∨ 5 ≤ r by omega with rfl | rfl | h
  · apply of_cover_bound (k := 4) (by omega) rfl hH
    intro G t hu ht
    obtain ⟨hd, hdU, hp⟩ := fano_facts
    have hg := permutation_averaging hu ht hdU hp
    rw [hd, show Nat.choose (3 + 4) (4 - 1) = 35 by rfl] at hg
    obtain ⟨C, hc, hb⟩ := matching_k_cover_bound (by omega) hu ht
    exact ⟨C, hc, by omega⟩
  · apply of_cover_bound (k := 4) (by omega) rfl hH
    intro G t hu ht
    obtain ⟨hd, hdU, hp⟩ := affine_facts
    have hg := permutation_averaging hu ht hdU hp
    rw [hd, show Nat.choose (4 + 4) (4 - 1) = 56 by rfl] at hg
    obtain ⟨C, hc, hb⟩ := matching_k_cover_bound (by omega) hu ht
    exact ⟨C, hc, by omega⟩
  · exact erdos_719_cone_proved r (by omega) _ (by omega) (by omega) H hH

/-- The nine cross edges of a balanced bipartition give the required lower bound. -/
private lemma nine_le_extremal : 9 ≤ Hypergraph.cliqueExtremalNumber 6 2 3 := by
  let B : Finset (Finset (Fin 6)) :=
    {{0, 3}, {0, 4}, {0, 5}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}}
  have hb : B.card = 9 ∧ (∀ e ∈ B, e.card = 2) ∧
      ∀ S ∈ (univ : Finset (Fin 6)).powersetCard 3, ¬ S.powersetCard 2 ⊆ B := by
    unfold B
    decide
  rw [← hb.1]
  apply free_le_extremal hb.2.1
  rintro ⟨S, hs, h⟩
  exact hb.2.2 S (mem_powersetCard.mpr ⟨subset_univ _, hs⟩) h

/-- Each missing edge destroys at most four triangles. -/
private lemma triangle_count (H : Finset (Finset (Fin 6))) (hH : H.IsUniform 2) :
    4 * H.card ≤ (uncovered 2 H).card + 40 := by
  let M := missingCompl 6 2 H
  have hm : M.card + H.card = 15 := by
    have hs : complHypergraph H ⊆ (univ : Finset (Fin 6)).powersetCard (6 - 2) := by
      intro A ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [complSet_card, hH e he]⟩
    have h := card_sdiff_add_card_eq_card hs
    rw [complHypergraph_card, card_powersetCard, card_univ, Fintype.card_fin] at h
    exact h
  have hb := card_biUnion_le_card_mul M (fun Q ↦ Q.powersetCard 3) 4 (by
    intro Q hQ
    rw [card_powersetCard, missingCompl_isUniform 6 2 H Q hQ]
    exact le_rfl)
  have hs : (univ : Finset (Fin 6)).powersetCard 3 ⊆
      uncovered 2 H ∪ M.biUnion (fun Q ↦ Q.powersetCard 3) := by
    intro T ht
    by_cases h : ∀ Q ∈ M, ¬ T ⊆ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
    push Not at h
    obtain ⟨Q, hQ, hT⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨Q, hQ,
      mem_powersetCard.mpr ⟨hT, (mem_powersetCard.mp ht).2⟩⟩)
  have hi := (card_le_card hs).trans (card_union_le _ _)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hi
  rw [show Nat.choose 6 3 = 20 by rfl] at hi
  omega

private def pasch : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}

set_option maxRecDepth 4096 in
private lemma pasch_facts :
    pasch.card = 4 ∧ (∀ A ∈ pasch, A.card = 3) ∧ Packing 4 pasch := by
  unfold Packing
  decide

/-- Average a four-triple packing on six vertices. For a graph with a triangle,
the integer bounds give at most nine pieces without a classification of covers. -/
private theorem graph_six {H : Finset (Finset (Fin 6))} (hH : H.IsUniform 2) :
    ∃ D, H.IsCompleteHypergraphDecomposition 2 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 6 2 3 := by
  by_cases hf : H.ContainsCompleteHypergraph 2 3
  · obtain ⟨S, hs, hS⟩ := hf
    obtain ⟨B, hb, hp, ht⟩ := maximum_packing 4 (uncovered 2 H)
    have hu : (uncovered 2 H).IsUniform (4 - 1) :=
      fun _ h ↦ (mem_powersetCard.mp (mem_filter.mp h).1).2
    have hd := pasch_facts
    have ha := permutation_averaging hu ht hd.2.1 hd.2.2
    rw [hd.1, show Nat.choose 6 (4 - 1) = 20 by rfl] at ha
    have hpos : 0 < (uncovered 2 H).card := by
      apply card_pos.mpr
      refine ⟨complSet S, (mem_uncovered (by omega)).mpr ?_⟩
      rw [complSet_complSet]
      exact ⟨hs, hS⟩
    have hP := packing_of_complements (k := 4) (by omega) rfl hb hp
    obtain ⟨hdc, he⟩ := packing_decomposition hH hP
    rw [complHypergraph_card] at he
    have hl := triangle_count H hH
    exact ⟨_, hdc, le_trans (by omega) nine_le_extremal⟩
  · exact ⟨H, isCompleteHypergraphDecomposition_self hH, free_le_extremal hH hf⟩

theorem erdos_719_codim_four_all_r_ge_2 :
    ∀ r : ℕ, 2 ≤ r → ∀ H : Finset (Finset (Fin (r + 4))), H.IsUniform r →
      ∃ D : Finset (Finset (Fin (r + 4))),
        H.IsCompleteHypergraphDecomposition r D ∧
          D.card ≤ Hypergraph.cliqueExtremalNumber (r + 4) r (r + 1) := by
  intro r hr H hH
  rcases hr.eq_or_lt with rfl | h
  · exact graph_six hH
  · exact erdos_719_codim_four_proved r h H hH


end Erdos719.Codim4Cone
