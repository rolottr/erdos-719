module

public import Erdos719.RankThreeExterior

@[expose] public section

namespace Erdos719.RankThreeClosing
open Finset
set_option autoImplicit false
variable {n : ℕ} {H P : Family n} {b X : Finset (Fin n)}

/-- Pay the two non-pair faces of every center. Only noncenter link edges
incident to the matching then need to be covered by pair faces. -/
theorem link_vertex_cover_peel (hP : Pack H P) (hn : P.Nonempty)
    (hb : b.card = 2) (root : ∀ Q ∈ P, b ⊆ Q) (hc : X.card ≤ P.card)
    (cover : ∀ R ∈ blocks H, R ∉ P → b ⊆ R →
      (∃ Q ∈ P, ∃ e ∈ Q.powersetCard 3, e ∈ R.powersetCard 3) →
        ∃ z ∈ X, z ∈ R ∧ z ∉ b) : Peel H := by
  classical
  let A := P.biUnion fun Q ↦ b.image (fun i ↦ Q.erase i)
  let B := X.image (fun z ↦ insert z b)
  let T := H ∩ (A ∪ B)
  have pay {Q i} (hq : Q ∈ P) (hi : i ∈ b) : Q.erase i ∈ T := by
    have hf : Q.erase i ∈ Q.powersetCard 3 := mem_powersetCard.mpr
      ⟨erase_subset _ _, by rw [card_erase_of_mem (root Q hq hi),block_size (hP.1 hq)]⟩
    exact mem_inter.mpr ⟨(mem_filter.mp (hP.1 hq)).2 hf,
      mem_union_left _ (mem_biUnion.mpr ⟨Q,hq,mem_image.mpr ⟨i,hi,rfl⟩⟩)⟩
  have ha : A.card ≤ P.card*2 := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (g := fun _ ↦ 2) (fun _ _ ↦ card_image_le.trans hb.le)).trans
      (by simp)
  have hB : B.card ≤ P.card := card_image_le.trans hc
  obtain ⟨Q0,hQ0⟩ := hn
  obtain ⟨i0,hi0⟩ := card_pos.mp (show 0 < b.card by omega)
  refine ⟨P,T,hP,⟨b,hb,root⟩,inter_subset_left,⟨_,pay hQ0 hi0⟩,?_,?_⟩
  · have := (card_le_card (inter_subset_right (s₁ := H) (s₂ := A ∪ B))).trans (card_union_le _ _)
    change T.card ≤ 3 * P.card
    dsimp only [T]
    omega
  · apply disjoint_left.mpr
    intro e he hf
    obtain ⟨Q,hq,heq⟩ := mem_biUnion.mp he
    obtain ⟨R,hr,her⟩ := mem_biUnion.mp hf
    obtain ⟨h4,hsub⟩ := mem_filter.mp hr
    have avoid {f} (h : f ∈ R.powersetCard 3) := (mem_sdiff.mp (hsub h)).2
    have hrH : R ∈ blocks H := mem_filter.mpr ⟨h4,hsub.trans sdiff_subset⟩
    by_cases hRP : R ∈ P
    · exact avoid (mem_powersetCard.mpr ⟨erase_subset i0 R,by
        rw [card_erase_of_mem (root R hRP hi0),block_size hrH]⟩) (pay hRP hi0)
    by_cases hbe : b ⊆ e
    · obtain ⟨z,hz,hzr,hzb⟩ := cover R hrH hRP (hbe.trans (mem_powersetCard.mp her).1)
        ⟨Q,hq,e,heq,her⟩
      have hfr : insert z b ∈ R.powersetCard 3 := mem_powersetCard.mpr
        ⟨insert_subset hzr (hbe.trans (mem_powersetCard.mp her).1),
          by rw [card_insert_of_notMem hzb,hb]⟩
      exact avoid hfr (mem_inter.mpr ⟨(mem_filter.mp hrH).2 hfr,
        mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩)⟩)
    · obtain ⟨i,hib,hie⟩ := not_subset.mp hbe
      have heq' : e = Q.erase i := eq_of_subset_of_card_le
        (fun z hz ↦ mem_erase.mpr ⟨fun h ↦ hie (h ▸ hz),(mem_powersetCard.mp heq).1 hz⟩)
        (by rw [card_erase_of_mem (root Q hq hib),block_size (hP.1 hq),(mem_powersetCard.mp heq).2])
      exact avoid her (heq'.symm ▸ pay hq hib)

#print axioms link_vertex_cover_peel
end Erdos719.RankThreeClosing
