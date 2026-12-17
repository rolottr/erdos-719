module

public import Erdos719.TenLinkRules
public import Erdos719.RankThreePairCharge

@[expose] public section

namespace Erdos719.TenLink

open Finset RankThreeClosing

/-- Turn a matching and its payment vertices in the ordinary pair link into
a peel of the ambient triple system. -/
theorem peel_of_charge (H : Family 10) (b : Edge) (hb : b.card = 2)
    (hc : Charge (((blocks H).filter (b ⊆ ·)).image (· \ b))) : Peel H := by
  classical
  let B := (blocks H).filter (b ⊆ ·)
  let L := B.image (· \ b)
  have spec (s) (hs : s ∈ L) : b ∪ s ∈ B ∧ Disjoint b s := by
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hs
    exact ⟨by rwa [union_comm,sdiff_union_of_subset (mem_filter.mp hQ).2],
      disjoint_left.mpr fun _ h h2 ↦ (mem_sdiff.mp h2).2 h⟩
  obtain ⟨M,X,hM,hn,hm,hcost,hcover⟩ := hc
  let P := M.image (fun s ↦ b ∪ s)
  have inj : (M : Set Edge).InjOn (fun s ↦ b ∪ s) := by
    intro a ha c hc he
    have da := (spec a (hM ha)).2
    have dc := (spec c (hM hc)).2
    dsimp only at he
    ext x
    by_cases h : x ∈ b
    · simp [fun ha ↦ disjoint_left.mp da h ha,fun hc ↦ disjoint_left.mp dc h hc]
    · have eq := Finset.ext_iff.mp he x
      simpa [h] using eq
  have hcard : P.card = M.card := card_image_of_injOn inj
  have hPB : P ⊆ B := by
    intro Q hQ
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hQ
    exact (spec s (hM hs)).1
  have share {a c e : Edge} (ha : e ∈ (b ∪ a).powersetCard 3)
      (hc : e ∈ (b ∪ c).powersetCard 3) : ¬ Disjoint a c := by
    intro hd
    have hsub : e ⊆ b := by
      intro x hx
      rcases mem_union.mp ((mem_powersetCard.mp ha).1 hx) with h | h
      · exact h
      rcases mem_union.mp ((mem_powersetCard.mp hc).1 hx) with hh | hh
      · exact hh
      exact False.elim (disjoint_left.mp hd h hh)
    have := card_le_card hsub
    rw [(mem_powersetCard.mp ha).2,hb] at this
    omega
  apply link_vertex_cover_peel (P := P) (X := X) (b := b) _ (hn.image _) hb
    (fun Q hQ ↦ (mem_filter.mp (hPB hQ)).2) (hcard.symm ▸ hcost)
  · intro R hR hnP hbR hex
    let r := R \ b
    have eq : b ∪ r = R := by rw [union_comm,sdiff_union_of_subset hbR]
    have hr : r ∈ L := mem_image_of_mem _ (mem_filter.mpr ⟨hR,hbR⟩ : R ∈ B)
    obtain ⟨Q,hQ,e,hq,her⟩ := hex
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hQ
    have nh : ¬ Disjoint X r := fun hd ↦ hcover r hr
      ⟨fun h ↦ hnP (eq ▸ mem_image_of_mem _ h),⟨s,hs,share hq (eq.symm ▸ her)⟩,hd⟩
    obtain ⟨z,hz,hzr⟩ := not_disjoint_iff.mp nh
    exact ⟨z,hz,(mem_sdiff.mp hzr).1,(mem_sdiff.mp hzr).2⟩
  · refine ⟨hPB.trans (filter_subset _ _),?_⟩
    intro A hA C hC ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hC
    exact disjoint_left.mpr fun _ h h' ↦ share h h' (hm a ha c hc (fun eq ↦ ne (congrArg _ eq)))

end Erdos719.TenLink
