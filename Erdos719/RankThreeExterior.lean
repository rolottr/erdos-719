module

public import Erdos719.RankThreeDischarge

@[expose] public section

namespace Erdos719.RankThreeClosing
open Finset
set_option autoImplicit false
variable {n : ℕ} {H P : Family n}

def packedVertices (P : Family n) : Finset (Fin n) := P.biUnion id

/-- Every tetrahedron shares a face with a maximum packing. -/
theorem maximum_hits_block (hp : Pack H P) (hm : ∀ L, Pack H L → L.card ≤ P.card)
    {Q : Finset (Fin n)} (hq : Q ∈ blocks H) :
    ∃ R ∈ P, ∃ e ∈ Q.powersetCard 3, e ∈ R.powersetCard 3 := by
  classical
  by_contra! h
  have hn : Q ∉ P := by
    intro hQ
    obtain ⟨e,he,hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ Q.card by rw [block_size hq]; decide)
    have hf := mem_powersetCard.mpr ⟨he,hc⟩
    exact h Q hQ e hf hf
  have hi : Pack H (insert Q P) := by
    refine ⟨insert_subset hq hp.1, ?_⟩
    intro A ha B hb hne
    rcases mem_insert.mp ha with rfl|ha1 <;> rcases mem_insert.mp hb with rfl|hb1
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun e he hf ↦ h B hb1 e he hf
    · exact disjoint_left.mpr fun e he hf ↦ h A ha1 e hf he
    · exact hp.2 ha1 hb1 hne
  have := hm _ hi
  rw [card_insert_of_notMem hn] at this
  omega

/-- A tetrahedron containing an exterior vertex projects to a packed face. -/
theorem exterior_projects (hp : Pack H P) (hm : ∀ L, Pack H L → L.card ≤ P.card)
    {Q : Finset (Fin n)} (hq : Q ∈ blocks H) {x : Fin n} (hx : x ∈ Q)
    (hout : x ∉ packedVertices P) : Q.erase x ∈ shadow P := by
  classical
  obtain ⟨R,hr,e,he,hf⟩ := maximum_hits_block hp hm hq
  have hn : x ∉ e := fun hx ↦ hout (mem_biUnion.mpr ⟨R,hr,(mem_powersetCard.mp hf).1 hx⟩)
  have heq : e = Q.erase x := eq_of_subset_of_card_le
    (fun z hz ↦ mem_erase.mpr ⟨fun h ↦ hn (h ▸ hz), (mem_powersetCard.mp he).1 hz⟩)
    (by rw [card_erase_of_mem hx, block_size hq, (mem_powersetCard.mp he).2])
  exact mem_biUnion.mpr ⟨R, hr, heq ▸ hf⟩

/-- Every pair in an exterior link triangle extends in a second link triangle. -/
theorem exterior_link_second (hp : Pack H P) (hm : ∀ L, Pack H L → L.card ≤ P.card)
    (hn : ¬Peel H) {Q b : Finset (Fin n)} (hq : Q ∈ blocks H) {x : Fin n}
    (hx : x ∈ Q) (hout : x ∉ packedVertices P) (hb : b ⊆ Q.erase x) (hc : b.card = 2) :
    ∃ R ∈ blocks H, x ∈ R ∧ R.erase x ∈ shadow P ∧ b ⊆ R.erase x ∧ R.erase x ≠ Q.erase x := by
  classical
  have hxb : x ∉ b := fun h ↦ (mem_erase.mp (hb h)).1 rfl
  have hf : insert x b ∈ Q.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset hx (hb.trans (erase_subset _ _)), by rw [card_insert_of_notMem hxb,hc]⟩
  obtain ⟨R,hr,hd,he⟩ := second_extension hn hq hf
  have sub := (mem_powersetCard.mp he).1
  have hxr := sub (mem_insert_self _ _)
  refine ⟨R,hr,hxr,exterior_projects hp hm hr hxr hout,fun z hz ↦ ?_,fun h ↦ hd ?_⟩
  · exact mem_erase.mpr ⟨(mem_erase.mp (hb hz)).1, sub (mem_insert_of_mem hz)⟩
  · simpa only [insert_erase hxr, insert_erase hx] using congrArg (insert x) h

#print axioms maximum_hits_block
#print axioms exterior_projects
#print axioms exterior_link_second
end Erdos719.RankThreeClosing
