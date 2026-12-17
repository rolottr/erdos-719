module

public import Erdos719.TenReduction
public import Erdos719.TenLinkPeel
public import Erdos719.TenLinkCases

@[expose] public section

namespace Erdos719

open Finset Erdos719Prep RankThreeClosing

/-- At packing number four or five, sparse pair links peel. If every
active pair link is dense, all tetrahedra fit on eight vertices. -/
theorem erdos_719_r3_n10_of_t_4_5 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3)
    (_ht3 : ¬ PackingBound 7 (uncovered 3 7 H) 3)
    (ht5 : PackingBound 7 (uncovered 3 7 H) 5) : TenDecomposition H := by
  apply Ten.middle_from_link_peel _ H hH ht5
  intro F _ b hb hsmall
  obtain ⟨Q,hQ,hbQ⟩ := mem_biUnion.mp hb
  obtain ⟨hbsub,hb2⟩ := mem_powersetCard.mp hbQ
  let B := (blocks F).filter (b ⊆ ·)
  have hB : Q ∈ B := mem_filter.mpr ⟨hQ,hbsub⟩
  apply TenLink.peel_of_charge F b hb2
  apply TenLink.charge_of_seven
  · intro s hs
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hs
    rw [card_sdiff_of_subset (mem_filter.mp hA).2,block_size (mem_filter.mp hA).1,hb2]
  · exact (show B.Nonempty from ⟨Q,hB⟩).image _
  · exact card_image_le.trans hsmall

theorem erdos_719_r3_n10 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 10)), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 :=
  erdos_719_r3_n10_from_middle erdos_719_r3_n10_of_t_4_5 H hH

#print axioms erdos_719_r3_n10_of_t_4_5
#print axioms erdos_719_r3_n10

end Erdos719
