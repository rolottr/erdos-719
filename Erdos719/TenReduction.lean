module

public import Erdos719.TenSupport

@[expose] public section

namespace Erdos719.Ten

open Finset Erdos719Prep RankThreeClosing

theorem density_eight {G : Fam} (hu : ∀ Q ∈ G, Q.card = 4) {t : ℕ}
    (ht : PackingBound 5 G t) (hs : (G.biUnion id).card ≤ 8) : G.card ≤ 5*t := by
  classical
  obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (G.biUnion id)) hs
    (by decide : 8 ≤ (univ : Finset (Fin 10)).card)
  let f := (S.orderEmbOfFin hc).toEmbedding
  let L : Family 8 := (univ.powersetCard 4).filter (fun q ↦ q.map f ∈ G)
  have he : L.image (Finset.map f) = G := by
    ext Q
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hq).2
    · intro hQ
      let q := univ.filter (fun x ↦ f x ∈ Q)
      have eq : q.map f = Q := by
        ext x
        constructor
        · intro hx
          obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
          exact (mem_filter.mp hy).2
        · intro hx
          have hxS := hS (mem_biUnion.mpr ⟨Q,hQ,hx⟩)
          rw [← map_orderEmbOfFin_univ S hc] at hxS
          obtain ⟨y,hy,rfl⟩ := mem_map.mp hxS
          exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _,by rw [← card_map f,eq,hu Q hQ]⟩,eq.symm ▸ hQ⟩,eq⟩
  have ht' : PackingBound 5 L t := by
    intro P hP hp
    rw [← card_image_of_injective P (map_injective f)]
    apply ht _ (he ▸ image_subset_image hP)
    intro A ha B hb hn
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    rw [← map_inter,card_map]
    exact hp a ha0 b hb0 (fun e ↦ hn (congrArg (map f) e))
  obtain ⟨D,hcD,hDu,hp⟩ := QuadFinite.packing_14_fin8
  have h := permutation_averaging (fun a (ha : a ∈ L) ↦ (mem_powersetCard.mp
    (mem_filter.mp ha).1).2) ht' hDu hp
  rw [hcD,show Nat.choose 8 4 = 70 by rfl] at h
  rw [← he,card_image_of_injective _ (map_injective f)]
  omega

private theorem strong_of_sparse {H : Fam} (hu : H.IsUniform 3)
    {P : Fam} (ht : PackingBound 5 (blocks H) P.card)
    (hg : (blocks H).card ≤ 5*P.card + 1) :
    H.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 + 3*P.card := by
  classical
  obtain ⟨C,hC,hc⟩ := matching_cover_bound (k := 7) (by decide) (by decide : 7 ≤ 10)
    (uncovered_isUniform (r := 3) (k := 7) H) ((primal_bound H _).mpr ht)
  rw [← primal_dual,complHypergraph,card_image_of_injective _ (complSet_injective 10)] at hc
  let T := H ∩ complHypergraph C
  have hfree : blocks (H \ T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨ha,hb⟩ := mem_filter.mp hQ
    have hQ' : Q ∈ blocks H := mem_filter.mpr ⟨ha,hb.trans sdiff_subset⟩
    have hq : complSet Q ∈ uncovered 3 7 H := by
      rw [← primal_dual,mem_complHypergraph,complSet_complSet]
      exact hQ'
    obtain ⟨c,hcC,hsub⟩ := hC.2 _ hq
    have hsub' := complSet_subset_iff.mp hsub
    rw [complSet_complSet] at hsub'
    have h3 : (complSet c).card = 3 := by rw [complSet_card,hC.1 c hcC]
    have hm := mem_sdiff.mp (hb (mem_powersetCard.mpr ⟨hsub',h3⟩))
    exact hm.2 (mem_inter.mpr ⟨hm.1,by simpa using hcC⟩)
  have hcost : T.card ≤ C.card := by
    calc T.card ≤ (complHypergraph C).card := card_le_card inter_subset_right
         _ ≤ C.card := card_image_le
  have := free_core_bound hu (show T ⊆ H from inter_subset_left) hfree
  omega

/-- Only links with one through seven edges require a local argument. -/
theorem middle_from_link_peel
    (link : ∀ H : Fam, H.IsUniform 3 → ∀ b ∈ (blocks H).biUnion (powersetCard 2),
      ((blocks H).filter (b ⊆ ·)).card ≤ 7 → Peel H)
    (H : Fam) (hu : H.IsUniform 3) (ht5 : PackingBound 7 (uncovered 3 7 H) 5) :
    TenDecomposition H := by
  classical
  suffices strong : ∀ F : Fam, F.IsUniform 3 → PackingBound 5 (blocks F) 5 →
      ∃ P, Pack F P ∧ F.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 + 3*P.card by
    obtain ⟨P,hp,hc⟩ := strong H hu ((primal_bound H _).mp ht5)
    obtain ⟨D,hd,he⟩ := decompose hu hp
    exact ⟨D,hd,by omega⟩
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hF ht
    by_cases peel : Peel F
    · obtain ⟨P,T,hP,_,hT,hne,hcost,hd⟩ := peel
      have sub : blocks (F \ T) ⊆ blocks F := by
        intro a ha
        obtain ⟨h1,h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h1,h2.trans sdiff_subset⟩
      have he := card_sdiff_add_card_eq_card hT
      have pos := card_pos.mpr hne
      have lt : F \ T ⊂ F := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset,fun eq ↦ by rw [eq] at he; omega⟩
      obtain ⟨R,hR,hr⟩ := ih _ lt (fun e he ↦ hF e (mem_sdiff.mp he).1)
        (fun L hL ↦ ht L (hL.trans sub))
      obtain ⟨hU,hc⟩ := pack_lift hP hR hd
      exact ⟨_,hU,by omega⟩
    · obtain ⟨P,hP,hpack,hmax⟩ := exists_max_packing 5 (blocks F)
      have dense (b) (hb : b ∈ (blocks F).biUnion (powersetCard 2)) :
          8 ≤ ((blocks F).filter (b ⊆ ·)).card := by
        by_contra! h
        exact peel (link F hF b hb (by omega))
      have hs := small_support_of_dense_links (fun _ h ↦ block_size h)
        (block_density ht) dense
      have hg := density_eight (fun _ h ↦ block_size h) hmax hs
      exact ⟨P,toPack hP hpack,strong_of_sparse hF hmax (by omega)⟩

end Erdos719.Ten
