module

public import Erdos719.TenPacking
public import Erdos719.RankThreeClosing

@[expose] public section

namespace Erdos719.Ten

open Finset Erdos719Prep RankThreeClosing

abbrev Fam := Family 10

theorem primal_dual (H : Fam) : complHypergraph (blocks H) = uncovered 3 7 H := by
  ext T
  rw [mem_complHypergraph, mem_uncovered_iff]
  simp only [blocks, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨hc, hs⟩
    have := complSet_card T
    exact ⟨by omega, by simpa using
      (powersetCard_subset_iff_missingCompl_avoids (r := 3) (by decide) hc).mp hs⟩
  · rintro ⟨hc, hs⟩
    have hc' : (complSet T).card = 4 := by rw [complSet_card,hc]
    exact ⟨hc', (powersetCard_subset_iff_missingCompl_avoids (r := 3) (by decide) hc').mpr
      (by simpa using hs)⟩

theorem toPack {H P : Fam} (h : P ⊆ blocks H) (hp : Packing 5 P) : Pack H P := by
  refine ⟨h, fun a ha b hb hn ↦ ?_⟩
  change Disjoint _ _
  rw [disjoint_powersetCard_iff_card_inter_lt]
  have := hp a ha b hb hn
  omega

theorem primal_bound (H : Fam) (t : ℕ) :
    PackingBound 7 (uncovered 3 7 H) t ↔ PackingBound 5 (blocks H) t := by
  rw [← primal_dual]
  constructor
  · intro ht P hP hp
    obtain ⟨hc,_,h⟩ := QuadFinite.packing_compl (w := 4) (by decide : 4 ≤ 10)
      (fun a ha ↦ block_size (hP ha)) hp
    rw [← hc]
    exact ht _ (image_subset_image hP) h
  · intro ht P hP hp
    have h6 (a) (ha : a ∈ P) : a.card = 6 := by
      have ha' := hP ha
      rw [primal_dual] at ha'
      exact uncovered_isUniform (r := 3) (k := 7) H a ha'
    obtain ⟨hc,_,h⟩ := QuadFinite.packing_compl (w := 6) (by decide : 6 ≤ 10)
      h6 hp
    rw [← hc]
    exact ht _ (by
      intro q hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      exact mem_complHypergraph.mp (hP ha)) h

theorem block_density {H : Fam} {t : ℕ} (ht : PackingBound 5 (blocks H) t) :
    (blocks H).card ≤ 7 * t := by
  have h := ExcessR3.density_r3_n10 (uncovered_isUniform (r := 3) (k := 7) H) ((primal_bound H t).mpr ht)
  rwa [← primal_dual, complHypergraph, card_image_of_injective _ (complSet_injective 10)] at h

/-- Count a uniform layer of subsets by the blocks containing them. -/
theorem shadow_incidence {n d : ℕ} {G : Family n} (hu : ∀ Q ∈ G, Q.card = d) (k : ℕ) :
    ∑ b ∈ G.biUnion (powersetCard k), (G.filter (b ⊆ ·)).card = G.card * d.choose k := by
  classical
  let L := G.biUnion (powersetCard k)
  change ∑ b ∈ L, (G.filter (b ⊆ ·)).card = _
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro Q hQ
  rw [← card_filter]
  have eq : L.filter (· ⊆ Q) = Q.powersetCard k := by
    ext b
    constructor
    · intro h
      obtain ⟨A,_,ha⟩ := mem_biUnion.mp (mem_filter.mp h).1
      exact mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(mem_powersetCard.mp ha).2⟩
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q,hQ,h⟩,(mem_powersetCard.mp h).1⟩
  rw [eq,card_powersetCard,hu Q hQ]

/-- If every used pair supports eight blocks, at most eight vertices can occur. -/
theorem small_support_of_dense_links {G : Fam} (hu : ∀ Q ∈ G, Q.card = 4)
    (hg : G.card ≤ 35)
    (hd : ∀ b ∈ G.biUnion (powersetCard 2), 8 ≤ (G.filter (b ⊆ ·)).card) :
    (G.biUnion id).card ≤ 8 := by
  classical
  let E := G.biUnion (powersetCard 2)
  let V := G.biUnion id
  have esize {b} (hb : b ∈ E) : b.card = 2 := by
    obtain ⟨Q,_,h⟩ := mem_biUnion.mp hb
    exact (mem_powersetCard.mp h).2
  have hsum := shadow_incidence hu 2
  have hE : E.card ≤ 26 := by
    have h := sum_le_sum (s := E) (f := fun _ ↦ 8) hd
    change ∑ b ∈ E, (G.filter (b ⊆ ·)).card = G.card * 6 at hsum
    simp only [sum_const, smul_eq_mul] at h
    omega
  let ep := fun x : Fin 10 ↦ E.filter (x ∈ ·)
  have degree (x) (hx : x ∈ V) : 6 ≤ (ep x).card := by
    obtain ⟨Q,hQ,hxQ⟩ := mem_biUnion.mp hx
    change x ∈ Q at hxQ
    obtain ⟨b,hxb,hbQ,hb2⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hxQ)
      (by simp : ({x} : Finset _).card ≤ 2) (by rw [hu Q hQ]; decide)
    have hxb' := singleton_subset_iff.mp hxb
    have hb : b ∈ E := mem_biUnion.mpr ⟨Q,hQ,mem_powersetCard.mpr ⟨hbQ,hb2⟩⟩
    let B := G.filter (b ⊆ ·)
    let W := (B.biUnion id) \ b
    have hf (A) (ha : A ∈ B) : A \ b ∈ W.powersetCard 2 := by
      obtain ⟨hA,hbA⟩ := mem_filter.mp ha
      refine mem_powersetCard.mpr ⟨fun z hz ↦ mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨A,ha,(mem_sdiff.mp hz).1⟩,(mem_sdiff.mp hz).2⟩,?_⟩
      rw [card_sdiff_of_subset hbA,hu A hA,hb2]
    have hcnt := card_le_card_of_injOn (fun A ↦ A \ b) hf (by
      intro A ha A' ha' eq
      dsimp only at eq
      calc A = (A \ b) ∪ b := (sdiff_union_of_subset (mem_filter.mp ha).2).symm
           _ = (A' \ b) ∪ b := by rw [eq]
           _ = A' := sdiff_union_of_subset (mem_filter.mp ha').2)
    rw [card_powersetCard] at hcnt
    have hw : 5 ≤ W.card := by
      by_contra! h
      have hh := Nat.choose_le_choose 2 (show W.card ≤ 4 by omega)
      have := hd b hb
      change 8 ≤ B.card at this
      change W.card.choose 2 ≤ 6 at hh
      omega
    let L := W.image (fun z ↦ ({x,z} : Finset _))
    have hxW : x ∉ W := fun hxW ↦ (mem_sdiff.mp hxW).2 hxb'
    have hL : L.card = W.card := by
      apply card_image_of_injOn
      intro z hz y hy he
      dsimp only at he
      have hz' : z ≠ x := fun h ↦ hxW (h ▸ hz)
      have hm : z ∈ ({x,y} : Finset _) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      simpa [hz'] using hm
    have hn : b ∉ L := by
      rintro h
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact (mem_sdiff.mp hz).2 (he ▸ mem_insert_of_mem (mem_singleton_self z))
    have sub : insert b L ⊆ ep x := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨hb,hxb'⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      obtain ⟨A,hA,hzA⟩ := mem_biUnion.mp (mem_sdiff.mp hz).1
      have hzx : x ≠ z := fun h ↦ hxW (h ▸ hz)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨A,(mem_filter.mp hA).1,mem_powersetCard.mpr
        ⟨insert_subset ((mem_filter.mp hA).2 hxb') (singleton_subset_iff.mpr hzA),card_pair hzx⟩⟩,by simp⟩
    have := card_le_card sub
    rw [card_insert_of_notMem hn,hL] at this
    omega
  have h := sum_le_sum (s := V) (f := fun _ ↦ 6) degree
  have heq : ∑ x ∈ V, (ep x).card = E.card * 2 := by
    simp only [ep,card_filter]
    rw [sum_comm]
    apply sum_const_nat
    intro b hb
    rw [← card_filter]
    have hh : V.filter (· ∈ b) = b := by
      ext x
      obtain ⟨Q,hQ,hbQ⟩ := mem_biUnion.mp hb
      exact mem_filter.trans ⟨And.right,fun hx ↦ ⟨mem_biUnion.mpr
        ⟨Q,hQ,(mem_powersetCard.mp hbQ).1 hx⟩,hx⟩⟩
    rw [hh,esize hb]
  simp only [sum_const,smul_eq_mul] at h
  change V.card ≤ 8
  omega

end Erdos719.Ten
