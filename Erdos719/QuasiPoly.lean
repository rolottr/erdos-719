module

public import Erdos719.CubicCone
public import Erdos719.ThreeRGe8

@[expose] public section

/-!
# A quasi-polynomial cone for Erdős 719

The proof uses packing geometry, pair reduction and an omission experiment.
A single variable retention probability handles all intermediate classes.
-/

namespace Erdos719

/-- Smallest rank with a nontrivial quasi-polynomial range. -/
def quasiPolyMinRank : ℕ := 2 ^ 1536

/-- Integral degree parameter for the quasi-polynomial range. -/
def quasiPolyExp (r : ℕ) : ℕ :=
  if quasiPolyMinRank ≤ r then Nat.log 2 r / 512 else 0

namespace QuasiPoly

open Finset Erdos719.Cubic Erdos719.ThreeRGe8

private lemma share_face_iff_exists_swap {n r : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = r + 1) (hB : B.card = r + 1) (hne : A ≠ B) :
    ¬ Disjoint (A.powersetCard r) (B.powersetCard r) ↔
      ∃ u ∈ A, ∃ x ∉ A, B = insert x (A.erase u) := by
  constructor
  · intro hnd
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e, heA, heB⟩
    rcases Finset.mem_powersetCard.mp heA with ⟨heA_sub, he_card⟩
    rcases Finset.mem_powersetCard.mp heB with ⟨heB_sub, _⟩
    have hsdiffA : (A \ e).card = 1 := by rw [Finset.card_sdiff_of_subset heA_sub, hA, he_card]; omega
    have hsdiffB : (B \ e).card = 1 := by rw [Finset.card_sdiff_of_subset heB_sub, hB, he_card]; omega
    rcases Finset.card_eq_one.mp hsdiffA with ⟨u, hu⟩
    rcases Finset.card_eq_one.mp hsdiffB with ⟨x, hx⟩
    have huA : u ∈ A := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
    have hue : u ∉ e := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
    have hxB : x ∈ B := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
    have hxe : x ∉ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
    have he_eq : e = A.erase u := by
      ext y; simp only [Finset.mem_erase]
      constructor
      · intro hy; exact ⟨fun h ↦ hue (h ▸ hy), heA_sub hy⟩
      · rintro ⟨hyu, hyA⟩; by_contra hye
        have : y ∈ A \ e := Finset.mem_sdiff.mpr ⟨hyA, hye⟩
        rw [hu, Finset.mem_singleton] at this; exact hyu this
    have hB_eq : B = insert x e := by
      ext y; simp only [Finset.mem_insert]
      constructor
      · intro hyB
        by_cases hye : y ∈ e
        · exact Or.inr hye
        · have : y ∈ B \ e := Finset.mem_sdiff.mpr ⟨hyB, hye⟩
          rw [hx, Finset.mem_singleton] at this; exact Or.inl this
      · rintro (rfl | hye); exact hxB; exact heB_sub hye
    have hxA : x ∉ A := by
      intro hxA
      have hxu : x = u := by
        have : x ∈ A \ e := Finset.mem_sdiff.mpr ⟨hxA, hxe⟩
        rw [hu, Finset.mem_singleton] at this; exact this
      apply hne; rw [hB_eq, he_eq, hxu, Finset.insert_erase huA]
    exact ⟨u, huA, x, hxA, by rw [hB_eq, he_eq]⟩
  · rintro ⟨u, huA, x, _, rfl⟩
    refine Finset.not_disjoint_iff.mpr ⟨A.erase u, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset u A, by rw [Finset.card_erase_of_mem huA, hA]; omega⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_insert x (A.erase u), by rw [Finset.card_erase_of_mem huA, hA]; omega⟩

private lemma share_face_iff_card_inter {n r : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = r + 1) (hB : B.card = r + 1) (hne : A ≠ B) :
    ¬ Disjoint (A.powersetCard r) (B.powersetCard r) ↔ (A ∩ B).card = r := by
  constructor
  · intro hnd
    rcases (share_face_iff_exists_swap hA hB hne).mp hnd with ⟨u, huA, x, hxA, rfl⟩
    have heq : A ∩ insert x (A.erase u) = A.erase u := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hyA, rfl | ⟨hyu, _⟩⟩
        · exact (hxA hyA).elim
        · exact ⟨hyu, hyA⟩
      · rintro ⟨hyu, hyA⟩; exact ⟨hyA, Or.inr ⟨hyu, hyA⟩⟩
    rw [heq, Finset.card_erase_of_mem huA, hA]; omega
  · intro hcard
    exact Finset.not_disjoint_iff.mpr ⟨A ∩ B,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcard⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard⟩⟩

private lemma sum_bool_prod_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (S : Finset ι) (f : ι → Bool) :
    ∑ b : ι → Bool, (if ∀ i ∈ S, b i = f i then ∏ i : ι, (if b i then q i else 1 - q i) else 0) =
      ∏ i ∈ S, (if f i then q i else 1 - q i) := by
  let g : ι → Bool → ℝ := fun i x ↦
    if i ∈ S then (if x = f i then (if x then q i else 1 - q i) else 0)
    else (if x then q i else 1 - q i)
  have hlhs : ∀ b : ι → Bool,
      (if ∀ i ∈ S, b i = f i then ∏ i : ι, (if b i then q i else 1 - q i) else 0) =
      ∏ i : ι, g i (b i) := by
    intro b
    by_cases h : ∀ i ∈ S, b i = f i
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      by_cases hi : i ∈ S
      · simp only [hi, h i hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
      push Not at h
      obtain ⟨i₀, hi₀S, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀S, hne])
  simp_rw [hlhs, ← Fintype.prod_sum]
  have hterm : ∀ i : ι, (∑ x : Bool, g i x) =
      if i ∈ S then (if f i then q i else 1 - q i) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    dsimp only [g]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      cases hfi : f i <;> simp
    · simp [hi]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i; simp

private lemma inter_mem_powersetCard_of_share {n r : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = r + 1) (hB : B.card = r + 1) (hne : A ≠ B)
    (hnd : ¬ Disjoint (A.powersetCard r) (B.powersetCard r)) :
    A ∩ B ∈ A.powersetCard r ∧ A ∩ B ∈ B.powersetCard r := by
  have hc := (share_face_iff_card_inter hA hB hne).mp hnd
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hc⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩⟩

private lemma twoBridge_decomp {n r : ℕ} (hr : 1 ≤ r) {C₁ C₂ B : Finset (Fin n)}
    (hC₁ : C₁.card = r + 1) (hC₂ : C₂.card = r + 1) (hB : B.card = r + 1)
    (h12 : C₁ ≠ C₂) (hdisj12 : Disjoint (C₁.powersetCard r) (C₂.powersetCard r))
    (hB1 : B ≠ C₁) (hB2 : B ≠ C₂)
    (hnd1 : ¬ Disjoint (B.powersetCard r) (C₁.powersetCard r))
    (hnd2 : ¬ Disjoint (B.powersetCard r) (C₂.powersetCard r)) :
    (C₁ ∩ C₂).card = r - 1 ∧ (C₁ \ C₂).card = 2 ∧ (C₂ \ C₁).card = 2 ∧
    ∃ x ∈ C₁ \ C₂, ∃ y ∈ C₂ \ C₁, B = insert x (insert y (C₁ ∩ C₂)) := by
  have h1 : (B ∩ C₁).card = r := (share_face_iff_card_inter hB hC₁ hB1).mp hnd1
  have h2 : (B ∩ C₂).card = r := (share_face_iff_card_inter hB hC₂ hB2).mp hnd2
  have h12_lt : (C₁ ∩ C₂).card ≤ r - 1 := by
    by_contra hgt
    have hge : r ≤ (C₁ ∩ C₂).card := by omega
    have hle : (C₁ ∩ C₂).card ≤ r + 1 := (Finset.card_le_card Finset.inter_subset_left).trans hC₁.le
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hreq : (C₁ ∩ C₂).card = r := by omega
      exact (share_face_iff_card_inter hC₁ hC₂ h12).mpr hreq hdisj12
    · have ea := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega : C₁.card ≤ (C₁ ∩ C₂).card)
      have eb := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega : C₂.card ≤ (C₁ ∩ C₂).card)
      exact h12 (ea.symm.trans eb)
  have hsub_u : (B ∩ C₁) ∪ (B ∩ C₂) ⊆ B := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hu_le : ((B ∩ C₁) ∪ (B ∩ C₂)).card ≤ r + 1 := (Finset.card_le_card hsub_u).trans hB.le
  have hinter_eq : (B ∩ C₁) ∩ (B ∩ C₂) = B ∩ (C₁ ∩ C₂) := by ext z; simp; tauto
  have hci : ((B ∩ C₁) ∩ (B ∩ C₂)).card ≤ (C₁ ∩ C₂).card := by
    rw [hinter_eq]; exact Finset.card_le_card Finset.inter_subset_right
  have hcu := Finset.card_union_add_card_inter (B ∩ C₁) (B ∩ C₂)
  have hC12_card : (C₁ ∩ C₂).card = r - 1 := by omega
  have hB12_card : (B ∩ (C₁ ∩ C₂)).card = r - 1 := by rw [← hinter_eq]; omega
  have hC12_sub_B : C₁ ∩ C₂ ⊆ B := by
    have heq : B ∩ (C₁ ∩ C₂) = C₁ ∩ C₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact heq ▸ Finset.inter_subset_left
  have hC1_sdiff : (C₁ \ C₂).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C₁ C₂
    omega
  have hC2_sdiff : (C₂ \ C₁).card = 2 := by
    have hcomm : (C₂ ∩ C₁).card = r - 1 := by rw [Finset.inter_comm]; exact hC12_card
    have := Finset.card_sdiff_add_card_inter C₂ C₁
    omega
  have hx_card : ((B ∩ C₁) \ (C₁ ∩ C₂)).card = 1 := by
    have hsub : C₁ ∩ C₂ ⊆ B ∩ C₁ := Finset.subset_inter hC12_sub_B Finset.inter_subset_left
    rw [Finset.card_sdiff_of_subset hsub, h1, hC12_card]; omega
  have hy_card : ((B ∩ C₂) \ (C₁ ∩ C₂)).card = 1 := by
    have hsub : C₁ ∩ C₂ ⊆ B ∩ C₂ := Finset.subset_inter hC12_sub_B Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset hsub, h2, hC12_card]; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hx_card
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hy_card
  have hx_m := Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)
  have hy_m := Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)
  have hxB : x ∈ B := (Finset.mem_inter.mp hx_m.1).1
  have hx1 : x ∈ C₁ := (Finset.mem_inter.mp hx_m.1).2
  have hx_not2 : x ∉ C₂ := fun h ↦ hx_m.2 (Finset.mem_inter.mpr ⟨hx1, h⟩)
  have hyB : y ∈ B := (Finset.mem_inter.mp hy_m.1).1
  have hy2 : y ∈ C₂ := (Finset.mem_inter.mp hy_m.1).2
  have hy_not1 : y ∉ C₁ := fun h ↦ hy_m.2 (Finset.mem_inter.mpr ⟨h, hy2⟩)
  have hxy : x ≠ y := fun h ↦ hy_not1 (h ▸ hx1)
  have hx_notI : x ∉ C₁ ∩ C₂ := hx_m.2
  have hy_notI : y ∉ C₁ ∩ C₂ := hy_m.2
  have hsub_ins : insert x (insert y (C₁ ∩ C₂)) ⊆ B :=
    Finset.insert_subset hxB (Finset.insert_subset hyB hC12_sub_B)
  have hcard_ins : (insert x (insert y (C₁ ∩ C₂))).card = r + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx_notI]),
      Finset.card_insert_of_notMem hy_notI, hC12_card]
    omega
  have hBeq : B = insert x (insert y (C₁ ∩ C₂)) :=
    (Finset.eq_of_subset_of_card_le hsub_ins (by omega)).symm
  exact ⟨hC12_card, hC1_sdiff, hC2_sdiff, x, Finset.mem_sdiff.mpr ⟨hx1, hx_not2⟩,
    y, Finset.mem_sdiff.mpr ⟨hy2, hy_not1⟩, hBeq⟩

private def nbr {n : ℕ} (r : ℕ) (P : Finset (Finset (Fin n))) (B : Finset (Fin n)) :=
  P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)

private lemma baseEq {n r : ℕ} (P : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hb : B.card = r+1) (hn : B ∉ P) :
    ((P.biUnion fun C ↦ C.powersetCard r) ∩ B.powersetCard r).card = (nbr r P B).card := by
  let T := nbr r P B
  have hh : ∀ C ∈ T, B ∩ C ∈ B.powersetCard r ∧ B ∩ C ∈ C.powersetCard r := by
    intro C hc
    obtain ⟨hC,hnd⟩ := mem_filter.mp hc
    exact inter_mem_powersetCard_of_share hb (hp C hC) (fun h ↦ hn (h ▸ hC)) hnd
  have hi : Set.InjOn (fun C ↦ B ∩ C) T := by
    intro C hc D hd' heq
    change B ∩ C = B ∩ D at heq
    by_contra hne
    exact disjoint_left.mp (hd (mem_filter.mp hc).1 (mem_filter.mp hd').1 hne)
      (hh C hc).2 (heq.symm ▸ (hh D hd').2)
  rw [← card_image_of_injOn hi]
  congr 1
  ext f
  constructor
  · intro h
    obtain ⟨hf,hfb⟩ := mem_inter.mp h
    obtain ⟨C,hC,hfc⟩ := mem_biUnion.mp hf
    have hc : C ∈ T := mem_filter.mpr ⟨hC,not_disjoint_iff.mpr ⟨f,hfb,hfc⟩⟩
    exact mem_image.mpr ⟨C,hc,(eq_of_subset_of_card_le
      (subset_inter (mem_powersetCard.mp hfb).1 (mem_powersetCard.mp hfc).1)
      (by rw [(mem_powersetCard.mp (hh C hc).1).2,(mem_powersetCard.mp hfb).2])).symm⟩
  · intro h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨C,(mem_filter.mp hc).1,(hh C hc).2⟩,(hh C hc).1⟩

/- Three centers determine a bridge. Conflict counts by common centers. -/

private lemma threeUnique {n r : ℕ} (hr : 1 ≤ r) (P : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    {B D : Finset (Fin n)} (hb : B.card = r+1) (hd' : D.card = r+1)
    (hn : B ∉ P) (hn' : D ∉ P)
    (h3 : 3 ≤ (nbr r P B ∩ nbr r P D).card) : B = D := by
  apply eq_of_subset_of_card_le _ (by omega)
  intro x hx
  let T := nbr r P B ∩ nbr r P D
  have he : B.erase x ∈ B.powersetCard r := mem_powersetCard.mpr
    ⟨erase_subset _ _,by rw [card_erase_of_mem hx,hb]; omega⟩
  have hs : ∀ C ∈ T, x ∉ C → B.erase x ∈ C.powersetCard r := by
    intro C hc hxc
    obtain ⟨hC,hnd⟩ := mem_filter.mp (mem_inter.mp hc).1
    have hh := inter_mem_powersetCard_of_share hb (hp C hC) (fun h ↦ hn (h ▸ hC)) hnd
    have hsub : B ∩ C ⊆ B.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun h ↦ hxc (h ▸ (mem_inter.mp hy).2),(mem_inter.mp hy).1⟩
    rw [← eq_of_subset_of_card_le hsub (by
      rw [(mem_powersetCard.mp he).2,(mem_powersetCard.mp hh.1).2])]
    exact hh.2
  have hsmall : (T.filter fun C ↦ x ∉ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro C hC E hE
    obtain ⟨hc,hnc⟩ := mem_filter.mp hC
    obtain ⟨he',hne⟩ := mem_filter.mp hE
    by_contra h
    exact disjoint_left.mp (hd (mem_filter.mp (mem_inter.mp hc).1).1
      (mem_filter.mp (mem_inter.mp he').1).1 h) (hs C hc hnc) (hs E he' hne)
  have hlarge : 1 < (T.filter fun C ↦ x ∈ C).card := by
    have h := card_filter_add_card_filter_not (s := T) (fun C ↦ x ∈ C)
    change 3 ≤ T.card at h3
    omega
  obtain ⟨C,hC,E,hE,hne⟩ := one_lt_card.mp hlarge
  obtain ⟨hc,hxc⟩ := mem_filter.mp hC
  obtain ⟨he',hxe⟩ := mem_filter.mp hE
  obtain ⟨hc',hcD⟩ := mem_filter.mp (mem_inter.mp hc).2
  obtain ⟨he'',heD⟩ := mem_filter.mp (mem_inter.mp he').2
  obtain ⟨_,_,_,a,_,b,_,h⟩ := twoBridge_decomp hr (hp C hc') (hp E he'') hd' hne
    (hd hc' he'' hne) (fun h ↦ hn' (h ▸ hc')) (fun h ↦ hn' (h ▸ he'')) hcD heD
  rw [h]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hxc,hxe⟩))

/- Expose the complement of the closed neighborhood. Small fibers are
charged to sets containing the vertex, large ones to addable neighbors. -/
private lemma independent {α : Type} [DecidableEq α] (S : Finset α)
    (a : α → α → Prop) [DecidableRel a]
    (sym : ∀ x y, a x y → a y x) (irr : ∀ x, ¬ a x x)
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x y → a x z → ¬ a y z)
    {h D : ℕ} (hd : h * (2^h + 1) ≤ D)
    (deg : ∀ v ∈ S, (S.filter (a v)).card ≤ D) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ a x y) ∧ h*S.card ≤ 3*D*I.card := by
  let F := S.powerset.filter fun (I : Finset α) ↦ ∀ x ∈ I, ∀ y ∈ I, ¬ a x y
  let A := fun v ↦ F.filter fun I ↦ v ∈ I
  let B := fun v ↦ F.filter fun I ↦ ∀ y ∈ I, ¬ a v y
  have sub : ∀ I ∈ F, I ⊆ S := fun _ hi ↦ mem_powerset.mp (mem_filter.mp hi).1
  have add : ∀ v ∈ S, ∀ I ∈ B v, insert v I ∈ A v := by
    intro v hv I hi
    obtain ⟨hf,hb⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv (sub I hf)),?_⟩,
      mem_insert_self _ _⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hy with rfl|hy1
    · exact irr _
    · exact hb _ hy1
    · exact fun h ↦ hb _ hx1 (sym _ _ h)
    · exact (mem_filter.mp hf).2 _ hx1 _ hy1
  have toggle : ∀ v ∈ S, (B v).card ≤ 2*(A v).card := by
    intro v hv
    have hs : B v ⊆ A v ∪ (A v).image (fun I ↦ I.erase v) := by
      intro I hi
      by_cases h : v ∈ I
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,add v hv I hi,erase_insert h⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by have := card_image_le (s := A v) (f := fun I ↦ I.erase v); omega))
  let N := fun v ↦ S.filter (a v)
  have localBound : ∀ v ∈ S, h*F.card ≤ D*(A v).card + ∑ w ∈ N v, 2*(A w).card := by
    intro v hv
    let W := fun I ↦ (N v).filter fun w ↦ I ∈ B w
    let L := F.filter fun I ↦ v ∉ I ∧ (W I).card < h
    let g := fun I ↦ insert v (I \ N v)
    have maps : ∀ I ∈ L, g I ∈ A v := by
      intro I hi
      have hf := (mem_filter.mp hi).1
      apply add v hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (sub I hf)),
        fun x hx y hy ↦ (mem_filter.mp hf).2 x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩,?_⟩
      exact fun y hy ha ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sub I hf (mem_sdiff.mp hy).1,ha⟩)
    have small : L.card ≤ (A v).card * 2^h := by
      rw [card_eq_sum_card_fiberwise (show Set.MapsTo g ↑L ↑(A v) from fun i hi ↦ maps i hi),
        ← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro J _
      let T := L.filter fun I ↦ g I = J
      rcases T.eq_empty_or_nonempty with ht|⟨I,hi⟩
      · change T.card ≤ _
        rw [ht,card_empty]; exact Nat.zero_le _
      have out : ∀ K ∈ T, K \ N v = J.erase v := by
        intro K hk
        obtain ⟨hl,he⟩ := mem_filter.mp hk
        rw [← he]
        exact (erase_insert (show v ∉ K \ N v from fun e ↦
          (mem_filter.mp hl).2.1 (mem_sdiff.mp e).1)).symm
      have inside : ∀ K ∈ T, K ∩ N v ⊆ W I := by
        intro K hk w hw
        obtain ⟨hwk,hn⟩ := mem_inter.mp hw
        obtain ⟨hws,ha⟩ := mem_filter.mp hn
        have hf := (mem_filter.mp (mem_filter.mp hi).1).1
        refine mem_filter.mpr ⟨hn,mem_filter.mpr ⟨hf,?_⟩⟩
        intro y hy
        by_cases e : y ∈ N v
        · exact tri v hv w hws y (sub I hf hy) ha (mem_filter.mp e).2
        have ey : y ∈ K \ N v := by rw [out K hk,← out I hi]; exact mem_sdiff.mpr ⟨hy,e⟩
        exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hk).1).1).2 w hwk y (mem_sdiff.mp ey).1
      refine le_trans (card_le_card_of_injOn (s := T) (t := (W I).powerset)
        (fun K ↦ K ∩ N v) (fun K hk ↦ mem_powerset.mpr (inside K hk)) ?_) ?_
      · intro K hk M hm eq
        have eo := (out K hk).trans (out M hm).symm
        change K ∩ N v = M ∩ N v at eq
        exact (sdiff_union_inter K (N v)).symm.trans (by rw [eo,eq,sdiff_union_inter])
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp (mem_filter.mp hi).1).2.2.le
    have big : h*F.card ≤ h*(A v).card + h*L.card + ∑ I ∈ F, (W I).card := by
      simp only [A,L,card_filter,mul_sum,← sum_add_distrib]
      rw [mul_comm h,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro I _
      change h ≤ _ + (W I).card
      by_cases hv : v ∈ I
      · simp [hv]
      by_cases hw : (W I).card < h
      · simp [hv,hw]
      simp [hv,hw,le_of_not_gt hw]
    have swap : (∑ I ∈ F, (W I).card) ≤ ∑ w ∈ N v, 2*(A w).card := by
      simp only [W,card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro w hw
      have hs : B w ⊆ F := filter_subset _ _
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
      exact toggle w (mem_filter.mp hw).1
    exact big.trans (add_le_add (by
      linarith only [Nat.mul_le_mul_left h small,Nat.mul_le_mul_right (A v).card hd]) swap)
  obtain ⟨I,hi,hm⟩ := F.exists_max_image card ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  refine ⟨I,sub I hi,(mem_filter.mp hi).2,?_⟩
  have total : (∑ v ∈ S, (A v).card) ≤ F.card * I.card := by
    simp only [A,card_filter]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro J hj
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub J hj)]
    exact hm J hj
  have double : (∑ v ∈ S, ∑ w ∈ N v, 2*(A w).card) ≤ D*(2*(F.card*I.card)) := by
    simp only [N,sum_filter]
    rw [sum_comm]
    refine le_trans (b := ∑ w ∈ S, D*(2*(A w).card)) ?_ ?_
    · apply sum_le_sum
      intro w hw
      rw [← sum_filter,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (show _ ⊆ N w from
        fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).1,sym _ _ (mem_filter.mp hv).2⟩)).trans
        (deg w hw))
    simp only [← mul_sum]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)
  have hsum := sum_le_sum localBound
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hsum
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ⟨I,hi⟩ : 0 < F.card)
  linarith only [hsum,double,Nat.mul_le_mul_left D total]

/- Weighted incidence bound used for both the deletion rows and the non-base faces. -/
private lemma weightedCover {α β : Type} (s : Finset α) (u : Finset β)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (R : α → β → Prop) [∀ i, DecidablePred (R i)]
    (b : ℝ) (hc : ∀ x ∈ u, ∃ i ∈ s, R i x)
    (hb : ∀ i ∈ s, (∑ x ∈ u with R i x, w x) ≤ b) :
    ∑ x ∈ u, w x ≤ s.card*b := by
  refine le_trans (b := ∑ i ∈ s, ∑ x ∈ u with R i x, w x) ?_
    ((sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,hr⟩ := hc x hx
  exact le_trans (by simp [hr]) (single_le_sum
    (f := fun j ↦ if R j x then w x else 0) (fun _ _ ↦ by split <;> simp [hw]) hi)

private def edge {n : ℕ} (r : ℕ) (B C : Finset (Fin n)) :=
  B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)

private lemma flipEdge {n r : ℕ} {B C : Finset (Fin n)} (e : edge r B C) : edge r C B :=
  ⟨e.1.symm,fun h ↦ e.2 h.symm⟩

/- A common neighbor either shares the deletion row or uses the same added point. -/
private lemma common {n r : ℕ} (hr : 2 ≤ r) (C B₁ : Finset (Fin n))
    (hC_card : C.card = r+1) (hc : B₁.card = r+1) (ha : edge r B₁ C)
    (E : Finset (Finset (Fin n))) (hB_card : ∀ b ∈ E, b.card = r+1)
    (w : Finset (Fin n) → ℝ)
    {D q : ℝ} (hq : 0 ≤ q) (hb : ∀ b ∈ E, w b ≤ q)
    (hD : ∀ e ∈ C.powersetCard r, (∑ b ∈ E with e ∈ b.powersetCard r, w b) ≤ D)
    (he : ∀ b ∈ E, edge r B₁ b ∧ edge r b C) :
    ∑ b ∈ E, w b ≤ D+r*q := by
    obtain ⟨hB1C_ne,hnd_k⟩ := ha
    rcases (share_face_iff_exists_swap hC_card hc hB1C_ne.symm).mp (fun h ↦ hnd_k h.symm) with
      ⟨i, hiC, u, huC, hB₁_eq⟩
    let S_face := E.filter fun B₂ ↦ C.erase i ∈ B₂.powersetCard r
    let S_apex := (C.erase i).image fun j ↦ insert u (C.erase j)
    have hsub : E ⊆ S_face ∪ S_apex := by
      intro B₂ hB₂E
      obtain ⟨⟨hne12,hnd12⟩,hB2C_ne,hnd2C⟩ := he B₂ hB₂E
      rcases (share_face_iff_exists_swap hC_card (hB_card B₂ hB₂E) hB2C_ne.symm).mp (fun h ↦ hnd2C h.symm) with
        ⟨j, hjC, v, hvC, hB₂_eq⟩
      by_cases hij : j = i
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB₂E, ?_⟩)
        rw [hB₂_eq, hij, Finset.mem_powersetCard]
        exact ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem hiC, hC_card]; omega⟩
      · have huv : v = u := by
          by_contra hne_uv
          have hinter : B₁ ∩ B₂ ⊆ (C.erase i).erase j := by
            intro y hy
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
            rw [hB₁_eq] at h1; rw [hB₂_eq] at h2
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · rcases Finset.mem_insert.mp h2 with h | h2'
              · exact (hne_uv h.symm).elim
              · exact (huC (Finset.mem_of_mem_erase h2')).elim
            · rcases Finset.mem_insert.mp h2 with rfl | h2'
              · exact (hvC (Finset.mem_of_mem_erase h1')).elim
              · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2').1, h1'⟩
          have hrc := (share_face_iff_card_inter hc (hB_card B₂ hB₂E) hne12).mp hnd12
          have hle := Finset.card_le_card hinter
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, hjC⟩),
            Finset.card_erase_of_mem hiC, hC_card] at hle
          omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, hjC⟩, ?_⟩)
        rw [hB₂_eq, huv]
    have hf := hD (C.erase i) (mem_powersetCard.mpr ⟨erase_subset i C,
      by rw [card_erase_of_mem hiC,hC_card]; omega⟩)
    have hS_apex_le : S_apex.card ≤ r := by
      calc S_apex.card ≤ (C.erase i).card := Finset.card_image_le
        _ = r := by rw [Finset.card_erase_of_mem hiC, hC_card]; omega
    rw [← sum_filter_add_sum_filter_not E (fun b ↦ C.erase i ∈ b.powersetCard r)]
    refine add_le_add hf ?_
    apply (sum_le_sum (fun b h ↦ hb b (mem_filter.mp h).1)).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hq
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) hS_apex_le
    intro b h
    exact (mem_union.mp (hsub (mem_filter.mp h).1)).resolve_left fun h' ↦
      (mem_filter.mp h).2 (mem_filter.mp h').2

private lemma twoCount {n r : ℕ} (hr : 2 ≤ r) (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hB_card : ∀ B ∈ E, B.card = r+1) (hB_notP : ∀ B ∈ E, B ∉ P)
    (B₁ : Finset (Fin n)) :
    let S := fun j ↦ E.filter fun B ↦
      B₁ ≠ B ∧ ¬ Disjoint (B₁.powersetCard r) (B.powersetCard r) ∧
        (nbr r P B₁ ∩ nbr r P B).card = j
    (S 2).card ≤ 2*(nbr r P B₁).card^2 := by
  classical
  intro S
  let T := nbr r P B₁
  have many {α : Type} [DecidableEq α] (s : Finset α) (g : α → Finset (Finset (Fin n)))
      (u : Finset (Finset (Fin n))) (b : ℕ)
      (hs : u ⊆ s.biUnion g) (hg : ∀ a ∈ s, (g a).card ≤ b) :
      u.card ≤ s.card*b :=
    (card_le_card hs).trans (card_biUnion_le.trans
      ((sum_le_sum hg).trans (by rw [sum_const,smul_eq_mul])))
  · let g := fun t : Finset (Finset (Fin n)) ↦ E.filter fun B ↦ t ⊆ nbr r P B
    have hf : (T.powersetCard 2).card * 4 ≤ 2*T.card^2 := by
      rw [card_powersetCard,Nat.choose_two_right,sq]
      have := Nat.mul_le_mul_left T.card (Nat.sub_le T.card 1)
      omega
    refine le_trans (many _ g _ 4 ?_ ?_) hf
    · intro B hB
      obtain ⟨hb,_,_,h2⟩ := mem_filter.mp hB
      exact mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨inter_subset_left,h2⟩,
        mem_filter.mpr ⟨hb,inter_subset_right⟩⟩
    intro t ht'
    obtain ⟨hts,htc⟩ := mem_powersetCard.mp ht'
    obtain ⟨C,D,hne,rfl⟩ := card_eq_two.mp htc
    have hc := (mem_filter.mp (hts (mem_insert_self _ _))).1
    have hd' := (mem_filter.mp (hts (mem_insert_of_mem (mem_singleton_self D)))).1
    let img := ((C \ D) ×ˢ (D \ C)).image fun p ↦ insert p.1 (insert p.2 (C ∩ D))
    rcases (g {C,D}).eq_empty_or_nonempty with h|h
    · rw [h,card_empty]; omega
    have sub : ∀ B ∈ g {C,D}, B ∈ img ∧ img.card ≤ 4 := by
      intro B hB
      obtain ⟨hb,hs⟩ := mem_filter.mp hB
      obtain ⟨_,h1,h2,x,hx,y,hy,eq⟩ := twoBridge_decomp (by omega : 1 ≤ r)
        (hp C hc) (hp D hd') (hB_card B hb) hne (hd hc hd' hne)
        (fun h ↦ hB_notP B hb (h ▸ hc)) (fun h ↦ hB_notP B hb (h ▸ hd'))
        (mem_filter.mp (hs (mem_insert_self _ _))).2
        (mem_filter.mp (hs (mem_insert_of_mem (mem_singleton_self D)))).2
      exact ⟨mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,eq.symm⟩,
        card_image_le.trans (by rw [card_product,h1,h2])⟩
    obtain ⟨B,hB⟩ := h
    exact (card_le_card (show g {C,D} ⊆ img from fun b hb ↦ (sub b hb).1)).trans (sub B hB).2

/- U records shared-center neighbors and R records disjoint-center neighbors.
The three sums charge shared edges, excess degree and ordered triangles. -/
private noncomputable def loss {α : Type} [DecidableEq α] (T R U : α → Finset α)
    (D : ℕ) (v : Finset α → ℝ) (x : α) : ℝ :=
  (∑ y ∈ U x, v (T x ∪ T y)) +
  (∑ y ∈ R x, v (T x ∪ T y)) / D +
  ∑ y ∈ R x, ∑ z ∈ R x ∩ R y, v (T x ∪ T y ∪ T z)

private lemma prune {α : Type} [DecidableEq α] (E : Finset α) (T R U : α → Finset α)
    (a : α → α → Prop) [DecidableRel a] (sym : ∀ x y, a x y → a y x) (irr : ∀ x, ¬ a x x)
    (splitEdge : ∀ x ∈ E, ∀ y ∈ E, a x y → y ∈ R x ∨ y ∈ U x)
    {h D : ℕ} (hd : h*(2^h+1) ≤ D) (dp : 0 < D)
    (ω : α → Bool) {w : ℝ} (hw : 0 ≤ w)
    (v : Finset α → ℝ) (hv : ∀ s, v s = if ∀ i ∈ s, ω i = true then w else 0) :
    ∃ I ⊆ E, (∀ x ∈ I, ∀ i ∈ T x, ω i = true) ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ a x y) ∧
      (h:ℝ)*(∑ x ∈ E, (v (T x) - loss T R U D v x)) ≤ 3*D*(I.card:ℝ)*w := by
  classical
  let S := E.filter fun x ↦ loss T R U D v x < v (T x)
  have vn : ∀ s, 0 ≤ v s := by intro s; rw [hv]; split <;> simp [hw]
  have ln : ∀ x, 0 ≤ loss T R U D v x := by
    intro x
    exact add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ vn _)
      (div_nonneg (sum_nonneg fun _ _ ↦ vn _) (Nat.cast_nonneg _)))
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ vn _)
  have sel : ∀ x ∈ S, ∀ i ∈ T x, ω i = true := by
    intro x hx
    have hh := (ln x).trans_lt (mem_filter.mp hx).2
    rw [hv] at hh
    split at hh
    · assumption
    · exact (lt_irrefl _ hh).elim
  have low : ∀ x ∈ S,
      (∑ y ∈ U x, v (T x ∪ T y)) < w ∧
      (∑ y ∈ R x, v (T x ∪ T y)) / D < w ∧
      (∑ y ∈ R x, ∑ z ∈ R x ∩ R y, v (T x ∪ T y ∪ T z)) < w := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    rw [hv,ite_eq_left_iff.mpr fun e ↦ (e (sel x hx)).elim,loss] at hh
    have hu := sum_nonneg (s := U x) (fun y _ ↦ vn (T x ∪ T y))
    have hr := div_nonneg (sum_nonneg (s := R x) (fun y _ ↦ vn (T x ∪ T y))) (Nat.cast_nonneg D)
    have ht := sum_nonneg (s := R x) (fun y _ ↦ sum_nonneg (s := R x ∩ R y)
      (fun z _ ↦ vn (T x ∪ T y ∪ T z)))
    constructor; · linarith
    constructor <;> linarith
  have ev : ∀ x ∈ S, ∀ y ∈ S, v (T x ∪ T y) = w := by
    intro x hx y hy
    rw [hv]; exact ite_eq_left_iff.mpr fun e ↦ (e (forall_mem_union.mpr ⟨sel x hx,sel y hy⟩)).elim
  have ok : ∀ x ∈ S, ∀ y ∈ S, a x y → y ∈ R x := by
    intro x hx y hy e
    refine (splitEdge x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 e).resolve_right fun hu ↦ ?_
    exact (low x hx).1.not_ge ((ev x hx y hy).symm.trans_le
      (single_le_sum (f := fun z ↦ v (T x ∪ T z)) (fun _ _ ↦ vn _) hu))
  have tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x y → a x z → ¬ a y z := by
    intro x hx y hy z hz e f g
    apply (low x hx).2.2.not_ge
    refine le_trans ?_ (single_le_sum (f := fun y ↦ ∑ z ∈ R x ∩ R y, v (T x ∪ T y ∪ T z))
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ vn _) (ok x hx y hy e))
    refine le_trans ?_ (single_le_sum (f := fun z ↦ v (T x ∪ T y ∪ T z))
      (fun _ _ ↦ vn _) (mem_inter.mpr ⟨ok x hx z hz f,ok y hy z hz g⟩))
    rw [hv]; apply le_of_eq; symm; exact ite_eq_left_iff.mpr fun e ↦ (e (forall_mem_union.mpr ⟨forall_mem_union.mpr ⟨sel x hx,sel y hy⟩,sel z hz⟩)).elim
  have deg : ∀ x ∈ S, (S.filter (a x)).card ≤ D := by
    intro x hx
    have hs : S.filter (a x) ⊆ R x := fun y hy ↦ ok x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have hh := (div_lt_iff₀ (by exact_mod_cast dp : (0:ℝ) < D)).mp (low x hx).2.1
    have hl := (sum_le_sum_of_subset_of_nonneg (f := fun y ↦ v (T x ∪ T y)) hs
      (fun _ _ _ ↦ vn _)).trans_lt hh
    rw [sum_congr rfl (fun y hy ↦ ev x hx y (mem_filter.mp hy).1),sum_const,nsmul_eq_mul,
      mul_comm w] at hl
    exact Nat.cast_le.mp (lt_of_mul_lt_mul_right hl hw).le
  obtain ⟨I,hi,ha,hc⟩ := independent S a sym irr tri hd deg
  refine ⟨I,hi.trans (filter_subset _ _),fun x hx ↦ sel x (hi hx),ha,?_⟩
  have bound : (∑ x ∈ E, (v (T x) - loss T R U D v x)) ≤ S.card*w := by
    unfold S
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun x _ ↦ ?_
    split
    · exact (sub_le_self _ (ln x)).trans (by rw [hv]; split <;> simp [hw])
    · exact sub_nonpos.mpr (le_of_not_gt (by assumption))
  have hc' : (h:ℝ)*S.card ≤ 3*D*(I.card:ℝ) := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg h)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc' hw)

private lemma averageLoss {α β : Type} [DecidableEq α] [Fintype β]
    (T R U : α → Finset α) (D : ℕ) (v : β → Finset α → ℝ)
    (u : Finset α → ℝ) (hv : ∀ s, ∑ i, v i s = u s) (x : α) :
    ∑ i, loss T R U D (v i) x = loss T R U D u x := by
  simp only [loss,sum_add_distrib,← sum_div]
  congr 1
  · rw [sum_comm, sum_comm (s := univ) (t := R x)]
    simp_rw [hv]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  simp_rw [hv]

/- A surviving packing can replace at most the selected centers. Sum this
pointwise bound with the independent Boolean product weights. -/
private lemma sampleBound {n r h D : ℕ} (P Q E : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ Q \ P) (R U : Finset (Fin n) → Finset (Finset (Fin n)))
    (hs : ∀ x ∈ E, ∀ y ∈ E, edge r x y → y ∈ R x ∨ y ∈ U x)
    (hd : h*(2^h+1) ≤ D) (dp : 0 < D) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hl : ∀ x ∈ E, loss (nbr r P) R U D (fun s ↦ p^s.card) x ≤ p^(nbr r P x).card/2) :
    (h:ℝ)*((∑ x ∈ E, p^(nbr r P x).card)/2) ≤ 3*D*(p*P.card) := by
  classical
  have hB_Q : ∀ B ∈ E, B ∈ Q := fun _ h ↦ (mem_sdiff.mp (he h)).1
  have hB_notP : ∀ B ∈ E, B ∉ P := fun _ h ↦ (mem_sdiff.mp (he h)).2
  let T := nbr r P
  let w := fun ω : Finset (Fin n) → Bool ↦ ∏ i, if ω i then p else 1-p
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ prod_nonneg fun i _ ↦ by
    split <;> linarith
  let Rset := fun ω : Finset (Fin n) → Bool ↦ P.filter fun C ↦ ω C = true
  have marg : ∀ s : Finset (Finset (Fin n)),
      (∑ ω, if ∀ i ∈ s, ω i = true then w ω else 0) = p^s.card := by
    intro s
    simpa [w] using sum_bool_prod_filter (fun _ : Finset (Fin n) ↦ p) s (fun _ ↦ true)
  have hER : ∑ ω, w ω * ((Rset ω).card:ℝ) = p*P.card := by
    simp only [Rset,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    have h : ∀ C ∈ P, (∑ ω, w ω * ((if ω C = true then 1 else 0 : ℕ):ℝ)) = p := by
      intro C _
      simpa [mul_ite] using marg {C}
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
  let v := fun (ω : Finset (Fin n) → Bool) (s : Finset (Finset (Fin n))) ↦
    if ∀ i ∈ s, ω i = true then w ω else 0
  have point : ∀ ω, (h:ℝ)*(∑ x ∈ E, (v ω (T x) - loss T R U D (v ω) x)) ≤
      3*D*(w ω * (Rset ω).card) := by
    intro ω
    obtain ⟨I,hIsub,sel,hIind,hIcw⟩ := prune E T R U (edge r)
      (fun _ _ ↦ flipEdge) (fun _ e ↦ e.1 rfl) hs hd dp ω (hw_nonneg ω) (v ω) (fun _ ↦ by simp [v])
    let Rctr := Rset ω
    have hRctr_sub : Rctr ⊆ P := filter_subset _ _
    have hcross : ∀ X ∈ I, ∀ Y ∈ P \ Rctr, Disjoint (X.powersetCard r) (Y.powersetCard r) := by
      intro X hX Y hY
      by_contra hnd
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hY
      exact hn (mem_filter.mpr ⟨hy,sel X hX Y (mem_filter.mpr ⟨hy,hnd⟩)⟩)
    have hI_sub_Q : I ⊆ Q := fun B hB ↦ hB_Q B (hIsub hB)
    have hI_disj_P : Disjoint I (P \ Rctr) := by
      rw [Finset.disjoint_left]; intro B hBI hBP
      exact hB_notP B (hIsub hBI) (Finset.mem_sdiff.mp hBP).1
    have hpack_disj : IsFaceDisjoint r (I ∪ (P \ Rctr)) := by
      intro X hX Y hY hXY
      rcases Finset.mem_union.mp hX with hXI | hXP <;>
      rcases Finset.mem_union.mp hY with hYI | hYP
      · by_contra hnd; exact hIind X hXI Y hYI ⟨hXY, hnd⟩
      · exact hcross X hXI Y hYP
      · exact (hcross Y hYI X hXP).symm
      · exact hP_disj (mem_sdiff.mp hXP).1 (mem_sdiff.mp hYP).1 hXY
    have hI_le_R : I.card ≤ Rctr.card := by
      have hmax := hP_max (I ∪ (P \ Rctr)) (union_subset hI_sub_Q (sdiff_subset.trans hP_sub)) hpack_disj
      rw [card_union_of_disjoint hI_disj_P, card_sdiff_of_subset hRctr_sub] at hmax
      have := card_le_card hRctr_sub
      omega
    refine hIcw.trans ?_
    rw [mul_assoc,mul_comm (I.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hI_le_R)
      (hw_nonneg ω)) (by positivity)
  have hh := sum_le_sum (s := univ) (fun ω _ ↦ point ω)
  rw [← mul_sum,← mul_sum,hER,sum_comm] at hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hh
  rw [sum_div]
  apply sum_le_sum
  intro x hx
  rw [sum_sub_distrib,averageLoss T R U D v (fun s ↦ p^s.card) marg,
    show ∑ ω, v ω (T x) = p^(T x).card from marg _]
  unfold T
  linarith only [hl x hx]

/- One common center costs a factor of 1/p, two cost at most 2m²p in total. -/
private lemma shared {n r m : ℕ} (hr : 2 ≤ r) (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hc : ∀ B ∈ E, B.card = r+1) (ho : ∀ B ∈ E, B ∉ P)
    (h3 : ∀ B ∈ E, 3 ≤ (nbr r P B).card ∧ (nbr r P B).card ≤ m)
    {p a : ℝ} (pp : 0 < p) (p1 : p ≤ 1) (ap : 0 ≤ a)
    (ha : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (∑ b ∈ E with e ∈ b.powersetCard r, p^(nbr r P b).card) ≤ a)
    (hsmall : m*(a+r*p^3) ≤ p/8) (hs : 2*(m:ℝ)^2*p ≤ 1/8)
    (x : Finset (Fin n)) (hx : x ∈ E) (U : Finset (Finset (Fin n)))
    (hu : ∀ y ∈ U, y ∈ E ∧ edge r x y ∧ ¬ Disjoint (nbr r P x) (nbr r P y)) :
    ∑ y ∈ U, p^(nbr r P x ∪ nbr r P y).card ≤ p^(nbr r P x).card/4 := by
  classical
  let T := nbr r P
  let A := U.filter fun y ↦ (T x ∩ T y).card = 1
  let B := U.filter fun y ↦ ¬ (T x ∩ T y).card = 1
  have two : ∀ y ∈ B, (T x ∩ T y).card = 2 := by
    intro y hy
    obtain ⟨hyu,hne⟩ := mem_filter.mp hy
    obtain ⟨he,e,hnd⟩ := hu y hyu
    have hl : (T x ∩ T y).card < 3 := lt_of_not_ge fun hh ↦ e.1
      (threeUnique (by omega) P hp hd (hc x hx) (hc y he) (ho x hx) (ho y he) hh)
    obtain ⟨c,h1,h2⟩ := not_disjoint_iff.mp hnd
    have hh : 0 < (T x ∩ T y).card := card_pos.mpr ⟨c,mem_inter.mpr ⟨h1,h2⟩⟩
    omega
  have size : (B.card:ℝ) ≤ 2*(m:ℝ)^2 := by
    have hh := twoCount hr P E hp hd hc ho x
    refine Nat.cast_le.mpr (le_trans (card_le_card ?_) hh) |>.trans ?_
    · intro y hy
      obtain ⟨he,e,_⟩ := hu y (mem_filter.mp hy).1
      exact mem_filter.mpr ⟨he,e.1,e.2,two y hy⟩
    · exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (h3 x hx).2 2)
  have one : (∑ y ∈ A, p^(T y).card) ≤ p/8 := by
    refine le_trans (weightedCover (T x) A (fun y ↦ p^(T y).card) (fun _ ↦ by positivity)
      (fun C y ↦ C ∈ T y) (a+r*p^3) ?_ ?_) ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (h3 x hx).2) (by positivity)).trans hsmall)
    · intro y hy
      obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < (T x ∩ T y).card by rw [(mem_filter.mp hy).2]; decide)
      exact ⟨c,(mem_inter.mp hc').1,(mem_inter.mp hc').2⟩
    intro C hC
    obtain ⟨hcm,hnd⟩ := mem_filter.mp hC
    let V := A.filter fun y ↦ C ∈ T y
    have vs : V ⊆ E := fun y hy ↦ (hu y (mem_filter.mp (mem_filter.mp hy).1).1).1
    refine common hr C x (hp C hcm) (hc x hx) ⟨fun h ↦ ho x hx (h ▸ hcm),hnd⟩ V
      (fun b hb ↦ hc b (vs hb)) _ (by positivity)
      (fun b hb ↦ pow_le_pow_of_le_one pp.le p1 (h3 b (vs hb)).1) ?_ ?_
    · intro e he
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ vs)
        (fun _ _ _ ↦ by positivity)).trans (ha C hcm e he)
    · intro b hb
      exact ⟨(hu b (mem_filter.mp (mem_filter.mp hb).1).1).2.1,
        fun h ↦ ho b (vs hb) (h ▸ hcm),(mem_filter.mp (mem_filter.mp hb).2).2⟩
  have first : (∑ y ∈ A, p^(T x ∪ T y).card) ≤ p^(T x).card/8 := by
    apply le_of_mul_le_mul_right _ pp
    rw [sum_mul]
    refine le_trans (b := p^(T x).card*(∑ y ∈ A, p^(T y).card)) ?_
      (by linarith only [mul_le_mul_of_nonneg_left one (pow_pos pp (T x).card).le])
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [← pow_succ,← pow_add,← card_union_add_card_inter,(mem_filter.mp hy).2]
  have second : (∑ y ∈ B, p^(T x ∪ T y).card) ≤ p^(T x).card/8 := by
    refine le_trans (b := ∑ _y ∈ B, p^((T x).card+1)) ?_ ?_
    · apply sum_le_sum
      intro y hy
      have hh : 3 ≤ (T y).card := (h3 y (hu y (mem_filter.mp hy).1).1).1
      exact pow_le_pow_of_le_one pp.le p1 (by
        have := card_union_add_card_inter (T x) (T y); have := two y hy; omega)
    rw [sum_const,nsmul_eq_mul,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ p^(T x).card*p by positivity),
      mul_le_mul_of_nonneg_right hs (pow_pos pp (T x).card).le]
  rw [← sum_filter_add_sum_filter_not U (fun y ↦ (T x ∩ T y).card = 1)]
  exact (add_le_add first second).trans_eq (by ring)

/- The disjoint-center degree and triangle terms each cost at most 1/8. -/
private lemma sparseLoss {n r m D : ℕ} (hr : 2 ≤ r) (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hc : ∀ B ∈ E, B.card = r+1) (ho : ∀ B ∈ E, B ∉ P)
    (h3 : ∀ B ∈ E, 3 ≤ (nbr r P B).card ∧ (nbr r P B).card ≤ m)
    {p a K : ℝ} (pp : 0 < p) (p1 : p ≤ 1) (ap : 0 ≤ a)
    (ha : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (∑ b ∈ E with e ∈ b.powersetCard r, p^(nbr r P b).card) ≤ a)
    (hk : ∀ e, (∑ b ∈ E with e ∈ b.powersetCard r, p^(nbr r P b).card) ≤ K)
    (hsmall : m*(a+r*p^3) ≤ p/8) (hs : 2*(m:ℝ)^2*p ≤ 1/8)
    (dp : 0 < D) (hdeg : ((r:ℝ)+1)*K ≤ D/8) (htri : K+r*p^3 ≤ 1/(D:ℝ))
    (R U : Finset (Fin n) → Finset (Finset (Fin n)))
    (hr' : ∀ x, ∀ y ∈ R x, y ∈ E ∧ edge r x y ∧ Disjoint (nbr r P x) (nbr r P y))
    (hu : ∀ x, ∀ y ∈ U x, y ∈ E ∧ edge r x y ∧ ¬ Disjoint (nbr r P x) (nbr r P y))
    (x : Finset (Fin n)) (hx : x ∈ E) :
    loss (nbr r P) R U D (fun s ↦ p^s.card) x ≤ p^(nbr r P x).card/2 := by
  let T := nbr r P
  have dpos : (0:ℝ) < D := by exact_mod_cast dp
  have hs' := shared hr P E hp hd hc ho h3 pp p1 ap ha hsmall hs x hx (U x) (hu x)
  have incl : ∀ x, R x ⊆ E := fun x y hy ↦ (hr' x y hy).1
  have cap : ∀ V ⊆ E, ∀ e, (∑ b ∈ V with e ∈ b.powersetCard r, p^(T b).card) ≤ K := by
    intro V hv e
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hv)
      (fun _ _ _ ↦ by positivity)).trans (hk e)
  have deg : (∑ y ∈ R x, p^(T y).card) ≤ D/8 := by
    refine le_trans (weightedCover (x.powersetCard r) (R x) _ (fun _ ↦ by positivity)
      (fun e y ↦ e ∈ y.powersetCard r) K ?_ (fun e _ ↦ cap _ (incl x) e)) ?_
    · exact fun y hy ↦ not_disjoint_iff.mp (hr' x y hy).2.1.2
    rw [card_powersetCard,hc x hx,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
    exact hdeg
  have joint : (∑ y ∈ R x, p^(T x ∪ T y).card) / D ≤ p^(T x).card/8 := by
    rw [div_le_iff₀ dpos]
    refine le_trans (b := p^(T x).card*(∑ y ∈ R x, p^(T y).card)) ?_
      (by linarith only [mul_le_mul_of_nonneg_left deg (pow_pos pp (T x).card).le])
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [card_union_of_disjoint (hr' x y hy).2.2,pow_add]
  have tri : (∑ y ∈ R x, ∑ z ∈ R x ∩ R y, p^(T x ∪ T y ∪ T z).card) ≤ p^(T x).card/8 := by
    apply le_trans _ joint
    rw [sum_div]
    apply sum_le_sum
    intro y hy
    let V := R x ∩ R y
    have vs : V ⊆ E := inter_subset_left.trans (incl x)
    have ht : (∑ z ∈ V, p^(T z).card) ≤ 1/(D:ℝ) := by
      refine le_trans (common hr x y (hc x hx) (hc y (incl x hy)) (flipEdge (hr' x y hy).2.1)
        V (fun b hb ↦ hc b (vs hb)) _ (by positivity)
        (fun b hb ↦ pow_le_pow_of_le_one pp.le p1 (h3 b (vs hb)).1)
        (fun e _ ↦ cap _ vs e) ?_) htri
      exact fun z hz ↦ ⟨(hr' y z (mem_inter.mp hz).2).2.1,flipEdge (hr' x z (mem_inter.mp hz).1).2.1⟩
    refine le_trans (b := p^(T x ∪ T y).card*(∑ z ∈ V, p^(T z).card)) ?_
      ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring))
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    have hdis : Disjoint (T x ∪ T y) (T z) := disjoint_union_left.mpr
      ⟨(hr' x z (mem_inter.mp hz).1).2.2,(hr' y z (mem_inter.mp hz).2).2.2⟩
    rw [card_union_of_disjoint hdis,pow_add]
  exact (add_le_add (add_le_add hs' joint) tri).trans_eq (by ring)

private lemma costs {r m D b p : ℝ} (hm : 1 ≤ m) (hmD : m ≤ D) (hD : D^2 ≤ r)
    (pb : p ≤ b) (pp : 0 < p) (hb : 256*r*b = 1) :
    p ≤ 1 ∧ p/(16*m) ≤ 16*D*b ∧ m*(p/(16*m)+r*p^3) ≤ p/8 ∧
    2*m^2*p ≤ 1/8 ∧ (r+1)*(16*D*b) ≤ D/8 ∧ 16*D*b+r*p^3 ≤ 1/D := by
  have hd : 1 ≤ D := hm.trans hmD
  have dr : D ≤ r := (show D ≤ D^2 by nlinarith).trans hD
  have mr := hmD.trans dr
  have bp := pp.trans_le pb
  have rp : r*p ≤ 1/256 := by nlinarith
  have mp : m*p ≤ 1/256 := (mul_le_mul_of_nonneg_right mr pp.le).trans rp
  have p1 : p ≤ 1 := by nlinarith
  have mp' : m^2*p ≤ 1/256 :=
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hmD 2).trans hD) pp.le).trans rp
  have rp' : r*p^3 ≤ p^2/256 := by linarith only [mul_le_mul_of_nonneg_right rp (sq_nonneg p)]
  refine ⟨p1,?_,?_,by linarith,?_,?_⟩
  · exact (div_le_self pp.le (by linarith : 1 ≤ 16*m)).trans
      (pb.trans (le_mul_of_one_le_left bp.le (by linarith)))
  · rw [mul_add,show m*(p/(16*m)) = p/16 by field_simp]
    linarith only [mul_le_mul_of_nonneg_left rp' (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_right mp pp.le,pp]
  · linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ r by linarith) (show 0 ≤ D*b by positivity),
      congrArg (D * ·) hb]
  · rw [le_div_iff₀ (by linarith)]
    have dp : D*p ≤ 1/256 := (mul_le_mul_of_nonneg_right dr pp.le).trans rp
    linarith only [mul_le_mul_of_nonneg_right hD bp.le,hb,
      mul_le_mul_of_nonneg_right rp' (show 0 ≤ D by linarith),
      mul_le_mul_of_nonneg_right dp pp.le,p1]

/- At the root, h = 8m and D = mL. Keeping half of the expected sample
would give 4Dpt ≤ 3Dpt by the triangle-free estimate and replacement. -/
private lemma decision {n r m L : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r) (hl : 1 ≤ L)
    (hd : (8*m)*(2^(8*m)+1) ≤ m*L) (hdr : (m*L)^2 ≤ r)
    (G P E : Finset (Finset (Fin n))) (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (ht : 0 < P.card)
    (h3 : ∀ B ∈ E, 3 ≤ (nbr r P B).card ∧ (nbr r P B).card ≤ m)
    {p b : ℝ} (pp : 0 < p) (pb : p ≤ b) (hb : 256*r*b = 1)
    (root : ∑ x ∈ E, p^(nbr r P x).card = p*L*P.card) :
    (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r), p/(16*m) ≤
      ∑ x ∈ E with f ∈ x.powersetCard r, p^(nbr r P x).card) ∨
    (∃ f ∈ G, 16*((↑(m*L:ℕ)):ℝ)*b ≤
      ∑ x ∈ E with f ∈ x.powersetCard r, p^(nbr r P x).card) := by
  classical
  by_contra! h
  let D := m*L
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨p1,ak,hs,hs',hdeg,htri⟩ := costs (m := m) (D := D)
    (by exact_mod_cast (show 1 ≤ m by omega)) (by exact_mod_cast Nat.le_mul_of_pos_right m hl)
    (by exact_mod_cast hdr) pb pp hb
  let T := nbr r P
  let R := fun x ↦ E.filter fun y ↦ edge r x y ∧ Disjoint (T x) (T y)
  let U := fun x ↦ E.filter fun y ↦ edge r x y ∧ ¬ Disjoint (T x) (T y)
  have hc : ∀ B ∈ cliquesOf n r G, B.card = r+1 :=
    fun _ e ↦ (mem_powersetCard.mp (mem_filter.mp e).1).2
  have ha : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (∑ x ∈ E with e ∈ x.powersetCard r, p^(T x).card) ≤ p/(16*m) :=
    fun C hC e he ↦ (h.1 e (mem_biUnion.mpr ⟨C,hC,he⟩)).le
  have hk : ∀ e, (∑ x ∈ E with e ∈ x.powersetCard r, p^(T x).card) ≤ 16*D*b := by
    intro e
    by_cases eg : e ∈ G
    · exact (h.2 e eg).le
    have hh : E.filter (fun x ↦ e ∈ x.powersetCard r) = ∅ := filter_eq_empty_iff.mpr
      fun x hx hxe ↦ eg ((mem_filter.mp (mem_sdiff.mp (he hx)).1).2 hxe)
    rw [hh,sum_empty]
    exact le_trans (by positivity) ak
  have hh := sampleBound P _ E hp hdis hmax he R U (by
    intro x _ y hy e
    by_cases d : Disjoint (T x) (T y)
    · exact .inl (mem_filter.mpr ⟨hy,e,d⟩)
    exact .inr (mem_filter.mpr ⟨hy,e,d⟩)) hd dp pp p1
    (sparseLoss hr P E (fun c e ↦ hc c (hp e)) hdis
      (fun x hx ↦ hc x (mem_sdiff.mp (he hx)).1) (fun _ hx ↦ (mem_sdiff.mp (he hx)).2)
      h3 pp p1 (by positivity) ha hk hs hs' dp hdeg htri R U
      (fun _ _ hy ↦ mem_filter.mp hy) (fun _ _ hy ↦ mem_filter.mp hy))
  rw [root] at hh
  push_cast at hh
  linarith only [hh,show 0 < p*(m:ℝ)*L*P.card by positivity]

/- Work with G = F/p, without dividing the coefficients by the packing size.
The two budgets include the value left in the polynomial, so even a last
deletion that takes us below the stopping threshold is fully paid for. -/
private noncomputable def mass {α : Type} (S : Finset α) (d : α → ℕ) (p : ℝ) :=
  ∑ x ∈ S, p^(d x)

private lemma powerRise {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (k : ℕ) :
    q*(q^k-p^k) ≤ k*(q-p)*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have hq := hp.trans_le hpq
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hpq k) (sub_nonneg.mpr hpq)
    linarith only [mul_le_mul_of_nonneg_left ih hq.le,mul_le_mul_of_nonneg_left hh hq.le]

private lemma rise {α : Type} (S : Finset α) (d : α → ℕ) {m : ℕ}
    (hd : ∀ x ∈ S, d x ≤ m) {p q M : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : mass S d q = M) :
    mass S d q - mass S d p ≤ m*M*(Real.log q - Real.log p) ∧
    q*mass S d q - p*mass S d p ≤ (m+1:ℝ)*M*(q-p) := by
  have qp := hp.trans_le hpq
  have ds := sub_nonneg.mpr hpq
  have h : q*(mass S d q - mass S d p) ≤ m*(q-p)*M := by
    rw [← hq]
    unfold mass
    rw [← sum_sub_distrib,mul_sum,mul_sum]
    exact sum_le_sum fun x hx ↦ (powerRise hp hpq (d x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd x hx)) ds)
        (by positivity))
  have mn : 0 ≤ M := hq ▸ sum_nonneg (fun _ _ ↦ by positivity)
  have hl := Real.log_le_sub_one_of_pos (div_pos hp qp)
  rw [Real.log_div hp.ne' qp.ne',le_sub_iff_add_le,le_div_iff₀ qp] at hl
  constructor
  · apply le_of_mul_le_mul_left _ qp
    linarith only [h,mul_le_mul_of_nonneg_left hl (show 0 ≤ m*M by positivity)]
  have he : mass S d p ≤ M := le_trans (sum_le_sum
    (fun x _ ↦ pow_le_pow_left₀ hp.le hpq (d x))) hq.le
  linarith only [h,mul_le_mul_of_nonneg_left he ds]

private lemma timesMass {α : Type} (S : Finset α) (k : α → ℕ) (p : ℝ)
    (hk : ∀ x ∈ S, 1 ≤ k x) :
    p * mass S (fun x ↦ k x - 1) p = ∑ x ∈ S, p^(k x) := by
  unfold mass
  rw [mul_sum]
  exact sum_congr rfl fun x hx ↦ by rw [← pow_succ',Nat.sub_add_cancel (hk x hx)]

private lemma massNonneg {α : Type} (S : Finset α) (d : α → ℕ) {p : ℝ} (hp : 0 < p) :
    0 ≤ mass S d p := sum_nonneg fun _ _ ↦ by positivity

private lemma walk {n r m : ℕ} (A G E : Finset (Finset (Fin n))) (d : Finset (Fin n) → ℕ)
    (hd : ∀ x ∈ E, d x ≤ m) {b M a K : ℝ} (hm : 0 < M) (ha : 0 < a) (hk : 0 < K)
    (step : ∀ S ⊆ E, ∀ q : ℝ, 0 < q → q ≤ b → mass S d q = M →
      (∃ f ∈ A, a ≤ mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q) ∨
      (∃ f ∈ G, K ≤ q*mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q))
    (S : Finset (Finset (Fin n))) (hs : S ⊆ E) (p : ℝ) (hp : 0 < p) (pb : p ≤ b)
    (hp' : mass S d p ≤ M) :
    ∃ U ⊆ A, ∃ Z ⊆ G,
      mass (S.filter fun x ↦ Disjoint (U ∪ Z) (x.powersetCard r)) d b ≤ M ∧
      U.card*a ≤ mass S d p + m*M*(Real.log b-Real.log p) ∧
      Z.card*K ≤ p*mass S d p + (m+1:ℝ)*M*(b-p) := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    by_cases stop : mass S d b ≤ M
    · refine ⟨∅,empty_subset _,∅,empty_subset _,by simpa using stop,?_,?_⟩
      · simp only [card_empty,Nat.cast_zero,zero_mul]
        exact add_nonneg (massNonneg _ _ hp) (mul_nonneg (by positivity)
          (sub_nonneg.mpr (Real.log_le_log hp pb)))
      · simp only [card_empty,Nat.cast_zero,zero_mul]
        exact add_nonneg (mul_nonneg hp.le (massNonneg _ _ hp)) (mul_nonneg (by positivity)
          (sub_nonneg.mpr pb))
    have cont : Continuous (mass S d) := by unfold mass; fun_prop
    obtain ⟨q,⟨pq,qb⟩,eq⟩ := intermediate_value_Icc pb cont.continuousOn
      (show M ∈ Set.Icc (mass S d p) (mass S d b) from ⟨hp',(lt_of_not_ge stop).le⟩)
    have qp := hp.trans_le pq
    obtain ⟨hu,hz⟩ := rise S d (fun x hx ↦ hd x (hs hx)) hp pq eq
    let W := fun f ↦ mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q
    have choose : ∃ f, 0 < W f ∧ ((f ∈ A ∧ a ≤ W f) ∨ (f ∈ G ∧ K ≤ q*W f)) := by
      rcases step S hs q qp qb eq with ⟨f,hf,hw⟩|⟨f,hf,hw⟩
      · exact ⟨f,ha.trans_le hw,.inl ⟨hf,hw⟩⟩
      exact ⟨f,pos_of_mul_pos_right (hk.trans_le hw) qp.le,.inr ⟨hf,hw⟩⟩
    obtain ⟨f,wpos,casef⟩ := choose
    let V := S.filter fun x ↦ f ∉ x.powersetCard r
    have drop : W f + mass V d q = mass S d q :=
      sum_filter_add_sum_filter_not S (fun x ↦ f ∈ x.powersetCard r) (fun x ↦ q^(d x))
    have sub : V ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun h ↦ by rw [h] at drop; linarith⟩
    obtain ⟨U,hU,Z,hZ,done,cu,cz⟩ := ih V sub (sub.1.trans hs) q qp qb (by linarith)
    have ru : U.card*a + W f ≤ mass S d p + m*M*(Real.log b-Real.log p) := by
      linarith only [cu,drop,hu]
    have rz : Z.card*K + q*W f ≤ p*mass S d p + (m+1:ℝ)*M*(b-p) := by
      linarith only [cz,congrArg (q * ·) drop,hz]
    have final : mass (S.filter fun x ↦ Disjoint (insert f (U ∪ Z)) (x.powersetCard r)) d b ≤ M := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by
        have := hp.trans_le pb; positivity)) done
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,disjoint_left.mp h2 (mem_insert_self _ _)⟩,
        h2.mono_left (subset_insert _ _)⟩
    rcases casef with ⟨hf,hw⟩|⟨hf,hw⟩
    · refine ⟨insert f U,insert_subset hf hU,Z,hZ,by simpa only [insert_union] using final,
        ?_,(le_add_of_nonneg_right (mul_pos qp wpos).le).trans rz⟩
      have hh : ((insert f U).card:ℝ) ≤ U.card+1 := by exact_mod_cast card_insert_le f U
      linarith only [ru,hw,mul_le_mul_of_nonneg_right hh ha.le]
    · refine ⟨U,hU,insert f Z,insert_subset hf hZ,by simpa only [union_insert] using final,
        (le_add_of_nonneg_right wpos.le).trans ru,?_⟩
      have hh : ((insert f Z).card:ℝ) ≤ Z.card+1 := by exact_mod_cast card_insert_le f Z
      linarith only [rz,hw,mul_le_mul_of_nonneg_right hh hk.le]

/- The rank comparison uses only integer powers. Here L denotes the sampling
multiplier 2^(128m), not the logarithm of the rank. -/
private lemma scaleFacts {m r : ℕ} (hm : 3 ≤ m) (hr : 2^(512*m) ≤ r) :
    let L : ℕ := 2^(128*m)
    (128*m^2)^3 ≤ r ∧ (8*m)*(2^(8*m)+1) ≤ m*L ∧ (m*L)^2 ≤ r ∧
    (2048*m^3*L)^2 ≤ r ∧ 1024^m*L ≤ r := by
  intro L
  have pm : m ≤ 2^m := Nat.lt_two_pow_self.le
  have pow (k : ℕ) (hk : k ≤ 512*m) : 2^k ≤ r :=
    (Nat.pow_le_pow_right (by decide) hk).trans hr
  have big : (2048*m^3*L)^2 ≤ r := by
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right L
      (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left pm 3))) 2) ?_
    change (2^11*(2^m)^3*2^(128*m))^2 ≤ r
    rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact pow _ (by omega)
  refine ⟨?_,?_,?_,big,?_⟩
  · refine le_trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left pm 2)) 3) ?_
    change (2^7*(2^m)^2)^3 ≤ r
    rw [← pow_mul,← pow_add,← pow_mul]
    exact pow _ (by omega)
  · rw [mul_comm 8 m,mul_assoc,mul_comm m 8]
    apply Nat.mul_le_mul_left
    have hh : 2^(8*m+4) ≤ L := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hh
    have h1 : 0 < 2^(8*m) := by positivity
    norm_num at hh
    omega
  · exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right L (by
      have := Nat.le_self_pow (by decide : 3 ≠ 0) m; omega)) 2) big
  · change (2^10)^m*2^(128*m) ≤ r
    rw [← pow_mul,← pow_add]
    exact pow _ (by omega)

private lemma accounts {r m L t b p x u z : ℝ} (hm : 3 ≤ m) (hr : 4 ≤ r)
    (hl : 1 ≤ L) (ht : 0 < t) (bp : 0 < b) (pp : 0 < p)
    (hs : 2048*m^3*L ≤ Real.sqrt r) (hx : x ≤ L*t)
    (hlog : Real.log b - Real.log p = (m+1)*Real.log (r/4))
    (hu : u*(1/(16*m)) ≤ x + m*(L*t)*(Real.log b-Real.log p))
    (hz : z*(16*(m*L)*b) ≤ p*x + (m+1)*(L*t)*(b-p)) :
    u ≤ r/16*t ∧ z ≤ t/12 := by
  have mp : 0 < m := by linarith
  have lp : 0 < L := by linarith
  have rp : 0 < r := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr rp)
  rw [Real.log_sqrt rp.le] at h1
  have h2 : Real.log (r/4) ≤ 2*Real.sqrt r :=
    (Real.log_le_log (by positivity) (by linarith : r/4 ≤ r)).trans (by linarith)
  have h3 : Real.log b-Real.log p ≤ 4*m*Real.sqrt r := by
    rw [hlog]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ m+1 by positivity),
      mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg r),Real.sqrt_nonneg r]
  have h4 : 1 ≤ m^2*Real.sqrt r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith : 1 ≤ m)) ((Real.le_sqrt (by norm_num) rp.le).mpr (by linarith))
  constructor
  · have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg r)
    rw [← sq,Real.sq_sqrt rp.le] at hh
    have hu' : u/(16*m) ≤ 5*m^2*Real.sqrt r*L*t := by
      rw [← mul_one_div]
      linarith only [hu,hx,mul_le_mul_of_nonneg_left h3 (show 0 ≤ m*(L*t) by positivity),
        mul_le_mul_of_nonneg_right h4 (show 0 ≤ L*t by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp hu',
      mul_le_mul_of_nonneg_right hh ht.le,mul_pos rp ht]
  · apply le_of_mul_le_mul_right _ (show 0 < 16*(m*L)*b by positivity)
    linarith only [hz,mul_le_mul_of_nonneg_left hx pp.le,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ L*t*b by positivity),
      show 0 < m*L*t*p by positivity]

private lemma scaledCount {b L r c t : ℝ} {k m : ℕ} (hkm : k ≤ m)
    (bp : 0 < b) (tp : 0 < t) (lp : 0 < L) (hb : 256*r*b = 1)
    (hl : 1024^m*L ≤ r) (h : c*b^k ≤ b*(L*t)) : c ≤ (r/4)^k*t := by
  apply le_of_mul_le_mul_right _ (show 0 < b^k*1024^k by positivity)
  have he : r/4*b*1024 = 1 := by linarith
  have hk := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1024) hkm)
    lp.le).trans hl
  rw [show (r/4)^k*t*(b^k*1024^k) = t by
    rw [mul_right_comm,← mul_pow,← mul_pow,← mul_assoc,he,one_pow,one_mul]]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (1024:ℝ)^k by positivity),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ b*t by positivity),congrArg (· * t) hb,tp]

/- The pair class uses the second-moment argument. -/
private lemma bridgeCounts {n r D K j : ℕ} (hj : 1 ≤ j) (hr : 2 ≤ r) (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hB_card : ∀ B ∈ E, B.card = r+1) (hB_notP : ∀ B ∈ E, B ∉ P)
    (h3 : ∀ B ∈ E, (nbr r P B).card = j+1)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D)
    (hK : ∀ F ∉ P.biUnion (fun C ↦ C.powersetCard r), F.card = r →
      (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ K)
    (B₁ : Finset (Fin n)) (hB₁ : B₁ ∈ E) :
    let S := fun j ↦ E.filter fun B ↦
      B₁ ≠ B ∧ ¬ Disjoint (B₁.powersetCard r) (B.powersetCard r) ∧
        (nbr r P B₁ ∩ nbr r P B).card = j
    (S 0).card ≤ r*K ∧ (S 1).card ≤ (j+1)*(D+r) ∧ (S 2).card ≤ 2*(j+1)^2 := by
  classical
  intro S
  let T := nbr r P B₁
  have ht : T.card = j+1 := h3 _ hB₁
  have many {α : Type} [DecidableEq α] (s : Finset α) (g : α → Finset (Finset (Fin n)))
      (u : Finset (Finset (Fin n))) (b : ℕ)
      (hs : u ⊆ s.biUnion g) (hg : ∀ a ∈ s, (g a).card ≤ b) :
      u.card ≤ s.card*b :=
    (card_le_card hs).trans (card_biUnion_le.trans
      ((sum_le_sum hg).trans (by rw [sum_const,smul_eq_mul])))
  refine ⟨?_,?_,?_⟩
  · let A := P.biUnion fun C ↦ C.powersetCard r
    let L := B₁.powersetCard r \ A
    have hl : L.card ≤ r := by
      obtain ⟨C,hc⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨hC,hnd⟩ := mem_filter.mp hc
      obtain ⟨f,hf,hfc⟩ := not_disjoint_iff.mp hnd
      have hfa : f ∈ A := mem_biUnion.mpr ⟨C,hC,hfc⟩
      have hsub : L ⊆ (B₁.powersetCard r).erase f := fun y hy ↦
        mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hy).2 (h ▸ hfa),(mem_sdiff.mp hy).1⟩
      apply (card_le_card hsub).trans
      rw [card_erase_of_mem hf,card_powersetCard,hB_card B₁ hB₁,Nat.choose_succ_self_right]
      omega
    refine le_trans (many L (fun f ↦ E.filter fun B ↦ f ∈ B.powersetCard r) _ K ?_ ?_)
      (Nat.mul_le_mul_right K hl)
    · intro B hB
      obtain ⟨hb,_,hnd,h0⟩ := mem_filter.mp hB
      obtain ⟨f,hf,hfb⟩ := not_disjoint_iff.mp hnd
      refine mem_biUnion.mpr ⟨f,mem_sdiff.mpr ⟨hf,?_⟩,mem_filter.mpr ⟨hb,hfb⟩⟩
      intro ha
      obtain ⟨C,hc,hfc⟩ := mem_biUnion.mp ha
      exact (Nat.ne_of_gt (card_pos.mpr ⟨C,mem_inter.mpr
        ⟨mem_filter.mpr ⟨hc,not_disjoint_iff.mpr ⟨f,hf,hfc⟩⟩,
         mem_filter.mpr ⟨hc,not_disjoint_iff.mpr ⟨f,hfb,hfc⟩⟩⟩⟩)) h0
    · exact fun f hf ↦ hK f (mem_sdiff.mp hf).2 (mem_powersetCard.mp (mem_sdiff.mp hf).1).2
  · rw [← ht]
    refine many T (fun C ↦ E.filter fun B ↦ B₁ ≠ B ∧
      ¬ Disjoint (B₁.powersetCard r) (B.powersetCard r) ∧
      ¬ Disjoint (B.powersetCard r) (C.powersetCard r)) _ _ ?_ ?_
    · intro B hB
      obtain ⟨hb,hne,hnd,h1⟩ := mem_filter.mp hB
      obtain ⟨C,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero (show
        (nbr r P B₁ ∩ nbr r P B).card ≠ 0 by omega))
      exact mem_biUnion.mpr ⟨C,(mem_inter.mp hc).1,mem_filter.mpr
        ⟨hb,hne,hnd,(mem_filter.mp (mem_inter.mp hc).2).2⟩⟩
    intro C hC
    obtain ⟨hcm,hnd_k⟩ := mem_filter.mp hC
    have hC_card := hp C hcm
    have hB1C_ne : B₁ ≠ C := fun h ↦ hB_notP B₁ hB₁ (h ▸ hcm)
    let V := E.filter fun B ↦ B₁ ≠ B ∧
      ¬ Disjoint (B₁.powersetCard r) (B.powersetCard r) ∧
      ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
    have vs : V ⊆ E := filter_subset _ _
    have row : ∀ e ∈ C.powersetCard r, (∑ _b ∈ V with e ∈ _b.powersetCard r, (1:ℝ)) ≤ D := by
      intro e he
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ vs)).trans (hD C hcm e he))
    have hh := common hr C B₁ hC_card (hB_card B₁ hB₁) ⟨hB1C_ne,hnd_k⟩ V
      (fun b hb ↦ hB_card b (vs hb)) (fun _ ↦ 1) (by norm_num : (0:ℝ) ≤ 1)
      (fun _ _ ↦ le_rfl) row (by
        intro b hb
        obtain ⟨he,hne,ha,hc⟩ := mem_filter.mp hb
        exact ⟨⟨hne,ha⟩,fun h ↦ hB_notP b he (h ▸ hcm),hc⟩)
    rw [sum_const,nsmul_eq_mul,mul_one,mul_one] at hh
    change V.card ≤ D+r
    exact_mod_cast hh
  · rw [← ht]
    exact twoCount hr P E hp hd hB_card hB_notP B₁

/- Independent weighted Boolean choices of centers and finite Cauchy–Schwarz. -/

private lemma bridgeSample {n r D K j : ℕ} (hj : 1 ≤ j) (hr : 2 ≤ r) (P Q E : Finset (Finset (Fin n)))
    (hQ : ∀ B ∈ Q, B.card = r+1) (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ Q \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = j+1)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D)
    (hK : ∀ F ∉ P.biUnion (fun C ↦ C.powersetCard r), F.card = r →
      (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ K)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpos : 0 < E.card)
    {q : ℝ} (hq : p^(j-1) ≤ q) :
    (E.card:ℝ)*p^j ≤ P.card*(1+2*((j:ℝ)+1)^2*q+(j+1:ℝ)*((D:ℝ)+r)*p^j+r*K*p^(j+1)) := by
  classical
  have hB_Q : ∀ B ∈ E, B ∈ Q := fun _ h ↦ (mem_sdiff.mp (he h)).1
  have hB_notP : ∀ B ∈ E, B ∉ P := fun _ h ↦ (mem_sdiff.mp (he h)).2
  have hB_card : ∀ B ∈ E, B.card = r+1 := fun B h ↦ hQ B (hB_Q B h)
  have hc : ∀ C ∈ P, C.card = r+1 := fun C h ↦ hQ _ (hP_sub h)
  let T := nbr r P
  let w := fun ω : Finset (Fin n) → Bool ↦ ∏ i, if ω i then p else 1-p
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ prod_nonneg fun i _ ↦ by
    split <;> linarith
  let Rset := fun ω : Finset (Fin n) → Bool ↦ P.filter fun C ↦ ω C = true
  let Sset := fun ω : Finset (Fin n) → Bool ↦ E.filter fun B ↦ ∀ C ∈ T B, ω C = true
  have marg : ∀ s : Finset (Finset (Fin n)),
      (∑ ω, if ∀ i ∈ s, ω i = true then w ω else 0) = p^s.card := by
    intro s
    simpa [w] using sum_bool_prod_filter (fun _ : Finset (Fin n) ↦ p) s (fun _ ↦ true)
  let Ccnt (ω : Finset (Fin n) → Bool) : ℕ :=
    ∑ B₁ ∈ Sset ω, ((Sset ω).filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)).card

  have hpointwise : ∀ ω,
      ((Sset ω).card : ℝ) ^ 2 ≤ ((Rset ω).card : ℝ) * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) := by
    intro ω
    let adj : Finset (Fin n) → Finset (Fin n) → Prop :=
      fun A B ↦ A ≠ B ∧ ¬ Disjoint (A.powersetCard r) (B.powersetCard r)
    obtain ⟨I, hIsub, hIind, hIcw⟩ := caro_wei_nat adj
      (fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun h ↦ hnd h.symm⟩)
      (fun _ ⟨hne, _⟩ ↦ hne rfl) (Sset ω).card (Sset ω) le_rfl
    let Rctr := Rset ω
    have hRctr_sub : Rctr ⊆ P := filter_subset _ _
    have hcross : ∀ X ∈ I, ∀ Y ∈ P \ Rctr, Disjoint (X.powersetCard r) (Y.powersetCard r) := by
      intro X hX Y hY
      by_contra hnd
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hY
      exact hn (mem_filter.mpr ⟨hy,(mem_filter.mp (hIsub hX)).2 Y (mem_filter.mpr ⟨hy,hnd⟩)⟩)
    have hI_sub_Q : I ⊆ Q := fun B hB ↦ hB_Q B (Finset.mem_filter.mp (hIsub hB)).1
    have hI_disj_P : Disjoint I (P \ Rctr) := by
      rw [Finset.disjoint_left]; intro B hBI hBP
      exact hB_notP B (Finset.mem_filter.mp (hIsub hBI)).1 (Finset.mem_sdiff.mp hBP).1
    have hpack_disj : IsFaceDisjoint r (I ∪ (P \ Rctr)) := by
      intro X hX Y hY hXY
      rcases Finset.mem_union.mp hX with hXI | hXP <;>
      rcases Finset.mem_union.mp hY with hYI | hYP
      · by_contra hnd; exact hIind X hXI Y hYI ⟨hXY, hnd⟩
      · exact hcross X hXI Y hYP
      · exact (hcross Y hYI X hXP).symm
      · exact hP_disj (mem_sdiff.mp hXP).1 (mem_sdiff.mp hYP).1 hXY
    have hI_le_R : I.card ≤ Rctr.card := by
      have hmax := hP_max (I ∪ (P \ Rctr)) (union_subset hI_sub_Q (sdiff_subset.trans hP_sub)) hpack_disj
      rw [card_union_of_disjoint hI_disj_P, card_sdiff_of_subset hRctr_sub] at hmax
      have := card_le_card hRctr_sub
      omega
    have hnat : (Sset ω).card ^ 2 ≤ (Rset ω).card * ((Sset ω).card + Ccnt ω) :=
      hIcw.trans (Nat.mul_le_mul_right _ hI_le_R)
    exact_mod_cast hnat
  have hCS : (∑ ω, w ω * ((Sset ω).card : ℝ)) ^ 2 ≤
      (∑ ω, w ω * ((Rset ω).card : ℝ)) * (∑ ω, w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) := by
    let f1 := fun ω ↦ Real.sqrt (w ω * ((Rset ω).card : ℝ))
    let f2 := fun ω ↦ Real.sqrt (w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)))
    have hle_sum : ∑ ω, w ω * ((Sset ω).card : ℝ) ≤ ∑ ω, f1 ω * f2 ω := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      dsimp only [f1, f2]
      rw [← Real.sqrt_mul (mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _))]
      have hnon : 0 ≤ w ω * ((Sset ω).card : ℝ) := mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _)
      rw [← Real.sqrt_sq hnon]
      refine Real.sqrt_le_sqrt ?_
      have hpw := hpointwise ω
      have hw2 : 0 ≤ w ω * w ω := mul_nonneg (hw_nonneg ω) (hw_nonneg ω)
      calc (w ω * ((Sset ω).card : ℝ)) ^ 2
          = (w ω * w ω) * ((Sset ω).card : ℝ) ^ 2 := by ring
        _ ≤ (w ω * w ω) * (((Rset ω).card : ℝ) * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) :=
            mul_le_mul_of_nonneg_left hpw hw2
        _ = (w ω * ((Rset ω).card : ℝ)) * (w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) := by ring
    have hsum_nn : 0 ≤ ∑ ω, w ω * ((Sset ω).card : ℝ) :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _)
    have hsq1 : (∑ ω, w ω * ((Sset ω).card : ℝ)) ^ 2 ≤ (∑ ω, f1 ω * f2 ω) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hle_sum 2
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n) → Bool)) f1 f2
    have hf1_sq : ∀ ω, f1 ω ^ 2 = w ω * ((Rset ω).card : ℝ) := fun ω ↦
      Real.sq_sqrt (mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _))
    have hf2_sq : ∀ ω, f2 ω ^ 2 = w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) := fun ω ↦
      Real.sq_sqrt (mul_nonneg (hw_nonneg ω) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    simp_rw [hf1_sq, hf2_sq] at hcs_fin
    exact hsq1.trans hcs_fin

  have hsum_add : ∑ ω, w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) =
      (∑ ω, w ω * ((Sset ω).card : ℝ)) + (∑ ω, w ω * (Ccnt ω : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hER : ∑ ω, w ω * ((Rset ω).card:ℝ) = p*P.card := by
    simp only [Rset,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    have h : ∀ C ∈ P, (∑ ω, w ω * ((if ω C = true then 1 else 0 : ℕ):ℝ)) = p := by
      intro C _
      simpa [mul_ite] using marg {C}
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
  have hES : ∑ ω, w ω * ((Sset ω).card:ℝ) = E.card*p^(j+1) := by
    simp only [Sset,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    have h : ∀ B ∈ E, (∑ ω, w ω * ((if ∀ i ∈ T B, ω i = true then 1 else 0 : ℕ):ℝ)) = p^(j+1) := by
      intro B hb
      simpa [T,h3 B hb,mul_ite] using marg (T B)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  rw [hsum_add,hER,hES] at hCS
  let cost := 2*((j:ℝ)+1)^2*(p^(j+1)*q)+(j+1:ℝ)*((D:ℝ)+r)*p^(j+1+j)+r*K*p^(j+1+(j+1))
  have per : ∀ B ∈ E, (∑ C ∈ E, if B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
      then p^(T B ∪ T C).card else 0) ≤ cost := by
    intro B hB
    let S := fun j ↦ E.filter fun C ↦ B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) ∧
        (T B ∩ T C).card = j
    obtain ⟨h0,h1,h2⟩ := bridgeCounts hj hr P E hc hP_disj hB_card hB_notP h3 hD hK B hB
    have h0' : ((S 0).card:ℝ) ≤ r*(K:ℝ) := by exact_mod_cast h0
    have h1' : ((S 1).card:ℝ) ≤ (j+1:ℝ)*((D:ℝ)+r) := by exact_mod_cast h1
    have h2' : ((S 2).card:ℝ) ≤ 2*((j:ℝ)+1)^2 := by exact_mod_cast h2
    have eq : ∀ j (a : ℝ), ((S j).card:ℝ)*a = ∑ C ∈ E, if B ≠ C ∧
        ¬ Disjoint (B.powersetCard r) (C.powersetCard r) ∧ (T B ∩ T C).card = j then a else 0 := by
      intro j a; rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hq0 := (pow_pos hp (j-1)).le.trans hq
    refine le_trans (b := ((S 2).card:ℝ)*(p^(j+1)*q)+((S 1).card:ℝ)*p^(j+1+j)+((S 0).card:ℝ)*p^(j+1+(j+1))) ?_
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2' (by positivity))
        (mul_le_mul_of_nonneg_right h1' (by positivity))) (mul_le_mul_of_nonneg_right h0' (by positivity)))
    rw [eq,eq,eq,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro C hC
    by_cases h : B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
    · have hlt : (T B ∩ T C).card < 3 := lt_of_not_ge fun hge ↦ h.1
        (threeUnique (by omega) P hc hP_disj (hB_card B hB) (hB_card C hC)
          (hB_notP B hB) (hB_notP C hC) hge)
      have hh := card_union_add_card_inter (T B) (T C)
      have hb : (T B).card = j+1 := h3 B hB
      have hc' : (T C).card = j+1 := h3 C hC
      interval_cases hi : (T B ∩ T C).card
      · rw [show (T B ∪ T C).card = j+1+(j+1) by omega]
        simp [h.1,h.2]
      · rw [show (T B ∪ T C).card = j+1+j by omega]
        simp [h.1,h.2]
      · rw [show (T B ∪ T C).card = j+1+(j-1) by omega,pow_add]
        simpa [h.1,h.2] using mul_le_mul_of_nonneg_left hq (pow_pos hp (j+1)).le
    · rw [ite_eq_right_iff.mpr fun hh ↦ (h hh).elim]; split_ifs <;> positivity
  have hEC : ∑ ω, w ω * (Ccnt ω:ℝ) ≤ E.card*cost := by
    have eq : ∀ ω, w ω * (Ccnt ω:ℝ) =
        ∑ B ∈ E, ∑ C ∈ E, if B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
          then (if ∀ i ∈ T B ∪ T C, ω i = true then w ω else 0) else 0 := by
      intro ω
      simp only [Ccnt,Sset,Nat.cast_sum,card_filter,mul_sum,sum_filter,ite_sum_zero]
      apply sum_congr rfl
      intro B _
      apply sum_congr rfl
      intro C _
      simp only [forall_mem_union,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      split_ifs <;> first | exact mul_zero _ | exact mul_one _ | exfalso; tauto
    simp_rw [eq]
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun B hB ↦ ?_
    rw [sum_comm]
    apply le_trans _ (per B hB)
    apply sum_le_sum
    intro C _
    split_ifs with h
    · exact (marg _).le
    · simp
  have hfinal := hCS.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEC)
    (show 0 ≤ p*P.card by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (E.card:ℝ)*p^(j+1)*p by positivity)
  unfold cost at hfinal
  simp only [pow_add,pow_one] at hfinal ⊢
  linarith only [hfinal]

private lemma buy {j : ℕ} {p x r m D K : ℝ}
    (hm : 1 ≤ m) (hj : (j:ℝ)+1 ≤ m) (hp : 0 < p)
    (hx : 32*m^2 ≤ x*p^j) (hr : 8*m*r ≤ x) (hd : ¬ x ≤ 8*((j:ℝ)+1)*D)
    (hs : x*p^j ≤ 1+2*((j:ℝ)+1)^2*1+(j+1:ℝ)*(D+r)*p^j+r*K*p^(j+1))
    (hr' : 0 ≤ r) : x ≤ 4*r*p*K := by
  have h1 := mul_le_mul_of_nonneg_right hj hr'
  have h2 : 4*((j:ℝ)+1)*(D+r) ≤ x := by linarith
  have h3 : 1+2*((j:ℝ)+1)^2 ≤ 8*m^2 := by nlinarith
  rw [pow_succ p j] at hs
  apply le_of_mul_le_mul_right _ (pow_pos hp j)
  linarith only [hs,hx,h3,sq_nonneg m,mul_le_mul_of_nonneg_right h2 (pow_pos hp j).le]

private lemma step {n r m j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) (hjm : j+1 ≤ m) (hmr : m ≤ r)
    (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = j+1)
    {x : ℝ} (hx : (E.card:ℝ) = x*P.card) (ht : 0 < P.card) (hbig : 8*(m:ℝ)*r ≤ x) (hxp : 0 < x)
    {p : ℝ} (hprob : 0 < p) (hprob1 : p ≤ 1) (hprobx : 32*(m:ℝ)^2 ≤ x*p^j) :
    (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r),
       x ≤ 8*((j:ℝ)+1) * ((E.filter fun B ↦ f ∈ B.powersetCard r).card:ℝ)) ∨
    (∃ f ∈ G, let K := (E.filter fun B ↦ f ∈ B.powersetCard r).card
              x ≤ 4*(r:ℝ)*p*K) := by
  classical
  let Q := cliquesOf n r G
  let A := P.biUnion fun C ↦ C.powersetCard r
  let deg := fun f ↦ (E.filter fun B ↦ f ∈ B.powersetCard r).card
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ hb ↦ (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have hE : ∀ B ∈ E, B ∈ Q \ P := fun _ h ↦ he h
  have hp' : (0:ℝ) < P.card := by exact_mod_cast ht
  have hpos : (0:ℝ) < E.card := hx.symm ▸ mul_pos (by linarith : 0 < x) hp'
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have hc := hQ B (mem_sdiff.mp (hE B hB)).1
  have hsub : B.powersetCard r ⊆ G := (mem_filter.mp (mem_sdiff.mp (hE B hB)).1).2
  have hb : (A ∩ B.powersetCard r).card = j+1 :=
    (baseEq P B (fun C hC ↦ hQ C (hp hC)) hdis hc (mem_sdiff.mp (he hB)).2).trans (h3 B hB)
  have hab : A.Nonempty := card_pos.mp (by
    have hh := card_le_card (inter_subset_left (s₁ := A) (s₂ := B.powersetCard r))
    omega)
  obtain ⟨u,hu,hd⟩ := A.exists_max_image deg hab
  let L := G.filter fun f ↦ f ∉ A ∧ f.card = r
  have hne : ¬ B.powersetCard r ⊆ A := by
    intro h
    rw [inter_eq_right.mpr h,card_powersetCard,hc,Nat.choose_succ_self_right] at hb
    omega
  obtain ⟨e,heB,hea⟩ := not_subset.mp hne
  have hel : e ∈ L := mem_filter.mpr ⟨hsub heB,hea,(mem_powersetCard.mp heB).2⟩
  obtain ⟨f,hf,hk⟩ := L.exists_max_image deg ⟨e,hel⟩
  have hall : ∀ g ∉ A, g.card = r → deg g ≤ deg f := by
    intro g hg hg'
    by_cases h : g ∈ G
    · exact hk _ (mem_filter.mpr ⟨h,hg,hg'⟩)
    have hem : E.filter (fun B ↦ g ∈ B.powersetCard r) = ∅ := by
      exact filter_eq_empty_iff.mpr fun b hb hgB ↦
        h ((mem_filter.mp (mem_sdiff.mp (hE b hb)).1).2 hgB)
    unfold deg
    rw [hem,card_empty]; exact Nat.zero_le _

  have h := bridgeSample hj hr P Q E hQ hp hdis hmax he h3 (D := deg u)
    (fun C hC g hg ↦ hd g (mem_biUnion.mpr ⟨C,hC,hg⟩)) hall
    hprob hprob1 (Nat.cast_pos.mp hpos) (pow_le_one₀ hprob.le hprob1 (n := j-1))
  by_cases hu' : x ≤ 8*((j:ℝ)+1)*(deg u:ℝ)
  · exact Or.inl ⟨u,hu,hu'⟩
  obtain ⟨hfg,_,_⟩ := mem_filter.mp hf
  refine Or.inr ⟨f,hfg,?_⟩
  rw [hx,mul_right_comm x] at h
  exact buy (by exact_mod_cast (show 1 ≤ m by omega)) (by exact_mod_cast hjm) hprob
    hprobx hbig hu' (le_of_mul_le_mul_right (h.trans_eq (mul_comm _ _)) hp')
    (Nat.cast_nonneg _)

private lemma ranks {r m : ℕ} (_hm : 3 ≤ m) (hr : (128*m^2)^3 ≤ r) :
    128*m ≤ r ∧ 512*(m:ℝ)^3 ≤ Real.sqrt r := by
  have h : (512*m^3)^2 ≤ r := by
    calc (512*m^3)^2 ≤ (128*m^2)^3 := by
           rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
           exact Nat.mul_le_mul_right _ (by decide)
         _ ≤ r := hr
  have h1 : m ≤ m^3 := Nat.le_self_pow (by decide) _
  constructor
  · have := Nat.le_self_pow (show 2 ≠ 0 by decide) (512*m^3)
    omega
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h)

/- Restore one face for each failed constraint of the Boolean omission experiment. -/
private lemma omitFaces {α β : Type} [DecidableEq α] [Fintype α]
    (U : Finset α) (T : Finset β) (s : β → Finset α)
    (hs : ∀ b ∈ T, (s b).Nonempty ∧ s b ⊆ U)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (u : ℕ)
    (hnet : (u:ℝ) + ∑ b ∈ T, p^(s b).card < p*U.card) :
    ∃ O ⊆ U, u ≤ O.card ∧ ∀ b ∈ T, ¬ s b ⊆ O := by
  classical
  let w := fun ω : α → Bool ↦ ∏ i, if ω i then p else 1-p
  have hw : ∀ ω, 0 ≤ w ω := fun ω ↦ prod_nonneg fun i _ ↦ by split <;> linarith
  have marg : ∀ a : Finset α,
      (∑ ω, if ∀ i ∈ a, ω i = true then w ω else 0) = p^a.card := by
    intro a
    simpa [w] using sum_bool_prod_filter (fun _ : α ↦ p) a (fun _ ↦ true)
  have total : ∑ ω, w ω = 1 := by simpa using marg ∅
  let O := fun ω : α → Bool ↦ U.filter fun i ↦ ω i = true
  let bad := fun ω : α → Bool ↦ T.filter fun b ↦ ∀ i ∈ s b, ω i = true
  have hO : ∑ ω, w ω * ((O ω).card:ℝ) = p*U.card := by
    simp only [O,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    have h : ∀ i ∈ U, (∑ ω, w ω * ((if ω i = true then 1 else 0 : ℕ):ℝ)) = p := by
      intro i _
      simpa [mul_ite] using marg {i}
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]
  have hbad : ∑ ω, w ω * ((u+(bad ω).card:ℕ):ℝ) =
      (u:ℝ) + ∑ b ∈ T, p^(s b).card := by
    simp only [Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,total,one_mul]
    congr 1
    simp only [bad,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    simpa [mul_ite] using marg (s b)
  rw [← hO,← hbad] at hnet
  obtain ⟨ω,_,hω⟩ := exists_lt_of_sum_lt hnet
  have hcard : u + (bad ω).card < (O ω).card :=
    Nat.cast_lt.mp (lt_of_mul_lt_mul_left hω (hw ω))
  have ho : (O ω).Nonempty := card_pos.mp (by omega)
  let f := fun b : β ↦ if h : b ∈ T then (hs b h).1.choose else ho.choose
  let R := (bad ω).image f
  refine ⟨O ω \ R,sdiff_subset.trans (filter_subset _ _),?_,?_⟩
  · have hR : R.card ≤ (bad ω).card := card_image_le
    have := card_le_card_sdiff_add_card (s := O ω) (t := R)
    omega
  intro b hb hsub
  have hm : b ∈ bad ω := mem_filter.mpr ⟨hb,fun i hi ↦
    (mem_filter.mp (mem_sdiff.mp (hsub hi)).1).2⟩
  have hf : f b ∈ s b := by simp only [f,hb,↓reduceDIte]; exact (hs b hb).1.choose_spec
  exact (mem_sdiff.mp (hsub hf)).2 (mem_image_of_mem f hm)

private lemma restoreCost {β : Type} (T : Finset β) (d : β → ℕ)
    {m : ℕ} (hm : 1 ≤ m) {p a t : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : a*p = 1/2) (ht : 0 ≤ t) (hd : ∀ b ∈ T, 2 ≤ d b)
    (hs : ∀ k, 2 ≤ k → k ≤ m → ((T.filter fun b ↦ d b = k).card:ℝ) ≤ a^k*t)
    (hT : (T.card:ℝ) ≤ a^(m+1)*t) :
    ∑ b ∈ T, p^d b ≤ t/2 := by
  have scale : ∀ (k : ℕ) (S : Finset β), (S.card:ℝ) ≤ a^k*t →
      (S.card:ℝ)*p^k ≤ (1/2:ℝ)^k*t := by
    intro k S h
    apply (mul_le_mul_of_nonneg_right h (pow_pos hp k).le).trans_eq
    rw [mul_right_comm,← mul_pow,ha]
  have low : ∀ i, 1 ≤ i → i ≤ m →
      (∑ b ∈ T with d b ≤ i, p^d b) ≤ (1/2-(1/2:ℝ)^i)*t := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have h : T.filter (fun b ↦ d b ≤ 1) = ∅ :=
        filter_eq_empty_iff.mpr fun b hb ↦ by have := hd b hb; omega
      simp [h]
    | succ i hi ih =>
      intro h
      have eq : (∑ b ∈ T with d b ≤ i+1, p^d b) =
          (∑ b ∈ T with d b ≤ i, p^d b) + ∑ b ∈ T with d b = i+1, p^(i+1) := by
        simp only [sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro b _
        by_cases he : d b = i+1
        · simp [he]
        have he' : d b ≤ i+1 ↔ d b ≤ i := by omega
        simp [he,he']
      rw [eq,sum_const,nsmul_eq_mul]
      apply (add_le_add (ih (by omega)) (scale _ _ (hs _ (by omega) h))).trans_eq
      rw [pow_succ]; ring
  rw [← sum_filter_add_sum_filter_not T (fun b ↦ d b ≤ m)]
  have high : (∑ b ∈ T with ¬ d b ≤ m, p^d b) ≤ (1/2:ℝ)^(m+1)*t := by
    refine le_trans (b := ∑ _b ∈ T with ¬ d _b ≤ m, p^(m+1)) ?_ ?_
    · exact sum_le_sum fun b hb ↦ pow_le_pow_of_le_one hp.le hp1
        (Nat.lt_of_not_ge (mem_filter.mp hb).2)
    rw [sum_const,nsmul_eq_mul]
    exact scale _ _ ((Nat.cast_le.mpr (card_filter_le _ _)).trans hT)
  have h := add_le_add (low m hm le_rfl) high
  rw [pow_succ _ m] at h
  linarith only [h,mul_nonneg (by positivity : 0 ≤ (1/2:ℝ)^m) ht]

/- Run the polynomial budget with multiplier 128, endpoint 12800/r² and d = 1. -/
private lemma reducePair {n r m : ℕ} (hm : 3 ≤ m) (hr : 2^(512*m) ≤ r)
    (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = 2)
    (ht : 0 < P.card) (hN : (E.card:ℝ) ≤ ((r:ℝ)/4)^(m+1)*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤
        (r:ℝ)^2/100*P.card ∧
      (U.card:ℝ) ≤ (r:ℝ)/16*P.card ∧
      (Z.card:ℝ) ≤ (P.card:ℝ)/36 := by
  have hlarge : 4194304*m ≤ r := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le : m ≤ 2^m)) ?_
    change 2^22*2^m ≤ r
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 22+m ≤ 512*m)).trans hr
  have large : 4194304*(m:ℝ) ≤ r := by exact_mod_cast hlarge
  have mp : (3:ℝ) ≤ m := by exact_mod_cast hm
  have rp : (4:ℝ) ≤ r := by linarith
  have tp : (0:ℝ) < P.card := by exact_mod_cast ht
  let N := ((r:ℝ)/4)^(m+1)
  have hn : 1 ≤ N := one_le_pow₀ (by linarith : 1 ≤ (r:ℝ)/4)
  have np : 0 < N := by linarith
  let b := 12800/(r:ℝ)^2
  have bp : 0 < b := by unfold b; positivity
  have hb : (r:ℝ)^2*b = 12800 := by unfold b; field_simp
  have rb : (r:ℝ)*b ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    linarith
  have b1 : b ≤ 1 := by nlinarith
  have bk : 4*(r:ℝ)*(3*(16*(m*128)*b)) ≤ 128 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    linarith only [congrArg ((m:ℝ) * ·) hb,large,mp]
  let p := b/N
  have pp := div_pos bp np
  have pb : p ≤ b := div_le_self bp.le hn
  let d := fun _ : Finset (Fin n) ↦ 1
  let A := P.biUnion fun C ↦ C.powersetCard r
  let M := 128*(P.card:ℝ)
  let a := 1/(16*(m:ℝ))
  let K := 3*(16*((m:ℝ)*128)*b)
  have val : ∀ S : Finset (Finset (Fin n)), ∀ q, mass S d q = S.card*q := by
    intro S q
    simp [mass,d]
  have initial : mass E d p ≤ M := by
    rw [val]
    refine (mul_le_mul_of_nonneg_right hN pp.le).trans ?_
    change N*P.card*p ≤ _
    rw [mul_right_comm,show N*p = b by unfold p; field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith : b ≤ 128) tp.le
  have nextStep : ∀ S ⊆ E, ∀ q : ℝ, 0 < q → q ≤ b → mass S d q = M →
      (∃ f ∈ A, a ≤ mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q) ∨
      (∃ f ∈ G, K ≤ q*mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q) := by
    intro S hS q qp qb eq
    rw [val] at eq
    let x := (S.card:ℝ)/P.card
    have hx : (S.card:ℝ) = x*P.card := (div_mul_cancel₀ _ tp.ne').symm
    have xq : x*q = 128 := by
      rw [hx,mul_right_comm] at eq
      exact mul_right_cancel₀ tp.ne' eq
    have xp : 0 < x := pos_of_mul_pos_left (by rw [xq]; norm_num : 0 < x*q) qp.le
    have xbig : 8*(2:ℝ)*r ≤ x := by
      apply le_of_mul_le_mul_right _ qp
      linarith only [xq,rb,mul_le_mul_of_nonneg_left qb (Nat.cast_nonneg (α := ℝ) r)]
    rcases step (by omega) (by decide : 1 ≤ 1) (by decide : 1+1 ≤ 2) (by omega)
        G P S hp hdis hmax (hS.trans he) (fun B h ↦ h3 B (hS h)) hx ht xbig xp qp (qb.trans b1)
        (by norm_num [xq]) with ⟨f,hf,hw⟩|⟨f,hf,hw⟩
    · refine Or.inl ⟨f,hf,?_⟩
      rw [val]
      rw [Nat.cast_one] at hw
      have ha : a ≤ 1 := div_le_one (by positivity : 0 < 16*(m:ℝ)) |>.mpr (by linarith)
      exact ha.trans (by linarith only [xq,mul_le_mul_of_nonneg_right hw qp.le])
    · refine Or.inr ⟨f,hf,?_⟩
      rw [val]
      apply le_of_mul_le_mul_left _ (show 0 < 4*(r:ℝ) by positivity)
      unfold K
      linarith only [bk,xq,mul_le_mul_of_nonneg_right hw qp.le]
  obtain ⟨U,hu,Z,hz,hf,cu,cz⟩ := walk A G E d
    (fun _ _ ↦ (by omega : 1 ≤ m)) (show 0 < M by unfold M; positivity)
    (show 0 < a by unfold a; positivity) (show 0 < K by unfold K; positivity)
    nextStep E (Subset.refl _) p pp pb initial
  have hl : 128 ≤ (2:ℕ)^(128*m) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 7 ≤ 128*m by omega)
  have hs : 2048*(m:ℝ)^3*128 ≤ Real.sqrt r := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2048*m^3) hl) 2).trans
      (scaleFacts hm hr).2.2.2.1
  have log : Real.log b - Real.log p = (m+1:ℝ)*Real.log (r/4) := by
    unfold p N
    rw [Real.log_div bp.ne' np.ne',Real.log_pow]
    push_cast
    ring
  unfold K at cz
  rw [← mul_assoc] at cz
  obtain ⟨u,z⟩ := accounts mp rp (by norm_num : (1:ℝ) ≤ 128) tp bp pp hs initial log cu cz
  refine ⟨U,hu,Z,hz,?_,u,by linarith only [z]⟩
  rw [val] at hf
  apply le_of_mul_le_mul_right _ bp
  unfold M at hf
  linarith only [hf,congrArg (· * (P.card:ℝ)) hb]

/- Run one polynomial budget for the entire range 3 through m. -/
private lemma middle {n r m : ℕ} (hm : 3 ≤ m) (hr : 2^(512*m) ≤ r)
    (G P : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (ht : 0 < P.card) (hN : ((cliquesOf n r G).card:ℝ) ≤ ((r:ℝ)/4)^(m+1)*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      (U.card:ℝ) ≤ (r:ℝ)/16*P.card ∧ (Z.card:ℝ) ≤ (P.card:ℝ)/12 ∧
      ∀ k, 3 ≤ k → k ≤ m →
        (((cliquesOf n r G \ P).filter fun b ↦ (nbr r P b).card = k ∧
          Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤ ((r:ℝ)/4)^k*P.card := by
  obtain ⟨hpair,hd,hdr,hbig,hscale⟩ := scaleFacts hm hr
  have hrm := (ranks hm hpair).1
  let L : ℕ := 2^(128*m)
  have hl : 0 < L := by unfold L; positivity
  have mp : (3:ℝ) ≤ m := by exact_mod_cast hm
  have rp : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have tp : (0:ℝ) < P.card := by exact_mod_cast ht
  have lp : (0:ℝ) < L := by exact_mod_cast hl
  let N := ((r:ℝ)/4)^(m+1)
  have hn : 1 ≤ N := one_le_pow₀ (by linarith : 1 ≤ (r:ℝ)/4)
  have np : 0 < N := by linarith
  let b := 1/(256*(r:ℝ))
  have bp : 0 < b := by unfold b; positivity
  have hb : 256*r*b = 1 := by unfold b; field_simp
  have b1 : b ≤ 1 := by nlinarith
  let p := b/N
  have pp := div_pos bp np
  have pb : p ≤ b := div_le_self bp.le hn
  let k := fun x ↦ (nbr r P x).card
  let E := (cliquesOf n r G \ P).filter fun x ↦ 3 ≤ k x ∧ k x ≤ m
  let d := fun x ↦ k x - 1
  let A := P.biUnion fun C ↦ C.powersetCard r
  let M : ℝ := L*(P.card:ℝ)
  let a := 1/(16*(m:ℝ))
  let K := 16*((↑(m*L:ℕ)):ℝ)*b
  have h3 : ∀ x ∈ E, 3 ≤ k x ∧ k x ≤ m := fun _ h ↦ (mem_filter.mp h).2
  have initial : mass E d p ≤ M := by
    refine le_trans (b := ∑ _x ∈ E, p) ?_ ?_
    · apply sum_le_sum
      intro x hx
      have hh := h3 x hx
      exact (pow_le_pow_of_le_one pp.le (pb.trans b1)
        (show 1 ≤ d x by unfold d; omega)).trans_eq (pow_one _)
    rw [sum_const,nsmul_eq_mul]
    have hE : (E.card:ℝ) ≤ N*P.card :=
      (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans sdiff_subset))).trans hN
    refine (mul_le_mul_of_nonneg_right hE pp.le).trans ?_
    rw [mul_right_comm,show N*p = b by unfold p; field_simp]
    exact mul_le_mul_of_nonneg_right (b1.trans (by exact_mod_cast hl : (1:ℝ) ≤ L)) tp.le
  have nextStep : ∀ S ⊆ E, ∀ q : ℝ, 0 < q → q ≤ b → mass S d q = M →
      (∃ f ∈ A, a ≤ mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q) ∨
      (∃ f ∈ G, K ≤ q*mass (S.filter fun x ↦ f ∈ x.powersetCard r) d q) := by
    intro S hS q qp qb eq
    have mul : ∀ V ⊆ S, q*mass V d q = ∑ x ∈ V, q^(k x) :=
      fun V hv ↦ timesMass V k q (fun x hx ↦ le_trans (by decide : 1 ≤ 3) (h3 x (hS (hv hx))).1)
    have root : ∑ x ∈ S, q^(k x) = q*L*P.card := by rw [← mul S (Subset.refl _),eq,mul_assoc]
    rcases decision hm (by omega) hl hd hdr G P S hp hdis hmax
        (hS.trans (filter_subset _ _)) ht (fun x hx ↦ h3 x (hS hx)) qp qb hb root with
      ⟨f,hf,hw⟩|⟨f,hf,hw⟩
    · refine Or.inl ⟨f,hf,le_of_mul_le_mul_left ?_ qp⟩
      rw [mul _ (filter_subset _ _)]
      unfold a
      rw [← mul_div_assoc,mul_one]
      exact hw
    · refine Or.inr ⟨f,hf,?_⟩; rw [mul _ (filter_subset _ _)]; exact hw
  obtain ⟨U,hu,Z,hz,hf,cu,cz⟩ := walk A G E d
    (fun x hx ↦ (Nat.sub_le _ _).trans (h3 x hx).2) (show 0 < M by unfold M; positivity)
    (show 0 < a by unfold a; positivity) (show 0 < K by unfold K; positivity)
    nextStep E (Subset.refl _) p pp pb initial
  have hs : 2048*(m:ℝ)^3*L ≤ Real.sqrt r :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hbig)
  have log : Real.log b - Real.log p = (m+1:ℝ)*Real.log (r/4) := by
    unfold p N
    rw [Real.log_div bp.ne' np.ne',Real.log_pow]
    push_cast
    ring
  unfold K at cz
  rw [Nat.cast_mul] at cz
  obtain ⟨u,z⟩ := accounts mp rp (by exact_mod_cast hl : (1:ℝ) ≤ L) tp bp pp hs initial log cu cz
  refine ⟨U,hu,Z,hz,u,z,?_⟩
  intro j hj hjm
  let V := (cliquesOf n r G \ P).filter fun x ↦ k x = j ∧ Disjoint (U ∪ Z) (x.powersetCard r)
  apply scaledCount hjm bp tp lp hb (by exact_mod_cast hscale)
  change (V.card:ℝ)*b^j ≤ b*M
  have hh : V ⊆ E.filter (fun x ↦ Disjoint (U ∪ Z) (x.powersetCard r)) := by
    intro x hx
    obtain ⟨he,eq,hdisj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,eq.symm ▸ (And.intro hj hjm)⟩,hdisj⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans
    (show mass V d b ≤ _ from sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ ↦ by positivity)) hf) bp.le)
  rw [timesMass V k b (fun x hx ↦ by rw [(mem_filter.mp hx).2.1]; omega),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx ↦ by rw [(mem_filter.mp hx).2.1]

/- Unite both lists of decisions. Additional decisions only reduce residual counts. -/
private lemma collect {n r m : ℕ} (hm : 3 ≤ m) (hr : 2^(512*m) ≤ r)
    (G P : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (ht : 0 < P.card) (hN : ((cliquesOf n r G).card:ℝ) ≤ ((r:ℝ)/4)^(m+1)*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      (U.card:ℝ) ≤ (r:ℝ)/8*P.card ∧ (Z.card:ℝ) ≤ (P.card:ℝ)/8 ∧
      ∀ k, 2 ≤ k → k ≤ m →
        (((cliquesOf n r G \ P).filter fun b ↦ (nbr r P b).card = k ∧
          Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤ ((r:ℝ)/4)^k*P.card := by
  let Q := cliquesOf n r G
  let E := (Q \ P).filter fun b ↦ (nbr r P b).card = 2
  obtain ⟨A,ha,B,hb,pairs,ca,cb⟩ := reducePair hm hr
    G P E hp hdis hmax (filter_subset _ _)
    (fun _ hx ↦ (mem_filter.mp hx).2) ht
    ((Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans sdiff_subset))).trans hN)
  obtain ⟨U,hu,Z,hz,cu,cz,mid⟩ := middle hm hr G P hp hdis hmax ht hN
  refine ⟨A ∪ U,union_subset ha hu,B ∪ Z,union_subset hb hz,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [cu,ca]
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [cz,cb,Nat.cast_nonneg (α := ℝ) P.card]
  intro k hk hkm
  rcases hk.eq_or_lt with rfl|h
  · apply le_trans _ (pairs.trans (mul_le_mul_of_nonneg_right
      (show (r:ℝ)^2/100 ≤ (r/4:ℝ)^2 by nlinarith [sq_nonneg (r:ℝ)]) (by positivity)))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b he
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2⟩,h3.mono_left
      (union_subset_union subset_union_left subset_union_left)⟩
  apply le_trans _ (mid k h hkm)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b he
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h1,h2,h3.mono_left (union_subset_union subset_union_right subset_union_right)⟩

private lemma net {r t z v w : ℝ} (hr : 128 ≤ r) (ht : 0 < t)
    (hz : z ≤ t/8) (hv : (r-3)*t ≤ v+r/8*t) (hw : w ≤ t/2) :
    t+z+w < 2/r*v := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith)]
  linarith only [hv,mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_right hr ht.le,ht]

private lemma cover {m r n : ℕ} (hm : 3 ≤ m) (hr : 2^(512*m) ≤ r)
    (hn : n ≤ (r/4)^(m+1)) (G P : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ cliquesOf n r G) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    ∃ F ⊆ G, HitsCliques r F (cliquesOf n r G) ∧ F.card ≤ r*P.card := by
  have hrm := (ranks hm (scaleFacts hm hr).1).1
  classical
  let Q := cliquesOf n r G
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

  by_cases hP0 : P.card = 0
  · have hQ_emp : Q = ∅ := by
      by_contra hne
      obtain ⟨S, hSQ⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have h1 := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ)
        (fun X hX Y hY hXY ↦ (hXY ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm)).elim)
      rw [Finset.card_singleton, hP0] at h1; omega
    exact ⟨∅,empty_subset _,fun S hS ↦ by change S ∈ Q at hS; simp [hQ_emp] at hS,by simp⟩
  have hP_pos : 0 < P.card := Nat.pos_of_ne_zero hP0
  rcases private_pairing_or_free_faces (by omega) G P hP_sub hP_disj hP_max with
    ⟨F, hF_sub, hF_hit, hF_card⟩ | ⟨U₀, hU₀_sub, hU₀_card, hpriv_hit⟩
  · exact ⟨F,hF_sub,hF_hit,hF_card⟩

  have hQ_gs : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
  let baseFaces := P.biUnion fun C ↦ C.powersetCard r
  have hN : (Q.card:ℝ) ≤ ((r:ℝ)/4)^(m+1)*P.card := by
    have hh : (Q.card:ℝ) ≤ ((↑(r/4:ℕ)):ℝ)^(m+1)*P.card := by
      exact_mod_cast hQ_gs.trans (Nat.mul_le_mul_right _ hn)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by simpa using
        (Nat.cast_div_le (α := ℝ) (m := r) (n := 4))) _) (by positivity))
  obtain ⟨W,hW,Z,hZ,hWc,hZc,hclasses⟩ :=
    collect hm hr G P hP_sub hP_disj hP_max hP_pos hN
  let U := U₀ \ W
  have hU_sub_U₀ : U ⊆ U₀ := sdiff_subset
  have hU_sub_base : U ⊆ baseFaces := hU_sub_U₀.trans hU₀_sub
  let T := Q.filter fun S ↦ Disjoint ((baseFaces \ U) ∪ Z) (S.powersetCard r)
  let s := fun S : Finset (Fin n) ↦ baseFaces ∩ S.powersetCard r
  have hs : ∀ S ∈ T, s S ⊆ U := by
    intro S hS e he
    obtain ⟨hb,hf⟩ := mem_inter.mp he
    by_contra hn'
    exact disjoint_left.mp (mem_filter.mp hS).2 (mem_union_left _ (mem_sdiff.mpr ⟨hb,hn'⟩)) hf
  have hcenter : ∀ S ∈ P, (s S).card = r+1 := by
    intro S hS
    have hh : S.powersetCard r ⊆ baseFaces := subset_biUnion_of_mem _ hS
    unfold s
    rw [inter_eq_right.mpr hh,card_powersetCard,hQ_card _ (hP_sub hS),Nat.choose_succ_self_right]
  have hsize : ∀ S ∈ T, 2 ≤ (s S).card := by
    intro S hS
    have hSQ := (mem_filter.mp hS).1
    by_cases hSP : S ∈ P
    · rw [hcenter _ hSP]; omega
    unfold s baseFaces
    rw [baseEq P S (fun C hC ↦ hQ_card C (hP_sub hC)) hP_disj (hQ_card _ hSQ) hSP]
    let S_nbr := nbr r P S
    have hpos_nbr : 1 ≤ S_nbr.card := by
      by_contra h0
      have hemp : S_nbr = ∅ := Finset.card_eq_zero.mp (by omega)
      have hdisj_all : ∀ C ∈ P, Disjoint (S.powersetCard r) (C.powersetCard r) := fun C hC ↦ by
        by_contra hnd
        have : C ∈ S_nbr := Finset.mem_filter.mpr ⟨hC, hnd⟩
        rw [hemp] at this; simp at this
      have hP'_disj : IsFaceDisjoint r (insert S P) := by
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXP <;> rcases Finset.mem_insert.mp hY with rfl | hYP
        · exact (hXY rfl).elim
        · exact hdisj_all Y hYP
        · exact (hdisj_all X hXP).symm
        · exact hP_disj hXP hYP hXY
      have hle := hP_max (insert S P) (Finset.insert_subset hSQ hP_sub) hP'_disj
      rw [Finset.card_insert_of_notMem hSP] at hle; omega
    by_cases h1 : S_nbr.card = 1
    · obtain ⟨e, heDiff0, heS⟩ := hpriv_hit S (Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩) h1
      obtain ⟨heBase, heNotU₀⟩ := Finset.mem_sdiff.mp heDiff0
      exact (heNotU₀ (hU_sub_U₀ (hs S hS (mem_inter.mpr ⟨heBase,heS⟩)))).elim
    change 2 ≤ S_nbr.card
    omega
  have hcount : ∀ k, 2 ≤ k → k ≤ m →
      ((T.filter fun S ↦ (s S).card = k).card:ℝ) ≤ ((r:ℝ)/4)^k*P.card := by
    intro k hk hkm
    apply le_trans _ (hclasses k hk hkm)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro S hS
    obtain ⟨ht,he⟩ := mem_filter.mp hS
    obtain ⟨hq,hd⟩ := mem_filter.mp ht
    have hp : S ∉ P := fun h ↦ by have := hcenter S h; omega
    have hw : W ⊆ baseFaces \ U := fun e h ↦
      mem_sdiff.mpr ⟨hW h,fun hh ↦ (mem_sdiff.mp hh).2 h⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,hp⟩,
      (baseEq P S (fun C hC ↦ hQ_card C (hP_sub hC)) hP_disj (hQ_card _ hq) hp).symm.trans he,
      hd.mono_left (union_subset_union hw (Subset.refl _))⟩
  have hr' : (128:ℝ) ≤ r := by exact_mod_cast (show 128 ≤ r by omega)
  have hrp : (0:ℝ) < r := by linarith
  have hp : 0 < 2/(r:ℝ) := by positivity
  have hp1 : 2/(r:ℝ) ≤ 1 := (div_le_one hrp).mpr (by linarith)
  have hcost := restoreCost T (fun S ↦ (s S).card) (by omega : 1 ≤ m) hp hp1
    (by field_simp; ring : (r:ℝ)/4*(2/r) = 1/2) (Nat.cast_nonneg P.card)
    hsize hcount ((Nat.cast_le.mpr (card_filter_le _ _)).trans hN)
  have hv : ((r:ℝ)-3)*P.card ≤ (U.card:ℝ)+r/8*P.card := by
    have h : (↑(r-3:ℕ):ℝ)*P.card ≤ (U.card:ℝ)+W.card := by
      exact_mod_cast hU₀_card.trans (card_le_card_sdiff_add_card (t := W))
    rw [Nat.cast_sub (by omega : 3 ≤ r)] at h
    push_cast at h
    linarith only [h,hWc]
  obtain ⟨O,hO_sub_U,hO_card,hno⟩ := omitFaces U T s
    (fun S hS ↦ ⟨card_pos.mp (by have := hsize S hS; omega),hs S hS⟩)
    hp hp1 (P.card+Z.card) (by
      rw [Nat.cast_add]
      exact net hr' (by exact_mod_cast hP_pos) hZc hv hcost)
  let F := baseFaces \ O
  have hbase_sub_G : baseFaces ⊆ G := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨C, hCP, heC⟩
    exact (Finset.mem_filter.mp (hP_sub hCP)).2 heC
  have hbase_card : baseFaces.card = (r + 1) * P.card := by
    rw [Finset.card_biUnion hP_disj]
    have hterm : ∀ C ∈ P, (C.powersetCard r).card = r + 1 := fun C hC ↦ by
      rw [Finset.card_powersetCard, hQ_card C (hP_sub hC)]; simp [Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hO_sub_base : O ⊆ baseFaces := hO_sub_U.trans hU_sub_base
  have hF_sub : F ⊆ G := Finset.sdiff_subset.trans hbase_sub_G

  have hF_card : (F ∪ Z).card ≤ r * P.card := by
    apply (card_union_le _ _).trans
    unfold F
    rw [Finset.card_sdiff_of_subset hO_sub_base, hbase_card]
    have : (r + 1) * P.card = P.card + r * P.card := by ring
    have hh := card_le_card hO_sub_base
    rw [hbase_card] at hh
    omega

  have hF_hit : HitsCliques r (F ∪ Z) Q := by
    intro S hSQ
    by_contra h
    have hd : Disjoint (F ∪ Z) (S.powersetCard r) :=
      disjoint_left.mpr fun e he he' ↦ h ⟨e,he,he'⟩
    have sub : baseFaces \ U ⊆ F := fun _ he ↦ mem_sdiff.mpr
      ⟨(mem_sdiff.mp he).1,fun ho ↦ (mem_sdiff.mp he).2 (hO_sub_U ho)⟩
    apply hno S (mem_filter.mpr ⟨hSQ,hd.mono_left (union_subset_union sub (Subset.refl _))⟩)
    intro e he
    obtain ⟨hb,hf⟩ := mem_inter.mp he
    by_contra ho
    exact disjoint_left.mp hd (mem_union_left _ (mem_sdiff.mpr ⟨hb,ho⟩)) hf
  exact ⟨_,union_subset hF_sub hZ,hF_hit,hF_card⟩

end QuasiPoly

open Finset Erdos719.Cubic Erdos719.ThreeRGe8

private lemma quasiPolyRank {r m : ℕ} (hr : quasiPolyMinRank ≤ r)
    (hm : m ≤ quasiPolyExp r) : 2^(512*m) ≤ r := by
  simp only [quasiPolyExp,hr,↓reduceIte] at hm
  have rp : 0 < r := lt_of_lt_of_le (by unfold quasiPolyMinRank; positivity) hr
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 512*m ≤ Nat.log 2 r by omega)) (Nat.pow_log_le_self _ rp.ne')

private lemma quasiPolyThree {r : ℕ} (hr : quasiPolyMinRank ≤ r) : 3 ≤ quasiPolyExp r := by
  have hrp := hr
  unfold quasiPolyMinRank at hrp
  have h : 1536 ≤ Nat.log 2 r := by
    generalize 1536 = a at hrp ⊢
    exact Nat.le_log_of_pow_le (by decide) hrp
  simp only [quasiPolyExp,hr,↓reduceIte]
  omega

/-- Decomposition bound for each admissible integer exponent. -/
theorem erdos_719_quasipoly_cone :
    ∀ r m n : ℕ, quasiPolyMinRank ≤ r → 3 ≤ m → m ≤ quasiPolyExp r →
    n ≤ (r / 4) ^ (m + 1) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  classical
  intro r m n hr hm he hn G hG
  let Q := cliquesOf n r G
  let packings := Q.powerset.filter (IsFaceDisjoint r)
  have hemp_in : (∅ : Finset (Finset (Fin n))) ∈ packings :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Q), fun _ h ↦ by simp at h⟩
  obtain ⟨P, hP_mem, hP_max_pack⟩ := packings.exists_max_image Finset.card ⟨∅, hemp_in⟩
  have hP_sub : P ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1
  have hP_disj : IsFaceDisjoint r P := (Finset.mem_filter.mp hP_mem).2
  have hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card := fun P' h1 h2 ↦
    hP_max_pack P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩)
  obtain ⟨F,hF,hit,hc⟩ := QuasiPoly.cover hm (quasiPolyRank hr he) hn G P hP_sub hP_disj hP_max
  exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj F hF hit hc

/-- Decomposition bound at the largest admissible exponent. Below rank 2^1536, quasiPolyExp r = 0 and the range reduces to n ≤ r / 4. -/
theorem erdos_719_quasipoly :
    ∀ r n : ℕ, n ≤ (r / 4) ^ (quasiPolyExp r + 1) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r n hn
  by_cases hr : quasiPolyMinRank ≤ r
  · exact erdos_719_quasipoly_cone r _ n hr (quasiPolyThree hr) le_rfl hn
  simp only [quasiPolyExp,hr,↓reduceIte,zero_add,pow_one] at hn
  intro H hH
  refine exists_decomp_of_primal_packing_and_hit H hH ∅ (empty_subset _)
    (fun _ hx ↦ by simp at hx) ∅ (empty_subset _) ?_ (by simp)
  intro S hS
  have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hh := card_le_univ S
  rw [Fintype.card_fin] at hh
  omega

/-- The binary logarithm is bounded by a constant multiple of the exponent above the threshold. -/
theorem quasiPolyExp_linear_log :
    ∃ C : ℕ, 0 < C ∧ ∀ r : ℕ, quasiPolyMinRank ≤ r → Nat.log 2 r ≤ C * quasiPolyExp r := by
  refine ⟨1024,by decide,?_⟩
  intro r hr
  have h := quasiPolyThree hr
  simp only [quasiPolyExp,hr,↓reduceIte] at h ⊢
  omega

/-- The clique-covering inequality for any maximum face-disjoint packing. The decomposition theorem is `erdos_719_quasipoly`. -/
theorem erdos_719_pure_quasipoly :
    ∀ r n : ℕ, n ≤ (r / 4) ^ (quasiPolyExp r + 1) →
    ∀ H P : Finset (Finset (Fin n)), P ⊆ cliquesOf n r H → IsFaceDisjoint r P →
      (∀ P' ⊆ cliquesOf n r H, IsFaceDisjoint r P' → P'.card ≤ P.card) →
      ∃ F ⊆ H, HitsCliques r F (cliquesOf n r H) ∧ F.card ≤ r * P.card := by
  intro r n hn H P hp hd hmax
  by_cases hr : quasiPolyMinRank ≤ r
  · exact QuasiPoly.cover (quasiPolyThree hr) (quasiPolyRank hr le_rfl) hn H P hp hd hmax
  simp only [quasiPolyExp,hr,↓reduceIte,zero_add,pow_one] at hn
  refine ⟨∅,empty_subset _,?_,by simp⟩
  intro S hS
  have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hh := card_le_univ S
  rw [Fintype.card_fin] at hh
  omega

end Erdos719
