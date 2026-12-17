module

public import Erdos719.CubicCone
public import Erdos719.ThreeRGe8

/-!
# Erdős 719 beyond every fixed power

For class k = j+1 the retention probability satisfies x p^j = 32 m².
The loop charges keeps to a logarithm and purchases to 4 j r p.
The final Boolean experiment charges one restoration per failed constraint.
-/

@[expose] public section

namespace Erdos719

/-- The rank threshold (128m²)ᵐ for degree parameter m. -/
def superPolyThreshold (m : ℕ) : ℕ :=
  (128 * m ^ 2) ^ m

namespace SuperPoly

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

private lemma perCenter {n r : ℕ} (C F : Finset (Fin n)) (hc : C.card = r+1)
    (hf : F.card = r) (ho : F ∉ C.powersetCard r)
    (S : Finset (Finset (Fin n))) (hs : ∀ B ∈ S, B.card = r+1 ∧ F ∈ B.powersetCard r ∧
      ¬ Disjoint (B.powersetCard r) (C.powersetCard r)) : S.card ≤ 2 := by
  have aux : ∀ B ∈ S, B ∈ (C \ F).image (fun x ↦ insert x F) ∧ (C \ F).card ≤ 2 := by
    intro B hB
    obtain ⟨hb,hfB,hnd⟩ := hs B hB
    obtain ⟨e,he,hec⟩ := not_disjoint_iff.mp hnd
    obtain ⟨heb,her⟩ := mem_powersetCard.mp he
    have sub := (mem_powersetCard.mp hfB).1
    have hne : ¬ e ⊆ F := fun h ↦ ho ((eq_of_subset_of_card_le h (by omega)) ▸ hec)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hne
    have eq : insert x F = B := eq_of_subset_of_card_le (insert_subset (heb hx) sub)
      (by rw [card_insert_of_notMem hx',hf,hb])
    refine ⟨mem_image.mpr ⟨x,mem_sdiff.mpr ⟨(mem_powersetCard.mp hec).1 hx,hx'⟩,eq⟩,?_⟩
    have h1 : (C \ e).card = 1 := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp hec).1,hc,her]; omega
    have h2 : C \ F ⊆ insert x (C \ e) := by
      intro y hy
      obtain ⟨hyc,hyf⟩ := mem_sdiff.mp hy
      by_cases hye : y ∈ e
      · have := heb hye
        rw [← eq,mem_insert] at this
        exact mem_insert.mpr (.inl (this.resolve_right hyf))
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyc,hye⟩)
    exact (card_le_card h2).trans ((card_insert_le _ _).trans (by omega))
  rcases S.eq_empty_or_nonempty with h|⟨B,hB⟩
  · simp [h]
  exact (card_le_card (show S ⊆ (C \ F).image (fun x ↦ insert x F) from
    fun b hb ↦ (aux b hb).1)).trans (card_image_le.trans (aux B hB).2)

private lemma multiplicity {n r k : ℕ} (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1)
    (he : ∀ B ∈ E, B.card = r+1 ∧
      (P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)).card = k)
    (F : Finset (Fin n)) (hf : F.card = r)
    (ho : F ∉ P.biUnion (fun C ↦ C.powersetCard r)) :
    k * (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ 2 * P.card := by
  let S := E.filter fun B ↦ F ∈ B.powersetCard r
  let R := fun B C : Finset (Fin n) ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
  calc k * S.card = ∑ B ∈ S, (P.filter (R B)).card := by
         rw [sum_congr rfl (show ∀ B ∈ S, (P.filter (R B)).card = k from
           fun B h ↦ (he B (mem_filter.mp h).1).2),sum_const,smul_eq_mul,mul_comm]
       _ = ∑ C ∈ P, (S.filter fun B ↦ R B C).card := by
         simp only [card_filter]
         rw [sum_comm]
       _ ≤ ∑ _C ∈ P, 2 := by
         refine sum_le_sum fun C hC ↦ perCenter C F (hp C hC) hf
           (fun h ↦ ho (mem_biUnion.mpr ⟨C,hC,h⟩)) _ ?_
         intro B hB
         obtain ⟨hs,hd⟩ := mem_filter.mp hB
         obtain ⟨hb,hfb⟩ := mem_filter.mp hs
         exact ⟨(he B hb).1,hfb,hd⟩
       _ = 2*P.card := by rw [sum_const,smul_eq_mul,mul_comm]

/- Strong induction on the surviving class. The last step has its own budget w. -/
private lemma loop {n r : ℕ} (A G E : Finset (Finset (Fin n)))
    {t B m w : ℝ} (ht : 1 ≤ t) (hB : 0 < B) (hm : 0 < m) (hw : 0 ≤ w)
    (L : ℝ → ℝ) (hL : ∀ x y, B ≤ y → y ≤ x → 0 ≤ L x ∧ L x ≤ L y)
    (step : ∀ S ⊆ E, ∀ x : ℝ, (S.card:ℝ) = x*t → B < x →
      (∃ f ∈ A, x ≤ m*((S.filter fun b ↦ f ∈ b.powersetCard r).card:ℝ)) ∨
      (∃ f ∈ G, let k : ℝ := (S.filter fun b ↦ f ∈ b.powersetCard r).card
                0 < k ∧ 1 ≤ w*t ∧
                  ∀ y, B ≤ y → y*t+k = x*t → 1 ≤ (L y-L x)*t))
    {N : ℝ} (hN : B ≤ N) (he : (E.card:ℝ) ≤ N*t) :
    ∃ U ⊆ A, ∃ Z ⊆ G,
      ((E.filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤ B*t ∧
      (U.card:ℝ) ≤ (1+m*(Real.log N-Real.log B))*t ∧
      (Z.card:ℝ) ≤ (w+L B)*t := by
  have ht' : 0 < t := by linarith
  have aux : ∀ S ⊆ E, ∀ x : ℝ, (S.card:ℝ) = x*t → B < x →
      ∃ U ⊆ A, ∃ Z ⊆ G,
        ((S.filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤ B*t ∧
        (U.card:ℝ) ≤ (1+m*(Real.log x-Real.log B))*t ∧
        (Z.card:ℝ) ≤ (w+L B-L x)*t := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hs x hx hb
      have xp := hB.trans hb
      have key : ∃ f, let k : ℝ := (S.filter fun b ↦ f ∈ b.powersetCard r).card
                      0 < k ∧ ((f ∈ A ∧ x ≤ m*k) ∨ (f ∈ G ∧ 1 ≤ w*t ∧
                        ∀ y, B ≤ y → y*t+k = x*t → 1 ≤ (L y-L x)*t)) := by
        rcases step S hs x hx hb with ⟨f,hf,hk⟩|⟨f,hf,hk,hw',hs'⟩
        · exact ⟨f,pos_of_mul_pos_right (xp.trans_le hk) hm.le,.inl ⟨hf,hk⟩⟩
        exact ⟨f,hk,.inr ⟨hf,hw',hs'⟩⟩
      obtain ⟨f,hk,hcase⟩ := key
      let S' := S.filter fun b ↦ f ∉ b.powersetCard r
      let k : ℝ := (S.filter fun b ↦ f ∈ b.powersetCard r).card
      let y : ℝ := S'.card / t
      have hy : (S'.card:ℝ) = y*t := (div_mul_cancel₀ _ ht'.ne').symm
      have hyk : y*t + k = x*t := by
        rw [← hy,← hx,add_comm]
        unfold k
        exact_mod_cast card_filter_add_card_filter_not (s := S) (fun b ↦ f ∈ b.powersetCard r)
      have hyx : y < x := lt_of_mul_lt_mul_right (by linarith : y*t < x*t) ht'.le
      let z := max B y
      have hz : B ≤ z := le_max_left _ _
      have hzx : z ≤ x := max_le hb.le hyx.le
      have hl := (hL x z hz hzx).2
      have hlog := Real.log_le_log (hB.trans_le hz) hzx
      have rec' : ∃ U ⊆ A, ∃ Z ⊆ G,
          ((S'.filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤ B*t ∧
          (U.card:ℝ) ≤ (1+m*(Real.log x-Real.log B))*t ∧
          (Z.card:ℝ) ≤ (w+L B-L x)*t ∧
          (x ≤ m*k → (U.card:ℝ)+1 ≤ (1+m*(Real.log x-Real.log B))*t) ∧
          (1 ≤ w*t → (B ≤ y → 1 ≤ (L y-L x)*t) →
            (Z.card:ℝ)+1 ≤ (w+L B-L x)*t) := by
        by_cases hyb : B < y
        · have hs' : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨filter_subset _ _,fun h ↦ hyx.ne (mul_right_cancel₀ ht'.ne'
              (hy.symm.trans (h ▸ hx)))⟩
          obtain ⟨U,hu,Z,hg,hc,hu',hg'⟩ := ih S' hs' (hs'.1.trans hs) y hy hyb
          have hz' : z = y := max_eq_right hyb.le
          rw [hz'] at hlog hl
          refine ⟨U,hu,Z,hg,hc,?_,?_,?_,?_⟩
          · nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ m*t by positivity)]
          · nlinarith
          · intro h
            have hyp := hB.trans hyb
            have h1 := Real.log_le_sub_one_of_pos (div_pos hyp xp)
            rw [Real.log_div hyp.ne' xp.ne'] at h1
            have h2 : (Real.log y - Real.log x + 1)*x ≤ y := by
              rw [← le_div_iff₀ xp]; linarith
            apply le_of_mul_le_mul_right _ xp
            linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ m*t by positivity),
              mul_le_mul_of_nonneg_right hu' xp.le,congrArg (m * ·) hyk,h]
          · intro _ h
            linarith [h hyb.le]
        · have h1 := mul_nonneg (mul_nonneg hm.le
            (sub_nonneg.mpr (Real.log_le_log hB hb.le))) ht'.le
          have h2 := mul_nonneg (sub_nonneg.mpr (hL x B le_rfl hb.le).2) ht'.le
          refine ⟨∅,empty_subset _,∅,empty_subset _,?_,?_⟩
          · simpa using hy.trans_le (mul_le_mul_of_nonneg_right (le_of_not_gt hyb) ht'.le)
          · simp only [card_empty,Nat.cast_zero]
            constructor
            · linarith
            constructor
            · linarith [mul_nonneg hw ht'.le]
            constructor
            · intro _; linarith
            · intro h _; linarith
      obtain ⟨U,hu,Z,hg,hc,hu',hg',hk',hb'⟩ := rec'
      have hsub : ((S.filter fun b ↦ Disjoint (insert f (U ∪ Z)) (b.powersetCard r)).card:ℝ) ≤ B*t := by
        apply le_trans _ hc
        apply Nat.cast_le.mpr
        apply card_le_card
        intro b h
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,disjoint_left.mp h2 (mem_insert_self _ _)⟩,
          h2.mono_left (subset_insert _ _)⟩
      rcases hcase with ⟨hf,h⟩|⟨hf,h,h'⟩
      · refine ⟨insert f U,insert_subset hf hu,Z,hg,by simpa only [insert_union] using hsub,?_,hg'⟩
        exact le_trans (by exact_mod_cast card_insert_le f U) (hk' h)
      · refine ⟨U,hu,insert f Z,insert_subset hf hg,by simpa only [union_insert] using hsub,hu',?_⟩
        exact le_trans (by exact_mod_cast card_insert_le f Z) (hb' h fun h0 ↦ h' y h0 hyk)
  by_cases hb : B < (E.card:ℝ)/t
  · have h := (div_le_iff₀ ht').mpr he
    obtain ⟨U,hu,Z,hg,hc,hu',hg'⟩ := aux E (Subset.refl _) _ (div_mul_cancel₀ _ ht'.ne').symm hb
    refine ⟨U,hu,Z,hg,hc,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right (Real.log_le_log (hB.trans hb) h)
        (show 0 ≤ m*t by positivity)]
    · nlinarith [(hL _ B le_rfl hb.le).1]
  · refine ⟨∅,empty_subset _,∅,empty_subset _,?_,?_,?_⟩
    · simpa using (div_le_iff₀ ht').mp (le_of_not_gt hb)
    · simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg (by nlinarith [Real.log_le_log hB hN]) ht'.le
    · simp only [card_empty,Nat.cast_zero]
      exact mul_nonneg (add_nonneg hw (hL B B le_rfl le_rfl).1) ht'.le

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
    rcases (share_face_iff_exists_swap hC_card (hB_card B₁ hB₁) hB1C_ne.symm).mp (fun h ↦ hnd_k h.symm) with
      ⟨i, hiC, u, huC, hB₁_eq⟩
    let S_face := E.filter fun B₂ ↦ C.erase i ∈ B₂.powersetCard r
    let S_apex := (C.erase i).image fun j ↦ insert u (C.erase j)
    have hsub : (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          ¬ Disjoint (B₂.powersetCard r) (C.powersetCard r)) ⊆ S_face ∪ S_apex := by
      intro B₂ hB₂
      obtain ⟨hB₂E, hne12, hnd12, hnd2C⟩ := Finset.mem_filter.mp hB₂
      have hB2C_ne : B₂ ≠ C := fun h ↦ hB_notP B₂ hB₂E (h ▸ hcm)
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
          have hrc := (share_face_iff_card_inter (hB_card B₁ hB₁) (hB_card B₂ hB₂E) hne12).mp hnd12
          have hle := Finset.card_le_card hinter
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, hjC⟩),
            Finset.card_erase_of_mem hiC, hC_card] at hle
          omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, hjC⟩, ?_⟩)
        rw [hB₂_eq, huv]
    have hS_face_le : S_face.card ≤ D :=
      hD C (hcm) (C.erase i) (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i C,
        by rw [Finset.card_erase_of_mem hiC, hC_card]; omega⟩)
    have hS_apex_le : S_apex.card ≤ r := by
      calc S_apex.card ≤ (C.erase i).card := Finset.card_image_le
        _ = r := by rw [Finset.card_erase_of_mem hiC, hC_card]; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS_face_le hS_apex_le))
  · let g := fun t : Finset (Finset (Fin n)) ↦ E.filter fun B ↦ t ⊆ nbr r P B
    have hf : (T.powersetCard 2).card * 4 ≤ 2*(j+1)^2 := by
      rw [card_powersetCard,ht,Nat.choose_two_right,sq]
      have := Nat.mul_le_mul_left (j+1) (Nat.sub_le (j+1) 1)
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

/- Choose p so x p^j is constant, where the class size is j+1. -/

private noncomputable def prob (j : ℕ) (c x : ℝ) :=
  Real.exp ((Real.log c - Real.log x) / j)

private lemma probPos (j : ℕ) (c x : ℝ) : 0 < prob j c x := Real.exp_pos _

private lemma probAnti {j : ℕ} {c x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    prob j c x ≤ prob j c y :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.log_le_log hy hyx) _) (Nat.cast_nonneg _))

private lemma probPow {j : ℕ} {c x : ℝ} (hj : 1 ≤ j) (hc : 0 < c) (hx : 0 < x) :
    x * prob j c x ^ j = c := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rw [prob,← Real.exp_natCast_mul,mul_div_cancel₀ _ hj'.ne',Real.exp_sub,
    Real.exp_log hc,Real.exp_log hx,mul_div_cancel₀ _ hx.ne']

/- A purchase before crossing the target increases the potential by at least 1/t. -/
private lemma gain {j : ℕ} {r c x y t K : ℝ} (hj : 1 ≤ j) (hr : 0 < r)
    (ht : 0 < t) (hy : 0 < y) (hx : 0 < x)
    (hk : x ≤ 4*r*prob j c x*K) (he : y*t+K = x*t) :
    1 ≤ (4*j*r*prob j c y - 4*j*r*prob j c x)*t := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hp := probPos j c x
  have hq := probPos j c y
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h2
  have eq : (j:ℝ)*(Real.log (prob j c y)-Real.log (prob j c x)) =
      Real.log x - Real.log y := by
    rw [prob,prob,Real.log_exp,Real.log_exp,mul_sub,mul_div_cancel₀ _ hj'.ne',
      mul_div_cancel₀ _ hj'.ne']; ring
  have h3 : 1-y/x ≤ (j:ℝ)*(prob j c y/prob j c x-1) := by
    linarith only [h1,eq,mul_le_mul_of_nonneg_left h2 hj'.le]
  have h4 : (x-y)*prob j c x ≤ (j:ℝ)*(prob j c y-prob j c x)*x := by
    field_simp at h3
    linarith only [h3]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4*r*t by positivity),
    congrArg (fun z ↦ 4*r*prob j c x*z) he,hk]

private lemma smallProb {j : ℕ} {r c a : ℝ} (hj : 1 ≤ j) (hr : 0 < r) (hc : 0 < c)
    (ha : 0 < a) (hb : 4*c*(4*a)^j ≤ r) :
    a*r*prob j c ((r/4)^(j+1)) ≤ 1 := by
  let B := (r/4)^(j+1)
  have hB : 0 < B := by unfold B; positivity
  have he := probPow hj hc hB
  apply le_of_pow_le_pow_left₀ (show j ≠ 0 by omega) (by norm_num)
  rw [one_pow,mul_pow]
  apply le_of_mul_le_mul_left _ hB
  rw [← mul_assoc,mul_right_comm,he,mul_one]
  calc c * (a*r)^j = 4*c*(4*a)^j*(r/4)^j/4 := by
         rw [mul_pow,mul_pow,div_pow]; field_simp
       _ ≤ r*(r/4)^j/4 := by gcongr
       _ = B := by unfold B; rw [pow_succ]; ring

private lemma buy {j : ℕ} {p x r m D K : ℝ}
    (hm : 1 ≤ m) (hj : (j:ℝ)+1 ≤ m) (hp : 0 < p)
    (hx : x*p^j = 32*m^2) (hr : 8*m*r ≤ x) (hd : ¬ x ≤ 8*((j:ℝ)+1)*D)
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
    {p : ℝ} (hprob : 0 < p) (hprob1 : p ≤ 1) (hprobx : x*p^j = 32*(m:ℝ)^2) :
    (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r),
       x ≤ 8*((j:ℝ)+1) * ((E.filter fun B ↦ f ∈ B.powersetCard r).card:ℝ)) ∨
    (∃ f ∈ G, let K := (E.filter fun B ↦ f ∈ B.powersetCard r).card
              K ≤ P.card ∧ x ≤ 4*(r:ℝ)*p*K) := by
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
  obtain ⟨hfg,hfa,hfr⟩ := mem_filter.mp hf
  have hmul := multiplicity (k := j+1) P E (fun C hC ↦ hQ C (hp hC))
    (fun b hb ↦ ⟨hQ b (mem_sdiff.mp (hE b hb)).1,h3 b hb⟩) f hfr hfa
  have hkt := (Nat.mul_le_mul_right (deg f) (show 2 ≤ j+1 by omega)).trans hmul
  refine Or.inr ⟨f,hfg,Nat.le_of_mul_le_mul_left hkt (by decide),?_⟩
  rw [hx,mul_right_comm x] at h
  exact buy (by exact_mod_cast (show 1 ≤ m by omega)) (by exact_mod_cast hjm) hprob
    hprobx hbig hu' (le_of_mul_le_mul_right (h.trans_eq (mul_comm _ _)) hp')
    (Nat.cast_nonneg _)

private lemma ranks {r m : ℕ} (hm : 3 ≤ m) (hr : superPolyThreshold m ≤ r) :
    128*m ≤ r ∧ 512*(m:ℝ)^3 ≤ Real.sqrt r := by
  unfold superPolyThreshold at hr
  have h : (512*m^3)^2 ≤ r := by
    calc (512*m^3)^2 ≤ (128*m^2)^3 := by
           rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
           exact Nat.mul_le_mul_right _ (by decide)
         _ ≤ (128*m^2)^m := Nat.pow_le_pow_right (by positivity) hm
         _ ≤ r := hr
  have h1 : m ≤ m^3 := Nat.le_self_pow (by decide) _
  constructor
  · have := Nat.le_self_pow (show 2 ≠ 0 by decide) (512*m^3)
    omega
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h)

private lemma budget {m r b : ℝ} (hm : 1 ≤ m) (hr : 4 ≤ r)
    (hs : 512*m^3 ≤ Real.sqrt r) (hb : 1 ≤ b) :
    1+8*m*((m+1)*Real.log (r/4)-Real.log b) ≤ r/(8*m) := by
  have hr' : 0 < r := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr')
  rw [Real.log_sqrt hr'.le] at h1
  have h2 : Real.log (r/4) ≤ 2*Real.sqrt r :=
    (Real.log_le_log (by positivity) (by linarith : r/4 ≤ r)).trans (by linarith)
  have h3 : (m+1)*Real.log (r/4)-Real.log b ≤ 2*m*(2*Real.sqrt r) := by
    exact (sub_le_self _ (Real.log_nonneg hb)).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m+1) |>.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have h4 : 1 ≤ m^2*Real.sqrt r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) ((Real.le_sqrt (by norm_num) hr'.le).mpr (by linarith))
  rw [le_div_iff₀ (by positivity)]
  have h5 : 1+8*m*((m+1)*Real.log (r/4)-Real.log b) ≤ 33*m^2*Real.sqrt r := by
    linarith only [h4,mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8*m by positivity)]
  have h6 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg r)
  rw [← sq,Real.sq_sqrt hr'.le] at h6
  linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ 8*m by positivity),h6,hr]

private lemma reduceClass {n r m j : ℕ} (hm : 3 ≤ m) (hr : superPolyThreshold m ≤ r)
    (hj : 1 ≤ j) (hjm : j+1 ≤ m) (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = j+1)
    (ht : 0 < P.card) (hN : (E.card:ℝ) ≤ ((r:ℝ)/4)^(m+1)*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤
        ((r:ℝ)/4)^(j+1)*P.card ∧
      (U.card:ℝ) ≤ (r:ℝ)/(8*m)*P.card ∧
      (Z.card:ℝ) ≤ 1/(8*(m:ℝ))*P.card := by
  obtain ⟨hrm,hs⟩ := ranks hm hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have ht' : (1:ℝ) ≤ P.card := by exact_mod_cast ht
  have ht0 : (0:ℝ) < P.card := by linarith
  have h4 : 1 ≤ (r:ℝ)/4 := by linarith
  let B := ((r:ℝ)/4)^(j+1)
  have hB : 1 ≤ B := one_le_pow₀ h4
  have hBp : 0 < B := by linarith
  let c := 32*(m:ℝ)^2
  let a := c
  have hc : 0 < c := by unfold c; positivity
  have ha : 1 ≤ a := by unfold a c; nlinarith
  have ha' : 0 < a := by linarith
  have hb : 4*c*(4*a)^j ≤ r := by
    change 4*c*(4*c)^j ≤ r
    rw [← pow_succ',show 4*c = 128*(m:ℝ)^2 by unfold c; ring]
    unfold superPolyThreshold at hr
    exact_mod_cast (Nat.pow_le_pow_right (by positivity : 0 < 128*m^2) hjm).trans hr
  have hsmall : a*r*prob j c B ≤ 1 := smallProb hj (by positivity) hc ha' hb
  let L := fun x ↦ 4*(j:ℝ)*r*prob j c x
  have hL : ∀ x y, B ≤ y → y ≤ x → 0 ≤ L x ∧ L x ≤ L y := by
    intro x y hy hyx
    exact ⟨mul_nonneg (by positivity) (probPos _ _ _).le,
      mul_le_mul_of_nonneg_left (probAnti (hBp.trans_le hy) hyx) (by positivity)⟩
  let w := 4*(r:ℝ)*prob j c B
  have hw : 0 ≤ w := mul_nonneg (by positivity) (probPos _ _ _).le
  have hcost : w + L B ≤ 1/(8*(m:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hjm' : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
    have hcoef : 32*((j:ℝ)+1)*m ≤ a := by
      unfold a c
      nlinarith
    unfold w L
    linarith only [hsmall,mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (probPos j c B).le)]
  have hstep : ∀ S ⊆ E, ∀ x : ℝ, (S.card:ℝ) = x*P.card → B < x →
      (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r),
        x ≤ 8*m*((S.filter fun b ↦ f ∈ b.powersetCard r).card:ℝ)) ∨
      (∃ f ∈ G, let k : ℝ := (S.filter fun b ↦ f ∈ b.powersetCard r).card
                0 < k ∧ 1 ≤ w*P.card ∧
                  ∀ y, B ≤ y → y*P.card+k = x*P.card → 1 ≤ (L y-L x)*P.card) := by
    intro S hS x hx hxb
    have xp := hBp.trans hxb
    have pp := probPos j c x
    have pa : prob j c x ≤ prob j c B := probAnti hBp hxb.le
    have p1 : prob j c x ≤ 1 :=
      pa.trans ((le_mul_of_one_le_left (probPos j c B).le
        (one_le_mul_of_one_le_of_one_le ha (by linarith : (1:ℝ) ≤ r))).trans hsmall)
    have hbig : 8*(m:ℝ)*r ≤ x := by
      have hh : 128*(m:ℝ) ≤ r := by exact_mod_cast hrm
      have hpow : ((r:ℝ)/4)^2 ≤ B := pow_le_pow_right₀ h4 (by omega : 2 ≤ j+1)
      linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r),hpow,hxb]
    rcases step (by omega) hj hjm (by omega) G P S hp hdis hmax (hS.trans he)
      (fun b h ↦ h3 b (hS h)) hx ht hbig xp pp p1 (probPow hj hc xp) with h|⟨f,hf,hk,hxk⟩
    · obtain ⟨f,hf,hd⟩ := h
      exact Or.inl ⟨f,hf,hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hjm : (j:ℝ)+1 ≤ m) (by norm_num))
        (by positivity))⟩
    let K : ℝ := (S.filter fun b ↦ f ∈ b.powersetCard r).card
    have hK : 0 < K := pos_of_mul_pos_right (xp.trans_le hxk) (by positivity)
    have hKt : K ≤ P.card := by unfold K; exact_mod_cast hk
    refine Or.inr ⟨f,hf,hK,?_,fun y hy hyk ↦ gain hj (by positivity) ht0 (hBp.trans_le hy) xp hxk hyk⟩
    exact (hB.trans hxb.le).trans (hxk.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left pa (by positivity)) hKt hK.le hw))
  obtain ⟨U,hu,Z,hz,hf,hu',hz'⟩ := loop _ G E ht' hBp (by positivity) hw L hL hstep
    (pow_le_pow_right₀ h4 (by omega : j+1 ≤ m+1)) hN
  rw [Real.log_pow _ (m+1),Nat.cast_add,Nat.cast_one] at hu'
  exact ⟨U,hu,Z,hz,hf,hu'.trans (mul_le_mul_of_nonneg_right
    (budget hm' hr' hs hB) ht0.le),hz'.trans (mul_le_mul_of_nonneg_right hcost ht0.le)⟩

/- Restorations are charged to the members whose entire support was omitted. -/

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

/- Process the classes separately and take unions of the decisions. -/
private lemma collect {n r m : ℕ} (hm : 3 ≤ m) (hr : superPolyThreshold m ≤ r)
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
  let I := Icc 2 m
  let E := fun k ↦ (Q \ P).filter fun b ↦ (nbr r P b).card = k
  have aux : ∀ k ∈ I, ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      (((E k).filter fun b ↦ Disjoint (U ∪ Z) (b.powersetCard r)).card:ℝ) ≤
        ((r:ℝ)/4)^k*P.card ∧
      (U.card:ℝ) ≤ (r:ℝ)/(8*m)*P.card ∧ (Z.card:ℝ) ≤ 1/(8*(m:ℝ))*P.card := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    cases k with
    | zero => omega
    | succ j =>
      exact reduceClass hm hr (by omega) hu G P (E (j+1)) hp hdis hmax (filter_subset _ _)
        (fun _ hb ↦ (mem_filter.mp hb).2) ht
        ((Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans sdiff_subset))).trans hN)
  choose! U hU Z hZ h using aux
  have cost (F : ℕ → Finset (Finset (Fin n))) (a : ℝ) (ha : 0 ≤ a)
      (hf : ∀ i ∈ I, ((F i).card:ℝ) ≤ a/(8*m)*P.card) :
      ((I.biUnion F).card:ℝ) ≤ a/8*P.card := by
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hI : (I.card:ℝ) ≤ m := Nat.cast_le.mpr (by unfold I; rw [Nat.card_Icc]; omega)
    apply le_trans (Nat.cast_le.mpr (card_biUnion_le (s := I) (t := F)))
    rw [Nat.cast_sum]
    apply (sum_le_sum hf).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hI (by positivity)).trans_eq
    field_simp
  refine ⟨I.biUnion U,biUnion_subset.mpr hU,I.biUnion Z,biUnion_subset.mpr hZ,
    cost U r (by positivity) (fun i hi ↦ (h i hi).2.1),?_,?_⟩
  · have hh := cost Z 1 (by norm_num) (fun i hi ↦ (h i hi).2.2)
    linarith
  intro k hk hkm
  have hi : k ∈ I := mem_Icc.mpr ⟨hk,hkm⟩
  apply le_trans _ (h k hi).1
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hb',he,hd⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb',he⟩,hd.mono_left
    (union_subset_union (subset_biUnion_of_mem U hi) (subset_biUnion_of_mem Z hi))⟩

private lemma net {r t z v w : ℝ} (hr : 128 ≤ r) (ht : 0 < t)
    (hz : z ≤ t/8) (hv : (r-3)*t ≤ v+r/8*t) (hw : w ≤ t/2) :
    t+z+w < 2/r*v := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith)]
  linarith only [hv,mul_le_mul_of_nonneg_right hz (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_right hr ht.le,ht]

private def Goal (r n : ℕ) : Prop :=
  ∀ G : Finset (Finset (Fin n)), G.IsUniform r →
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

private lemma master {m r n : ℕ} (hm : 3 ≤ m) (hr : superPolyThreshold m ≤ r)
    (hn : n ≤ (r/4)^(m+1)) : Goal r n := by
  have hrm := (ranks hm hr).1
  classical
  intro G hG
  let Q := cliquesOf n r G
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2

  let packings := Q.powerset.filter (IsFaceDisjoint r)
  have hemp_in : (∅ : Finset (Finset (Fin n))) ∈ packings :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Q), fun _ h ↦ by simp at h⟩
  obtain ⟨P, hP_mem, hP_max_pack⟩ := packings.exists_max_image Finset.card ⟨∅, hemp_in⟩
  have hP_sub : P ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1
  have hP_disj : IsFaceDisjoint r P := (Finset.mem_filter.mp hP_mem).2
  have hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card := fun P' h1 h2 ↦
    hP_max_pack P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩)

  by_cases hP0 : P.card = 0
  · have hQ_emp : Q = ∅ := by
      by_contra hne
      obtain ⟨S, hSQ⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have h1 := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ)
        (fun X hX Y hY hXY ↦ (hXY ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm)).elim)
      rw [Finset.card_singleton, hP0] at h1; omega
    exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj
      ∅ (Finset.empty_subset G) (fun S hS ↦ by
        have hS' : S ∈ Q := hS
        rw [hQ_emp] at hS'; exact (Finset.notMem_empty S hS').elim) (by simp)
  have hP_pos : 0 < P.card := Nat.pos_of_ne_zero hP0
  rcases private_pairing_or_free_faces (by omega) G P hP_sub hP_disj hP_max with
    ⟨F, hF_sub, hF_hit, hF_card⟩ | ⟨U₀, hU₀_sub, hU₀_card, hpriv_hit⟩
  · exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj F hF_sub hF_hit hF_card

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
  exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj _
    (union_subset hF_sub hZ) hF_hit hF_card

end SuperPoly

open Finset Erdos719.Cubic Erdos719.ThreeRGe8

/-- The largest admissible degree through r, with zero as the empty case. -/
def superPolyExp (r : ℕ) : ℕ :=
  Nat.findGreatest (fun m ↦ 3 ≤ m ∧ superPolyThreshold m ≤ r) r

/-- For m ≥ 3 and r ≥ (128m²)ᵐ, the decomposition bound holds up to n ≤ ⌊r/4⌋^(m+1). -/
theorem erdos_719_degree_cone :
    ∀ m : ℕ, 3 ≤ m → ∀ r : ℕ, superPolyThreshold m ≤ r →
    ∀ n : ℕ, n ≤ (r / 4) ^ (m + 1) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  fun _ hm _ hr _ hn ↦ SuperPoly.master hm hr hn

/-- The decomposition bound holds up to n ≤ ⌊r/4⌋^(superPolyExp r + 1).
For r < 1,528,823,808, superPolyExp r = 0 and this gives only the trivial range n ≤ ⌊r/4⌋. -/
theorem erdos_719_superpoly :
    ∀ r n : ℕ, n ≤ (r / 4) ^ (superPolyExp r + 1) →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r n hn
  by_cases h : ∃ m ≤ r, 3 ≤ m ∧ superPolyThreshold m ≤ r
  · obtain ⟨m,hm,hp⟩ := h
    have hs : 3 ≤ superPolyExp r ∧ superPolyThreshold (superPolyExp r) ≤ r :=
      Nat.findGreatest_spec (P := fun i ↦ 3 ≤ i ∧ superPolyThreshold i ≤ r) hm hp
    exact erdos_719_degree_cone _ hs.1 _ hs.2 _ hn
  have he : superPolyExp r = 0 := Nat.findGreatest_eq_zero_iff.mpr
    fun {m} _ hm hp ↦ h ⟨m,hm,hp⟩
  rw [he,pow_one] at hn
  intro H hH
  refine exists_decomp_of_primal_packing_and_hit H hH ∅ (empty_subset _)
    (fun _ hx ↦ by simp at hx) ∅ (empty_subset _) ?_ (by simp)
  intro S hS
  have hc := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have hh := card_le_univ S
  rw [Fintype.card_fin] at hh
  omega

/-- For every fixed degree d, the order bound eventually dominates r^d. -/
theorem superPolyExp_unbounded :
    ∀ d : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      r ^ d ≤ (r / 4) ^ (superPolyExp r + 1) := by
  intro d
  let m := 2*d+3
  refine ⟨max 32 (superPolyThreshold m),?_⟩
  intro r hr
  obtain ⟨hr',ht⟩ := max_le_iff.mp hr
  have hm : 3 ≤ m := by unfold m; omega
  have hmr := (SuperPoly.ranks hm ht).1
  have h : m ≤ superPolyExp r :=
    Nat.le_findGreatest (P := fun i ↦ 3 ≤ i ∧ superPolyThreshold i ≤ r)
      (by omega : m ≤ r) ⟨hm,ht⟩
  have hs : r ≤ (r/4)^2 := by
    have hq : 8 ≤ r/4 := by omega
    nlinarith [show r ≤ 4*(r/4)+3 by omega]
  exact (Nat.pow_le_pow_left hs d).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold m at h; omega))

/-- For every fixed natural degree d and all sufficiently large ranks r, the decomposition bound holds for every n ≤ r^d. -/
theorem erdos_719_all_poly_degrees :
    ∀ d : ℕ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
    ∀ n : ℕ, n ≤ r ^ d →
    ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
      ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro d
  obtain ⟨r₀,h⟩ := superPolyExp_unbounded d
  exact ⟨r₀,fun r hr n hn ↦ erdos_719_superpoly r n (hn.trans (h r hr))⟩

end Erdos719
