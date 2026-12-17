module

public import Erdos719.CubicCone
public import Erdos719.ThreeRGe8

/-!
# Cubic and quartic ranges for the Erdős–Sauer decomposition problem

Finite packing and degree reduction give cubic bounds beginning at rank 20 and
quartic bounds beginning at rank 2500. Priority estimates use finite sums.
-/

@[expose] public section

namespace Erdos719.SharperCubic

open Finset Erdos719.Cubic Erdos719.ThreeRGe8

/- Swap geometry and the pair bound with non-base multiplicity K. -/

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

private lemma swap_unique {n : ℕ} {A : Finset (Fin n)} {u₁ u₂ x₁ x₂ : Fin n}
    (_hu₁ : u₁ ∈ A) (hx₁ : x₁ ∉ A) (hu₂ : u₂ ∈ A) (_hx₂ : x₂ ∉ A)
    (heq : insert x₁ (A.erase u₁) = insert x₂ (A.erase u₂)) :
    u₁ = u₂ ∧ x₁ = x₂ := by
  have hx1_mem : x₁ ∈ insert x₂ (A.erase u₂) := heq ▸ Finset.mem_insert_self x₁ _
  have hx1_eq : x₁ = x₂ := by
    rcases Finset.mem_insert.mp hx1_mem with h | h
    · exact h
    · exact (hx₁ (Finset.mem_of_mem_erase h)).elim
  subst hx1_eq
  have hu2_not : u₂ ∉ insert x₁ (A.erase u₁) := by
    rw [heq]; intro h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hx₁ hu₂
    · exact (Finset.mem_erase.mp h').1 rfl
  have hu1_eq : u₁ = u₂ := by
    by_contra hne
    exact hu2_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hu₂⟩))
  exact ⟨hu1_eq, rfl⟩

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

private lemma pair_bound {n r K R : ℕ} (hr : 2 ≤ r) (hR : 2 ≤ R) (hRr : r-1 ≤ R) (hn : 1 ≤ K)
    (P Q E : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hE_sub : E ⊆ twoBridges r P Q)
    (hK : ∀ F ∉ P.biUnion (fun C ↦ C.powersetCard r), F.card = r →
      (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ K)
    (D : ℕ)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D) :
    (E.card : ℝ) ≤ (2 * Real.sqrt (2 * (R : ℝ) * (K : ℝ)) + 2 * (D : ℝ) + 2 * (r : ℝ)) * (P.card : ℝ) := by
  classical
  by_cases hE0 : E.card = 0
  · rw [hE0]; simp only [Nat.cast_zero]
    positivity
  have hE_pos : 0 < E.card := Nat.pos_of_ne_zero hE0
  have hP_pos : 0 < P.card := by
    obtain ⟨B, hBE⟩ := Finset.card_pos.mp hE_pos
    have h2 := (Finset.mem_filter.mp (hE_sub hBE)).2
    have hle := Finset.card_le_card (Finset.filter_subset (fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)) P)
    omega
  let t := P.card
  let eP : P ≃ Fin t := Fintype.equivFinOfCardEq (by simp [t])
  let ctr (i : Fin t) : Finset (Fin n) := (eP.symm i).1
  have hctr_mem : ∀ i : Fin t, ctr i ∈ P := fun i ↦ (eP.symm i).2
  have hctr_card : ∀ i : Fin t, (ctr i).card = r + 1 := fun i ↦ hQ _ (hP_sub (hctr_mem i))
  have hctr_inj : Function.Injective ctr := fun i j hij ↦
    eP.symm.injective (Subtype.ext hij)

  have hB_pair : ∀ B ∈ E, ∃ i j : Fin t, i < j ∧
      (P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)) = {ctr i, ctr j} := by
    intro B hBE
    have h2 := (Finset.mem_filter.mp (hE_sub hBE)).2
    obtain ⟨C₁, C₂, h12, heq⟩ := Finset.card_eq_two.mp h2
    have hC₁ : C₁ ∈ P := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self C₁ {C₂})).1
    have hC₂ : C₂ ∈ P := (Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂))).1
    let i₁ := eP ⟨C₁, hC₁⟩
    let i₂ := eP ⟨C₂, hC₂⟩
    have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (congrArg Subtype.val (eP.injective h))
    have hc1 : ctr i₁ = C₁ := by simp [ctr, i₁]
    have hc2 : ctr i₂ = C₂ := by simp [ctr, i₂]
    rcases lt_or_gt_of_ne hi12 with hlt | hgt
    · exact ⟨i₁, i₂, hlt, by rw [heq, hc1, hc2]⟩
    · exact ⟨i₂, i₁, hgt, by rw [heq, hc1, hc2, Finset.pair_comm]⟩
  let idx1 (B : Finset (Fin n)) : Fin t :=
    if h : B ∈ E then Classical.choose (hB_pair B h) else ⟨0, hP_pos⟩
  let idx2 (B : Finset (Fin n)) : Fin t :=
    if h : B ∈ E then Classical.choose (Classical.choose_spec (hB_pair B h)) else ⟨0, hP_pos⟩
  have hidx_spec : ∀ B ∈ E, idx1 B < idx2 B ∧
      (P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)) =
        {ctr (idx1 B), ctr (idx2 B)} := by
    intro B hBE
    simp only [idx1, idx2, hBE, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hB_pair B hBE))
  have hB_Q : ∀ B ∈ E, B ∈ Q := fun B hB ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hE_sub hB)).1).1
  have hB_notP : ∀ B ∈ E, B ∉ P := fun B hB ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hE_sub hB)).1).2
  have hB_card : ∀ B ∈ E, B.card = r + 1 := fun B hB ↦ hQ B (hB_Q B hB)
  have hB_hits : ∀ B ∈ E,
      ¬ Disjoint (B.powersetCard r) ((ctr (idx1 B)).powersetCard r) ∧
      ¬ Disjoint (B.powersetCard r) ((ctr (idx2 B)).powersetCard r) := by
    intro B hBE
    have heq := (hidx_spec B hBE).2
    have h1 : ctr (idx1 B) ∈ P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) := by
      rw [heq]; simp
    have h2 : ctr (idx2 B) ∈ P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) := by
      rw [heq]; simp
    exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

  let bitB (B : Finset (Fin n)) : Bool :=
    let C₁ := ctr (idx1 B)
    let C₂ := ctr (idx2 B)
    if h1 : (C₁ \ C₂).Nonempty then
      if h2 : (C₂ \ C₁).Nonempty then
        decide (((C₁ \ C₂).min' h1 ∈ B) ↔ ((C₂ \ C₁).min' h2 ∈ B))
      else false
    else false

  have hsame_pair_disj : ∀ B₁ ∈ E, ∀ B₂ ∈ E, B₁ ≠ B₂ →
      s(idx1 B₁, idx2 B₁) = s(idx1 B₂, idx2 B₂) → bitB B₁ = bitB B₂ →
      Disjoint (B₁.powersetCard r) (B₂.powersetCard r) := by
    intro B₁ hB₁ B₂ hB₂ hne hpair hbit
    have hlt1 := (hidx_spec B₁ hB₁).1
    have hlt2 := (hidx_spec B₂ hB₂).1
    have h12_eq : idx1 B₁ = idx1 B₂ ∧ idx2 B₁ = idx2 B₂ := by
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · omega
    let C₁ := ctr (idx1 B₁)
    let C₂ := ctr (idx2 B₁)
    have hC12_ne : C₁ ≠ C₂ := fun h ↦ ne_of_lt hlt1 (hctr_inj h)
    have hdisj12 : Disjoint (C₁.powersetCard r) (C₂.powersetCard r) :=
      hP_disj (hctr_mem _) (hctr_mem _) hC12_ne
    have hd1 := twoBridge_decomp (by omega) (hctr_card _) (hctr_card _) (hB_card B₁ hB₁) hC12_ne hdisj12
      (fun h ↦ hB_notP B₁ hB₁ (h ▸ hctr_mem _)) (fun h ↦ hB_notP B₁ hB₁ (h ▸ hctr_mem _))
      (hB_hits B₁ hB₁).1 (hB_hits B₁ hB₁).2
    have hd2 := twoBridge_decomp (by omega) (hctr_card _) (hctr_card _) (hB_card B₂ hB₂) hC12_ne hdisj12
      (fun h ↦ hB_notP B₂ hB₂ (h ▸ hctr_mem _)) (fun h ↦ hB_notP B₂ hB₂ (h ▸ hctr_mem _))
      (h12_eq.1 ▸ (hB_hits B₂ hB₂).1) (h12_eq.2 ▸ (hB_hits B₂ hB₂).2)
    rcases hd1 with ⟨hI_card, hS1_card, hS2_card, x₁, hx₁, y₁, hy₁, hB₁_eq⟩
    rcases hd2 with ⟨_, _, _, x₂, hx₂, y₂, hy₂, hB₂_eq⟩
    have hS1_ne : (C₁ \ C₂).Nonempty := Finset.card_pos.mp (by rw [hS1_card]; omega)
    have hS2_ne : (C₂ \ C₁).Nonempty := Finset.card_pos.mp (by rw [hS2_card]; omega)
    let m1 := (C₁ \ C₂).min' hS1_ne
    let m2 := (C₂ \ C₁).min' hS2_ne
    have hmem_m1 : ∀ x ∈ C₁ \ C₂, ∀ y ∈ C₂ \ C₁,
        (m1 ∈ insert x (insert y (C₁ ∩ C₂)) ↔ m1 = x) := by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_inter]
      have hm1 := Finset.mem_sdiff.mp (Finset.min'_mem (C₁ \ C₂) hS1_ne)
      have hy' := Finset.mem_sdiff.mp hy
      exact ⟨by rintro (h | h | ⟨_, h2⟩); exact h; exact (hy'.2 (h ▸ hm1.1)).elim; exact (hm1.2 h2).elim,
        fun h ↦ Or.inl h⟩
    have hmem_m2 : ∀ x ∈ C₁ \ C₂, ∀ y ∈ C₂ \ C₁,
        (m2 ∈ insert x (insert y (C₁ ∩ C₂)) ↔ m2 = y) := by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_inter]
      have hm2 := Finset.mem_sdiff.mp (Finset.min'_mem (C₂ \ C₁) hS2_ne)
      have hx' := Finset.mem_sdiff.mp hx
      exact ⟨by rintro (h | h | ⟨h1, _⟩); exact (hx'.2 (h ▸ hm2.1)).elim; exact h; exact (hm2.2 h1).elim,
        fun h ↦ Or.inr (Or.inl h)⟩
    have hbit_iff : (m1 = x₁ ↔ m2 = y₁) ↔ (m1 = x₂ ↔ m2 = y₂) := by
      have hm1_B1 : m1 ∈ B₁ ↔ m1 = x₁ := by
        have h := hmem_m1 x₁ hx₁ y₁ hy₁; rwa [← hB₁_eq] at h
      have hm2_B1 : m2 ∈ B₁ ↔ m2 = y₁ := by
        have h := hmem_m2 x₁ hx₁ y₁ hy₁; rwa [← hB₁_eq] at h
      have hm1_B2 : m1 ∈ B₂ ↔ m1 = x₂ := by
        have h := hmem_m1 x₂ hx₂ y₂ hy₂; rwa [← hB₂_eq] at h
      have hm2_B2 : m2 ∈ B₂ ↔ m2 = y₂ := by
        have h := hmem_m2 x₂ hx₂ y₂ hy₂; rwa [← hB₂_eq] at h
      have hb1 : bitB B₁ = decide ((m1 = x₁) ↔ (m2 = y₁)) := by
        dsimp only [bitB]
        change (if h1 : (C₁ \ C₂).Nonempty then if h2 : (C₂ \ C₁).Nonempty then
          decide ((C₁ \ C₂).min' h1 ∈ B₁ ↔ (C₂ \ C₁).min' h2 ∈ B₁) else false else false) = _
        simp only [hS1_ne, hS2_ne, ↓reduceDIte]
        exact decide_eq_decide.mpr (iff_congr hm1_B1 hm2_B1)
      have hb2 : bitB B₂ = decide ((m1 = x₂) ↔ (m2 = y₂)) := by
        dsimp only [bitB]
        rw [← h12_eq.1, ← h12_eq.2]
        change (if h1 : (C₁ \ C₂).Nonempty then if h2 : (C₂ \ C₁).Nonempty then
          decide ((C₁ \ C₂).min' h1 ∈ B₂ ↔ (C₂ \ C₁).min' h2 ∈ B₂) else false else false) = _
        simp only [hS1_ne, hS2_ne, ↓reduceDIte]
        exact decide_eq_decide.mpr (iff_congr hm1_B2 hm2_B2)
      rw [hb1, hb2] at hbit
      exact decide_eq_decide.mp hbit

    have h2_other : ∀ {S : Finset (Fin n)} (hneS : S.Nonempty), S.card = 2 →
        ∀ a ∈ S, ∀ b ∈ S, (S.min' hneS = a ↔ S.min' hneS = b) → a = b := by
      intro S hneS hcard a ha b hb hiff
      obtain ⟨u, v, huv, hSeq⟩ := Finset.card_eq_two.mp hcard
      have hmS := Finset.min'_mem S hneS
      have hmS' : S.min' hneS ∈ ({u, v} : Finset (Fin n)) := hSeq ▸ hmS
      have ha' : a ∈ ({u, v} : Finset (Fin n)) := hSeq ▸ ha
      have hb' : b ∈ ({u, v} : Finset (Fin n)) := hSeq ▸ hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hmS'
      rcases hmS' with hm | hm <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exact (huv (hm.symm.trans (hiff.mp hm))).elim
      · exact (huv (hm.symm.trans (hiff.mpr hm))).elim
      · rfl
      · rfl
      · exact (huv ((hiff.mpr hm).symm.trans hm)).elim
      · exact (huv ((hiff.mp hm).symm.trans hm)).elim
      · rfl
    have hne_xy : x₁ ≠ x₂ ∧ y₁ ≠ y₂ := by
      constructor
      · intro hxeq; subst hxeq
        have hyiff : m2 = y₁ ↔ m2 = y₂ := by
          by_cases hm1 : m1 = x₁
          · constructor
            · intro h; exact (hbit_iff.mp (by simp [hm1, h])).mp hm1
            · intro h; exact (hbit_iff.mpr (by simp [hm1, h])).mp hm1
          · constructor
            · intro h; by_contra h2; exact (hbit_iff.mpr (by simp [hm1, h2])).mpr h |> hm1
            · intro h; by_contra h1; exact (hbit_iff.mp (by simp [hm1, h1])).mpr h |> hm1
        have hyeq : y₁ = y₂ := h2_other hS2_ne hS2_card y₁ hy₁ y₂ hy₂ hyiff
        exact hne (by rw [hB₁_eq, hB₂_eq, hyeq])
      · intro hyeq; subst hyeq
        have hxiff : m1 = x₁ ↔ m1 = x₂ := by
          by_cases hm2 : m2 = y₁
          · constructor
            · intro h; exact (hbit_iff.mp (by simp [hm2, h])).mpr hm2
            · intro h; exact (hbit_iff.mpr (by simp [hm2, h])).mpr hm2
          · constructor
            · intro h; by_contra h2; exact (hbit_iff.mpr (by simp [hm2, h2])).mp h |> hm2
            · intro h; by_contra h1; exact (hbit_iff.mp (by simp [hm2, h1])).mp h |> hm2
        have hxeq : x₁ = x₂ := h2_other hS1_ne hS1_card x₁ hx₁ x₂ hx₂ hxiff
        exact hne (by rw [hB₁_eq, hB₂_eq, hxeq])

    have hinter_sub : B₁ ∩ B₂ ⊆ C₁ ∩ C₂ := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      rw [hB₁_eq] at hz1; rw [hB₂_eq] at hz2
      simp only [Finset.mem_insert] at hz1 hz2
      rcases hz1 with rfl | rfl | hzI
      · rcases hz2 with h | h | hzI
        · exact (hne_xy.1 h).elim
        · exact ((Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp (h ▸ hy₂)).1).elim
        · exact hzI
      · rcases hz2 with h | h | hzI
        · exact ((Finset.mem_sdiff.mp hy₁).2 (Finset.mem_sdiff.mp (h ▸ hx₂)).1).elim
        · exact (hne_xy.2 h).elim
        · exact hzI
      · exact hzI
    by_contra hnd
    have hrc := (share_face_iff_card_inter (hB_card B₁ hB₁) (hB_card B₂ hB₂) hne).mp hnd
    have hle := (Finset.card_le_card hinter_sub).trans hI_card.le
    omega

  have hcnt_share1 : ∀ B₁ ∈ E,
      (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) ∧
        (idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁)).card
      ≤ 2 * (D + r) := by
    intro B₁ hB₁

    have hper_ctr : ∀ k : Fin t, ¬ Disjoint (B₁.powersetCard r) ((ctr k).powersetCard r) →
        (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          ¬ Disjoint (B₂.powersetCard r) ((ctr k).powersetCard r)).card ≤ D + r := by
      intro k hnd_k
      let C := ctr k
      have hC_card := hctr_card k
      have hB1C_ne : B₁ ≠ C := fun h ↦ hB_notP B₁ hB₁ (h ▸ hctr_mem k)
      rcases (share_face_iff_exists_swap hC_card (hB_card B₁ hB₁) hB1C_ne.symm).mp (fun h ↦ hnd_k h.symm) with
        ⟨i, hiC, u, huC, hB₁_eq⟩
      let S_face := E.filter fun B₂ ↦ C.erase i ∈ B₂.powersetCard r
      let S_apex := (C.erase i).image fun j ↦ insert u (C.erase j)
      have hsub : (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
            ¬ Disjoint (B₂.powersetCard r) (C.powersetCard r)) ⊆ S_face ∪ S_apex := by
        intro B₂ hB₂
        obtain ⟨hB₂E, hne12, hnd12, hnd2C⟩ := Finset.mem_filter.mp hB₂
        have hB2C_ne : B₂ ≠ C := fun h ↦ hB_notP B₂ hB₂E (h ▸ hctr_mem k)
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
        hD C (hctr_mem k) (C.erase i) (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i C,
          by rw [Finset.card_erase_of_mem hiC, hC_card]; omega⟩)
      have hS_apex_le : S_apex.card ≤ r := by
        calc S_apex.card ≤ (C.erase i).card := Finset.card_image_le
          _ = r := by rw [Finset.card_erase_of_mem hiC, hC_card]; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS_face_le hS_apex_le))
    have hsub_u : (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) ∧
          (idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁)) ⊆
        (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          ¬ Disjoint (B₂.powersetCard r) ((ctr (idx1 B₁)).powersetCard r)) ∪
        (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          ¬ Disjoint (B₂.powersetCard r) ((ctr (idx2 B₁)).powersetCard r)) := by
      intro B₂ hB₂
      obtain ⟨hB₂E, hne12, hnd12, _, hsh⟩ := Finset.mem_filter.mp hB₂
      rcases hsh with h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB₂E, hne12, hnd12, h ▸ (hB_hits B₂ hB₂E).1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB₂E, hne12, hnd12, h ▸ (hB_hits B₂ hB₂E).1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB₂E, hne12, hnd12, h ▸ (hB_hits B₂ hB₂E).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB₂E, hne12, hnd12, h ▸ (hB_hits B₂ hB₂E).2⟩)
    have h1 := hper_ctr (idx1 B₁) (hB_hits B₁ hB₁).1
    have h2 := hper_ctr (idx2 B₁) (hB_hits B₁ hB₁).2
    have hle := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  have hcnt_share0 : ∀ B₁ ∈ E,
      (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        idx1 B₂ ≠ idx1 B₁ ∧ idx1 B₂ ≠ idx2 B₁ ∧ idx2 B₂ ≠ idx1 B₁ ∧ idx2 B₂ ≠ idx2 B₁).card
      ≤ R * K := by
    intro B₁ hB₁
    let base := P.biUnion fun C ↦ C.powersetCard r
    let T := B₁.powersetCard r \ base
    have hT : T.card ≤ R := by
      have hh := baseEq P B₁ (fun C hC ↦ hQ C (hP_sub hC)) hP_disj (hB_card B₁ hB₁) (hB_notP B₁ hB₁)
      have h2 : (nbr r P B₁).card = 2 := (mem_filter.mp (hE_sub hB₁)).2
      unfold T base
      rw [card_sdiff,hh,h2,card_powersetCard,hB_card B₁ hB₁,Nat.choose_succ_self_right]
      omega
    let L := fun F ↦ E.filter fun B ↦ F ∈ B.powersetCard r
    refine le_trans (b := (T.biUnion L).card) (card_le_card ?_) ?_
    · intro B₂ hB₂
      obtain ⟨hB₂E, _, hnd12, h11, h12', h21, h22⟩ := mem_filter.mp hB₂
      obtain ⟨F, h1, h2⟩ := not_disjoint_iff.mp hnd12
      refine mem_biUnion.mpr ⟨F, mem_sdiff.mpr ⟨h1, ?_⟩, mem_filter.mpr ⟨hB₂E,h2⟩⟩
      intro hf
      obtain ⟨C,hC,hFC⟩ := mem_biUnion.mp hf
      have c1 := (mem_filter (s := P)
        (p := fun D ↦ ¬ Disjoint (B₁.powersetCard r) (D.powersetCard r))).mpr
        ⟨hC, not_disjoint_iff.mpr ⟨F,h1,hFC⟩⟩
      have c2 := (mem_filter (s := P)
        (p := fun D ↦ ¬ Disjoint (B₂.powersetCard r) (D.powersetCard r))).mpr
        ⟨hC, not_disjoint_iff.mpr ⟨F,h2,hFC⟩⟩
      rw [(hidx_spec _ hB₁).2, mem_insert, mem_singleton] at c1
      rw [(hidx_spec _ hB₂E).2, mem_insert, mem_singleton] at c2
      rcases c1 with e|e <;> rcases c2 with f|f <;>
        have := hctr_inj (f.symm.trans e) <;> contradiction
    · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ K) ?_).trans ?_)
      · intro F hF
        exact hK F (mem_sdiff.mp hF).2 (mem_powersetCard.mp (mem_sdiff.mp hF).1).2
      · simpa using Nat.mul_le_mul_right K hT
  let p : ℝ := Real.sqrt (2 / ((R : ℝ) * (K : ℝ)))
  have hrn_ge2 : (2 : ℝ) ≤ (R : ℝ) * (K : ℝ) := by
    have : 2 ≤ R * K := by nlinarith only [hR,hn]
    exact_mod_cast this
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hp_le1 : p ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one (by positivity)).mpr hrn_ge2
  have hp_sq : p ^ 2 = 2 / ((R : ℝ) * (K : ℝ)) :=
    Real.sq_sqrt (by positivity)
  let wR (b : Fin t → Bool) : ℝ := ∏ i : Fin t, if b i then p else 1 - p
  let wM (m : Sym2 (Fin t) → Bool) : ℝ := ∏ u : Sym2 (Fin t), if m u then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)
  have hwR_nonneg : ∀ b, 0 ≤ wR b := fun b ↦ Finset.prod_nonneg fun i _ ↦ by
    cases b i <;> simp <;> linarith
  have hwM_nonneg : ∀ m, 0 ≤ wM m := fun m ↦ Finset.prod_nonneg fun u _ ↦ by
    cases m u <;> norm_num
  have hwR_sum : ∑ b : Fin t → Bool, wR b = 1 := by
    simpa [wR] using sum_bool_prod_filter (fun _ : Fin t ↦ p) ∅ (fun _ ↦ true)
  have hwM_sum : ∑ m : Sym2 (Fin t) → Bool, wM m = 1 := by
    simpa [wM] using sum_bool_prod_filter (fun _ : Sym2 (Fin t) ↦ (1 / 2 : ℝ)) ∅ (fun _ ↦ true)
  let w (ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool)) : ℝ := wR ω.1 * wM ω.2
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ mul_nonneg (hwR_nonneg ω.1) (hwM_nonneg ω.2)
  let Rset (b : Fin t → Bool) : Finset (Fin t) := Finset.univ.filter fun i ↦ b i = true
  let Sset (ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool)) : Finset (Finset (Fin n)) :=
    E.filter fun B ↦ ω.1 (idx1 B) = true ∧ ω.1 (idx2 B) = true ∧ ω.2 s(idx1 B, idx2 B) = bitB B
  let Ccnt (ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool)) : ℕ :=
    ∑ B₁ ∈ Sset ω, ((Sset ω).filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)).card

  have hpointwise : ∀ ω,
      ((Sset ω).card : ℝ) ^ 2 ≤ ((Rset ω.1).card : ℝ) * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) := by
    intro ω
    let adj : Finset (Fin n) → Finset (Fin n) → Prop :=
      fun A B ↦ A ≠ B ∧ ¬ Disjoint (A.powersetCard r) (B.powersetCard r)
    obtain ⟨I, hIsub, hIind, hIcw⟩ := caro_wei_nat adj
      (fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun h ↦ hnd h.symm⟩)
      (fun _ ⟨hne, _⟩ ↦ hne rfl) (Sset ω).card (Sset ω) le_rfl

    let Rctr := (Rset ω.1).image ctr
    have hRctr_sub : Rctr ⊆ P := fun C hC ↦ by
      rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩; exact hctr_mem i
    have hRctr_card : Rctr.card = (Rset ω.1).card :=
      Finset.card_image_of_injective _ hctr_inj
    have hI_sub_Q : I ⊆ Q := fun B hB ↦ hB_Q B (Finset.mem_filter.mp (hIsub hB)).1
    have hI_disj_P : Disjoint I (P \ Rctr) := by
      rw [Finset.disjoint_left]; intro B hBI hBP
      exact hB_notP B (Finset.mem_filter.mp (hIsub hBI)).1 (Finset.mem_sdiff.mp hBP).1
    have hpack_disj : IsFaceDisjoint r (I ∪ (P \ Rctr)) := by
      intro X hX Y hY hXY
      rcases Finset.mem_union.mp hX with hXI | hXP <;>
      rcases Finset.mem_union.mp hY with hYI | hYP
      · by_contra hnd; exact hIind X hXI Y hYI ⟨hXY, hnd⟩
      · by_contra hnd
        have hXE := (Finset.mem_filter.mp (hIsub hXI)).1
        have hXret := (Finset.mem_filter.mp (hIsub hXI)).2
        have hYP' := (Finset.mem_sdiff.mp hYP).1
        have hY_in : Y ∈ P.filter fun C ↦ ¬ Disjoint (X.powersetCard r) (C.powersetCard r) :=
          Finset.mem_filter.mpr ⟨hYP', hnd⟩
        rw [(hidx_spec X hXE).2, Finset.mem_insert, Finset.mem_singleton] at hY_in
        rcases hY_in with rfl | rfl
        · exact (Finset.mem_sdiff.mp hYP).2 (Finset.mem_image_of_mem ctr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXret.1⟩))
        · exact (Finset.mem_sdiff.mp hYP).2 (Finset.mem_image_of_mem ctr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXret.2.1⟩))
      · by_contra hnd
        have hYE := (Finset.mem_filter.mp (hIsub hYI)).1
        have hYret := (Finset.mem_filter.mp (hIsub hYI)).2
        have hXP' := (Finset.mem_sdiff.mp hXP).1
        have hX_in : X ∈ P.filter fun C ↦ ¬ Disjoint (Y.powersetCard r) (C.powersetCard r) :=
          Finset.mem_filter.mpr ⟨hXP', fun h ↦ hnd h.symm⟩
        rw [(hidx_spec Y hYE).2, Finset.mem_insert, Finset.mem_singleton] at hX_in
        rcases hX_in with rfl | rfl
        · exact (Finset.mem_sdiff.mp hXP).2 (Finset.mem_image_of_mem ctr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYret.1⟩))
        · exact (Finset.mem_sdiff.mp hXP).2 (Finset.mem_image_of_mem ctr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYret.2.1⟩))
      · exact hP_disj (Finset.mem_sdiff.mp hXP).1 (Finset.mem_sdiff.mp hYP).1 hXY
    have hI_le_R : I.card ≤ (Rset ω.1).card := by
      have hmax := hP_max (I ∪ (P \ Rctr)) (Finset.union_subset hI_sub_Q (Finset.sdiff_subset.trans hP_sub)) hpack_disj
      rw [Finset.card_union_of_disjoint hI_disj_P, Finset.card_sdiff_of_subset hRctr_sub, hRctr_card] at hmax
      have hRle : (Rset ω.1).card ≤ P.card := by
        simpa [t] using Finset.card_le_univ (Rset ω.1)
      omega
    have hnat : (Sset ω).card ^ 2 ≤ (Rset ω.1).card * ((Sset ω).card + Ccnt ω) :=
      hIcw.trans (Nat.mul_le_mul_right _ hI_le_R)
    exact_mod_cast hnat

  have hER : ∑ ω, w ω * ((Rset ω.1).card : ℝ) = p * (t : ℝ) := by
    have hsplit : ∑ ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool), w ω * ((Rset ω.1).card : ℝ) =
        (∑ b : Fin t → Bool, wR b * ((Rset b).card : ℝ)) * (∑ m : Sym2 (Fin t) → Bool, wM m) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [w]; ring
    rw [hsplit, hwM_sum, mul_one]
    have hcard_sum : ∀ b : Fin t → Bool, ((Rset b).card : ℝ) = ∑ i : Fin t, if b i = true then (1 : ℝ) else 0 := by
      intro b; rw [Finset.card_filter, Nat.cast_sum]; simp
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin t, (∑ b : Fin t → Bool, wR b * (if b i = true then (1 : ℝ) else 0)) = p := by
      intro i
      have hrew : ∀ b : Fin t → Bool,
          wR b * (if b i = true then (1 : ℝ) else 0) = if ∀ k ∈ ({i} : Finset (Fin t)), b k = true then wR b else 0 := by
        intro b; by_cases h : b i = true <;> simp [h]
      simp_rw [hrew]
      simpa [wR] using sum_bool_prod_filter (fun _ : Fin t ↦ p) {i} (fun _ ↦ true)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hES : ∑ ω, w ω * ((Sset ω).card : ℝ) = (E.card : ℝ) * (p ^ 2 / 2) := by
    have hcard_sum : ∀ ω, ((Sset ω).card : ℝ) =
        ∑ B ∈ E, if ω.1 (idx1 B) = true ∧ ω.1 (idx2 B) = true ∧ ω.2 s(idx1 B, idx2 B) = bitB B then (1 : ℝ) else 0 := by
      intro ω; rw [Finset.card_filter, Nat.cast_sum]; simp
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ B ∈ E,
        (∑ ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool),
          w ω * (if ω.1 (idx1 B) = true ∧ ω.1 (idx2 B) = true ∧ ω.2 s(idx1 B, idx2 B) = bitB B then (1 : ℝ) else 0))
        = p ^ 2 / 2 := by
      intro B hBE
      have hne := ne_of_lt (hidx_spec B hBE).1
      rw [Fintype.sum_prod_type]
      have hfac : ∀ b : Fin t → Bool,
          (∑ m : Sym2 (Fin t) → Bool, w (b, m) *
            (if b (idx1 B) = true ∧ b (idx2 B) = true ∧ m s(idx1 B, idx2 B) = bitB B then (1 : ℝ) else 0)) =
          (if ∀ k ∈ ({idx1 B, idx2 B} : Finset (Fin t)), b k = true then wR b else 0) *
          (∑ m : Sym2 (Fin t) → Bool, if ∀ u ∈ ({s(idx1 B, idx2 B)} : Finset (Sym2 (Fin t))), m u = bitB B then wM m else 0) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [w]
        by_cases h1 : b (idx1 B) = true ∧ b (idx2 B) = true <;> by_cases h2 : m s(idx1 B, idx2 B) = bitB B <;>
          simp [h1, h2]
      simp_rw [hfac, ← Finset.sum_mul]
      have hR := sum_bool_prod_filter (fun _ : Fin t ↦ p) {idx1 B, idx2 B} (fun _ ↦ true)
      have hM := sum_bool_prod_filter (fun _ : Sym2 (Fin t) ↦ (1 / 2 : ℝ)) {s(idx1 B, idx2 B)} (fun _ ↦ bitB B)
      have hR' : (∑ b : Fin t → Bool, if ∀ k ∈ ({idx1 B, idx2 B} : Finset (Fin t)), b k = true then wR b else 0) =
          ∏ k ∈ ({idx1 B, idx2 B} : Finset (Fin t)), (if (true : Bool) then p else 1 - p) := by
        simpa [wR] using hR
      have hM' : (∑ m : Sym2 (Fin t) → Bool, if ∀ u ∈ ({s(idx1 B, idx2 B)} : Finset (Sym2 (Fin t))), m u = bitB B then wM m else 0) =
          ∏ _u ∈ ({s(idx1 B, idx2 B)} : Finset (Sym2 (Fin t))), (if bitB B then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) := by
        simpa [wM] using hM
      rw [hR', hM', Finset.prod_pair hne, Finset.prod_singleton]
      cases bitB B <;> norm_num <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

  have hEC : ∑ ω, w ω * (Ccnt ω : ℝ) ≤
      (E.card : ℝ) * (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) := by
    let pairOK (B₁ B₂ : Finset (Fin n)) (ω : (Fin t → Bool) × (Sym2 (Fin t) → Bool)) : Prop :=
      B₁ ∈ Sset ω ∧ B₂ ∈ Sset ω ∧ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)
    have hrew : ∀ ω, w ω * (Ccnt ω : ℝ) =
        ∑ B₁ ∈ E, ∑ B₂ ∈ E, if pairOK B₁ B₂ ω then w ω else 0 := by
      intro ω
      dsimp only [Ccnt]
      rw [Nat.cast_sum, Finset.mul_sum]
      have h1 : ∀ B₁ ∈ E,
          (if B₁ ∈ Sset ω then w ω * (((Sset ω).filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)).card : ℝ) else 0) =
          ∑ B₂ ∈ E, if pairOK B₁ B₂ ω then w ω else 0 := by
        intro B₁ hB₁
        by_cases h1in : B₁ ∈ Sset ω
        · simp only [h1in, ↓reduceIte]
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          have hsub : Sset ω ⊆ E := Finset.filter_subset _ E
          symm
          rw [← Finset.sum_subset hsub (fun x _ hx ↦ by simp [pairOK, hx])]
          refine Finset.sum_congr rfl fun B₂ hB₂S ↦ ?_
          by_cases hc : B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)
          · have hp : pairOK B₁ B₂ ω := ⟨h1in, hB₂S, hc.1, hc.2⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ (hn hp).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim]
            simp
          · have hnp : ¬ pairOK B₁ B₂ ω := fun h ↦ hc ⟨h.2.2.1, h.2.2.2⟩
            rw [ite_eq_right_iff.mpr fun hp ↦ (hnp hp).elim, ite_eq_right_iff.mpr fun hp ↦ (hc hp).elim]
            simp
        · simp only [h1in, ↓reduceIte]; symm
          exact Finset.sum_eq_zero fun B₂ _ ↦ by simp [pairOK, h1in]
      rw [← Finset.sum_congr rfl h1]
      have hsub : Sset ω ⊆ E := Finset.filter_subset _ E
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have hinner_comm : ∀ B₁ ∈ E,
        (∑ ω, ∑ B₂ ∈ E, if pairOK B₁ B₂ ω then w ω else 0) =
        ∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0 := fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hinner_comm]

    have hpair_prob : ∀ B₁ ∈ E, ∀ B₂ ∈ E,
        (∑ ω, if pairOK B₁ B₂ ω then w ω else 0) ≤
        if B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧ s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) then
          if idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁ then
            p ^ 3 / 4
          else p ^ 4 / 4
        else 0 := by
      intro B₁ hB₁ B₂ hB₂
      by_cases hc : B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r)
      · by_cases hsp : s(idx1 B₁, idx2 B₁) = s(idx1 B₂, idx2 B₂)
        · have hnotc : ¬ (B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧ s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂)) :=
            fun h ↦ h.2.2 hsp
          simp only [hnotc, ↓reduceIte]
          apply le_of_eq
          refine Finset.sum_eq_zero fun ω _ ↦ ?_
          rw [ite_eq_right_iff]; intro ⟨h1, h2, hne, hnd⟩
          have hm1 := (Finset.mem_filter.mp h1).2.2.2
          have hm2 := (Finset.mem_filter.mp h2).2.2.2
          rw [← hsp] at hm2
          exact (hnd (hsame_pair_disj B₁ hB₁ B₂ hB₂ hne hsp (hm1.symm.trans hm2))).elim
        · have hcondc : B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧ s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) :=
            ⟨hc.1, hc.2, hsp⟩
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcondc).elim]
          let S_ctr : Finset (Fin t) := {idx1 B₁, idx2 B₁, idx1 B₂, idx2 B₂}
          let S_pair : Finset (Sym2 (Fin t)) := {s(idx1 B₁, idx2 B₁), s(idx1 B₂, idx2 B₂)}
          let f_pair : Sym2 (Fin t) → Bool := fun u ↦ if u = s(idx1 B₁, idx2 B₁) then bitB B₁ else bitB B₂
          have heq_sum : (∑ ω, if pairOK B₁ B₂ ω then w ω else 0) =
              (∑ b : Fin t → Bool, if ∀ k ∈ S_ctr, b k = true then wR b else 0) *
              (∑ m : Sym2 (Fin t) → Bool, if ∀ u ∈ S_pair, m u = f_pair u then wM m else 0) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hiff_p : pairOK B₁ B₂ (b, m) ↔
                ((∀ k ∈ S_ctr, b k = true) ∧ (∀ u ∈ S_pair, m u = f_pair u)) := by
              constructor
              · intro ⟨h1, h2, _, _⟩
                have h1' := (Finset.mem_filter.mp h1).2
                have h2' := (Finset.mem_filter.mp h2).2
                refine ⟨fun k hk ↦ ?_, fun u hu ↦ ?_⟩
                · simp only [S_ctr, Finset.mem_insert, Finset.mem_singleton] at hk
                  rcases hk with rfl | rfl | rfl | rfl
                  · exact h1'.1
                  · exact h1'.2.1
                  · exact h2'.1
                  · exact h2'.2.1
                · simp only [S_pair, Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl
                  · simp only [f_pair, ↓reduceIte]; exact h1'.2.2
                  · simp only [f_pair, Ne.symm hsp, ↓reduceIte]; exact h2'.2.2
              · intro ⟨hb, hm⟩
                refine ⟨Finset.mem_filter.mpr ⟨hB₁, hb _ (by simp [S_ctr]), hb _ (by simp [S_ctr]), ?_⟩,
                  Finset.mem_filter.mpr ⟨hB₂, hb _ (by simp [S_ctr]), hb _ (by simp [S_ctr]), ?_⟩, hc.1, hc.2⟩
                · have h := hm s(idx1 B₁, idx2 B₁) (by simp [S_pair]); simpa [f_pair] using h
                · have h := hm s(idx1 B₂, idx2 B₂) (by simp [S_pair]); simpa [f_pair, Ne.symm hsp] using h
            by_cases h1 : ∀ k ∈ S_ctr, b k = true <;> by_cases h2 : ∀ u ∈ S_pair, m u = f_pair u
            · have hp : pairOK B₁ B₂ (b, m) := hiff_p.mpr ⟨h1, h2⟩
              rw [ite_eq_left_iff.mpr fun hn ↦ (hn hp).elim,
                ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim,
                ite_eq_left_iff.mpr fun hn ↦ (hn h2).elim]
            · have hnp : ¬ pairOK B₁ B₂ (b, m) := fun hp ↦ h2 (hiff_p.mp hp).2
              rw [ite_eq_right_iff.mpr fun hp ↦ (hnp hp).elim,
                ite_eq_right_iff.mpr fun hh ↦ (h2 hh).elim, mul_zero]
            · have hnp : ¬ pairOK B₁ B₂ (b, m) := fun hp ↦ h1 (hiff_p.mp hp).1
              rw [ite_eq_right_iff.mpr fun hp ↦ (hnp hp).elim,
                ite_eq_right_iff.mpr fun hh ↦ (h1 hh).elim, zero_mul]
            · have hnp : ¬ pairOK B₁ B₂ (b, m) := fun hp ↦ h1 (hiff_p.mp hp).1
              rw [ite_eq_right_iff.mpr fun hp ↦ (hnp hp).elim,
                ite_eq_right_iff.mpr fun hh ↦ (h1 hh).elim, zero_mul]
          rw [heq_sum]
          have hR_val : (∑ b : Fin t → Bool, if ∀ k ∈ S_ctr, b k = true then wR b else 0) = p ^ S_ctr.card := by
            have := sum_bool_prod_filter (fun _ : Fin t ↦ p) S_ctr (fun _ ↦ true)
            have hR' : (∑ b : Fin t → Bool, if ∀ k ∈ S_ctr, b k = true then wR b else 0) =
                ∏ _k ∈ S_ctr, (if (true : Bool) then p else 1 - p) := by
              refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans this
              dsimp only [wR]
              by_cases h : ∀ k ∈ S_ctr, b k = true <;> simp [h]
            rw [hR']; simp
          have hM_val : (∑ m : Sym2 (Fin t) → Bool, if ∀ u ∈ S_pair, m u = f_pair u then wM m else 0) = 1 / 4 := by
            have := sum_bool_prod_filter (fun _ : Sym2 (Fin t) ↦ (1 / 2 : ℝ)) S_pair f_pair
            have hM' : (∑ m : Sym2 (Fin t) → Bool, if ∀ u ∈ S_pair, m u = f_pair u then wM m else 0) =
                ∏ u ∈ S_pair, (if f_pair u then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) := by
              simpa [wM] using this
            rw [hM', Finset.prod_pair hsp]
            cases f_pair s(idx1 B₁, idx2 B₁) <;> cases f_pair s(idx1 B₂, idx2 B₂) <;> norm_num
          rw [hR_val, hM_val]
          have hlt1 := (hidx_spec B₁ hB₁).1
          have hlt2 := (hidx_spec B₂ hB₂).1
          have hne1 : idx1 B₁ ≠ idx2 B₁ := ne_of_lt hlt1
          have hne2 : idx1 B₂ ≠ idx2 B₂ := ne_of_lt hlt2
          by_cases hsh : idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁
          · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsh).elim]
            have hcard3 : 3 ≤ S_ctr.card := by
              by_contra hlt3
              have hsub : ({idx1 B₂, idx2 B₂} : Finset (Fin t)) ⊆ {idx1 B₁, idx2 B₁} := by
                intro x hx
                by_contra hxnot
                have h3 : 3 ≤ (insert x ({idx1 B₁, idx2 B₁} : Finset (Fin t))).card := by
                  rw [Finset.card_insert_of_notMem hxnot, Finset.card_pair hne1]
                have hsub' : insert x ({idx1 B₁, idx2 B₁} : Finset (Fin t)) ⊆ S_ctr := by
                  intro y hy; simp only [S_ctr, Finset.mem_insert, Finset.mem_singleton] at hy hx ⊢
                  rcases hy with rfl | rfl | rfl
                  · rcases hx with rfl | rfl
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr rfl))
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                have := Finset.card_le_card hsub'; omega
              have heq_set : ({idx1 B₂, idx2 B₂} : Finset (Fin t)) = {idx1 B₁, idx2 B₁} :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1, Finset.card_pair hne2])
              have h1m : idx1 B₂ ∈ ({idx1 B₁, idx2 B₁} : Finset (Fin t)) := heq_set ▸ by simp
              have h2m : idx2 B₂ ∈ ({idx1 B₁, idx2 B₁} : Finset (Fin t)) := heq_set ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
              apply hsp
              rcases h1m with h1 | h1 <;> rcases h2m with h2 | h2
              · exact (hne2 (h1.trans h2.symm)).elim
              · rw [h1, h2]
              · rw [h1, h2, Sym2.eq_swap]
              · exact (hne2 (h1.trans h2.symm)).elim
            have hp3 : p ^ S_ctr.card ≤ p ^ 3 := pow_le_pow_of_le_one hp_pos.le hp_le1 hcard3
            linarith
          · rw [ite_eq_right_iff.mpr fun hp ↦ (hsh hp).elim]
            push Not at hsh
            have hcard4 : S_ctr.card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hne1, hsh.1.symm, hsh.2.2.1.symm]),
                Finset.card_insert_of_notMem (by simp [hsh.2.1.symm, hsh.2.2.2.symm]),
                Finset.card_pair hne2]
            rw [hcard4]; linarith
      · have hnotc : ¬ (B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧ s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂)) :=
          fun h ↦ hc ⟨h.1, h.2.1⟩
        simp only [hnotc, ↓reduceIte]
        apply le_of_eq
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        rw [ite_eq_right_iff]; intro ⟨_, _, h1, h2⟩; exact (hc ⟨h1, h2⟩).elim

    have hper_B1 : ∀ B₁ ∈ E,
        (∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0) ≤
        (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) := by
      intro B₁ hB₁
      let S1 := E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) ∧
        (idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁)
      let S0 := E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        idx1 B₂ ≠ idx1 B₁ ∧ idx1 B₂ ≠ idx2 B₁ ∧ idx2 B₂ ≠ idx1 B₁ ∧ idx2 B₂ ≠ idx2 B₁
      have hterm_le : ∀ B₂ ∈ E,
          (∑ ω, if pairOK B₁ B₂ ω then w ω else 0) ≤
          (if B₂ ∈ S1 then p ^ 3 / 4 else 0) + (if B₂ ∈ S0 then p ^ 4 / 4 else 0) := by
        intro B₂ hB₂
        refine (hpair_prob B₁ hB₁ B₂ hB₂).trans ?_
        by_cases hc : B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
            s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂)
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim]
          by_cases hsh : idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁
          · have h1 : B₂ ∈ S1 := Finset.mem_filter.mpr ⟨hB₂, hc.1, hc.2.1, hc.2.2, hsh⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsh).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim]
            linarith [show (0 : ℝ) ≤ if B₂ ∈ S0 then p ^ 4 / 4 else 0 by split_ifs <;> positivity]
          · rw [ite_eq_right_iff.mpr fun hp ↦ (hsh hp).elim]
            push Not at hsh
            have h0 : B₂ ∈ S0 := Finset.mem_filter.mpr ⟨hB₂, hc.1, hc.2.1, hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2⟩
            rw [ite_eq_left_iff.mpr fun hn ↦ (hn h0).elim]
            linarith [show (0 : ℝ) ≤ if B₂ ∈ S1 then p ^ 3 / 4 else 0 by split_ifs <;> positivity]
        · rw [ite_eq_right_iff.mpr fun hp ↦ (hc hp).elim]
          have h1 : (0 : ℝ) ≤ if B₂ ∈ S1 then p ^ 3 / 4 else 0 := by split_ifs <;> positivity
          have h2 : (0 : ℝ) ≤ if B₂ ∈ S0 then p ^ 4 / 4 else 0 := by split_ifs <;> positivity
          linarith
      calc (∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0)
          ≤ ∑ B₂ ∈ E, ((if B₂ ∈ S1 then p ^ 3 / 4 else 0) + (if B₂ ∈ S0 then p ^ 4 / 4 else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (S1.card : ℝ) * (p ^ 3 / 4) + (S0.card : ℝ) * (p ^ 4 / 4) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ E),
              Finset.inter_eq_right.mpr (Finset.filter_subset _ E),
              Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ (2 * ((D : ℝ) + (r : ℝ))) * (p ^ 3 / 4) + ((R : ℝ) * (K : ℝ)) * (p ^ 4 / 4) := by
            have h1 : (S1.card : ℝ) ≤ 2 * ((D : ℝ) + (r : ℝ)) := by
              have := hcnt_share1 B₁ hB₁; exact_mod_cast this
            have h0 : (S0.card : ℝ) ≤ (R : ℝ) * (K : ℝ) := by
              have := hcnt_share0 B₁ hB₁; exact_mod_cast this
            have hp3 : (0 : ℝ) ≤ p ^ 3 / 4 := by positivity
            have hp4 : (0 : ℝ) ≤ p ^ 4 / 4 := by positivity
            nlinarith
        _ = (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) := by ring
    calc (∑ B₁ ∈ E, ∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0)
        ≤ ∑ _B₁ ∈ E, (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) :=
          Finset.sum_le_sum hper_B1
      _ = (E.card : ℝ) * (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

  have hCS : (∑ ω, w ω * ((Sset ω).card : ℝ)) ^ 2 ≤
      (∑ ω, w ω * ((Rset ω.1).card : ℝ)) * (∑ ω, w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) := by
    let f1 := fun ω ↦ Real.sqrt (w ω * ((Rset ω.1).card : ℝ))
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
        _ ≤ (w ω * w ω) * (((Rset ω.1).card : ℝ) * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) :=
            mul_le_mul_of_nonneg_left hpw hw2
        _ = (w ω * ((Rset ω.1).card : ℝ)) * (w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ))) := by ring
    have hsum_nn : 0 ≤ ∑ ω, w ω * ((Sset ω).card : ℝ) :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _)
    have hsq1 : (∑ ω, w ω * ((Sset ω).card : ℝ)) ^ 2 ≤ (∑ ω, f1 ω * f2 ω) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hle_sum 2
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin t → Bool) × (Sym2 (Fin t) → Bool))) f1 f2
    have hf1_sq : ∀ ω, f1 ω ^ 2 = w ω * ((Rset ω.1).card : ℝ) := fun ω ↦
      Real.sq_sqrt (mul_nonneg (hw_nonneg ω) (Nat.cast_nonneg _))
    have hf2_sq : ∀ ω, f2 ω ^ 2 = w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) := fun ω ↦
      Real.sq_sqrt (mul_nonneg (hw_nonneg ω) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    simp_rw [hf1_sq, hf2_sq] at hcs_fin
    exact hsq1.trans hcs_fin

  have hsum_add : ∑ ω, w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) =
      (∑ ω, w ω * ((Sset ω).card : ℝ)) + (∑ ω, w ω * (Ccnt ω : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum_add, hER, hES] at hCS
  have hES_pos : 0 < (E.card : ℝ) * (p ^ 2 / 2) :=
    mul_pos (Nat.cast_pos.mpr hE_pos) (div_pos (pow_pos hp_pos 2) two_pos)
  have hpt_nn : 0 ≤ p * (t : ℝ) := mul_nonneg hp_pos.le (Nat.cast_nonneg _)
  have hstep1 : ((E.card : ℝ) * (p ^ 2 / 2)) ^ 2 ≤
      (p * (t : ℝ)) * ((E.card : ℝ) * (p ^ 2 / 2) *
        (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2)) := by
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ hpt_nn)
    linarith [hEC]
  have hstep2 : (E.card : ℝ) * (p ^ 2 / 2) ≤
      (p * (t : ℝ)) * (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2) := by
    have hmul : (E.card : ℝ) * (p ^ 2 / 2) * ((E.card : ℝ) * (p ^ 2 / 2)) ≤
        (E.card : ℝ) * (p ^ 2 / 2) * ((p * (t : ℝ)) *
          (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ) / 2)) := by
      linarith [hstep1]
    exact le_of_mul_le_mul_left hmul hES_pos
  have hstep3 : (E.card : ℝ) * p ≤
      (t : ℝ) * (2 + 2 * p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ)) := by
    have hmul : p * ((E.card : ℝ) * p) ≤
        p * ((t : ℝ) * (2 + 2 * p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (R : ℝ) * (K : ℝ))) := by
      linarith [hstep2]
    exact le_of_mul_le_mul_left hmul hp_pos
  have hr_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_rn : p ^ 2 * (R : ℝ) * (K : ℝ) = 2 := by
    rw [hp_sq]
    have hrn_ne : ((R : ℝ) * (K : ℝ)) ≠ 0 := ne_of_gt (mul_pos hr_pos hn_pos)
    calc 2 / ((R : ℝ) * (K : ℝ)) * (R : ℝ) * (K : ℝ)
        = 2 / ((R : ℝ) * (K : ℝ)) * ((R : ℝ) * (K : ℝ)) := by ring
      _ = 2 := div_mul_cancel₀ 2 hrn_ne
  have h2_over_p : 2 / p = Real.sqrt (2 * (R : ℝ) * (K : ℝ)) := by
    have hsq : (2 / p) ^ 2 = 2 * (R : ℝ) * (K : ℝ) := by
      rw [div_pow, hp_sq]
      calc (2 : ℝ) ^ 2 / (2 / ((R : ℝ) * (K : ℝ)))
          = 4 * ((R : ℝ) * (K : ℝ)) / 2 := by rw [div_div_eq_mul_div]; norm_num
        _ = 2 * (R : ℝ) * (K : ℝ) := by ring
    have hnn : 0 ≤ 2 / p := div_nonneg zero_le_two hp_pos.le
    rw [← Real.sqrt_sq hnn, hsq]
  have hstep4 : (E.card : ℝ) ≤
      (t : ℝ) * (4 / p + 2 * ((D : ℝ) + (r : ℝ))) := by
    rw [hp_rn] at hstep3
    have hdiv := (le_div_iff₀ hp_pos).mpr hstep3
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    calc (E.card : ℝ)
        ≤ (t : ℝ) * (2 + 2 * p * ((D : ℝ) + (r : ℝ)) + 2) / p := hdiv
      _ = (t : ℝ) * (4 / p + 2 * ((D : ℝ) + (r : ℝ))) := by
          field_simp [hp_ne]; ring
  have h4p : 4 / p = 2 * Real.sqrt (2 * (R : ℝ) * (K : ℝ)) := by
    rw [← h2_over_p]; ring
  rw [h4p] at hstep4
  have hteq : (t : ℝ) = (P.card : ℝ) := rfl
  rw [hteq] at hstep4
  linarith

private lemma vertex_bound {n r : ℕ} (E : Finset (Finset (Fin n)))
    (hE : ∀ B ∈ E, B.card = r+1) (F : Finset (Fin n)) (hf : F.card = r) :
    (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ n-r := by
  refine le_trans (b := ((univ \ F).image fun x ↦ insert x F).card) (card_le_card ?_) ?_
  · intro B hB
    obtain ⟨hb, hfb⟩ := mem_filter.mp hB
    have sub := (mem_powersetCard.mp hfb).1
    have h : (B \ F).card = 1 := by rw [card_sdiff_of_subset sub, hE _ hb, hf]; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp h
    have hmem : x ∈ B \ F := by simp [hx]
    refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hmem).2⟩, ?_⟩
    exact eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp hmem).1 sub)
      (by rw [card_insert_of_notMem (mem_sdiff.mp hmem).2,hf,hE _ hb])
  · apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _), hf, card_univ, Fintype.card_fin]
private lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 607 / 1000 := by
  have hsum : ∑ i ∈ Finset.range 6, ((1 / 2 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (1 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 6
  have hval : ∑ i ∈ Finset.range 6, ((1 / 2 : ℝ) ^ i / (i.factorial : ℝ)) = 6331 / 3840 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have hmul : 1 ≤ (607 / 1000 : ℝ) * Real.exp (1 / 2) := by linarith
  have h1 : (Real.exp (1 / 2 : ℝ))⁻¹ * 1 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * ((607 / 1000 : ℝ) * Real.exp (1 / 2)) :=
    mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hexp_pos.le)
  have hcancel : (Real.exp (1 / 2 : ℝ))⁻¹ * ((607 / 1000 : ℝ) * Real.exp (1 / 2)) = 607 / 1000 := by
    rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt hexp_pos), mul_one]
  linarith

private lemma inducedTwoBridges_erase {n r : ℕ} (P Q U : Finset (Finset (Fin n)))
    (hU_sub : U ⊆ P.biUnion fun C ↦ C.powersetCard r) {u : Finset (Fin n)} (hu : u ∈ U) :
    inducedTwoBridges r P Q (U.erase u) =
      (inducedTwoBridges r P Q U).filter fun B ↦ u ∉ B.powersetCard r := by
  ext B
  simp only [inducedTwoBridges, Finset.mem_filter]
  constructor
  · rintro ⟨hB2, hsub⟩
    refine ⟨⟨hB2, hsub.trans (Finset.erase_subset u U)⟩, fun huB ↦ ?_⟩
    have hu_in : u ∈ (P.biUnion fun C ↦ C.powersetCard r) ∩ B.powersetCard r :=
      Finset.mem_inter.mpr ⟨hU_sub hu, huB⟩
    exact (Finset.mem_erase.mp (hsub hu_in)).1 rfl
  · rintro ⟨⟨hB2, hsub⟩, huNotB⟩
    refine ⟨hB2, fun e he ↦ Finset.mem_erase.mpr ⟨?_, hsub he⟩⟩
    intro heq
    exact huNotB (heq ▸ (Finset.mem_inter.mp he).2)

private lemma inducedTwoBridges_inter_card {n r : ℕ} (P Q U : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1) (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hU_sub : U ⊆ P.biUnion fun C ↦ C.powersetCard r)
    {B : Finset (Fin n)} (hB : B ∈ inducedTwoBridges r P Q U) :
    (U ∩ B.powersetCard r).card = 2 := by
  have hB2 := (Finset.mem_filter.mp hB).1
  have hsub := (Finset.mem_filter.mp hB).2
  have hB_Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB2).1).1
  have hB_notP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB2).1).2
  have hcard2 := (Finset.mem_filter.mp hB2).2
  obtain ⟨C₁, C₂, hC12, hSeq⟩ := Finset.card_eq_two.mp hcard2
  have hC₁_mem : C₁ ∈ P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) :=
    hSeq.symm ▸ Finset.mem_insert_self C₁ {C₂}
  have hC₂_mem : C₂ ∈ P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) :=
    hSeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self C₂)
  have hC₁P := (Finset.mem_filter.mp hC₁_mem).1
  have hC₂P := (Finset.mem_filter.mp hC₂_mem).1
  have hnd₁ := (Finset.mem_filter.mp hC₁_mem).2
  have hnd₂ := (Finset.mem_filter.mp hC₂_mem).2
  have hB_ne1 : B ≠ C₁ := fun h ↦ hB_notP (h ▸ hC₁P)
  have hB_ne2 : B ≠ C₂ := fun h ↦ hB_notP (h ▸ hC₂P)
  have h1 := inter_mem_powersetCard_of_share (hQ B hB_Q) (hQ C₁ (hP_sub hC₁P)) hB_ne1 hnd₁
  have h2 := inter_mem_powersetCard_of_share (hQ B hB_Q) (hQ C₂ (hP_sub hC₂P)) hB_ne2 hnd₂
  have hne_f : B ∩ C₁ ≠ B ∩ C₂ := fun heq ↦
    Finset.disjoint_left.mp (hP_disj hC₁P hC₂P hC12) h1.2 (heq ▸ h2.2)
  have hEq : U ∩ B.powersetCard r = {B ∩ C₁, B ∩ C₂} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨heU, heB⟩
      rcases Finset.mem_biUnion.mp (hU_sub heU) with ⟨C, hCP, heC⟩
      have hCin : C ∈ P.filter fun C' ↦ ¬ Disjoint (B.powersetCard r) (C'.powersetCard r) :=
        Finset.mem_filter.mpr ⟨hCP, Finset.not_disjoint_iff.mpr ⟨e, heB, heC⟩⟩
      rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at hCin
      rcases hCin with rfl | rfl
      · left
        exact Finset.eq_of_subset_of_card_le
          (Finset.subset_inter (Finset.mem_powersetCard.mp heB).1 (Finset.mem_powersetCard.mp heC).1)
          (by rw [(Finset.mem_powersetCard.mp heB).2,
            (share_face_iff_card_inter (hQ B hB_Q) (hQ C (hP_sub hCP)) hB_ne1).mp hnd₁])
      · right
        exact Finset.eq_of_subset_of_card_le
          (Finset.subset_inter (Finset.mem_powersetCard.mp heB).1 (Finset.mem_powersetCard.mp heC).1)
          (by rw [(Finset.mem_powersetCard.mp heB).2,
            (share_face_iff_card_inter (hQ B hB_Q) (hQ C (hP_sub hCP)) hB_ne2).mp hnd₂])
    · rintro (rfl | rfl)
      · exact ⟨hsub (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨C₁, hC₁P, h1.2⟩, h1.1⟩), h1.1⟩
      · exact ⟨hsub (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨C₂, hC₂P, h2.2⟩, h2.1⟩), h2.1⟩
  rw [hEq, Finset.card_pair hne_f]

private lemma peel_one_step {n r : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n-r)
    (P Q : Finset (Finset (Fin n))) (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hP_pos : 0 < P.card)
    (U : Finset (Finset (Fin n))) (hU_sub : U ⊆ P.biUnion fun C ↦ C.powersetCard r)
    (hU_ne : U.Nonempty) :
    let A : ℝ := (2 * Real.sqrt (2 * ((r-1:ℕ) : ℝ) * ((n-r : ℕ) : ℝ)) + 2 * (r : ℝ)) * (P.card : ℝ)
    ∃ u ∈ U,
      max (0 : ℝ) (((inducedTwoBridges r P Q (U.erase u)).card : ℝ) - A) ≤
        (1 - 1 / (2 * (P.card : ℝ))) * max (0 : ℝ) (((inducedTwoBridges r P Q U).card : ℝ) - A) := by
  classical
  intro A
  let E := inducedTwoBridges r P Q U
  let deg : Finset (Fin n) → ℕ := fun f ↦ (E.filter fun B ↦ f ∈ B.powersetCard r).card
  obtain ⟨u, huU, hu_max⟩ := U.exists_max_image deg hU_ne
  let D := deg u
  have hD_all : ∀ C ∈ P, ∀ e ∈ C.powersetCard r, (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D := by
    intro C hCP e heC
    by_cases heU : e ∈ U
    · exact hu_max e heU
    · have hemp : E.filter (fun B ↦ e ∈ B.powersetCard r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B hBE heB
        exact heU ((Finset.mem_filter.mp hBE).2 (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, heB⟩))
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  have hbridge := pair_bound (by omega) (by omega : 2 ≤ r-1) le_rfl hn P Q E hQ hP_sub hP_disj hP_max
    (Finset.filter_subset _ _) (fun F _ hf ↦ vertex_bound E
      (fun B hB ↦ hQ _ (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hB).1).1).1) F hf) D hD_all
  have hcard_er : (inducedTwoBridges r P Q (U.erase u)).card + D = E.card := by
    rw [inducedTwoBridges_erase P Q U hU_sub huU]
    have hdisj : Disjoint (E.filter fun B ↦ u ∉ B.powersetCard r) (E.filter fun B ↦ u ∈ B.powersetCard r) :=
      Finset.disjoint_filter.mpr fun _ _ hn h ↦ hn h
    have hun : (E.filter fun B ↦ u ∉ B.powersetCard r) ∪ (E.filter fun B ↦ u ∈ B.powersetCard r) = E := by
      ext B; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have ht_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP_pos
  have h1sub_nn : (0 : ℝ) ≤ 1 - 1 / (2 * (P.card : ℝ)) := by
    have ht1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP_pos
    have hle : 1 / (2 * (P.card : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  refine ⟨u, huU, ?_⟩
  have hcard_er_R : ((inducedTwoBridges r P Q (U.erase u)).card : ℝ) = (E.card : ℝ) - (D : ℝ) := by
    have : ((inducedTwoBridges r P Q (U.erase u)).card : ℝ) + (D : ℝ) = (E.card : ℝ) := by
      exact_mod_cast hcard_er
    linarith
  have h2tD : (E.card : ℝ) - A ≤ 2 * (P.card : ℝ) * (D : ℝ) := by
    dsimp only [A]; linarith
  have hD_ge : ((E.card : ℝ) - A) / (2 * (P.card : ℝ)) ≤ (D : ℝ) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine max_le (mul_nonneg h1sub_nn (le_max_left _ _)) ?_
  by_cases hEA : (E.card : ℝ) ≤ A
  · have hle0 : ((inducedTwoBridges r P Q (U.erase u)).card : ℝ) - A ≤ 0 := by
      have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      linarith
    exact hle0.trans (mul_nonneg h1sub_nn (le_max_left _ _))
  · have hmax_eq : max (0 : ℝ) ((E.card : ℝ) - A) = (E.card : ℝ) - A := max_eq_right (by linarith)
    rw [hmax_eq, hcard_er_R]
    have hmul : (1 - 1 / (2 * (P.card : ℝ))) * ((E.card : ℝ) - A) =
        ((E.card : ℝ) - A) - ((E.card : ℝ) - A) / (2 * (P.card : ℝ)) := by ring
    linarith

private lemma peel_steps {n r : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n-r)
    (P Q : Finset (Finset (Fin n))) (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hP_pos : 0 < P.card) :
    ∀ m : ℕ, ∀ U₀ : Finset (Finset (Fin n)),
      U₀ ⊆ P.biUnion (fun C ↦ C.powersetCard r) → m ≤ U₀.card →
      let A : ℝ := (2 * Real.sqrt (2 * ((r-1:ℕ) : ℝ) * ((n-r : ℕ) : ℝ)) + 2 * (r : ℝ)) * (P.card : ℝ)
      ∃ U ⊆ U₀, U.card = U₀.card - m ∧
        max (0 : ℝ) (((inducedTwoBridges r P Q U).card : ℝ) - A) ≤
          (1 - 1 / (2 * (P.card : ℝ))) ^ m * max (0 : ℝ) (((inducedTwoBridges r P Q U₀).card : ℝ) - A) := by
  intro m
  induction m with
  | zero =>
    intro U₀ _ _
    exact ⟨U₀, Finset.Subset.refl _, by simp, by simp⟩
  | succ m ih =>
    intro U₀ hU₀_sub hm_le A
    obtain ⟨U₁, hU₁_sub, hU₁_card, hU₁_bd⟩ := ih U₀ hU₀_sub (Nat.le_of_succ_le hm_le)
    have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huU₁, hstep⟩ := peel_one_step hr hn P Q hQ hP_sub hP_disj hP_max hP_pos
      U₁ (hU₁_sub.trans hU₀_sub) hU₁_ne
    have h1sub_nn : (0 : ℝ) ≤ 1 - 1 / (2 * (P.card : ℝ)) := by
      have ht1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP_pos
      have hle : 1 / (2 * (P.card : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    refine ⟨U₁.erase u, (Finset.erase_subset u U₁).trans hU₁_sub, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem huU₁, hU₁_card]; omega
    · calc max (0 : ℝ) (((inducedTwoBridges r P Q (U₁.erase u)).card : ℝ) - A)
          ≤ (1 - 1 / (2 * (P.card : ℝ))) * max (0 : ℝ) (((inducedTwoBridges r P Q U₁).card : ℝ) - A) := hstep
        _ ≤ (1 - 1 / (2 * (P.card : ℝ))) *
              ((1 - 1 / (2 * (P.card : ℝ))) ^ m * max (0 : ℝ) (((inducedTwoBridges r P Q U₀).card : ℝ) - A)) :=
            mul_le_mul_of_nonneg_left hU₁_bd h1sub_nn
        _ = (1 - 1 / (2 * (P.card : ℝ))) ^ (m + 1) * max (0 : ℝ) (((inducedTwoBridges r P Q U₀).card : ℝ) - A) := by
            rw [pow_succ', mul_assoc]

private lemma one_sub_inv_two_t_pow_le {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    (1 - 1 / (2 * (t : ℝ))) ^ (j * t) ≤ (607 / 1000 : ℝ) ^ j := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h1sub_nn : (0 : ℝ) ≤ 1 - 1 / (2 * (t : ℝ)) := by
    have hle : 1 / (2 * (t : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hbase : 1 - 1 / (2 * (t : ℝ)) ≤ Real.exp (-(1 / (2 * (t : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (2 * (t : ℝ))))
    linarith
  have hpow_t : (1 - 1 / (2 * (t : ℝ))) ^ t ≤ 607 / 1000 := by
    calc (1 - 1 / (2 * (t : ℝ))) ^ t
        ≤ (Real.exp (-(1 / (2 * (t : ℝ))))) ^ t := pow_le_pow_left₀ h1sub_nn hbase t
      _ = Real.exp ((t : ℝ) * -(1 / (2 * (t : ℝ)))) := (Real.exp_natCast_mul t _).symm
      _ = Real.exp (-(1 / 2 : ℝ)) := by
          congr 1; field_simp [ne_of_gt ht_pos]
      _ ≤ 607 / 1000 := exp_neg_half_le
  rw [mul_comm j t, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h1sub_nn t) hpow_t j

/- Finite association, rounding and binned priority estimates. -/

private lemma chebyshev_fin {M : ℕ} (f g : Fin M → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ x : Fin M, f x) * (∑ x : Fin M, g x) ≤ (M : ℝ) * ∑ x : Fin M, f x * g x := by
  have hnn : 0 ≤ ∑ x : Fin M, ∑ y : Fin M, (f x - f y) * (g x - g y) := by
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hxy)) (sub_nonpos.mpr (hg hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf hyx)) (sub_nonneg.mpr (hg hyx))
  have hexp : ∑ x : Fin M, ∑ y : Fin M, (f x - f y) * (g x - g y) =
      2 * ((M : ℝ) * (∑ x : Fin M, f x * g x) - (∑ x : Fin M, f x) * (∑ x : Fin M, g x)) := by
    have h1 : ∀ x : Fin M, ∑ y : Fin M, (f x - f y) * (g x - g y) =
        (M : ℝ) * (f x * g x) - f x * (∑ y : Fin M, g y) -
          (∑ y : Fin M, f y) * g x + (∑ y : Fin M, f y * g y) := by
      intro x
      have hsub : ∀ y : Fin M, (f x - f y) * (g x - g y) =
          (f x * g x - f x * g y) - (f y * g x - f y * g y) := fun y ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma harris_fin_pow {M : ℕ} :
    ∀ d : ℕ, ∀ f g : (Fin d → Fin M) → ℝ,
      (∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y) →
      (∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) →
      (∑ x : Fin d → Fin M, f x) * (∑ x : Fin d → Fin M, g x) ≤
        ((M : ℝ) ^ d) * ∑ x : Fin d → Fin M, f x * g x := by
  intro d
  induction d with
  | zero =>
    intro f g _ _
    have hsum : ∀ h : (Fin 0 → Fin M) → ℝ, ∑ x : Fin 0 → Fin M, h x = h Fin.elim0 := fun h ↦ by
      rw [Fintype.sum_unique]
      exact congrArg h (funext fun i ↦ i.elim0)
    rw [hsum f, hsum g, hsum (fun x ↦ f x * g x), pow_zero, one_mul]
  | succ d ih =>
    intro f g hf hg
    let e : Fin M × (Fin d → Fin M) ≃ (Fin (d + 1) → Fin M) :=
      Fin.consEquiv fun _ ↦ Fin M
    have hsum_e : ∀ h : (Fin (d + 1) → Fin M) → ℝ,
        ∑ x : Fin (d + 1) → Fin M, h x = ∑ a : Fin M, ∑ v : Fin d → Fin M, h (Fin.cons a v) := fun h ↦ by
      rw [← Fintype.sum_equiv e (fun p ↦ h (Fin.cons p.1 p.2)) h (fun _ ↦ rfl), Fintype.sum_prod_type]
    let F : Fin M → ℝ := fun a ↦ ∑ v : Fin d → Fin M, f (Fin.cons a v)
    let G : Fin M → ℝ := fun a ↦ ∑ v : Fin d → Fin M, g (Fin.cons a v)
    have hF_mono : Monotone F := fun a₁ a₂ ha ↦ Finset.sum_le_sum fun v _ ↦
      hf _ _ fun i ↦ Fin.cases ha (fun j ↦ le_refl (v j)) i
    have hG_mono : Monotone G := fun a₁ a₂ ha ↦ Finset.sum_le_sum fun v _ ↦
      hg _ _ fun i ↦ Fin.cases ha (fun j ↦ le_refl (v j)) i
    have hslice : ∀ a : Fin M,
        F a * G a ≤ ((M : ℝ) ^ d) * ∑ v : Fin d → Fin M, f (Fin.cons a v) * g (Fin.cons a v) := fun a ↦
      ih (fun v ↦ f (Fin.cons a v)) (fun v ↦ g (Fin.cons a v))
        (fun v₁ v₂ hv ↦ hf _ _ fun i ↦ Fin.cases (le_refl a) hv i)
        (fun v₁ v₂ hv ↦ hg _ _ fun i ↦ Fin.cases (le_refl a) hv i)
    rw [hsum_e f, hsum_e g, hsum_e (fun x ↦ f x * g x)]
    calc (∑ a : Fin M, F a) * (∑ a : Fin M, G a)
        ≤ (M : ℝ) * ∑ a : Fin M, F a * G a := chebyshev_fin F G hF_mono hG_mono
      _ ≤ (M : ℝ) * ∑ a : Fin M, ((M : ℝ) ^ d) * ∑ v : Fin d → Fin M, f (Fin.cons a v) * g (Fin.cons a v) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hslice a) (Nat.cast_nonneg M)
      _ = ((M : ℝ) ^ (d + 1)) * ∑ a : Fin M, ∑ v : Fin d → Fin M, f (Fin.cons a v) * g (Fin.cons a v) := by
          rw [← Finset.mul_sum, pow_succ', mul_assoc]

private lemma harris_fin_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (f g : (ι → Fin M) → ℝ)
    (hf : ∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y)
    (hg : ∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) :
    (∑ x : ι → Fin M, f x) * (∑ x : ι → Fin M, g x) ≤
      ((M : ℝ) ^ Fintype.card ι) * ∑ x : ι → Fin M, f x * g x := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqv : (Fin (Fintype.card ι) → Fin M) ≃ (ι → Fin M) :=
    { toFun := fun x i ↦ x (e i)
      invFun := fun y j ↦ y (e.symm j)
      left_inv := fun x ↦ by funext j; simp
      right_inv := fun y ↦ by funext i; simp }
  have h1 := harris_fin_pow (M := M) (Fintype.card ι) (fun x ↦ f (eqv x)) (fun x ↦ g (eqv x))
    (fun x y hxy ↦ hf _ _ fun i ↦ hxy (e i))
    (fun x y hxy ↦ hg _ _ fun i ↦ hxy (e i))
  rwa [Fintype.sum_equiv eqv (fun x ↦ f (eqv x)) f (fun _ ↦ rfl),
    Fintype.sum_equiv eqv (fun x ↦ g (eqv x)) g (fun _ ↦ rfl),
    Fintype.sum_equiv eqv (fun x ↦ f (eqv x) * g (eqv x)) (fun y ↦ f y * g y) (fun _ ↦ rfl)] at h1

private lemma harris_fin_list {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (hM : 0 < M) :
    ∀ L : List ((ι → Fin M) → ℝ),
      (∀ f ∈ L, (∀ x, 0 ≤ f x) ∧ (∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y)) →
      (L.map fun f ↦ (∑ x : ι → Fin M, f x) / ((M : ℝ) ^ Fintype.card ι)).prod ≤
        (∑ x : ι → Fin M, (L.map fun f ↦ f x).prod) / ((M : ℝ) ^ Fintype.card ι) := by
  intro L
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.mpr hM) _
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Nat.cast_pow]
    rw [div_self (ne_of_gt hMpow_pos)]
  | cons f fs ih =>
    intro hL
    have hf := hL f List.mem_cons_self
    have hfs : ∀ g ∈ fs, (∀ x, 0 ≤ g x) ∧ (∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) :=
      fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
    have hih := ih hfs
    let acc : (ι → Fin M) → ℝ := fun x ↦ (fs.map fun g ↦ g x).prod
    have hacc_nn : ∀ x, 0 ≤ acc x := fun x ↦
      List.prod_nonneg fun v hv ↦ by
        rcases List.mem_map.mp hv with ⟨g, hg, rfl⟩; exact (hfs g hg).1 x
    have hacc_mono : ∀ x y, (∀ i, x i ≤ y i) → acc x ≤ acc y := by
      intro x y hxy
      dsimp only [acc]
      clear hih ih hf hL f hacc_nn
      induction fs with
      | nil => simp
      | cons g gs ihg =>
        have hg := hfs g List.mem_cons_self
        have hgs : ∀ h ∈ gs, (∀ z, 0 ≤ h z) ∧ (∀ z w, (∀ i, z i ≤ w i) → h z ≤ h w) :=
          fun h hh ↦ hfs h (List.mem_cons_of_mem g hh)
        simp only [List.map_cons, List.prod_cons]
        have hgs_nn : 0 ≤ (gs.map fun h ↦ h x).prod :=
          List.prod_nonneg fun v hv ↦ by
            rcases List.mem_map.mp hv with ⟨h, hh, rfl⟩; exact (hgs h hh).1 x
        exact mul_le_mul (hg.2 x y hxy) (ihg hgs) hgs_nn (hg.1 y)
    have havg_f_nn : 0 ≤ (∑ x : ι → Fin M, f x) / ((M : ℝ) ^ Fintype.card ι) :=
      div_nonneg (Finset.sum_nonneg fun x _ ↦ hf.1 x) hMpow_pos.le
    have hfk := harris_fin_prod f acc hf.2 hacc_mono
    simp only [List.map_cons, List.prod_cons]
    calc ((∑ x, f x) / (M : ℝ) ^ Fintype.card ι) *
            (fs.map fun g ↦ (∑ x, g x) / (M : ℝ) ^ Fintype.card ι).prod
        ≤ ((∑ x, f x) / (M : ℝ) ^ Fintype.card ι) *
            ((∑ x, acc x) / (M : ℝ) ^ Fintype.card ι) :=
          mul_le_mul_of_nonneg_left hih havg_f_nn
      _ = ((∑ x, f x) * (∑ x, acc x)) / (((M : ℝ) ^ Fintype.card ι) * ((M : ℝ) ^ Fintype.card ι)) := by
          rw [div_mul_div_comm]
      _ ≤ (((M : ℝ) ^ Fintype.card ι) * ∑ x, f x * acc x) /
            (((M : ℝ) ^ Fintype.card ι) * ((M : ℝ) ^ Fintype.card ι)) :=
          div_le_div_of_nonneg_right hfk (mul_nonneg hMpow_pos.le hMpow_pos.le)
      _ = (∑ x, f x * acc x) / (M : ℝ) ^ Fintype.card ι :=
          mul_div_mul_left _ _ (ne_of_gt hMpow_pos)

private lemma sum_fin_prod_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (S : Finset ι) (P : ι → Fin M → Prop) [∀ i, DecidablePred (P i)] :
    (∑ π : ι → Fin M, if ∀ i ∈ S, P i (π i) then (1 : ℝ) else 0) =
      (∏ i ∈ S, ((Finset.univ.filter (P i)).card : ℝ)) * (M : ℝ) ^ (Fintype.card ι - S.card) := by
  let g : ι → Fin M → ℝ := fun i x ↦ if i ∈ S then (if P i x then 1 else 0) else 1
  have hlhs : ∀ π : ι → Fin M,
      (if ∀ i ∈ S, P i (π i) then (1 : ℝ) else 0) = ∏ i : ι, g i (π i) := by
    intro π
    by_cases h : ∀ i ∈ S, P i (π i)
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
      symm; refine Finset.prod_eq_one fun i _ ↦ ?_
      dsimp only [g]
      by_cases hi : i ∈ S
      · simp [hi, h i hi]
      · simp [hi]
    · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
      push Not at h
      obtain ⟨i₀, hi₀S, hnotP⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀S, hnotP])
  simp_rw [hlhs, ← Fintype.prod_sum]
  have hterm : ∀ i : ι, (∑ x : Fin M, g i x) =
      if i ∈ S then ((Finset.univ.filter (P i)).card : ℝ) else (M : ℝ) := by
    intro i
    dsimp only [g]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : P i x <;> simp [hx]
    · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [Finset.prod_ite]
  have hS_eq : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by ext i; simp
  have hSc_card : (Finset.univ.filter (fun i : ι ↦ i ∉ S)).card = Fintype.card ι - S.card := by
    have hdisj : Disjoint (Finset.univ.filter fun i : ι ↦ i ∈ S) (Finset.univ.filter fun i : ι ↦ i ∉ S) :=
      Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
    have hun : (Finset.univ.filter fun i : ι ↦ i ∈ S) ∪ (Finset.univ.filter fun i : ι ↦ i ∉ S) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em (i ∈ S))
    have h1 : (Finset.univ.filter fun i : ι ↦ i ∈ S).card + (Finset.univ.filter fun i : ι ↦ i ∉ S).card =
        (Finset.univ : Finset ι).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    rw [hS_eq, Finset.card_univ] at h1
    omega
  rw [hS_eq, Finset.prod_const, hSc_card]

private lemma exp_neg_div_le_one_sub {w u : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) (hu : u < 1) :
    Real.exp (-w / (1 - u)) ≤ 1 - w := by
  have h1u : 0 < 1 - u := by linarith
  have hexp : 1 + w / (1 - u) ≤ Real.exp (w / (1 - u)) := by
    linarith [Real.add_one_le_exp (w / (1 - u))]
  have h1 : 1 ≤ (1 - w) * (1 + w / (1 - u)) := by
    have hdiff : (1 - w) * (1 + w / (1 - u)) - 1 = w * (u - w) / (1 - u) := by
      field_simp [ne_of_gt h1u]; ring
    have hnn : 0 ≤ w * (u - w) / (1 - u) := div_nonneg (mul_nonneg hw (by linarith)) h1u.le
    linarith
  have h2 : 1 ≤ (1 - w) * Real.exp (w / (1 - u)) :=
    h1.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hneg : Real.exp (-w / (1 - u)) = (Real.exp (w / (1 - u)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hneg]
  have hepos : 0 < Real.exp (w / (1 - u)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hepos.le)
  have hcancel : (Real.exp (w / (1 - u)))⁻¹ * ((1 - w) * Real.exp (w / (1 - u))) = 1 - w := by
    rw [mul_left_comm, inv_mul_cancel₀ (ne_of_gt hepos), mul_one]
  linarith

private lemma two_mul_sum_bin_lin (i K : ℕ) :
    2 * (∑ s ∈ Finset.range K, (i * K + s + 1)) = K * (2 * i * K + K + 1) := by
  have hlin : ∀ m : ℕ, 2 * (∑ s ∈ Finset.range m, (i * K + s + 1)) = m * (2 * i * K + m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  exact hlin K

private lemma six_mul_sum_bin_sq (i K : ℕ) :
    6 * (∑ s ∈ Finset.range K, (i * K + s + 1) ^ 2) =
      K * (6 * i * i * K * K + 6 * i * K * (K + 1) + (K + 1) * (2 * K + 1)) := by
  have hsq : ∀ m : ℕ, 6 * (∑ s ∈ Finset.range m, (i * K + s + 1) ^ 2) =
      m * (6 * i * i * K * K + 6 * i * K * (m + 1) + (m + 1) * (2 * m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  exact hsq K

private def K_BINS : ℕ := 100000
private def D_SCALE : ℕ := 1000000000
private def CERT_SCALE : ℕ := 1000000000000000000
private def N_POW : ℕ := 65536

private def sqIter (z : ℕ) : ℕ → ℕ
  | 0 => z
  | n + 1 => sqIter ((z * z) / CERT_SCALE) n

private lemma sqIter_le (z : ℕ) : ∀ n : ℕ,
    ((sqIter z n : ℝ) / (CERT_SCALE : ℝ)) ≤ ((z : ℝ) / (CERT_SCALE : ℝ)) ^ (2 ^ n) := by
  intro n
  induction n generalizing z with
  | zero => simp [sqIter]
  | succ n ih =>
    simp only [sqIter]
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hdiv : (((z * z) / CERT_SCALE : ℕ) : ℝ) / (CERT_SCALE : ℝ) ≤
        ((z : ℝ) / (CERT_SCALE : ℝ)) ^ 2 := by
      have hnat : ((z * z) / CERT_SCALE) * CERT_SCALE ≤ z * z := Nat.div_mul_le_self _ _
      have hR : (((z * z) / CERT_SCALE : ℕ) : ℝ) * (CERT_SCALE : ℝ) ≤ (z : ℝ) * (z : ℝ) := by
        exact_mod_cast hnat
      rw [div_pow, div_le_div_iff₀ hS_pos (pow_pos hS_pos 2)]
      nlinarith
    have hstep := ih ((z * z) / CERT_SCALE)
    have hpow := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hdiv (2 ^ n)
    calc ((sqIter ((z * z) / CERT_SCALE) n : ℝ) / (CERT_SCALE : ℝ))
        ≤ ((((z * z) / CERT_SCALE : ℕ) : ℝ) / (CERT_SCALE : ℝ)) ^ (2 ^ n) := hstep
      _ ≤ (((z : ℝ) / (CERT_SCALE : ℝ)) ^ 2) ^ (2 ^ n) := hpow
      _ = ((z : ℝ) / (CERT_SCALE : ℝ)) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, pow_succ']

private def binVal (H d_num l_num i : ℕ) : ℕ :=
  let num_a := CERT_SCALE * d_num * (2 * i * K_BINS + K_BINS + 1) * H * 15
  let den_a := N_POW * D_SCALE * 2 * K_BINS * (480 * H - 8 * (i + 1))
  let a_i := (num_a + den_a - 1) / den_a
  let q_poly := 6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1)
  let num_b := CERT_SCALE * l_num * q_poly * H * H
  let den_b := N_POW * D_SCALE * 6 * K_BINS * K_BINS * (1024 * H * H - (i + 1) * (i + 1))
  let b_i := (num_b + den_b - 1) / den_b
  if a_i + b_i < CERT_SCALE then sqIter (CERT_SCALE - (a_i + b_i)) 16 else 0

private def sumBinsTree (H d_num l_num : ℕ) : ℕ → ℕ → ℕ
  | lo, 0 => binVal H d_num l_num lo
  | lo, k + 1 => sumBinsTree H d_num l_num lo k + sumBinsTree H d_num l_num (lo + 2 ^ k) k

private def cubicCertOk (H W v_num d_num l_num : ℕ) : Bool :=
  decide (32 * W * CERT_SCALE < v_num * sumBinsTree H d_num l_num 0 8)

private lemma sumBinsTree_eq (H d_num l_num : ℕ) :
    ∀ k lo : ℕ, sumBinsTree H d_num l_num lo k = ∑ i ∈ Finset.range (2 ^ k), binVal H d_num l_num (lo + i) := by
  intro k
  induction k with
  | zero => intro lo; simp [sumBinsTree]
  | succ k ih =>
    intro lo
    simp only [sumBinsTree, ih]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc])

private lemma ceil_div_mul_ge {num den : ℕ} (hden : 0 < den) :
    num ≤ ((num + den - 1) / den) * den := by
  have h := Nat.div_add_mod (num + den - 1) den
  have hmod : (num + den - 1) % den < den := Nat.mod_lt _ hden
  rw [mul_comm] at h
  omega

private lemma binVal_le_exp {H d_num l_num i : ℕ} (hH : 45 ≤ H) (hi : i < 256) :
    let u_i : ℝ := ((i + 1 : ℕ) : ℝ) / (32 * (H : ℝ))
    let xbar_i : ℝ := ((2 * i * K_BINS + K_BINS + 1 : ℕ) : ℝ) / (64 * (K_BINS : ℝ))
    let x2bar_i : ℝ :=
      ((6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1) : ℕ) : ℝ) /
        (6 * 1024 * ((K_BINS : ℝ) ^ 2))
    let X_i : ℝ :=
      ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - 8/15*u_i) +
        ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2)
    ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) ≤ Real.exp (-X_i) := by
  intro u_i xbar_i x2bar_i X_i
  dsimp only [binVal]
  set num_a := CERT_SCALE * d_num * (2 * i * K_BINS + K_BINS + 1) * H * 15
  set den_a := N_POW * D_SCALE * 2 * K_BINS * (480 * H - 8 * (i + 1))
  set a_i := (num_a + den_a - 1) / den_a
  set q_poly := 6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1)
  set num_b := CERT_SCALE * l_num * q_poly * H * H
  set den_b := N_POW * D_SCALE * 6 * K_BINS * K_BINS * (1024 * H * H - (i + 1) * (i + 1))
  set b_i := (num_b + den_b - 1) / den_b
  by_cases hlt : a_i + b_i < CERT_SCALE
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : 8 * (i + 1) < 480 * H := by omega
    have hsub2 : (i + 1) * (i + 1) < 1024 * H * H := by nlinarith
    have hden_a_pos : 0 < den_a := by
      dsimp only [den_a]
      have h1 : 0 < N_POW * D_SCALE * 2 * K_BINS := by decide
      exact Nat.mul_pos h1 (by omega)
    have hden_b_pos : 0 < den_b := by
      dsimp only [den_b]
      have h1 : 0 < N_POW * D_SCALE * 6 * K_BINS * K_BINS := by decide
      exact Nat.mul_pos h1 (by omega)
    have ha_nat : num_a ≤ a_i * den_a := ceil_div_mul_ge hden_a_pos
    have hb_nat : num_b ≤ b_i * den_b := ceil_div_mul_ge hden_b_pos
    have h1mu : 1 - 8/15*u_i = ((480 * H - 8 * (i + 1) : ℕ) : ℝ) / (480 * (H : ℝ)) := by
      dsimp only [u_i]
      rw [Nat.cast_sub (Nat.le_of_lt hsub1)]
      push_cast; field_simp [ne_of_gt hH_pos]; ring
    have h1mu2 : 1 - u_i ^ 2 = ((1024 * H * H - (i + 1) * (i + 1) : ℕ) : ℝ) / (1024 * (H : ℝ) ^ 2) := by
      dsimp only [u_i]
      rw [Nat.cast_sub (Nat.le_of_lt hsub2)]
      push_cast; field_simp [ne_of_gt hH_pos]; ring
    have h1mu_pos : 0 < 1 - 8/15*u_i := by
      rw [h1mu]; exact div_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
    have h1mu2_pos : 0 < 1 - u_i ^ 2 := by
      rw [h1mu2]; exact div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
    have ha_R : ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - 8/15*u_i) / (N_POW : ℝ) ≤
        (a_i : ℝ) / (CERT_SCALE : ℝ) := by
      have ha_cast : (num_a : ℝ) ≤ (a_i : ℝ) * (den_a : ℝ) := by exact_mod_cast ha_nat
      have hden_a_R : (0 : ℝ) < (den_a : ℝ) := Nat.cast_pos.mpr hden_a_pos
      have heq : ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - 8/15*u_i) / (N_POW : ℝ) =
          (num_a : ℝ) / ((den_a : ℝ) * (CERT_SCALE : ℝ)) := by
        rw [h1mu]; dsimp only [xbar_i, num_a, den_a]
        push_cast
        have hsub1_ne : ((480 * H - 8 * (i + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hD_ne : (D_SCALE : ℝ) ≠ 0 := by norm_num [D_SCALE]
        have hK_ne : (K_BINS : ℝ) ≠ 0 := by norm_num [K_BINS]
        have hN_ne : (N_POW : ℝ) ≠ 0 := by norm_num [N_POW]
        have hS_ne : (CERT_SCALE : ℝ) ≠ 0 := ne_of_gt hS_pos
        field_simp [hsub1_ne, hD_ne, hK_ne, hN_ne, hS_ne, ne_of_gt hH_pos]
        ring
      rw [heq, div_le_div_iff₀ (mul_pos hden_a_R hS_pos) hS_pos]
      calc (num_a : ℝ) * (CERT_SCALE : ℝ)
          ≤ ((a_i : ℝ) * (den_a : ℝ)) * (CERT_SCALE : ℝ) := mul_le_mul_of_nonneg_right ha_cast hS_pos.le
        _ = (a_i : ℝ) * ((den_a : ℝ) * (CERT_SCALE : ℝ)) := by ring
    have hb_R : ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2) / (N_POW : ℝ) ≤
        (b_i : ℝ) / (CERT_SCALE : ℝ) := by
      have hb_cast : (num_b : ℝ) ≤ (b_i : ℝ) * (den_b : ℝ) := by exact_mod_cast hb_nat
      have hden_b_R : (0 : ℝ) < (den_b : ℝ) := Nat.cast_pos.mpr hden_b_pos
      have heq : ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2) / (N_POW : ℝ) =
          (num_b : ℝ) / ((den_b : ℝ) * (CERT_SCALE : ℝ)) := by
        rw [h1mu2]; dsimp only [x2bar_i, num_b, den_b, q_poly]
        push_cast
        have hsub2_ne : ((1024 * H * H - (i + 1) * (i + 1) : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (by omega))
        have hD_ne : (D_SCALE : ℝ) ≠ 0 := by norm_num [D_SCALE]
        have hK_ne : (K_BINS : ℝ) ≠ 0 := by norm_num [K_BINS]
        have hN_ne : (N_POW : ℝ) ≠ 0 := by norm_num [N_POW]
        have hS_ne : (CERT_SCALE : ℝ) ≠ 0 := ne_of_gt hS_pos
        field_simp [hsub2_ne, hD_ne, hK_ne, hN_ne, hS_ne, ne_of_gt hH_pos]
      rw [heq, div_le_div_iff₀ (mul_pos hden_b_R hS_pos) hS_pos]
      calc (num_b : ℝ) * (CERT_SCALE : ℝ)
          ≤ ((b_i : ℝ) * (den_b : ℝ)) * (CERT_SCALE : ℝ) := mul_le_mul_of_nonneg_right hb_cast hS_pos.le
        _ = (b_i : ℝ) * ((den_b : ℝ) * (CERT_SCALE : ℝ)) := by ring
    have hz_le : ((CERT_SCALE - (a_i + b_i) : ℕ) : ℝ) / (CERT_SCALE : ℝ) ≤ Real.exp (-X_i / (N_POW : ℝ)) := by
      rw [Nat.cast_sub (Nat.le_of_lt hlt), Nat.cast_add]
      have hsub_eq : ((CERT_SCALE : ℝ) - ((a_i : ℝ) + (b_i : ℝ))) / (CERT_SCALE : ℝ) =
          1 - (a_i : ℝ) / (CERT_SCALE : ℝ) - (b_i : ℝ) / (CERT_SCALE : ℝ) := by
        field_simp [ne_of_gt hS_pos]; ring
      rw [hsub_eq]
      have hexp := Real.add_one_le_exp (-X_i / (N_POW : ℝ))
      have hneg_div : -X_i / (N_POW : ℝ) = -(X_i / (N_POW : ℝ)) := neg_div _ _
      have hX_split : X_i / (N_POW : ℝ) =
          ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - 8/15*u_i) / (N_POW : ℝ) +
            ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2) / (N_POW : ℝ) := by
        dsimp only [X_i]; ring
      linarith
    calc ((sqIter (CERT_SCALE - (a_i + b_i)) 16 : ℝ) / (CERT_SCALE : ℝ))
        ≤ (((CERT_SCALE - (a_i + b_i) : ℕ) : ℝ) / (CERT_SCALE : ℝ)) ^ (2 ^ 16) := sqIter_le _ 16
      _ ≤ (Real.exp (-X_i / (N_POW : ℝ))) ^ (2 ^ 16) :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hz_le (2 ^ 16)
      _ = Real.exp (((2 ^ 16 : ℕ) : ℝ) * (-X_i / (N_POW : ℝ))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-X_i) := by
          congr 1
          have hN : ((2 ^ 16 : ℕ) : ℝ) = (N_POW : ℝ) := by norm_num [N_POW]
          have hN_ne : (N_POW : ℝ) ≠ 0 := by norm_num [N_POW]
          rw [hN, mul_div_cancel₀ (-X_i) hN_ne]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (hlt hp).elim]
    simp [Real.exp_nonneg]

private noncomputable def fourOmit {α β γ : Type*} [DecidableEq α]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (R_quad : Finset γ) (supp4 : γ → Finset α)
    {M : ℕ} (π : {x : α // x ∈ U} → Fin M) : Finset α := by
  classical
  exact U.filter fun u ↦
    (∀ e ∈ E_pairs, u ∈ supp2 e → ∃ w, ∃ hw : w ∈ U, w ∈ supp2 e ∧
      ∀ hu : u ∈ U, π ⟨u, hu⟩ < π ⟨w, hw⟩) ∧
    (∀ q ∈ Q_tri, u ∈ supp3 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp3 q ∧
      ∀ hu : u ∈ U, π ⟨u, hu⟩ < π ⟨w, hw⟩) ∧
    (∀ q ∈ R_quad, u ∈ supp4 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp4 q ∧
      ∀ hu : u ∈ U, π ⟨u, hu⟩ < π ⟨w, hw⟩)

private lemma fourFKG {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (R_quad : Finset γ) (supp4 : γ → Finset α)
    (h2 : ∀ e ∈ E_pairs, supp2 e ⊆ U ∧ (supp2 e).card = 2)
    (h3 : ∀ q ∈ Q_tri, supp3 q ⊆ U ∧ (supp3 q).card = 3)
    (h4 : ∀ q ∈ R_quad, supp4 q ⊆ U ∧ (supp4 q).card = 4)
    {M : ℕ} (hM_pos : 0 < M) (u : {x : α // x ∈ U}) (a : Fin M) :
    (1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (E_pairs.filter fun e ↦ u.1 ∈ supp2 e).card *
      (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ^ (Q_tri.filter fun q ↦ u.1 ∈ supp3 q).card *
      (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3) ^ (R_quad.filter fun q ↦ u.1 ∈ supp4 q).card ≤
    (∑ π : {x : α // x ∈ U} → Fin M,
      if π u = a ∧ u.1 ∈ fourOmit U E_pairs supp2 Q_tri supp3 R_quad supp4 π then (1 : ℝ) else 0) /
      ((M : ℝ) ^ (U.card - 1)) := by
  classical
  let O_of := fourOmit U E_pairs supp2 Q_tri supp3 R_quad supp4 (M := M)
  let ι := {v : {x : α // x ∈ U} // v ≠ u}
  have hcard_ι : Fintype.card ι = U.card - 1 := by
    rw [Fintype.card_subtype, show Finset.univ.filter (fun v : {x : α // x ∈ U} ↦ v ≠ u) = Finset.univ.erase u by
      ext v; simp, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_coe]
  let ext_π (π' : ι → Fin M) : {x : α // x ∈ U} → Fin M :=
    fun v ↦ if hv : v = u then a else π' ⟨v, hv⟩
  have hfiber : (∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0) =
      ∑ π' : ι → Fin M, if u.1 ∈ O_of (ext_π π') then (1 : ℝ) else 0 := by
    let eqv : Fin M × (ι → Fin M) ≃ ({x : α // x ∈ U} → Fin M) :=
      { toFun := fun p v ↦ if hv : v = u then p.1 else p.2 ⟨v, hv⟩
        invFun := fun π ↦ (π u, fun v ↦ π v.1)
        left_inv := fun ⟨b, π'⟩ ↦ by
          ext
          · simp
          · rename_i v; simp [v.2]
        right_inv := fun π ↦ by
          funext v; by_cases hv : v = u <;> simp [hv] }
    rw [← Fintype.sum_equiv eqv (fun p ↦ if eqv p u = a ∧ u.1 ∈ O_of (eqv p) then (1 : ℝ) else 0)
      (fun π ↦ if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ b : Fin M,
        (∑ π' : ι → Fin M, if eqv (b, π') u = a ∧ u.1 ∈ O_of (eqv (b, π')) then (1 : ℝ) else 0) =
        if b = a then ∑ π' : ι → Fin M, if u.1 ∈ O_of (ext_π π') then (1 : ℝ) else 0 else 0 := by
      intro b
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun π' _ ↦ ?_
        have h1 : eqv (b, π') = ext_π π' := rfl
        have h2' : eqv (b, π') u = b := by simp [eqv]
        simp [h1, h2']
      · simp only [hba, ↓reduceIte]
        refine Finset.sum_eq_zero fun π' _ ↦ ?_
        have h2' : eqv (b, π') u = b := by simp [eqv]
        simp [h2', hba]
    simp_rw [hinner]
    simp
  rw [hfiber, ← hcard_ι]
  let E_u := E_pairs.filter fun e ↦ u.1 ∈ supp2 e
  let Q_u := Q_tri.filter fun q ↦ u.1 ∈ supp3 q
  let R_u := R_quad.filter fun q ↦ u.1 ∈ supp4 q
  let ind2 (e : β) (π' : ι → Fin M) : ℝ :=
    if ∃ w : ι, w.1.1 ∈ supp2 e ∧ a < π' w then 1 else 0
  let ind3 (q : γ) (π' : ι → Fin M) : ℝ :=
    if ∃ w : ι, w.1.1 ∈ supp3 q ∧ a < π' w then 1 else 0
  let ind4 (q : γ) (π' : ι → Fin M) : ℝ :=
    if ∃ w : ι, w.1.1 ∈ supp4 q ∧ a < π' w then 1 else 0
  let L : List ((ι → Fin M) → ℝ) := (E_u.toList.map ind2) ++ (Q_u.toList.map ind3) ++ (R_u.toList.map ind4)
  have hL_props : ∀ f ∈ L, (∀ π', 0 ≤ f π') ∧ (∀ π₁ π₂, (∀ i, π₁ i ≤ π₂ i) → f π₁ ≤ f π₂) := by
    intro f hfL
    simp only [L,List.mem_append] at hfL
    rcases hfL with (h2m | h3m) | h4m
    · rcases List.mem_map.mp h2m with ⟨e, _, rfl⟩
      refine ⟨fun π' ↦ by dsimp only [ind2]; split_ifs <;> norm_num, fun π₁ π₂ hle ↦ ?_⟩
      dsimp only [ind2]; split_ifs with h1 h2'
      · exact le_rfl
      · rcases h1 with ⟨w, hw, hlt⟩; exact (h2' ⟨w, hw, lt_of_lt_of_le hlt (hle w)⟩).elim
      · norm_num
      · exact le_rfl
    · rcases List.mem_map.mp h3m with ⟨q, _, rfl⟩
      refine ⟨fun π' ↦ by dsimp only [ind3]; split_ifs <;> norm_num, fun π₁ π₂ hle ↦ ?_⟩
      dsimp only [ind3]; split_ifs with h1 h2'
      · exact le_rfl
      · rcases h1 with ⟨w, hw, hlt⟩; exact (h2' ⟨w, hw, lt_of_lt_of_le hlt (hle w)⟩).elim
      · norm_num
      · exact le_rfl
    · rcases List.mem_map.mp h4m with ⟨q, _, rfl⟩
      refine ⟨fun π' ↦ by dsimp only [ind4]; split_ifs <;> norm_num, fun π₁ π₂ hle ↦ ?_⟩
      dsimp only [ind4]; split_ifs with h1 h2'
      · exact le_rfl
      · rcases h1 with ⟨w, hw, hlt⟩; exact (h2' ⟨w, hw, lt_of_lt_of_le hlt (hle w)⟩).elim
      · norm_num
      · exact le_rfl
  have hlist_le1 : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) → l.prod ≤ 1 := fun l ↦ by
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h
      rw [List.prod_cons]
      have hx := h x List.mem_cons_self
      have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
      have hnn : 0 ≤ xs.prod := List.prod_nonneg fun y hy ↦ (hxs y hy).1
      nlinarith [ih hxs]
  have hprod_le : ∀ π' : ι → Fin M,
      (L.map fun f ↦ f π').prod ≤ if u.1 ∈ O_of (ext_π π') then (1 : ℝ) else 0 := by
    intro π'
    by_cases hO : u.1 ∈ O_of (ext_π π')
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hO).elim]
      refine hlist_le1 _ fun v hv ↦ ?_
      rcases List.mem_map.mp hv with ⟨f, hfL, rfl⟩
      refine ⟨(hL_props f hfL).1 π', ?_⟩
      simp only [L,List.mem_append] at hfL
      rcases hfL with (h2m | h3m) | h4m
      · rcases List.mem_map.mp h2m with ⟨e, _, rfl⟩; dsimp only [ind2]; split_ifs <;> norm_num
      · rcases List.mem_map.mp h3m with ⟨q, _, rfl⟩; dsimp only [ind3]; split_ifs <;> norm_num
      · rcases List.mem_map.mp h4m with ⟨q, _, rfl⟩; dsimp only [ind4]; split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun hp ↦ (hO hp).elim]
      apply le_of_eq
      refine List.prod_eq_zero ?_
      have hnot : ¬ ((∀ e ∈ E_pairs, u.1 ∈ supp2 e → ∃ w, ∃ hw : w ∈ U, w ∈ supp2 e ∧
            ∀ hu : u.1 ∈ U, ext_π π' ⟨u.1, hu⟩ < ext_π π' ⟨w, hw⟩) ∧
          (∀ q ∈ Q_tri, u.1 ∈ supp3 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp3 q ∧
            ∀ hu : u.1 ∈ U, ext_π π' ⟨u.1, hu⟩ < ext_π π' ⟨w, hw⟩) ∧
          (∀ q ∈ R_quad, u.1 ∈ supp4 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp4 q ∧
            ∀ hu : u.1 ∈ U, ext_π π' ⟨u.1, hu⟩ < ext_π π' ⟨w, hw⟩)) := by
        intro h; exact hO (Finset.mem_filter.mpr ⟨u.2, h⟩)
      simp only [not_and_or] at hnot
      rcases hnot with hnot2 | hnot3 | hnot4
      · push Not at hnot2
        obtain ⟨e, heE, hue, hfail⟩ := hnot2
        have heEu : e ∈ E_u := Finset.mem_filter.mpr ⟨heE, hue⟩
        have hind0 : ind2 e π' = 0 := by
          dsimp only [ind2]
          rw [ite_eq_right_iff]; rintro ⟨w, hwe, hlt⟩
          obtain ⟨hu', hfail'⟩ := hfail w.1.1 w.1.2 hwe
          have h1 : ext_π π' ⟨u.1, hu'⟩ = a := by simp [ext_π]
          have h2' : ext_π π' w.1 = π' w := by simp [ext_π, w.2]
          rw [h1, h2'] at hfail'
          exact (not_lt_of_ge hfail' hlt).elim
        rw [← hind0]
        exact List.mem_map.mpr ⟨ind2 e, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heEu, rfl⟩)), rfl⟩
      · push Not at hnot3
        obtain ⟨q, hqQ, huq, hfail⟩ := hnot3
        have hqQu : q ∈ Q_u := Finset.mem_filter.mpr ⟨hqQ, huq⟩
        have hind0 : ind3 q π' = 0 := by
          dsimp only [ind3]
          rw [ite_eq_right_iff]; rintro ⟨w, hwq, hlt⟩
          obtain ⟨hu', hfail'⟩ := hfail w.1.1 w.1.2 hwq
          have h1 : ext_π π' ⟨u.1, hu'⟩ = a := by simp [ext_π]
          have h2' : ext_π π' w.1 = π' w := by simp [ext_π, w.2]
          rw [h1, h2'] at hfail'
          exact (not_lt_of_ge hfail' hlt).elim
        rw [← hind0]
        exact List.mem_map.mpr ⟨ind3 q, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQu, rfl⟩)), rfl⟩
      · push Not at hnot4
        obtain ⟨q, hqQ, huq, hfail⟩ := hnot4
        have hqQu : q ∈ R_u := Finset.mem_filter.mpr ⟨hqQ, huq⟩
        have hind0 : ind4 q π' = 0 := by
          dsimp only [ind4]
          rw [ite_eq_right_iff]; rintro ⟨w, hwq, hlt⟩
          obtain ⟨hu', hfail'⟩ := hfail w.1.1 w.1.2 hwq
          have h1 : ext_π π' ⟨u.1, hu'⟩ = a := by simp [ext_π]
          have h2' : ext_π π' w.1 = π' w := by simp [ext_π, w.2]
          rw [h1, h2'] at hfail'
          exact (not_lt_of_ge hfail' hlt).elim
        rw [← hind0]
        exact List.mem_map.mpr ⟨ind4 q, List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQu, rfl⟩), rfl⟩
  have havg2 : ∀ e ∈ E_u,
      (∑ π' : ι → Fin M, ind2 e π') / ((M : ℝ) ^ Fintype.card ι) = 1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
    intro e heEu
    have heE := (Finset.mem_filter.mp heEu).1
    have hue := (Finset.mem_filter.mp heEu).2
    have hcard_er : ((supp2 e).erase u.1).card = 1 := by
      rw [Finset.card_erase_of_mem hue, (h2 e heE).2]
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hw₀_er : w₀ ∈ (supp2 e).erase u.1 := hw₀_eq.symm ▸ Finset.mem_singleton_self w₀
    have hw₀_ne : w₀ ≠ u.1 := (Finset.mem_erase.mp hw₀_er).1
    have hw₀_e : w₀ ∈ supp2 e := (Finset.mem_erase.mp hw₀_er).2
    let w : ι := ⟨⟨w₀, (h2 e heE).1 hw₀_e⟩, fun h ↦ hw₀_ne (congrArg Subtype.val h)⟩
    have hind_eq : ∀ π' : ι → Fin M, ind2 e π' = if ∀ i ∈ ({w} : Finset ι), a < π' i then (1 : ℝ) else 0 := by
      intro π'
      dsimp only [ind2]
      have hiff : (∃ v : ι, v.1.1 ∈ supp2 e ∧ a < π' v) ↔ ∀ i ∈ ({w} : Finset ι), a < π' i := by
        constructor
        · rintro ⟨v, hve, hlt⟩ i hi
          rw [Finset.mem_singleton.mp hi]
          have hv_ne : v.1.1 ≠ u.1 := fun h ↦ v.2 (Subtype.ext h)
          have hvw : v.1.1 = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ Finset.mem_erase.mpr ⟨hv_ne, hve⟩)
          have : v = w := Subtype.ext (Subtype.ext hvw)
          rwa [← this]
        · intro h; exact ⟨w, hw₀_e, h w (Finset.mem_singleton_self w)⟩
      by_cases h : ∀ i ∈ ({w} : Finset ι), a < π' i
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mpr h)).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (h (hiff.mp hp)).elim, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
    simp_rw [hind_eq]
    rw [sum_fin_prod_filter {w} (fun _ x ↦ a < x), Finset.prod_singleton, Finset.card_singleton]
    have hcnt : (Finset.univ.filter fun x : Fin M ↦ a < x).card = M - (a.val + 1) := by
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin M ↦ a < x) (Finset.univ.filter fun x : Fin M ↦ ¬ a < x) :=
        Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
      have hun : (Finset.univ.filter fun x : Fin M ↦ a < x) ∪ (Finset.univ.filter fun x : Fin M ↦ ¬ a < x) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (a < x))
      have h1 : (Finset.univ.filter fun x : Fin M ↦ a < x).card + (Finset.univ.filter fun x : Fin M ↦ ¬ a < x).card =
          (Finset.univ : Finset (Fin M)).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have hle_cnt : (Finset.univ.filter fun x : Fin M ↦ ¬ a < x).card = a.val + 1 := by
        have heq : (Finset.univ.filter fun x : Fin M ↦ ¬ a < x).image Fin.val = Finset.range (a.val + 1) := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; have : x.val ≤ a.val := not_lt.mp hx; omega
          · intro hk; refine ⟨⟨k, by omega⟩, by simp [Fin.lt_def]; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
      rw [hle_cnt, Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [hcnt, Nat.cast_sub (Nat.succ_le_of_lt a.isLt)]
    have hι_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨w⟩
    have hpow : ((M : ℝ) ^ Fintype.card ι) = (M : ℝ) * (M : ℝ) ^ (Fintype.card ι - 1) := by
      conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
    have hMp_ne : (M : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, hMp_ne]
  have havg3 : ∀ q ∈ Q_u,
      (∑ π' : ι → Fin M, ind3 q π') / ((M : ℝ) ^ Fintype.card ι) =
        1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
    intro q hqQu
    have hqQ := (Finset.mem_filter.mp hqQu).1
    have huq := (Finset.mem_filter.mp hqQu).2
    have hcard_er : ((supp3 q).erase u.1).card = 2 := by
      rw [Finset.card_erase_of_mem huq, (h3 q hqQ).2]
    obtain ⟨w₁₀, w₂₀, hw12_ne, hw_eq⟩ := Finset.card_eq_two.mp hcard_er
    have hw₁_er : w₁₀ ∈ (supp3 q).erase u.1 := hw_eq.symm ▸ Finset.mem_insert_self w₁₀ {w₂₀}
    have hw₂_er : w₂₀ ∈ (supp3 q).erase u.1 := hw_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂₀)
    let w₁ : ι := ⟨⟨w₁₀, (h3 q hqQ).1 (Finset.mem_erase.mp hw₁_er).2⟩, fun h ↦ (Finset.mem_erase.mp hw₁_er).1 (congrArg Subtype.val h)⟩
    let w₂ : ι := ⟨⟨w₂₀, (h3 q hqQ).1 (Finset.mem_erase.mp hw₂_er).2⟩, fun h ↦ (Finset.mem_erase.mp hw₂_er).1 (congrArg Subtype.val h)⟩
    have hw12 : w₁ ≠ w₂ := fun h ↦ hw12_ne (congrArg (fun z : ι ↦ z.1.1) h)
    have hind_eq : ∀ π' : ι → Fin M,
        ind3 q π' = (1 : ℝ) - if ∀ i ∈ ({w₁, w₂} : Finset ι), π' i ≤ a then (1 : ℝ) else 0 := by
      intro π'
      dsimp only [ind3]
      have hiff : (¬ ∃ v : ι, v.1.1 ∈ supp3 q ∧ a < π' v) ↔ ∀ i ∈ ({w₁, w₂} : Finset ι), π' i ≤ a := by
        constructor
        · intro hno i hi
          by_contra hgt
          have hlt : a < π' i := not_le.mp hgt
          rw [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact hno ⟨w₁, (Finset.mem_erase.mp hw₁_er).2, hlt⟩
          · exact hno ⟨w₂, (Finset.mem_erase.mp hw₂_er).2, hlt⟩
        · rintro hle ⟨v, hvq, hlt⟩
          have hv_ne : v.1.1 ≠ u.1 := fun h ↦ v.2 (Subtype.ext h)
          have hv_in : v.1.1 ∈ ({w₁₀, w₂₀} : Finset α) := hw_eq ▸ Finset.mem_erase.mpr ⟨hv_ne, hvq⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with h1 | h2'
          · have : v = w₁ := Subtype.ext (Subtype.ext h1)
            exact not_lt_of_ge (hle w₁ (Finset.mem_insert_self _ _)) (this ▸ hlt)
          · have : v = w₂ := Subtype.ext (Subtype.ext h2')
            exact not_lt_of_ge (hle w₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) (this ▸ hlt)
      by_cases h : ∀ i ∈ ({w₁, w₂} : Finset ι), π' i ≤ a
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hiff.mpr h hp).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]; norm_num
      · have hex : ∃ v : ι, v.1.1 ∈ supp3 q ∧ a < π' v := by
          by_contra hno; exact h (hiff.mp hno)
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hex).elim, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]; norm_num
    simp_rw [hind_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Nat.cast_pow]
    rw [sum_fin_prod_filter {w₁, w₂} (fun _ x ↦ x ≤ a), Finset.prod_pair hw12, Finset.card_pair hw12]
    have hcnt : (Finset.univ.filter fun x : Fin M ↦ x ≤ a).card = a.val + 1 := by
      have heq : (Finset.univ.filter fun x : Fin M ↦ x ≤ a).image Fin.val = Finset.range (a.val + 1) := by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; have : x.val ≤ a.val := hx; omega
        · intro hk; refine ⟨⟨k, by omega⟩, by simp [Fin.le_def]; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    rw [hcnt]
    have hι_ge2 : 2 ≤ Fintype.card ι := by
      have hle := Finset.card_le_univ ({w₁, w₂} : Finset ι)
      rwa [Finset.card_pair hw12] at hle
    have hpow : ((M : ℝ) ^ Fintype.card ι) = (M : ℝ) ^ 2 * (M : ℝ) ^ (Fintype.card ι - 2) := by
      conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 2) + 2 by omega, pow_add, mul_comm]
    rw [Finset.card_univ, hpow]
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
    have hMp_ne : (M : ℝ) ^ (Fintype.card ι - 2) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, hMp_ne]
  have havg4 : ∀ q ∈ R_u,
      (∑ π' : ι → Fin M, ind4 q π') / ((M : ℝ) ^ Fintype.card ι) =
        1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3 := by
    intro q hqQu
    have hqQ := (Finset.mem_filter.mp hqQu).1
    have huq := (Finset.mem_filter.mp hqQu).2
    have hcard_er : ((supp4 q).erase u.1).card = 3 := by
      rw [Finset.card_erase_of_mem huq, (h4 q hqQ).2]
    let T := Finset.univ.filter fun v : ι ↦ v.1.1 ∈ supp4 q
    have hc : T.card = 3 := by
      have hi : Function.Injective (fun v : ι ↦ v.1.1) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext h)
      have he : T.image (fun v : ι ↦ v.1.1) = (supp4 q).erase u.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
          exact mem_erase.mpr ⟨fun h ↦ v.2 (Subtype.ext h),(mem_filter.mp hv).2⟩
        · intro hx
          obtain ⟨hn,hs⟩ := mem_erase.mp hx
          exact mem_image.mpr ⟨⟨⟨x,(h4 q hqQ).1 hs⟩,fun h ↦ hn (congrArg Subtype.val h)⟩,
            mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
      rw [← card_image_of_injective T hi,he,hcard_er]
    have hind_eq : ∀ π' : ι → Fin M,
        ind4 q π' = (1 : ℝ) - if ∀ i ∈ T, π' i ≤ a then (1 : ℝ) else 0 := by
      intro π'
      dsimp only [ind4]
      have hiff : (¬ ∃ v : ι, v.1.1 ∈ supp4 q ∧ a < π' v) ↔ ∀ i ∈ T, π' i ≤ a := by
        simp [T]
      by_cases h : ∀ i ∈ T, π' i ≤ a
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hiff.mpr h hp).elim, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]; norm_num
      · have hex : ∃ v : ι, v.1.1 ∈ supp4 q ∧ a < π' v := by
          by_contra hno; exact h (hiff.mp hno)
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn hex).elim, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]; norm_num
    simp_rw [hind_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Nat.cast_pow]
    rw [sum_fin_prod_filter T (fun _ x ↦ x ≤ a), Finset.prod_const, hc]
    have hcnt : (Finset.univ.filter fun x : Fin M ↦ x ≤ a).card = a.val + 1 := by
      have heq : (Finset.univ.filter fun x : Fin M ↦ x ≤ a).image Fin.val = Finset.range (a.val + 1) := by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; have : x.val ≤ a.val := hx; omega
        · intro hk; refine ⟨⟨k, by omega⟩, by simp [Fin.le_def]; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    rw [hcnt]
    have hι_ge3 : 3 ≤ Fintype.card ι := hc ▸ card_le_univ T
    have hpow : ((M : ℝ) ^ Fintype.card ι) = (M : ℝ) ^ 3 * (M : ℝ) ^ (Fintype.card ι - 3) := by
      conv_lhs => rw [show Fintype.card ι = (Fintype.card ι - 3) + 3 by omega, pow_add, mul_comm]
    rw [Finset.card_univ, hpow]
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM_pos)
    have hMp_ne : (M : ℝ) ^ (Fintype.card ι - 3) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, hMp_ne]
  have hlist := harris_fin_list hM_pos L hL_props
  have hL_prod_eq : (L.map fun f ↦ (∑ π' : ι → Fin M, f π') / ((M : ℝ) ^ Fintype.card ι)).prod =
      (1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ E_u.card *
        (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ^ Q_u.card *
        (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3) ^ R_u.card := by
    dsimp only [L]
    rw [List.map_append, List.prod_append, List.map_append, List.prod_append, List.map_map, List.map_map, List.map_map]
    have h2m : (E_u.toList.map ((fun f ↦ (∑ π' : ι → Fin M, f π') / ((M : ℝ) ^ Fintype.card ι)) ∘ ind2)) =
        List.replicate E_u.toList.length (1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact havg2 e (Finset.mem_toList.mp he)
    have h3m : (Q_u.toList.map ((fun f ↦ (∑ π' : ι → Fin M, f π') / ((M : ℝ) ^ Fintype.card ι)) ∘ ind3)) =
        List.replicate Q_u.toList.length (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact havg3 q (Finset.mem_toList.mp hq)
    have h4m : (R_u.toList.map ((fun f ↦ (∑ π' : ι → Fin M, f π') / ((M : ℝ) ^ Fintype.card ι)) ∘ ind4)) =
        List.replicate R_u.toList.length (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3) := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact havg4 q (Finset.mem_toList.mp hq)
    rw [h2m, h3m, h4m, List.prod_replicate, Finset.length_toList, List.prod_replicate, List.prod_replicate, Finset.length_toList, Finset.length_toList]
  rw [hL_prod_eq] at hlist
  refine hlist.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ ↦ hprod_le π') ?_)
  exact pow_nonneg (Nat.cast_nonneg M) _

private lemma sharpExp {w u : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) (hu : u ≤ 1/5) :
    Real.exp (-w / (1 - 8/15*u)) ≤ 1-w := by
  let d := 1-8/15*w
  have hd : 0 < d := by unfold d; linarith
  have he : 1 + w/d + (w/d)^2/2 + (w/d)^3/6 ≤ Real.exp (w/d) := by
    have := Real.sum_le_exp_of_nonneg (div_nonneg hw hd.le) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at this
    linarith
  have hm : 1 ≤ (1-w)*(1 + w/d + (w/d)^2/2 + (w/d)^3/6) := by
    have hx : 0 ≤ (8/15-1)*d^2 + d/2+w*(-d/2+1/6)-w^2/6 := by
      unfold d
      nlinarith
    field_simp
    unfold d at *
    linarith only [mul_nonneg (sq_nonneg w) hx]
  have h : 1 ≤ (1-w)*Real.exp (w/d) :=
    hm.trans (mul_le_mul_of_nonneg_left he (by linarith))
  rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left hw (by linarith) (by unfold d; linarith))) (by linarith))

private lemma jointCost {D L d l r u x y v : ℝ} (hr : 45 ≤ r) (hu : 0 ≤ u) (hu' : u ≤ 1/5)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ 8*x) (hv : 0 < v)
    (hd : D ≤ d*r*v) (hl : L + 3/2*D ≤ l*r^2*v + 3/2*(d*r*v)) :
    D/(v*r)*x/(1-8/15*u) + L/(v*r^2)*y/(1-u^2) ≤
      d*x/(1-8/15*u) + l*y/(1-u^2) := by
  have hr' : 0 < r := by linarith
  have h1 : 0 < 1-8/15*u := by linarith
  have h2 : 0 < 1-u^2 := by nlinarith
  have h3 : 3/2*y/(1-u^2) ≤ r*x/(1-8/15*u) := by
    have h4 : 3/2*y/(1-u^2) ≤ 45*x := by
      rw [div_le_iff₀ h2]
      nlinarith [mul_nonneg (show 0 ≤ 1/2-u^2 by nlinarith) hx]
    exact h4.trans ((mul_le_mul_of_nonneg_right hr hx).trans
      (le_div_self (by positivity) h1 (by linarith)))
  apply le_of_mul_le_mul_left _ (show 0 < v*r^2 by positivity)
  have he : v*r^2*(D/(v*r)*x/(1-8/15*u) + L/(v*r^2)*y/(1-u^2)) =
      D*(r*x/(1-8/15*u)) + L*(y/(1-u^2)) := by field_simp
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ y/(1-u^2) by positivity)
  rw [show 3/2*y/(1-u^2) = 3/2*(y/(1-u^2)) by ring] at h3
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h3),
    show v*r^2*(d*x/(1-8/15*u)+l*y/(1-u^2)) =
      d*r*v*(r*x/(1-8/15*u)) + l*r^2*v*(y/(1-u^2)) by ring]

private lemma priority_bin_lb {α : Type*} [DecidableEq α]
    (U : Finset α) (deg2 deg3 : α → ℕ)
    {r H d_num l_num i : ℕ} (hU_pos : 0 < U.card) (hH : 45 ≤ H) (hrH : H ≤ r) (hi : i < 256)
    (hd_sum : ((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ))
    (hl_sum : ((∑ u ∈ U, deg3 u : ℕ) : ℝ) + 3/2*((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) + 3/2*((d_num:ℝ)/D_SCALE*r*U.card)) :
    let M : ℕ := 32 * K_BINS * r
    ((U.card : ℝ) * (K_BINS : ℝ)) * ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) ≤
      ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range K_BINS,
        (1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
          (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 := by
  intro M
  let u_i : ℝ := ((i + 1 : ℕ) : ℝ) / (32 * (H : ℝ))
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K_BINS : ℝ) := by norm_num [K_BINS]
  have hu_lt1 : u_i < 1 := by
    dsimp only [u_i]; rw [div_lt_one (by linarith : (0 : ℝ) < 32 * (H : ℝ))]
    have : i + 1 < 32 * H := by omega
    exact_mod_cast this
  have hu5 : u_i ≤ 1/5 := by
    unfold u_i
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hi' : (i:ℝ) < 256 := by exact_mod_cast hi
    have hh : (45:ℝ) ≤ H := by exact_mod_cast hH
    push_cast; linarith
  have h1u_pos : 0 < 1 - 8/15*u_i := by linarith
  have hu_nn : 0 ≤ u_i := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h1u2_pos : 0 < 1 - u_i ^ 2 := by nlinarith
  have hM_eq : (M : ℝ) = 32 * (K_BINS : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
  let f_us (p : {x : α // x ∈ U} × ℕ) : ℝ :=
    let x_s : ℝ := ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ));
    -(((deg2 p.1.1 : ℝ) * (x_s / (r : ℝ)) / (1 - 8/15*u_i)) +
      ((deg3 p.1.1 : ℝ) * ((x_s / (r : ℝ)) ^ 2) / (1 - u_i ^ 2)))
  have hpt_exp : ∀ p ∈ (Finset.univ : Finset {x : α // x ∈ U}) ×ˢ Finset.range K_BINS,
      Real.exp (f_us p) ≤
        (1 - (((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 p.1.1 *
          (1 - ((((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 p.1.1 := by
    intro p hp
    have hs_lt : p.2 < K_BINS := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    let y_s : ℝ := ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (M : ℝ)
    have hy_nn : 0 ≤ y_s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hy_le_u : y_s ≤ u_i := by
      dsimp only [y_s, u_i]
      rw [hM_eq, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hK_pos) hr_pos) (by linarith)]
      have h1 : (i * K_BINS + p.2 + 1 : ℕ) ≤ (i + 1) * K_BINS := by nlinarith
      have h1R : ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (K_BINS : ℝ) := by
        exact_mod_cast h1
      have hHr : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrH
      nlinarith
    have h1y : Real.exp (-y_s / (1 - 8/15*u_i)) ≤ 1 - y_s := sharpExp hy_nn hy_le_u hu5
    have hy2_le : y_s ^ 2 ≤ u_i ^ 2 := by nlinarith
    have hu2_lt1 : u_i ^ 2 < 1 := by nlinarith
    have h1y2 : Real.exp (-(y_s ^ 2) / (1 - u_i ^ 2)) ≤ 1 - y_s ^ 2 :=
      exp_neg_div_le_one_sub (sq_nonneg y_s) hy2_le hu2_lt1
    have hy_eq : ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ) = y_s := by
      dsimp only [y_s]; rw [hM_eq, div_div]
    have hf_eq : Real.exp (f_us p) =
        (Real.exp (-y_s / (1 - 8/15*u_i))) ^ deg2 p.1.1 * (Real.exp (-(y_s ^ 2) / (1 - u_i ^ 2))) ^ deg3 p.1.1 := by
      dsimp only [f_us]
      rw [hy_eq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    rw [hf_eq]
    exact mul_le_mul
      (pow_le_pow_left₀ (Real.exp_nonneg _) h1y _)
      (pow_le_pow_left₀ (Real.exp_nonneg _) h1y2 _)
      (pow_nonneg (Real.exp_nonneg _) _)
      (pow_nonneg (by linarith) _)
  let S_prod := (Finset.univ : Finset {x : α // x ∈ U}) ×ˢ Finset.range K_BINS
  have hS_card : (S_prod.card : ℝ) = (U.card : ℝ) * (K_BINS : ℝ) := by
    dsimp only [S_prod]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Finset.card_range, Nat.cast_mul]
  have hS_pos : 0 < (S_prod.card : ℝ) := by rw [hS_card]; exact mul_pos (Nat.cast_pos.mpr hU_pos) hK_pos
  let w_unif : ({x : α // x ∈ U} × ℕ) → ℝ := fun _ ↦ 1 / (S_prod.card : ℝ)
  have hjensen := convexOn_exp.map_sum_le (t := S_prod) (w := w_unif) (p := f_us)
    (fun _ _ ↦ div_nonneg zero_le_one hS_pos.le)
    (by simp [w_unif, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, ne_of_gt hS_pos])
    (fun _ _ ↦ Set.mem_univ _)
  let xbar_i : ℝ := ((2 * i * K_BINS + K_BINS + 1 : ℕ) : ℝ) / (64 * (K_BINS : ℝ))
  let x2bar_i : ℝ :=
    ((6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1) : ℕ) : ℝ) /
      (6 * 1024 * ((K_BINS : ℝ) ^ 2))
  let X_i : ℝ :=
    ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - 8/15*u_i) +
      ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2)
  have hsum_lin : (∑ s ∈ Finset.range K_BINS, ((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) =
      (K_BINS : ℝ) * xbar_i := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have h2 := two_mul_sum_bin_lin i K_BINS
    have h2R : 2 * ((∑ s ∈ Finset.range K_BINS, (i * K_BINS + s + 1) : ℕ) : ℝ) =
        (K_BINS : ℝ) * ((2 * i * K_BINS + K_BINS + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    dsimp only [xbar_i]
    field_simp [ne_of_gt hK_pos]; linarith
  have hsum_sq : (∑ s ∈ Finset.range K_BINS, (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) ^ 2) =
      (K_BINS : ℝ) * x2bar_i := by
    have hrew : ∀ s ∈ Finset.range K_BINS,
        (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) ^ 2 =
        (((i * K_BINS + s + 1) ^ 2 : ℕ) : ℝ) / (1024 * (K_BINS : ℝ) ^ 2) := fun s _ ↦ by
      push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, ← Nat.cast_sum]
    have h6 := six_mul_sum_bin_sq i K_BINS
    have h6R : 6 * ((∑ s ∈ Finset.range K_BINS, (i * K_BINS + s + 1) ^ 2 : ℕ) : ℝ) =
        (K_BINS : ℝ) * ((6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1) : ℕ) : ℝ) := by
      exact_mod_cast h6
    dsimp only [x2bar_i]
    field_simp [ne_of_gt hK_pos]; linarith
  have havg_f : -X_i ≤ ∑ p ∈ S_prod, w_unif p * f_us p := by
    let D2 : ℝ := ((∑ u ∈ U, deg2 u : ℕ) : ℝ)
    let D3 : ℝ := ((∑ u ∈ U, deg3 u : ℕ) : ℝ)
    have hsum_f : ∑ p ∈ S_prod, f_us p =
        -(D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i) +
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) := by
      dsimp only [S_prod]
      rw [Finset.sum_product]
      have hinner : ∀ u : {x : α // x ∈ U},
          (∑ s ∈ Finset.range K_BINS, f_us (u, s)) =
          -((deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i) +
            (deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) := by
        intro u
        dsimp only [f_us]
        simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have h1 : (∑ s ∈ Finset.range K_BINS, (deg2 u.1 : ℝ) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) / (1 - 8/15*u_i)) =
            (deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i) := by
          rw [← hsum_lin]
          have hrew : ∀ s ∈ Finset.range K_BINS,
              (deg2 u.1 : ℝ) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) / (1 - 8/15*u_i) =
              ((deg2 u.1 : ℝ) / (r : ℝ) / (1 - 8/15*u_i)) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) :=
            fun s _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]; ring
        have h2 : (∑ s ∈ Finset.range K_BINS, (deg3 u.1 : ℝ) * ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) ^ 2) / (1 - u_i ^ 2)) =
            (deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2) := by
          rw [← hsum_sq]
          have hrew : ∀ s ∈ Finset.range K_BINS,
              (deg3 u.1 : ℝ) * ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) ^ 2) / (1 - u_i ^ 2) =
              ((deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) / (1 - u_i ^ 2)) * ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) ^ 2) :=
            fun s _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]; ring
        rw [h1, h2]
      simp_rw [hinner, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hsd2 : (∑ u : {x : α // x ∈ U}, (deg2 u.1 : ℝ)) = D2 := by
        dsimp only [D2]; rw [Nat.cast_sum]; exact Finset.sum_coe_sort U (fun u ↦ (deg2 u : ℝ))
      have hsd3 : (∑ u : {x : α // x ∈ U}, (deg3 u.1 : ℝ)) = D3 := by
        dsimp only [D3]; rw [Nat.cast_sum]; exact Finset.sum_coe_sort U (fun u ↦ (deg3 u : ℝ))
      have hA : (∑ u : {x : α // x ∈ U}, (deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i)) =
          D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i) := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hsd2]
      have hB : (∑ u : {x : α // x ∈ U}, (deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) =
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2) := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hsd3]
      rw [hA, hB]
    have hrew_w : ∑ p ∈ S_prod, w_unif p * f_us p = (∑ p ∈ S_prod, f_us p) / (S_prod.card : ℝ) := by
      dsimp only [w_unif]; rw [← Finset.mul_sum]; ring
    rw [hrew_w, hsum_f, hS_card]
    have hxbar_nn : 0 ≤ xbar_i := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hx2bar_nn : 0 ≤ x2bar_i := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hU_ne : (U.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hU_pos)
    have hK_ne : (K_BINS : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have heq_div : -(D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - 8/15*u_i) +
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) /
          ((U.card : ℝ) * (K_BINS : ℝ)) =
        -(D2 / ((U.card : ℝ) * (r : ℝ)) * xbar_i / (1 - 8/15*u_i) +
          D3 / ((U.card : ℝ) * (r : ℝ) ^ 2) * x2bar_i / (1 - u_i ^ 2)) := by
      field_simp [hU_ne, hK_ne, hr_ne, ne_of_gt h1u_pos, ne_of_gt h1u2_pos]
    rw [heq_div]
    dsimp only [X_i]
    have hh : x2bar_i ≤ 8*xbar_i := by
      rw [← mul_le_mul_iff_right₀ hK_pos, mul_left_comm (K_BINS:ℝ) 8, ← hsum_sq, ← hsum_lin, Finset.mul_sum]
      apply sum_le_sum
      intro s hs
      have hh : i*K_BINS+s+1 ≤ 256*K_BINS := by
        have := mem_range.mp hs
        unfold K_BINS at this ⊢; omega
      have h : ((i*K_BINS+s+1:ℕ):ℝ)/(32*K_BINS) ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (show i*K_BINS+s+1 ≤ 8*(32*K_BINS) by omega)
      rw [sq]; exact mul_le_mul_of_nonneg_right h (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hK_pos.le))
    have hr45 : (45:ℝ) ≤ r := by exact_mod_cast (hH.trans hrH)
    exact neg_le_neg (jointCost hr45 hu_nn hu5 hxbar_nn hx2bar_nn hh
      (Nat.cast_pos.mpr hU_pos) hd_sum hl_sum)
  have hbin_e := binVal_le_exp (d_num := d_num) (l_num := l_num) hH hi
  have hexp_le : Real.exp (-X_i) ≤ (∑ p ∈ S_prod, Real.exp (f_us p)) / (S_prod.card : ℝ) := by
    calc Real.exp (-X_i)
        ≤ Real.exp (∑ p ∈ S_prod, w_unif p * f_us p) := Real.exp_le_exp.mpr havg_f
      _ ≤ ∑ p ∈ S_prod, w_unif p * Real.exp (f_us p) := by simpa only [smul_eq_mul] using hjensen
      _ = (∑ p ∈ S_prod, Real.exp (f_us p)) / (S_prod.card : ℝ) := by
          dsimp only [w_unif]; rw [← Finset.mul_sum]; ring
  have hsum_le : ∑ p ∈ S_prod, Real.exp (f_us p) ≤
      ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range K_BINS,
        (1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
          (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 := by
    calc ∑ p ∈ S_prod, Real.exp (f_us p)
        ≤ ∑ p ∈ S_prod,
            (1 - (((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 p.1.1 *
              (1 - ((((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 p.1.1 :=
          Finset.sum_le_sum hpt_exp
      _ = _ := Finset.sum_product _ _ _
  have h1 := hbin_e.trans hexp_le
  rw [hS_card, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hU_pos) hK_pos)] at h1
  calc ((U.card : ℝ) * (K_BINS : ℝ)) * ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ))
      = ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) * ((U.card : ℝ) * (K_BINS : ℝ)) := by ring
    _ ≤ ∑ p ∈ S_prod, Real.exp (f_us p) := h1
    _ ≤ _ := hsum_le

private lemma sum_blocks_le_univ {M B K : ℕ} (hM_pos : 0 < M) (hBK : B * K ≤ M)
    (f : Fin M → ℝ) (hf : ∀ a : Fin M, 0 ≤ f a)
    (g : ℕ → ℕ → ℝ)
    (hg : ∀ i < B, ∀ s < K, ∀ hlt : i * K + s < M, g i s ≤ f ⟨i * K + s, hlt⟩) :
    ∑ i ∈ Finset.range B, ∑ s ∈ Finset.range K, g i s ≤ ∑ a : Fin M, f a := by
  let embed (p : ℕ × ℕ) : Fin M :=
    if h : p.1 * K + p.2 < M then ⟨p.1 * K + p.2, h⟩ else ⟨0, hM_pos⟩
  have hembed_inj : Set.InjOn embed (↑(Finset.range B ×ˢ Finset.range K)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    have hp₂' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have h1i : p₁.1 < B := Finset.mem_range.mp hp₁'.1
    have h1s : p₁.2 < K := Finset.mem_range.mp hp₁'.2
    have h2i : p₂.1 < B := Finset.mem_range.mp hp₂'.1
    have h2s : p₂.2 < K := Finset.mem_range.mp hp₂'.2
    have hlt1 : p₁.1 * K + p₁.2 < M := by nlinarith
    have hlt2 : p₂.1 * K + p₂.2 < M := by nlinarith
    dsimp only [embed] at heq
    simp only [hlt1, hlt2, ↓reduceDIte] at heq
    have hval : p₁.1 * K + p₁.2 = p₂.1 * K + p₂.2 := congrArg Fin.val heq
    have h1 : p₁.1 = p₂.1 := by nlinarith
    have h2 : p₁.2 = p₂.2 := by nlinarith
    exact Prod.ext h1 h2
  calc (∑ i ∈ Finset.range B, ∑ s ∈ Finset.range K, g i s)
      = ∑ p ∈ Finset.range B ×ˢ Finset.range K, g p.1 p.2 :=
        (Finset.sum_product (Finset.range B) (Finset.range K) (fun p ↦ g p.1 p.2)).symm
    _ ≤ ∑ p ∈ Finset.range B ×ˢ Finset.range K, f (embed p) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hi : p.1 < B := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hs : p.2 < K := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        have hlt : p.1 * K + p.2 < M := by nlinarith
        have hemb : embed p = ⟨p.1 * K + p.2, hlt⟩ := by
          dsimp only [embed]; simp only [hlt, ↓reduceDIte]
        rw [hemb]
        exact hg p.1 hi p.2 hs hlt
    _ = ∑ a ∈ (Finset.range B ×ˢ Finset.range K).image embed, f a :=
        (Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ hembed_inj hp₁ hp₂ heq)).symm
    _ ≤ ∑ a : Fin M, f a := Finset.sum_le_univ_sum_of_nonneg hf

private lemma omission {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (h2 : ∀ e ∈ E_pairs, supp2 e ⊆ U ∧ (supp2 e).card = 2)
    (h3 : ∀ q ∈ Q_tri, supp3 q ⊆ U ∧ (supp3 q).card = 3)
    {r t H W v_num d_num l_num : ℕ} (hw : 0 < W) (ht : 1 ≤ t) (hH : 45 ≤ H) (hrH : H ≤ r) (hv_pos : 1 ≤ v_num)
    (hU_card : ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) ≤ (U.card : ℝ))
    (hE_avg : 2 * (E_pairs.card : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ))
    (hQ_avg : 3 * (Q_tri.card : ℝ) + 3 * E_pairs.card ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) + 3/2*((d_num:ℝ)/D_SCALE*r*U.card))
    (hcert : cubicCertOk H W v_num d_num l_num = true) :
    ∃ O ⊆ U, t ≤ O.card ∧ (∀ e ∈ E_pairs, ¬ supp2 e ⊆ O) ∧ (∀ q ∈ Q_tri, ¬ supp3 q ⊆ O) := by
  classical
  have hU_pos : 0 < U.card := by
    have hpos : (0 : ℝ) < (U.card : ℝ) := by
      have hv : (0 : ℝ) < (v_num : ℝ) := Nat.cast_pos.mpr (by omega)
      have hHr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have htr : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (0 : ℝ) < ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) :=
        mul_pos (mul_pos (div_pos hv hHr) hrr) htr
      linarith
    exact Nat.cast_pos.mp hpos
  let M : ℕ := 32 * K_BINS * r
  have hM_pos : 0 < M := by dsimp only [M, K_BINS]; omega
  have hM_ge : 256 * K_BINS ≤ M := by dsimp only [M, K_BINS]; nlinarith
  let O_of := fourOmit U E_pairs supp2 Q_tri supp3 (∅ : Finset γ) supp3 (M := M)
  have hO_valid : ∀ π : {x : α // x ∈ U} → Fin M,
      O_of π ⊆ U ∧ (∀ e ∈ E_pairs, ¬ supp2 e ⊆ O_of π) ∧ (∀ q ∈ Q_tri, ¬ supp3 q ⊆ O_of π) := by
    intro π
    refine ⟨Finset.filter_subset _ U, ?_, ?_⟩
    · intro e he hsub
      have hne : (supp2 e).Nonempty := Finset.card_pos.mp (by rw [(h2 e he).2]; omega)
      obtain ⟨u, hu, hu_max⟩ := (supp2 e).exists_max_image
        (fun x ↦ if hx : x ∈ U then (π ⟨x, hx⟩).val else 0) hne
      have huU : u ∈ U := (h2 e he).1 hu
      obtain ⟨w, hwU, hw_e, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.1 e he hu
      have hle := hu_max w hw_e
      simp only [huU, hwU, ↓reduceDIte] at hle
      exact Nat.not_lt_of_ge hle (hlt huU)
    · intro q hq hsub
      have hne : (supp3 q).Nonempty := Finset.card_pos.mp (by rw [(h3 q hq).2]; omega)
      obtain ⟨u, hu, hu_max⟩ := (supp3 q).exists_max_image
        (fun x ↦ if hx : x ∈ U then (π ⟨x, hx⟩).val else 0) hne
      have huU : u ∈ U := (h3 q hq).1 hu
      obtain ⟨w, hwU, hw_q, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.2.1 q hq hu
      have hle := hu_max w hw_q
      simp only [huU, hwU, ↓reduceDIte] at hle
      exact Nat.not_lt_of_ge hle (hlt huU)
  let deg2 (u : α) : ℕ := (E_pairs.filter fun e ↦ u ∈ supp2 e).card
  let deg3 (u : α) : ℕ := (Q_tri.filter fun q ↦ u ∈ supp3 q).card
  have hsum_deg2 : ∑ u ∈ U, deg2 u = 2 * E_pairs.card := by
    have h1 : ∀ u ∈ U, deg2 u = ∑ e ∈ E_pairs, if u ∈ supp2 e then 1 else 0 := fun u _ ↦ by
      dsimp only [deg2]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2' : ∀ e ∈ E_pairs, (∑ u ∈ U, if u ∈ supp2 e then 1 else 0) = 2 := fun e he ↦ by
      rw [← Finset.card_filter]
      have heq : U.filter (fun u ↦ u ∈ supp2 e) = supp2 e := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h2 e he).1 h, h⟩⟩
      rw [heq, (h2 e he).2]
    rw [Finset.sum_congr rfl h2', Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_deg3 : ∑ u ∈ U, deg3 u = 3 * Q_tri.card := by
    have h1 : ∀ u ∈ U, deg3 u = ∑ q ∈ Q_tri, if u ∈ supp3 q then 1 else 0 := fun u _ ↦ by
      dsimp only [deg3]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h3' : ∀ q ∈ Q_tri, (∑ u ∈ U, if u ∈ supp3 q then 1 else 0) = 3 := fun q hq ↦ by
      rw [← Finset.card_filter]
      have heq : U.filter (fun u ↦ u ∈ supp3 q) = supp3 q := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h3 q hq).1 h, h⟩⟩
      rw [heq, (h3 q hq).2]
    rw [Finset.sum_congr rfl h3', Finset.sum_const, smul_eq_mul, mul_comm]
  have hd_sum : ((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ) := by
    rw [hsum_deg2, Nat.cast_mul]; simpa using hE_avg
  have hl_sum : ((∑ u ∈ U, deg3 u : ℕ) : ℝ) + 3/2*((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) + 3/2*((d_num:ℝ)/D_SCALE*r*U.card) := by
    rw [hsum_deg3,hsum_deg2]; push_cast; linarith only [hQ_avg]
  let N_tot : ℝ := (M : ℝ) ^ U.card
  have hcond_fkg := fun u a ↦ fourFKG U E_pairs supp2 Q_tri supp3 (∅ : Finset γ) supp3 h2 h3 (by simp) hM_pos u a
  have hbin_lb : ∀ i ∈ Finset.range 256,
      ((U.card : ℝ) * (K_BINS : ℝ)) * ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) ≤
        ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range K_BINS,
          (1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
            (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 :=
    fun i hi ↦ priority_bin_lb U deg2 deg3 hU_pos hH hrH (Finset.mem_range.mp hi) hd_sum hl_sum
  have hE_sum : (∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ)) =
      ∑ u : {x : α // x ∈ U}, ∑ a : Fin M,
        ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 := by
    have hcard : ∀ π : {x : α // x ∈ U} → Fin M,
        ((O_of π).card : ℝ) = ∑ u : {x : α // x ∈ U}, if u.1 ∈ O_of π then (1 : ℝ) else 0 := by
      intro π
      symm
      rw [Finset.sum_coe_sort U (fun u ↦ if u ∈ O_of π then (1 : ℝ) else 0)]
      have h1 : (∑ u ∈ U, if u ∈ O_of π then (1 : ℝ) else 0) = ((U.filter fun u ↦ u ∈ O_of π).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by by_cases h : u ∈ O_of π <;> simp [h]
      rw [h1]
      congr 2; ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hO_valid π).1 h, h⟩⟩
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_eq_single (π u)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

  have hsum_gt : (t : ℝ) * N_tot < ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) := by

    have hrestrict : ∀ u : {x : α // x ∈ U},
        (∑ i ∈ Finset.range 256, ∑ s ∈ Finset.range K_BINS,
          ((M : ℝ) ^ (U.card - 1)) *
            ((1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
              (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1)) ≤
        ∑ a : Fin M, ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 := by
      intro u
      let f_a (a : Fin M) : ℝ :=
        ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0
      have hfa_nn : ∀ a : Fin M, 0 ≤ f_a a := fun a ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      refine sum_blocks_le_univ hM_pos hM_ge f_a hfa_nn _ fun i _ s _ hlt ↦ ?_
      have hfkg := hcond_fkg u ⟨i * K_BINS + s, hlt⟩
      rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM_pos) _)] at hfkg
      simp only [filter_empty,card_empty,pow_zero,mul_one] at hfkg
      dsimp only [f_a]; linarith
    have hcert_nat : 32 * W * CERT_SCALE < v_num * ∑ i ∈ Finset.range 256, binVal H d_num l_num i := by
      have h1 := of_decide_eq_true hcert
      rw [sumBinsTree_eq] at h1
      have h28 : (2 : ℕ) ^ 8 = 256 := by decide
      rw [h28] at h1
      have hzero : (∑ i ∈ Finset.range 256, binVal H d_num l_num (0 + i)) =
          ∑ i ∈ Finset.range 256, binVal H d_num l_num i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.zero_add]
      rwa [hzero] at h1
    have hcert_R : (32 : ℝ) * (W : ℝ) * (CERT_SCALE : ℝ) <
        (v_num : ℝ) * ∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ) := by
      have h1 : ((32 * W * CERT_SCALE : ℕ) : ℝ) <
          ((v_num * ∑ i ∈ Finset.range 256, binVal H d_num l_num i : ℕ) : ℝ) := by exact_mod_cast hcert_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h1
      norm_num at h1 ⊢
      exact h1
    have hM_pow_eq : (M : ℝ) * (M : ℝ) ^ (U.card - 1) = N_tot := by
      dsimp only [N_tot]; conv_rhs => rw [show U.card = (U.card - 1) + 1 by omega, pow_succ']
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hH_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_pos : (0 : ℝ) < (K_BINS : ℝ) := by norm_num [K_BINS]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMp_pos : (0 : ℝ) < (M : ℝ) ^ (U.card - 1) := pow_pos (Nat.cast_pos.mpr hM_pos) _
    have hstep_sum :
        ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (K_BINS : ℝ)) *
          (∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ))) ≤
        ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) := by
      rw [hE_sum]
      calc ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (K_BINS : ℝ)) *
              (∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)))
          = ((M : ℝ) ^ (U.card - 1)) * ∑ i ∈ Finset.range 256,
              ((U.card : ℝ) * (K_BINS : ℝ)) * ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ ≤ ((M : ℝ) ^ (U.card - 1)) * ∑ i ∈ Finset.range 256, ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range K_BINS,
              (1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
                (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbin_lb) hMp_pos.le
        _ = ∑ u : {x : α // x ∈ U}, ∑ i ∈ Finset.range 256, ∑ s ∈ Finset.range K_BINS,
              ((M : ℝ) ^ (U.card - 1)) *
                ((1 - (((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
                  (1 - ((((i * K_BINS + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ u : {x : α // x ∈ U}, ∑ a : Fin M,
              ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun u _ ↦ hrestrict u
    have hstrict : (t : ℝ) * N_tot <
        ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (K_BINS : ℝ)) *
          (∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ))) := by
      have hU_mul : ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) ≤ (U.card : ℝ) * (K_BINS : ℝ) :=
        mul_le_mul_of_nonneg_right hU_card hK_pos.le
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) hS_pos.le
      have h1 : (t : ℝ) * N_tot <
          ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ)) *
            (∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ))) := by
        have hM_R : (M : ℝ) = 32 * (K_BINS : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
        have hN_rew : (t : ℝ) * N_tot =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) *
              (32 * (W : ℝ) * (CERT_SCALE : ℝ)) := by
          rw [← hM_pow_eq]
          have h1' : (t : ℝ) * ((M : ℝ) * (M : ℝ) ^ (U.card - 1)) =
              (t : ℝ) * ((32 * (K_BINS : ℝ) * (r : ℝ)) * (M : ℝ) ^ (U.card - 1)) := by
            congr 2
          rw [h1']
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        have hfac2 : ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ)) *
              ((∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ)) / (CERT_SCALE : ℝ)) =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) *
              ((v_num : ℝ) * ∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ)) := by
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        rw [hN_rew, ← Finset.sum_div, hfac2]
        have hcoef_pos : 0 < ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) :=
          div_pos (mul_pos (mul_pos (mul_pos hMp_pos hr_pos) ht_pos) hK_pos) (mul_pos hH_pos hS_pos)
        exact mul_lt_mul_of_pos_left hcert_R hcoef_pos
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU_mul hMp_pos.le) hsum_nn)
    exact lt_of_lt_of_le hstrict hstep_sum

  have hex_π : ∃ π : {x : α // x ∈ U} → Fin M, t ≤ (O_of π).card := by
    by_contra hall
    push Not at hall
    have hle_sum : ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) ≤ (t : ℝ) * N_tot := by
      calc ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ)
          ≤ ∑ _π : {x : α // x ∈ U} → Fin M, (t : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ by exact_mod_cast Nat.le_of_lt (hall π)
        _ = (t : ℝ) * N_tot := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
              Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              Nat.cast_pow, mul_comm]
    linarith
  obtain ⟨π, hπ_card⟩ := hex_π
  exact ⟨O_of π, (hO_valid π).1, hπ_card, (hO_valid π).2.1, (hO_valid π).2.2⟩

/- Conversion of cubic degree and reserve bounds to a decomposition. -/

private noncomputable def leftPairs {n : ℕ} (r : ℕ) (P Q U Z : Finset (Finset (Fin n))) :=
  (inducedTwoBridges r P Q U).filter fun S ↦ Disjoint Z (S.powersetCard r)

private def Goal (r n : ℕ) : Prop :=
  ∀ G : Finset (Finset (Fin n)), G.IsUniform r →
    ∃ D : Finset (Finset (Fin n)), G.IsCompleteHypergraphDecomposition r D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

private lemma master {r n H W v d l : ℕ} (hH : 45 ≤ H) (hrH : H ≤ r)
    (hw : 0 < W) (hv : 1 ≤ v) (hc : cubicCertOk H W v d l = true)
    (reduce : ∀ G P U₀ : Finset (Finset (Fin n)),
      let Q := cliquesOf n r G
      P ⊆ Q → IsFaceDisjoint r P →
      (∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card) →
      0 < P.card → U₀ ⊆ P.biUnion (fun C ↦ C.powersetCard r) →
      (r-3)*P.card ≤ U₀.card →
      ∃ U ⊆ U₀, ∃ Z ⊆ G,
        (v:ℝ) / W * r * ((P.card:ℝ) + Z.card) ≤ U.card ∧
        2 * ((leftPairs r P Q U Z).card:ℝ) ≤ (d:ℝ) / 1000000000 * r * U.card ∧
        3 * (n:ℝ) * P.card ≤ (l:ℝ) / 1000000000 * r^2 * U.card +
          3/2*((d:ℝ)/1000000000*r*U.card)) :
    Goal r n := by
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

  obtain ⟨U,hU_sub_U₀,Z,hZ,hV,hD,hL⟩ :=
    reduce G P U₀ hP_sub hP_disj hP_max hP_pos hU₀_sub hU₀_card
  let E_final := leftPairs r P Q U Z
  have hU_sub_base : U ⊆ P.biUnion fun C ↦ C.powersetCard r := hU_sub_U₀.trans hU₀_sub
  have hQ_gs : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
  let baseFaces := P.biUnion fun C ↦ C.powersetCard r
  let supp2 (B : Finset (Fin n)) : Finset (Finset (Fin n)) := U ∩ B.powersetCard r
  have h2_spec : ∀ B ∈ E_final, supp2 B ⊆ U ∧ (supp2 B).card = 2 := fun B hB ↦
    ⟨Finset.inter_subset_left, inducedTwoBridges_inter_card P Q U hQ_card hP_sub hP_disj hU_sub_base (mem_filter.mp hB).1⟩
  let Q_tri := Q.filter fun S ↦ 3 ≤ (U ∩ S.powersetCard r).card
  have htri_ex : ∀ S ∈ Q_tri, ∃ T ⊆ U ∩ S.powersetCard r, T.card = 3 := fun S hS ↦
    Finset.exists_subset_card_eq (Finset.mem_filter.mp hS).2
  let supp3 (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    if h : S ∈ Q_tri then Classical.choose (htri_ex S h) else ∅
  have h3_spec : ∀ S ∈ Q_tri, supp3 S ⊆ U ∧ (supp3 S).card = 3 := fun S hS ↦ by
    simp only [supp3, hS, ↓reduceDIte]
    have hs := Classical.choose_spec (htri_ex S hS)
    exact ⟨hs.1.trans Finset.inter_subset_left, hs.2⟩
  have h3_sub_S : ∀ S ∈ Q_tri, supp3 S ⊆ S.powersetCard r := fun S hS ↦ by
    simp only [supp3, hS, ↓reduceDIte]
    exact (Classical.choose_spec (htri_ex S hS)).1.trans Finset.inter_subset_right

  have hL' : 3 * (Q_tri.card:ℝ) + 3*E_final.card ≤
      (l:ℝ) / D_SCALE * r^2 * U.card + 3/2*((d:ℝ)/D_SCALE*r*U.card) := by
    have hdis : Disjoint Q_tri E_final := by
      refine disjoint_left.mpr fun B hb he ↦ ?_
      have h := (mem_filter.mp hb).2
      have hh := (h2_spec B he).2
      unfold supp2 at hh
      omega
    have h : Q_tri.card + E_final.card ≤ n*P.card := by
      rw [← card_union_of_disjoint hdis]
      exact (card_le_card (union_subset (filter_subset _ Q)
        (show E_final ⊆ Q from fun _ h ↦
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1))).trans hQ_gs
    have hh : (Q_tri.card:ℝ) + E_final.card ≤ (n:ℝ)*P.card := by exact_mod_cast h
    exact (by linarith only [hh] : 3 * (Q_tri.card:ℝ) + 3*E_final.card ≤ 3 * (n:ℝ) * P.card).trans hL
  obtain ⟨O,hO_sub_U,hO_card,hO_no2,hO_no3⟩ :=
    omission U E_final supp2 Q_tri supp3 h2_spec h3_spec hw
      (show 1 ≤ P.card + Z.card by omega) hH hrH hv (by push_cast; exact hV) hD hL' hc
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
    by_cases hz : Disjoint Z (S.powersetCard r)
    swap
    · obtain ⟨f,hf,hs⟩ := not_disjoint_iff.mp hz
      exact ⟨f,mem_union_right _ hf,hs⟩
    suffices ∃ f ∈ F, f ∈ S.powersetCard r by
      obtain ⟨f,hf,hs⟩ := this
      exact ⟨f,mem_union_left _ hf,hs⟩
    by_cases hout : ∃ e ∈ baseFaces \ U, e ∈ S.powersetCard r
    · obtain ⟨e, heDiff, heS⟩ := hout
      obtain ⟨heBase, heNotU⟩ := Finset.mem_sdiff.mp heDiff
      exact ⟨e, Finset.mem_sdiff.mpr ⟨heBase, fun heO ↦ heNotU (hO_sub_U heO)⟩, heS⟩
    · push Not at hout
      have hS_base_sub_U : baseFaces ∩ S.powersetCard r ⊆ U := fun e he ↦ by
        by_contra heNotU
        exact hout e (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp he).1, heNotU⟩) (Finset.mem_inter.mp he).2
      have hS_inter_eq : U ∩ S.powersetCard r = baseFaces ∩ S.powersetCard r := by
        ext e; simp only [Finset.mem_inter]
        exact ⟨fun ⟨heU, heS⟩ ↦ ⟨hU_sub_base heU, heS⟩, fun ⟨heB, heS⟩ ↦ ⟨hS_base_sub_U (Finset.mem_inter.mpr ⟨heB, heS⟩), heS⟩⟩
      by_cases hSP : S ∈ P
      · have hS_sub_U : S.powersetCard r ⊆ U := fun e he ↦
          hS_base_sub_U (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he⟩, he⟩)
        have hS_tri : S ∈ Q_tri := by
          refine Finset.mem_filter.mpr ⟨hSQ, ?_⟩
          rw [Finset.inter_eq_right.mpr hS_sub_U, Finset.card_powersetCard, hQ_card S hSQ]
          simp only [Nat.choose_succ_self_right]; omega
        have hnot_sub := hO_no3 S hS_tri
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨e, he3, heNotO⟩ := hnot_sub
        exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base ((h3_spec S hS_tri).1 he3), heNotO⟩, h3_sub_S S hS_tri he3⟩
      · let S_nbr := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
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
          exact (hout e (Finset.mem_sdiff.mpr ⟨heBase, fun heU ↦ heNotU₀ (hU_sub_U₀ heU)⟩) heS).elim
        · by_cases h2 : S_nbr.card = 2
          · have hS_E : S ∈ E_final := mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩, h2⟩, hS_base_sub_U⟩, hz⟩
            have hnot_sub := hO_no2 S hS_E
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨e, he2, heNotO⟩ := hnot_sub
            exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base (Finset.mem_inter.mp he2).1, heNotO⟩,
              (Finset.mem_inter.mp he2).2⟩
          · have hge3_nbr : 3 ≤ S_nbr.card := by omega
            have hge3_faces : 3 ≤ (U ∩ S.powersetCard r).card := by
              rw [hS_inter_eq]
              have himg_sub : S_nbr.image (fun C ↦ S ∩ C) ⊆ baseFaces ∩ S.powersetCard r := by
                intro e he
                rcases Finset.mem_image.mp he with ⟨C, hC, rfl⟩
                have hCP := (Finset.mem_filter.mp hC).1
                have hnd := (Finset.mem_filter.mp hC).2
                have hSC : S ≠ C := fun h ↦ hSP (h ▸ hCP)
                have hinter := inter_mem_powersetCard_of_share (hQ_card S hSQ) (hQ_card C (hP_sub hCP)) hSC hnd
                exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCP, hinter.2⟩, hinter.1⟩
              have himg_inj : Set.InjOn (fun C ↦ S ∩ C) S_nbr := fun C₁ hC₁ C₂ hC₂ heq ↦ by
                dsimp only at heq
                by_contra hne
                have hC₁P := (Finset.mem_filter.mp hC₁).1
                have hC₂P := (Finset.mem_filter.mp hC₂).1
                have h1' := inter_mem_powersetCard_of_share (hQ_card S hSQ) (hQ_card C₁ (hP_sub hC₁P))
                  (fun h ↦ hSP (h ▸ hC₁P)) (Finset.mem_filter.mp hC₁).2
                have h2' := inter_mem_powersetCard_of_share (hQ_card S hSQ) (hQ_card C₂ (hP_sub hC₂P))
                  (fun h ↦ hSP (h ▸ hC₂P)) (Finset.mem_filter.mp hC₂).2
                exact Finset.disjoint_left.mp (hP_disj hC₁P hC₂P hne) h1'.2 (heq ▸ h2'.2)
              calc 3 ≤ S_nbr.card := hge3_nbr
                _ = (S_nbr.image fun C ↦ S ∩ C).card := (Finset.card_image_of_injOn himg_inj).symm
                _ ≤ (baseFaces ∩ S.powersetCard r).card := Finset.card_le_card himg_sub
            have hS_tri : S ∈ Q_tri := Finset.mem_filter.mpr ⟨hSQ, hge3_faces⟩
            have hnot_sub := hO_no3 S hS_tri
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨e, he3, heNotO⟩ := hnot_sub
            exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base ((h3_spec S hS_tri).1 he3), heNotO⟩, h3_sub_S S hS_tri he3⟩
  exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj _ (union_subset hF_sub hZ) hF_hit hF_card

/- Finite intervals with the extension bound n minus r. -/

private lemma scaled {r t e u n b v c d l : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hv : v*r*t ≤ u)
    (he : e ≤ b*r^2*t) (hn : n ≤ c*r^3)
    (hb : 2*b ≤ d*v) (hc : 3*c ≤ (l+3/2*d/r)*v) :
    2*e ≤ d*r*u ∧ 3*n*t ≤ l*r^2*u+3/2*(d*r*u) := by
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right hb (show 0 ≤ r^2*t by positivity),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ d*r by positivity)]
  · have eq : (l+3/2*d/r)*v*r^3*t = l*v*r^3*t+3/2*d*v*r^2*t := by field_simp
    linarith only [eq,mul_le_mul_of_nonneg_left hv (show 0 ≤ d*r by positivity),
      mul_le_mul_of_nonneg_right hn ht.le,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ r^3*t by positivity),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ l*r^2 by positivity)]

private lemma smallRoot {r n H T a c : ℝ} (h : 0 < H) (hr : H ≤ r) (ht : r ≤ T)
    (hnr : r ≤ n) (hr1 : 1 ≤ r) (hn : n ≤ c*r^3) (ha : 0 ≤ a) (hs : 8*(c*T^2-1)*(T-1) ≤ a^2*T^3) :
    2*Real.sqrt (2*(r-1)*(n-r)) + 2*r ≤ (a+2/H)*r^2 := by
  have hp := h.trans_le hr
  have hT := hp.trans_le ht
  have hh : 8*(r-1)*(n-r) ≤ a^2*r^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos hT 3)
    have h1 : (n-r)*T^2 ≤ (c*T^2-1)*r^3 := by
      linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg T),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht 2) hp.le]
    have h2 : (r-1)*T ≤ (T-1)*r := by linarith
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ (T-1)*r by
        exact mul_nonneg (by linarith) hp.le),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hnr) (sq_nonneg T))]
  have hb : 2 * Real.sqrt (2*(r-1)*(n-r)) ≤ a*r^2 := by
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2), Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith only [hh]⟩
  have h2 : 2*r ≤ 2/H*r^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h]
    nlinarith
  linarith

private lemma decayBound {x y A a b s f : ℝ} (ha : A ≤ a) (hx : x ≤ b)
    (hp : 0 ≤ s) (hs : s ≤ 1) (hf : f ≤ s)
    (he : max 0 (y-A) ≤ f * max 0 (x-A)) :
    y ≤ max a ((1-s)*a+s*b) := by
  have h := (le_max_right _ _).trans (he.trans
    (mul_le_mul_of_nonneg_right hf (le_max_left _ _)))
  rcases le_total x A with h1|h1
  · rw [max_eq_left (sub_nonpos.mpr h1)] at h
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonneg.mpr h1)] at h
    exact le_max_of_le_right (by nlinarith)

private lemma window (H T j V a d l : ℕ) (c : ℝ)
    (hH : 45 ≤ H) (hV : V + j + 3 = H) (hv : 1 ≤ V)
    (hc : 0 ≤ c)
    (hs : 8*(c*T^2-1)*(T-1) ≤ ((a:ℝ)/10^9)^2*T^3)
    (hd : let A := (a:ℝ)/10^9+2/H
          let p := (607/1000:ℝ)^j
          2 * max A ((1-p)*A+p*(c*T)) ≤ d/1000000000*((V:ℝ)/H))
    (hl : 3*c ≤ (l/1000000000+3/2*(d/1000000000)/T)*((V:ℝ)/H))
    (cert : cubicCertOk H H V d l = true)
    {r n : ℕ} (hr : H ≤ r) (ht : r ≤ T) (hn : (n:ℝ) ≤ c*r^3) :
    Goal r n := by
  apply master hH hr (by omega) hv cert
  intro G P U₀ Q hP hdis hmax hp hu hsize
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ hb ↦ (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have hnr : r+1 ≤ n := by
    obtain ⟨B,hB⟩ := card_pos.mp hp
    rw [← hQ B (hP hB)]
    simpa using card_le_univ B
  have hm := (Nat.mul_le_mul_right P.card (show j ≤ r-3 by omega)).trans hsize
  obtain ⟨U,hu',hcard,he⟩ := peel_steps (by omega) (by omega) P Q hQ hP hdis hmax hp
    (j*P.card) U₀ hu hm
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hr' : (H:ℝ) ≤ r := by exact_mod_cast hr
  have hrp := hH'.trans_le hr'
  have ht' : (r:ℝ) ≤ T := by exact_mod_cast ht
  have hpp : (0:ℝ) < P.card := by exact_mod_cast hp
  have hu'': (V:ℝ)/H*r*P.card ≤ U.card := by
    have h1 : (V:ℝ)/H*r ≤ ((r-3-j : ℕ):ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hH',Nat.cast_sub (by omega : j ≤ r-3),
        Nat.cast_sub (by omega : 3 ≤ r)]
      push_cast
      have hh : (V:ℝ)+j+3=H := by exact_mod_cast hV
      nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg j)]
    apply (mul_le_mul_of_nonneg_right h1 hpp.le).trans
    exact_mod_cast (show (r-3-j)*P.card ≤ U.card by rw [hcard,Nat.sub_mul]; omega)
  refine ⟨U,hu',∅,empty_subset _,by simpa using hu'',?_⟩
  let A := (a:ℝ)/10^9+2/H
  let p := (607/1000:ℝ)^j
  refine scaled hrp hpp (by positivity) (by positivity) hu'' ?_ hn hd (hl.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) hrp ht')) (by positivity)))
  have h0 : (inducedTwoBridges r P Q U₀).card ≤ n * P.card :=
    (card_le_card ((filter_subset _ _).trans
      ((filter_subset _ _).trans Finset.sdiff_subset))).trans (graham_sloane_card_le Q P hQ hmax)
  have hx : ((inducedTwoBridges r P Q U₀).card:ℝ) ≤ c*T*r^2*P.card := by
    have h1 : (n:ℝ) ≤ c*T*r^2 := by
      linarith only [hn,mul_le_mul_of_nonneg_left ht' (show 0 ≤ c*r^2 by positivity)]
    exact le_trans (by exact_mod_cast h0) (mul_le_mul_of_nonneg_right h1 hpp.le)
  have ha := smallRoot hH' hr' ht' (by exact_mod_cast (show r ≤ n by omega)) (by exact_mod_cast (show 1 ≤ r by omega)) hn (by positivity) hs
  rw [← Nat.cast_sub (by omega : r ≤ n),← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ r)] at ha
  have h1 : (2*Real.sqrt (2*((r-1:ℕ):ℝ)*((n-r:ℕ):ℝ))+2*r)*P.card ≤ A*r^2*P.card :=
    mul_le_mul_of_nonneg_right ha hpp.le
  have h2 := decayBound h1 hx (show 0 ≤ p by unfold p; positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (one_sub_inv_two_t_pow_le hp j) he
  simp only [leftPairs, disjoint_empty_left, filter_true]
  rw [max_mul_of_nonneg _ _ (sq_nonneg _),max_mul_of_nonneg _ _ hpp.le]
  convert h2 using 2; ring

private lemma low45 {r n : ℕ} (h : 45 ≤ r) (ht : r ≤ 45) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 45 45 3 39 279488933 823751084 8818555 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low46 {r n : ℕ} (h : 46 ≤ r) (ht : r ≤ 46) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 46 46 3 40 279855076 825324634 9243242 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low47 {r n : ℕ} (h : 47 ≤ r) (ht : r ≤ 47) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 47 47 3 41 280199352 827038903 9646119 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low48 {r n : ℕ} (h : 48 ≤ r) (ht : r ≤ 48) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 48 48 3 42 280523528 828884550 10028788 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low49 {r n : ℕ} (h : 49 ≤ r) (ht : r ≤ 49) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 49 49 3 43 280829191 830853040 10392702 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low50 {r n : ℕ} (h : 50 ≤ r) (ht : r ≤ 50) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 50 50 3 44 281117770 832936559 10739178 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low51 {r n : ℕ} (h : 51 ≤ r) (ht : r ≤ 51) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 51 51 4 44 281390561 810530500 12602687 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low52 {r n : ℕ} (h : 52 ≤ r) (ht : r ≤ 53) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 52 53 4 45 281893351 814132316 13289188 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low54 {r n : ℕ} (h : 54 ≤ r) (ht : r ≤ 56) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 54 56 4 47 282555112 817761575 14218227 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low57 {r n : ℕ} (h : 57 ≤ r) (ht : r ≤ 57) (hn : (n:ℝ) ≤ 1048/100000*r^3) :
    Goal r n :=
  window 57 57 4 50 282754356 811196499 14494325 (1048/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low58 {r n : ℕ} (h : 58 ≤ r) (ht : r ≤ 60) (hn : (n:ℝ) ≤ 1071/100000*r^3) :
    Goal r n :=
  window 58 60 5 50 286473063 806107882 17118104 (1071/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low61 {r n : ℕ} (h : 61 ≤ r) (ht : r ≤ 66) (hn : (n:ℝ) ≤ 1071/100000*r^3) :
    Goal r n :=
  window 61 66 5 53 287355352 810284807 18564249 (1071/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low67 {r n : ℕ} (h : 67 ≤ r) (ht : r ≤ 82) (hn : (n:ℝ) ≤ 1071/100000*r^3) :
    Goal r n :=
  window 67 82 6 58 288894209 801063908 22462083 (1071/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low83 {r n : ℕ} (h : 83 ≤ r) (ht : r ≤ 83) (hn : (n:ℝ) ≤ 1235/100000*r^3) :
    Goal r n :=
  window 83 83 7 73 310583900 808717506 27509967 (1235/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low84 {r n : ℕ} (h : 84 ≤ r) (ht : r ≤ 86) (hn : (n:ℝ) ≤ 1235/100000*r^3) :
    Goal r n :=
  window 84 86 7 74 310776568 809747252 27933260 (1235/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low87 {r n : ℕ} (h : 87 ≤ r) (ht : r ≤ 94) (hn : (n:ℝ) ≤ 1235/100000*r^3) :
    Goal r n :=
  window 87 94 7 77 311212438 811926099 28905422 (1235/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low95 {r n : ℕ} (h : 95 ≤ r) (ht : r ≤ 127) (hn : (n:ℝ) ≤ 1235/100000*r^3) :
    Goal r n :=
  window 95 127 8 84 312297859 805492665 32388094 (1235/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low128 {r n : ℕ} (h : 128 ≤ r) (ht : r ≤ 136) (hn : (n:ℝ) ≤ 1235/100000*r^3) :
    Goal r n :=
  window 128 136 9 116 312480695 757460581 32528415 (1235/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low137 {r n : ℕ} (h : 137 ≤ r) (ht : r ≤ 142) (hn : (n:ℝ) ≤ 1482/100000*r^3) :
    Goal r n :=
  window 137 142 10 124 342536303 815369894 40508068 (1482/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low143 {r n : ℕ} (h : 143 ≤ r) (ht : r ≤ 149) (hn : (n:ℝ) ≤ 1482/100000*r^3) :
    Goal r n :=
  window 143 149 10 130 342646130 812250232 40728986 (1482/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low150 {r n : ℕ} (h : 150 ≤ r) (ht : r ≤ 186) (hn : (n:ℝ) ≤ 1500/100000*r^3) :
    Goal r n :=
  window 150 186 11 136 345144669 812867623 43076970 (1500/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma low187 {r n : ℕ} (h : 187 ≤ r) (ht : r ≤ 199) (hn : (n:ℝ) ≤ 1500/100000*r^3) :
    Goal r n :=
  window 187 199 11 173 345247717 792921227 42664827 (1500/100000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num [max_def]) (by norm_num) rfl h ht hn

private lemma from150 {r n : ℕ} (hr : 150 ≤ r) (hn : 100000 * n ≤ 1500 * r ^ 3) : Goal r n := by
  have hn' : (n:ℝ) ≤ 1500/100000*r^3 := by
    have hh : (100000:ℝ)*n ≤ 1500*r^3 := by exact_mod_cast hn
    linarith
  by_cases hu : r ≤ 186
  · exact low150 (by omega) hu hn'
  by_cases hu : r ≤ 199
  · exact low187 (by omega) hu hn'
  exact erdos_719_cubic_0154_ge_200 r (by omega) n (by omega)

private lemma from137 {r n : ℕ} (hr : 137 ≤ r) (hn : 100000 * n ≤ 1482 * r ^ 3) : Goal r n := by
  have hn' : (n:ℝ) ≤ 1482/100000*r^3 := by
    have hh : (100000:ℝ)*n ≤ 1482*r^3 := by exact_mod_cast hn
    linarith
  by_cases hu : r ≤ 142
  · exact low137 (by omega) hu hn'
  by_cases hu : r ≤ 149
  · exact low143 (by omega) hu hn'
  exact from150 (by omega) (by omega)

private lemma from83 {r n : ℕ} (hr : 83 ≤ r) (hn : 100000 * n ≤ 1235 * r ^ 3) : Goal r n := by
  have hn' : (n:ℝ) ≤ 1235/100000*r^3 := by
    have hh : (100000:ℝ)*n ≤ 1235*r^3 := by exact_mod_cast hn
    linarith
  by_cases hu : r ≤ 83
  · exact low83 (by omega) hu hn'
  by_cases hu : r ≤ 86
  · exact low84 (by omega) hu hn'
  by_cases hu : r ≤ 94
  · exact low87 (by omega) hu hn'
  by_cases hu : r ≤ 127
  · exact low95 (by omega) hu hn'
  by_cases hu : r ≤ 136
  · exact low128 (by omega) hu hn'
  exact from137 (by omega) (by omega)

private lemma from58 {r n : ℕ} (hr : 58 ≤ r) (hn : 100000 * n ≤ 1071 * r ^ 3) : Goal r n := by
  have hn' : (n:ℝ) ≤ 1071/100000*r^3 := by
    have hh : (100000:ℝ)*n ≤ 1071*r^3 := by exact_mod_cast hn
    linarith
  by_cases hu : r ≤ 60
  · exact low58 (by omega) hu hn'
  by_cases hu : r ≤ 66
  · exact low61 (by omega) hu hn'
  by_cases hu : r ≤ 82
  · exact low67 (by omega) hu hn'
  exact from83 (by omega) (by omega)

private lemma from45 {r n : ℕ} (hr : 45 ≤ r) (hn : 100000 * n ≤ 1048 * r ^ 3) : Goal r n := by
  have hn' : (n:ℝ) ≤ 1048/100000*r^3 := by
    have hh : (100000:ℝ)*n ≤ 1048*r^3 := by exact_mod_cast hn
    linarith
  by_cases hu : r ≤ 45
  · exact low45 (by omega) hu hn'
  by_cases hu : r ≤ 46
  · exact low46 (by omega) hu hn'
  by_cases hu : r ≤ 47
  · exact low47 (by omega) hu hn'
  by_cases hu : r ≤ 48
  · exact low48 (by omega) hu hn'
  by_cases hu : r ≤ 49
  · exact low49 (by omega) hu hn'
  by_cases hu : r ≤ 50
  · exact low50 (by omega) hu hn'
  by_cases hu : r ≤ 51
  · exact low51 (by omega) hu hn'
  by_cases hu : r ≤ 53
  · exact low52 (by omega) hu hn'
  by_cases hu : r ≤ 56
  · exact low54 (by omega) hu hn'
  by_cases hu : r ≤ 57
  · exact low57 (by omega) hu hn'
  exact from58 (by omega) (by omega)

/- Incidence counting and the pair purchase threshold. -/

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

private lemma pairStep {n r : ℕ} (hr : 2 ≤ r) (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ twoBridges r P (cliquesOf n r G))
    {x : ℝ} (hx : (E.card:ℝ) = x*P.card) (ht : 0 < P.card) (hbig : 40*(r:ℝ) ≤ x) :
    (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r),
       x ≤ 10 * ((E.filter fun B ↦ f ∈ B.powersetCard r).card:ℝ)) ∨
    (∃ f ∈ G, let K := (E.filter fun B ↦ f ∈ B.powersetCard r).card
              K ≤ P.card ∧ x^2 ≤ 16*(r:ℝ)*K) := by
  classical
  let Q := cliquesOf n r G
  let A := P.biUnion fun C ↦ C.powersetCard r
  let deg := fun f ↦ (E.filter fun B ↦ f ∈ B.powersetCard r).card
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ hb ↦ (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have hE : ∀ B ∈ E, B ∈ Q \ P := fun _ h ↦ (mem_filter.mp (he h)).1
  have hp' : (0:ℝ) < P.card := by exact_mod_cast ht
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0:ℝ) < E.card := hx.symm ▸ mul_pos (by linarith : 0 < x) hp'
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have hc := hQ B (mem_sdiff.mp (hE B hB)).1
  have hsub : B.powersetCard r ⊆ G := (mem_filter.mp (mem_sdiff.mp (hE B hB)).1).2
  have hb : (A ∩ B.powersetCard r).card = 2 :=
    inducedTwoBridges_inter_card P Q A hQ hp hdis (Subset.refl _)
      (mem_filter.mpr ⟨he hB,inter_subset_left⟩)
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
  have hkpos : 1 ≤ deg f := le_trans (card_pos.mpr
    ⟨B,mem_filter.mpr ⟨hB,heB⟩⟩ : 0 < deg e) (hk _ hel)
  have hall : ∀ g ∉ A, g.card = r → deg g ≤ deg f := by
    intro g hg hg'
    by_cases h : g ∈ G
    · exact hk _ (mem_filter.mpr ⟨h,hg,hg'⟩)
    have hem : E.filter (fun B ↦ g ∈ B.powersetCard r) = ∅ := by
      exact filter_eq_empty_iff.mpr fun b hb hgB ↦
        h ((mem_filter.mp (mem_sdiff.mp (hE b hb)).1).2 hgB)
    unfold deg
    rw [hem,card_empty]; exact Nat.zero_le _
  have h := pair_bound hr hr (by omega) hkpos P Q E hQ hp hdis hmax he hall (deg u)
    (fun C hC g hg ↦ hd g (mem_biUnion.mpr ⟨C,hC,hg⟩))
  by_cases hu' : x ≤ 10*(deg u:ℝ)
  · exact Or.inl ⟨u,hu,hu'⟩
  obtain ⟨hfg,hfa,hfr⟩ := mem_filter.mp hf
  have hmul := multiplicity (k := 2) P E (fun C hC ↦ hQ C (hp hC))
    (fun b hb ↦ ⟨hQ b (mem_sdiff.mp (hE b hb)).1,(mem_filter.mp (he hb)).2⟩) f hfr hfa
  refine Or.inr ⟨f,hfg,by omega,?_⟩
  rw [hx] at h
  have hb' := le_of_mul_le_mul_right h hp'
  have hl : 3*x ≤ 8*Real.sqrt (2*(r:ℝ)*deg f) := by linarith
  change x^2 ≤ 16*(r:ℝ)*deg f
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 3*x) hl 2,
    Real.sq_sqrt (show 0 ≤ 2*(r:ℝ)*deg f by positivity)]

/- One reduction loop for either bridge class. L accounts for purchases. -/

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

/- Logarithmic keep budget and the reciprocal potential for pairs. -/

private lemma logBound {H r B m : ℝ} (k i : ℕ) (hH : 0 < H) (hr : H ≤ r)
    (hb : 0 < B) (hm : 0 < m)
    (hk : m*i ≤ 1+m*(7/10*k)) :
    B ≤ B*2^k*(r/H)^i ∧
    1+m*(Real.log (B*2^k*(r/H)^i)-Real.log B) ≤ (1+m*(7/10*k))/H*r := by
  have h : 1 ≤ r/H := (one_le_div hH).mpr hr
  have h' := hH.trans_le hr
  constructor
  · exact le_trans (le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num)))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hb.ne' (by positivity),
    Real.log_pow,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (div_pos h' hH)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by
    linarith [Real.log_two_lt_d9]) (show 0 ≤ m*k by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ m*i by positivity),
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h)]

private lemma pairCost {H r b : ℝ} (hH : 0 < H) (hr : H ≤ r) (hb : 0 < b) :
    16*r/(b*r^2)^2 + 16*r/(b*r^2) ≤ 16/(b*H^2)^2*H + 16/(b*H) := by
  have hr' := hH.trans_le hr
  apply add_le_add
  · field_simp
    nlinarith [pow_le_pow_left₀ hH.le hr 3]
  · field_simp
    linarith

private lemma pairReduce {n r : ℕ} (hr : 2 ≤ r) (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ twoBridges r P (cliquesOf n r G)) (ht : 0 < P.card)
    {H b : ℝ} (k i : ℕ) (hH : 0 < H) (hrH : H ≤ r) (hb : 0 < b) (hbh : 40 ≤ b*H)
    (hk : 10*(i:ℝ) ≤ 1+10*(7/10*k))
    (hN : (E.card:ℝ) ≤ b*r^2*2^k*((r:ℝ)/H)^i*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun B ↦ Disjoint (U ∪ Z) (B.powersetCard r)).card:ℝ) ≤ b*r^2*P.card ∧
      (U.card:ℝ) ≤ (1+10*(7/10*k))/H*r*P.card ∧
      (Z.card:ℝ) ≤ (16/(b*H^2)^2*H + 16/(b*H))*P.card := by
  have hr' := hH.trans_le hrH
  let B := b*(r:ℝ)^2
  have hB : 0 < B := by unfold B; positivity
  have ht' : (1:ℝ) ≤ P.card := by exact_mod_cast ht
  have ht0 : (0:ℝ) < P.card := by linarith
  obtain ⟨hl,hu⟩ := logBound k i hH hrH hB (by norm_num : (0:ℝ) < 10) hk
  let L := fun x : ℝ ↦ 16*r/x
  have hL : ∀ x y, B ≤ y → y ≤ x → 0 ≤ L x ∧ L x ≤ L y := by
    intro x y hy hxy
    have := hB.trans_le hy
    have := this.trans_le hxy
    exact ⟨by unfold L; positivity,div_le_div_of_nonneg_left (by positivity) (hB.trans_le hy) hxy⟩
  suffices hh : ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun a ↦ Disjoint (U ∪ Z) (a.powersetCard r)).card:ℝ) ≤ B*P.card ∧
      (U.card:ℝ) ≤ (1+10*(Real.log (B*2^k*((r:ℝ)/H)^i)-Real.log B))*P.card ∧
      (Z.card:ℝ) ≤ (16*r/B^2 + L B)*P.card by
    obtain ⟨U,h1,Z,h2,hs,h3,h4⟩ := hh
    exact ⟨U,h1,Z,h2,hs,h3.trans (mul_le_mul_of_nonneg_right hu ht0.le),
      h4.trans (mul_le_mul_of_nonneg_right (pairCost hH hrH hb) ht0.le)⟩
  refine loop _ G E ht' hB (by norm_num) (by positivity) L hL ?_ hl hN
  intro S hs x hx hxb
  have h40 : 40*(r:ℝ) ≤ x := by
    apply le_trans _ hxb.le
    unfold B
    nlinarith [mul_le_mul_of_nonneg_right (hbh.trans (mul_le_mul_of_nonneg_left hrH hb.le)) hr'.le]
  rcases pairStep hr G P S hp hdis hmax (hs.trans he) hx ht h40 with h|⟨f,hf,hk,hxk⟩
  · exact Or.inl h
  refine Or.inr ⟨f,hf,?_⟩
  let K : ℝ := (S.filter fun a ↦ f ∈ a.powersetCard r).card
  have hx' := hB.trans hxb
  have hK : 0 < K := pos_of_mul_pos_right ((sq_pos_of_pos hx').trans_le hxk) (by positivity)
  have hKt : K ≤ P.card := by unfold K; exact_mod_cast hk
  refine ⟨hK,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_le_div (by positivity)]
    exact (pow_le_pow_left₀ hB.le hxb.le 2).trans (hxk.trans
      (mul_le_mul_of_nonneg_left hKt (by positivity)))
  intro y hy hyk
  have hy' := hB.trans_le hy
  have hyx : y ≤ x := le_of_mul_le_mul_right (by linarith : y*(P.card:ℝ) ≤ x*P.card) ht0
  unfold L
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hyx hx'.le,hxk,congrArg (16*(r:ℝ)*·) hyk]

/- Cubic certificates after keep-or-buy reduction. -/

private lemma reserve {r t H u z v w p : ℝ} (h : 0 < H) (hr : 0 < r) (ht : 0 < t)
    (hu : (r-3)*t ≤ u + w/H*r*t) (hh : H ≤ r)
    (hz : z ≤ p*t) (hv : 0 ≤ v) (hc : v*(1+p) ≤ 1-(3+w)/H) :
    (1-(3+w)/H)*r*t ≤ u ∧ v*r*(t+z) ≤ u := by
  have h3 : 3 ≤ 3/H*r := by rw [div_mul_eq_mul_div,le_div_iff₀ h]; linarith
  have h1 : (1-(3+w)/H)*r*t ≤ u := by
    rw [add_div]
    linarith only [mul_le_mul_of_nonneg_right h3 ht.le,hu]
  exact ⟨h1, by linarith only [h1,mul_le_mul_of_nonneg_left hz (show 0 ≤ v*r by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ r*t by positivity)]⟩

private lemma high (H k V d l : ℕ) (b c : ℝ) (hH : 45 ≤ H) (hb : 0 < b) (hbh : 40 ≤ b*H)
    (hk : (10:ℝ) ≤ 1+10*(7/10*k)) (hN : c*H ≤ b*2^k)
    (hv : 1 ≤ V)
    (hc : let v := 1-(3+(1+10*(7/10*(k:ℝ))))/H
          (V:ℝ)/1000000000*(1+(16/(b*H^2)^2*H + 16/(b*H))) ≤ v ∧
          2*b ≤ (d:ℝ)/1000000000*v ∧ 3*c ≤ (l:ℝ)/1000000000*v)
    (cert : cubicCertOk H 1000000000 V d l = true)
    {r n : ℕ} (hr : H ≤ r) (hn : (n:ℝ) ≤ c*r^3) :
    Goal r n := by
  apply master hH hr (by decide) hv cert
  intro G P U₀ Q hp hdis hmax ht hu hs
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ h ↦ (mem_powersetCard.mp (mem_filter.mp h).1).2
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hr' : (H:ℝ) ≤ r := by exact_mod_cast hr
  have hrp := hH'.trans_le hr'
  have ht' : (0:ℝ) < P.card := by exact_mod_cast ht
  let E := inducedTwoBridges r P Q U₀
  have he : E.card ≤ n*P.card :=
    (card_le_card ((filter_subset _ _).trans ((filter_subset _ _).trans
      Finset.sdiff_subset))).trans (graham_sloane_card_le Q P hQ hmax)
  have hn' : (n:ℝ) ≤ b*r^2*2^k*((r:ℝ)/H)^1 := by
    rw [pow_one,← mul_div_assoc,le_div_iff₀ hH']
    linarith only [mul_le_mul_of_nonneg_right hn hH'.le,
      mul_le_mul_of_nonneg_right hN (show 0 ≤ (r:ℝ)^3 by positivity)]
  have he' : (E.card:ℝ) ≤ b*r^2*2^k*((r:ℝ)/H)^1*P.card :=
    le_trans (by exact_mod_cast he) (mul_le_mul_of_nonneg_right hn' ht'.le)
  obtain ⟨U,hu',Z,hz,hec,huc,hzc⟩ :=
    pairReduce (by omega) G P E hp hdis hmax (filter_subset _ _) ht k 1
      hH' hr' hb hbh (by simpa using hk) he'
  have hsize : ((r:ℝ)-3)*P.card ≤ ((U₀ \ U).card:ℝ) + (1+10*(7/10*k))/(H:ℝ)*r*P.card := by
    have hcc : U₀.card ≤ (U₀ \ U).card + U.card := by
      rw [card_sdiff]
      have := card_le_card (inter_subset_left (s₁ := U) (s₂ := U₀))
      omega
    have h1 : (((r-3:ℕ):ℝ))*P.card ≤ ((U₀ \ U).card:ℝ) + U.card :=
      by exact_mod_cast hs.trans hcc
    rw [Nat.cast_sub (by omega : 3 ≤ r),Nat.cast_ofNat] at h1
    linarith
  obtain ⟨hv',hv''⟩ := reserve hH' hrp ht' hsize hr' hzc
    (by positivity) hc.1
  refine ⟨U₀ \ U,sdiff_subset,Z,?_,?_⟩
  exact hz
  refine ⟨hv'',scaled hrp ht' (by positivity) (by positivity) hv' ?_ hn hc.2.1
    (hc.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by
        have h0 := hc.1
        exact le_trans (by positivity) h0)))⟩
  apply le_trans _ hec
  apply Nat.cast_le.mpr
  apply card_le_card
  intro B hB
  obtain ⟨h,hz'⟩ := mem_filter.mp hB
  obtain ⟨hb',hsub⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hb',hsub.trans sdiff_subset⟩,disjoint_left.mpr ?_⟩
  intro f hf hfB
  rcases mem_union.mp hf with h|h
  · exact (mem_sdiff.mp (hsub (mem_inter.mpr ⟨hu' h,hfB⟩))).2 h
  · exact disjoint_left.mp hz' h hfB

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

private lemma tripleCounts {n r D K : ℕ} (hr : 2 ≤ r) (P E : Finset (Finset (Fin n)))
    (hp : ∀ C ∈ P, C.card = r+1) (hd : IsFaceDisjoint r P)
    (hB_card : ∀ B ∈ E, B.card = r+1) (hB_notP : ∀ B ∈ E, B ∉ P)
    (h3 : ∀ B ∈ E, (nbr r P B).card = 3)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D)
    (hK : ∀ F ∉ P.biUnion (fun C ↦ C.powersetCard r), F.card = r →
      (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ K)
    (B₁ : Finset (Fin n)) (hB₁ : B₁ ∈ E) :
    let S := fun j ↦ E.filter fun B ↦
      B₁ ≠ B ∧ ¬ Disjoint (B₁.powersetCard r) (B.powersetCard r) ∧
        (nbr r P B₁ ∩ nbr r P B).card = j
    (S 0).card ≤ r*K ∧ (S 1).card ≤ 3*(D+r) ∧ (S 2).card ≤ 12 := by
  classical
  intro S
  let T := nbr r P B₁
  have ht : T.card = 3 := h3 _ hB₁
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
    have hf : (T.powersetCard 2).card = 3 := by rw [card_powersetCard,ht]; decide
    rw [show 12 = (T.powersetCard 2).card * 4 by omega]
    refine many _ g _ _ ?_ ?_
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

private lemma tripleSample {n r D K : ℕ} (hr : 2 ≤ r) (P Q E : Finset (Finset (Fin n)))
    (hQ : ∀ B ∈ Q, B.card = r+1) (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ Q \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = 3)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D)
    (hK : ∀ F ∉ P.biUnion (fun C ↦ C.powersetCard r), F.card = r →
      (E.filter fun B ↦ F ∈ B.powersetCard r).card ≤ K)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpos : 0 < E.card) :
    (E.card:ℝ)*p^2 ≤ P.card*(1+12*p+3*((D:ℝ)+r)*p^2+r*K*p^3) := by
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
  have hES : ∑ ω, w ω * ((Sset ω).card:ℝ) = E.card*p^3 := by
    simp only [Sset,card_filter,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    have h : ∀ B ∈ E, (∑ ω, w ω * ((if ∀ i ∈ T B, ω i = true then 1 else 0 : ℕ):ℝ)) = p^3 := by
      intro B hb
      simpa [T,h3 B hb,mul_ite] using marg (T B)
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  rw [hsum_add,hER,hES] at hCS
  let cost := 12*p^4+3*((D:ℝ)+r)*p^5+r*K*p^6
  have per : ∀ B ∈ E, (∑ C ∈ E, if B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)
      then p^(T B ∪ T C).card else 0) ≤ cost := by
    intro B hB
    let S := fun j ↦ E.filter fun C ↦ B ≠ C ∧ ¬ Disjoint (B.powersetCard r) (C.powersetCard r) ∧
        (T B ∩ T C).card = j
    obtain ⟨h0,h1,h2⟩ := tripleCounts hr P E hc hP_disj hB_card hB_notP h3 hD hK B hB
    have h0' : ((S 0).card:ℝ) ≤ r*(K:ℝ) := by exact_mod_cast h0
    have h1' : ((S 1).card:ℝ) ≤ 3*((D:ℝ)+r) := by exact_mod_cast h1
    have h2' : ((S 2).card:ℝ) ≤ 12 := by exact_mod_cast h2
    have eq : ∀ j (a : ℝ), ((S j).card:ℝ)*a = ∑ C ∈ E, if B ≠ C ∧
        ¬ Disjoint (B.powersetCard r) (C.powersetCard r) ∧ (T B ∩ T C).card = j then a else 0 := by
      intro j a; rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine le_trans (b := ((S 2).card:ℝ)*p^4+((S 1).card:ℝ)*p^5+((S 0).card:ℝ)*p^6) ?_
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
      have hb : (T B).card = 3 := h3 B hB
      have hc' : (T C).card = 3 := h3 C hC
      have hf : (T B ∪ T C).card = 6 - (T B ∩ T C).card := by omega
      rw [hf]
      interval_cases hi : (T B ∩ T C).card <;> simp [h.1,h.2]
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
  apply le_of_mul_le_mul_left _ (show 0 < (E.card:ℝ)*p^4 by positivity)
  unfold cost at hfinal
  linarith only [hfinal]

/- Triple purchase threshold at retention probability two over the square root of x. -/

private lemma sampleAlgebra {x r D K : ℝ} (hx : 14400 ≤ x) (hr : 60*r ≤ x) (hd : ¬ x ≤ 20*D)
    (h : let p := 2/Real.sqrt x
         x*p^2 ≤ 1+12*p+3*(D+r)*p^2+r*K*p^3) :
    x*Real.sqrt x ≤ 4*r*K := by
  have hx' : 0 < x := by linarith
  let s := Real.sqrt x
  have hs : 120 ≤ s := (Real.le_sqrt (by norm_num) hx'.le).mpr (by norm_num; linarith)
  have he : s^2 = x := Real.sq_sqrt hx'.le
  have hp : 0 < s := by linarith
  change x*(2/s)^2 ≤ 1+12*(2/s)+3*(D+r)*(2/s)^2+r*K*(2/s)^3 at h
  have h1 : (2/s)^2 = 4/x := by rw [div_pow,he]; norm_num
  rw [pow_succ (2/s) 2,h1] at h
  field_simp at h
  change x*s ≤ 4*r*K
  linarith only [h, mul_le_mul_of_nonneg_right hr hp.le,
    mul_le_mul_of_nonneg_right (le_of_not_ge hd) hp.le, mul_le_mul_of_nonneg_left hs hx'.le]

private lemma tripleStep {n r : ℕ} (hr : 3 ≤ r) (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = 3)
    {x : ℝ} (hx : (E.card:ℝ) = x*P.card) (ht : 0 < P.card) (hbig : 60*(r:ℝ) ≤ x) (hbig' : 14400 ≤ x) :
    (∃ f ∈ P.biUnion (fun C ↦ C.powersetCard r),
       x ≤ 20 * ((E.filter fun B ↦ f ∈ B.powersetCard r).card:ℝ)) ∨
    (∃ f ∈ G, let K := (E.filter fun B ↦ f ∈ B.powersetCard r).card
              K ≤ P.card ∧ x*Real.sqrt x ≤ 4*(r:ℝ)*K) := by
  classical
  let Q := cliquesOf n r G
  let A := P.biUnion fun C ↦ C.powersetCard r
  let deg := fun f ↦ (E.filter fun B ↦ f ∈ B.powersetCard r).card
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ hb ↦ (mem_powersetCard.mp (mem_filter.mp hb).1).2
  have hE : ∀ B ∈ E, B ∈ Q \ P := fun _ h ↦ he h
  have hp' : (0:ℝ) < P.card := by exact_mod_cast ht
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0:ℝ) < E.card := hx.symm ▸ mul_pos (by linarith : 0 < x) hp'
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have hc := hQ B (mem_sdiff.mp (hE B hB)).1
  have hsub : B.powersetCard r ⊆ G := (mem_filter.mp (mem_sdiff.mp (hE B hB)).1).2
  have hb : (A ∩ B.powersetCard r).card = 3 :=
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

  have hs : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hh : 0 < Real.sqrt x := by linarith
  have h := tripleSample (by omega) P Q E hQ hp hdis hmax he h3 (D := deg u)
    (fun C hC g hg ↦ hd g (mem_biUnion.mpr ⟨C,hC,hg⟩)) hall
    (by positivity : 0 < 2/Real.sqrt x) ((div_le_one hh).mpr hs) (Nat.cast_pos.mp hpos)
  by_cases hu' : x ≤ 20*(deg u:ℝ)
  · exact Or.inl ⟨u,hu,hu'⟩
  obtain ⟨hfg,hfa,hfr⟩ := mem_filter.mp hf
  have hmul := multiplicity (k := 3) P E (fun C hC ↦ hQ C (hp hC))
    (fun b hb ↦ ⟨hQ b (mem_sdiff.mp (hE b hb)).1,h3 b hb⟩) f hfr hfa
  refine Or.inr ⟨f,hfg,by omega,?_⟩
  rw [hx] at h
  rw [mul_right_comm x] at h
  exact sampleAlgebra hbig' hbig hu' (le_of_mul_le_mul_right (h.trans_eq (mul_comm _ _)) hp')

/- The reciprocal square root potential for triples. -/

private lemma tripleCost {H r b a : ℝ} (hH : 0 < H) (hr : H ≤ r) (hb : 0 < b)
    (ha : 0 < a) (ha' : a^2 ≤ b*H) :
    4*r/(b*r^3*Real.sqrt (b*r^3)) + 8*r/Real.sqrt (b*r^3) ≤ 4/(b*H^3*a)+8/a := by
  have hr' := hH.trans_le hr
  have hs : a*r ≤ Real.sqrt (b*r^3) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right
      (ha'.trans (mul_le_mul_of_nonneg_left hr hb.le)) (sq_nonneg r)]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hH.le hr 3) hs (by positivity) (by positivity)) hb.le]
  · rw [div_le_div_iff₀ (by positivity) ha]
    linarith

private lemma sqrtGain {r x y t K : ℝ} (hr : 0 < r) (ht : 0 < t) (hy : 0 < y)
    (hyx : y ≤ x) (hk : x*Real.sqrt x ≤ 4*r*K) (he : y*t+K = x*t) :
    1 ≤ (8*r/Real.sqrt y - 8*r/Real.sqrt x)*t := by
  have hx := hy.trans_le hyx
  have h1 : K ≤ 2*x*t - 2*Real.sqrt x*Real.sqrt y*t := by
    have hh := mul_le_mul_of_nonneg_right
      (sq_nonneg (Real.sqrt x - Real.sqrt y)) ht.le
    rw [sub_sq,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le] at hh
    linarith
  have h2 := hk.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hs := Real.sqrt_pos.mpr hx
  have hs' := Real.sqrt_pos.mpr hy
  rw [← Real.sq_sqrt hx.le] at h2
  rw [Real.sqrt_sq hs.le] at h2
  field_simp
  apply le_of_mul_le_mul_left _ hs
  linarith only [h2,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) (sq_nonneg (Real.sqrt x))]

private lemma tripleReduce {n r : ℕ} (hr : 3 ≤ r) (G P E : Finset (Finset (Fin n)))
    (hp : P ⊆ cliquesOf n r G) (hdis : IsFaceDisjoint r P)
    (hmax : ∀ P' ⊆ cliquesOf n r G, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (he : E ⊆ cliquesOf n r G \ P) (h3 : ∀ B ∈ E, (nbr r P B).card = 3) (ht : 0 < P.card)
    {H b a : ℝ} (k i : ℕ) (hH : 0 < H) (hrH : H ≤ r) (hb : 0 < b) (hbh : 60 ≤ b*H^2)
    (hbig : 14400 ≤ b*H^3) (ha : 0 < a) (ha' : a^2 ≤ b*H)
    (hk : 20*(i:ℝ) ≤ 1+20*(7/10*k))
    (hN : (E.card:ℝ) ≤ b*r^3*2^k*((r:ℝ)/H)^i*P.card) :
    ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun B ↦ Disjoint (U ∪ Z) (B.powersetCard r)).card:ℝ) ≤ b*r^3*P.card ∧
      (U.card:ℝ) ≤ (1+20*(7/10*k))/H*r*P.card ∧
      (Z.card:ℝ) ≤ (4/(b*H^3*a)+8/a)*P.card := by
  have hr' := hH.trans_le hrH
  let B := b*(r:ℝ)^3
  have hB : 0 < B := by unfold B; positivity
  have ht' : (1:ℝ) ≤ P.card := by exact_mod_cast ht
  have ht0 : (0:ℝ) < P.card := by linarith
  obtain ⟨hl,hu⟩ := logBound k i hH hrH hB (by norm_num : (0:ℝ) < 20) hk
  let L := fun x : ℝ ↦ 8*r/Real.sqrt x
  have hL : ∀ x y, B ≤ y → y ≤ x → 0 ≤ L x ∧ L x ≤ L y := by
    intro x y hy hxy
    have := hB.trans_le hy
    have := this.trans_le hxy
    exact ⟨by unfold L; positivity,div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (hB.trans_le hy)) (Real.sqrt_le_sqrt hxy)⟩
  suffices hh : ∃ U ⊆ P.biUnion (fun C ↦ C.powersetCard r), ∃ Z ⊆ G,
      ((E.filter fun a ↦ Disjoint (U ∪ Z) (a.powersetCard r)).card:ℝ) ≤ B*P.card ∧
      (U.card:ℝ) ≤ (1+20*(Real.log (B*2^k*((r:ℝ)/H)^i)-Real.log B))*P.card ∧
      (Z.card:ℝ) ≤ (4*r/(B*Real.sqrt B) + L B)*P.card by
    obtain ⟨U,h1,Z,h2,hs,h3,h4⟩ := hh
    exact ⟨U,h1,Z,h2,hs,h3.trans (mul_le_mul_of_nonneg_right hu ht0.le),
      h4.trans (mul_le_mul_of_nonneg_right (tripleCost hH hrH hb ha ha') ht0.le)⟩
  refine loop _ G E ht' hB (by norm_num) (by positivity) L hL ?_ hl hN
  intro S hs x hx hxb
  have h60 : 60*(r:ℝ) ≤ x := by
    apply le_trans _ hxb.le
    unfold B
    linarith only [mul_le_mul_of_nonneg_right
      (hbh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le hrH 2) hb.le)) hr'.le]
  have hbig' : 14400 ≤ x := hbig.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hH.le hrH 3) hb.le).trans hxb.le)
  rcases tripleStep hr G P S hp hdis hmax (hs.trans he) (fun b h ↦ h3 b (hs h))
    hx ht h60 hbig' with h|⟨f,hf,hk,hxk⟩
  · exact Or.inl h
  refine Or.inr ⟨f,hf,?_⟩
  let K : ℝ := (S.filter fun a ↦ f ∈ a.powersetCard r).card
  have hx' := hB.trans hxb
  have hK : 0 < K := pos_of_mul_pos_right
    ((mul_pos hx' (Real.sqrt_pos.mpr hx')).trans_le hxk) (by positivity)
  have hKt : K ≤ P.card := by unfold K; exact_mod_cast hk
  refine ⟨hK,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_le_div (by positivity)]
    exact (mul_le_mul hxb.le (Real.sqrt_le_sqrt hxb.le) (by positivity) hx'.le).trans (hxk.trans
      (mul_le_mul_of_nonneg_left hKt (by positivity)))
  intro y hy hyk
  have hy' := hB.trans_le hy
  have hyx : y ≤ x := le_of_mul_le_mul_right (by linarith : y*(P.card:ℝ) ≤ x*P.card) ht0
  exact sqrtGain hr' ht0 hy' hyx hxk hyk

/- Right endpoint estimates for quartic certificates. -/

private def qBin (d l m i : ℕ) :=
  let j := i+1
  let a := CERT_SCALE*(d*j*128^2+l*j^2*128+m*j^3)
  let b := N_POW*D_SCALE*128^3
  sqIter (CERT_SCALE - (a+b-1)/b) 16

private def qTree (d_num l_num m_num : ℕ) : ℕ → ℕ → ℕ
  | lo, 0 => qBin d_num l_num m_num lo
  | lo, k + 1 => qTree d_num l_num m_num lo k + qTree d_num l_num m_num (lo + 2 ^ k) k

private def qCert (W v_num d_num l_num m_num : ℕ) : Bool :=
  decide (128 * W * CERT_SCALE < v_num * qTree d_num l_num m_num 0 10)

private lemma qTree_eq (d_num l_num m_num : ℕ) :
    ∀ k lo : ℕ, qTree d_num l_num m_num lo k = ∑ i ∈ Finset.range (2 ^ k), qBin d_num l_num m_num (lo + i) := by
  intro k
  induction k with
  | zero => intro lo; simp [qTree]
  | succ k ih =>
    intro lo
    simp only [qTree, ih]
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc])

private lemma qLower (d l m i : ℕ) :
    let x := ((i+1:ℕ):ℝ)/128
    (qBin d l m i:ℝ)/CERT_SCALE ≤
      Real.exp (-(d/(D_SCALE:ℝ)*x + l/(D_SCALE:ℝ)*x^2 + m/(D_SCALE:ℝ)*x^3)) := by
  intro x
  let j := i+1
  let a := CERT_SCALE*(d*j*128^2+l*j^2*128+m*j^3)
  let b := N_POW*D_SCALE*128^3
  let z := (a+b-1)/b
  let X := d/(D_SCALE:ℝ)*x + l/(D_SCALE:ℝ)*x^2 + m/(D_SCALE:ℝ)*x^3
  have ha : a ≤ z*b := ceil_div_mul_ge (by decide)
  have he : X/N_POW ≤ (z:ℝ)/CERT_SCALE := by
    have hh : (a:ℝ) ≤ (z:ℝ)*b := by exact_mod_cast ha
    unfold a b j at hh
    unfold X x
    norm_num [D_SCALE,N_POW,CERT_SCALE] at hh ⊢
    linarith
  have hs : (0:ℝ) < CERT_SCALE := by norm_num [CERT_SCALE]
  have hz : ((CERT_SCALE-z:ℕ):ℝ)/CERT_SCALE ≤ Real.exp (-X/N_POW) := by
    rcases le_total z CERT_SCALE with h|h
    · rw [Nat.cast_sub h,sub_div,div_self hs.ne']
      rw [neg_div]; linarith [Real.add_one_le_exp (-(X/N_POW))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]; exact Real.exp_nonneg _
  refine (sqIter_le (CERT_SCALE-z) 16).trans
    ((pow_le_pow_left₀ (by positivity) hz (2^16)).trans_eq ?_)
  rw [← Real.exp_natCast_mul,show ((2^16:ℕ):ℝ) = N_POW by norm_num [N_POW],
    mul_div_cancel₀ _ (by norm_num [N_POW] : (N_POW:ℝ) ≠ 0)]

private lemma qMean {α : Type*} (U : Finset α) (a : α → ℕ)
    {r k : ℕ} {d x v : ℝ} (hr : (0:ℝ) < r) (hv : 0 < 1-v) (hx : 0 ≤ x)
    (ha : ((∑ u ∈ U, a u : ℕ):ℝ) ≤ d * (1-v) * (r:ℝ)^k * U.card) :
    (∑ u : U, (a u:ℝ)*((x/r)^k)/(1-v)) ≤ U.card*(d*x^k) := by
  rw [← sum_div,← sum_mul,← Finset.attach_eq_univ,Finset.sum_attach (f := fun u ↦ (a u:ℝ)),← Nat.cast_sum]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (x/r)^k)) hv.le)
  rw [div_pow]
  exact le_of_eq (by field_simp)

private lemma qPriority {α : Type*} [DecidableEq α] (U : Finset α) (a b c : α → ℕ)
    {H r d l m i : ℕ} (_hU : 0 < U.card) (hH : 45 ≤ H) (hr : H ≤ r) (hi : i < 1024)
    (ha : ((∑ u ∈ U, a u : ℕ):ℝ) ≤ d/(D_SCALE:ℝ)*(1-8/(H:ℝ))*r*U.card)
    (hb : ((∑ u ∈ U, b u : ℕ):ℝ) ≤ l/(D_SCALE:ℝ)*(1-8/(H:ℝ))*r^2*U.card)
    (hc : ((∑ u ∈ U, c u : ℕ):ℝ) ≤ m/(D_SCALE:ℝ)*(1-8/(H:ℝ))*r^3*U.card) :
    let M : ℕ := 128 * 1 * r
    ((U.card:ℝ)*(1:ℕ))*((qBin d l m i:ℝ)/CERT_SCALE) ≤
      ∑ u : U, ∑ s ∈ range 1,
        (1 - (((i*1+s+1:ℕ):ℝ)/M)) ^ a u *
        (1 - (((i*1+s+1:ℕ):ℝ)/M)^2) ^ b u *
        (1 - (((i*1+s+1:ℕ):ℝ)/M)^3) ^ c u := by
  intro M
  let x := ((i+1:ℕ):ℝ)/128
  let y := x/r
  let v := 8/(H:ℝ)
  let X := d/(D_SCALE:ℝ)*x + l/(D_SCALE:ℝ)*x^2 + m/(D_SCALE:ℝ)*x^3
  let F := fun u : U ↦ -((a u:ℝ)*y/(1-v) + (b u:ℝ)*y^2/(1-v) + (c u:ℝ)*y^3/(1-v))
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hH' : (8:ℝ) < H := by exact_mod_cast (show 8 < H by omega)
  have hv : v < 1 := (div_lt_one (by linarith : (0:ℝ) < H)).mpr hH'
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := div_nonneg hx hr'.le
  have hy' : y ≤ v := by
    have hx8 : x ≤ 8 := (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
      (by exact_mod_cast (show i+1 ≤ 8*128 by omega))
    exact div_le_div₀ (by norm_num) hx8 (by linarith) (by exact_mod_cast hr)
  have h1 : (∑ u : U, (a u:ℝ)*y/(1-v)) ≤ U.card*(d/(D_SCALE:ℝ)*x) := by
    simpa only [pow_one] using qMean U a (k := 1) (d := d/(D_SCALE:ℝ)) hr'
      (sub_pos.mpr hv) hx (by simpa only [pow_one] using ha)
  have h2 := qMean U b hr' (sub_pos.mpr hv) hx hb
  have h3 := qMean U c hr' (sub_pos.mpr hv) hx hc
  have hsum : -(U.card:ℝ)*X ≤ ∑ u : U, F u := by
    simp only [F,sum_neg_distrib,sum_add_distrib,X,y]
    unfold y at h1
    linarith only [h1,h2,h3]
  have hpt : ∀ u : U, Real.exp (F u) ≤
      (1-y)^a u*(1-y^2)^b u*(1-y^3)^c u := by
    intro u
    have hpow : ∀ k j : ℕ, 1 ≤ k → Real.exp (-((j:ℝ)*y^k/(1-v))) ≤ (1-y^k)^j := by
      intro k j hk
      have hyk : y^k ≤ v := (pow_le_of_le_one hy (hy'.trans hv.le) (by omega : k ≠ 0)).trans hy'
      rw [show -((j:ℝ)*y^k/(1-v)) = j*(-(y^k)/(1-v)) by ring,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_div_le_one_sub (by positivity) hyk hv) _
    have h := hpow 1 (a u) le_rfl
    rw [pow_one] at h
    simp only [F,neg_add,Real.exp_add]
    exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg h (hpow 2 (b u) (by decide))
      (Real.exp_nonneg _) ((Real.exp_nonneg _).trans (hpow 2 (b u) (by decide))))
      (hpow 3 (c u) (by decide)) (by positivity)
      ((Real.exp_nonneg _).trans (hpow 3 (c u) (by decide)))
  have he : ((i+1:ℕ):ℝ)/M = y := by unfold y x M; push_cast; ring
  simp only [sum_range_one,mul_one,add_zero,he,Nat.cast_one]
  refine le_trans (mul_le_mul_of_nonneg_left (qLower d l m i) (Nat.cast_nonneg _)) ?_
  apply le_trans _ (sum_le_sum (fun u _ ↦ hpt u))
  have hlin : ∑ u : U, Real.exp (-X)*(F u + X + 1) ≤ ∑ u : U, Real.exp (F u) := by
    apply sum_le_sum
    intro u _
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F u + X)) (Real.exp_nonneg (-X))
    rwa [← Real.exp_add,show -X+(F u+X) = F u by ring] at h
  apply le_trans _ hlin
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,nsmul_eq_mul,mul_comm (U.card:ℝ) (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)

/- Priority omissions for tests of sizes two through four. -/

private def unitBin : ℕ := 1

private lemma fourOmission {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (R_quad : Finset γ) (supp4 : γ → Finset α)
    (h2 : ∀ e ∈ E_pairs, supp2 e ⊆ U ∧ (supp2 e).card = 2)
    (h3 : ∀ q ∈ Q_tri, supp3 q ⊆ U ∧ (supp3 q).card = 3)
    (h4 : ∀ q ∈ R_quad, supp4 q ⊆ U ∧ (supp4 q).card = 4)
    {r t H W v_num d_num l_num m_num : ℕ} (hw : 0 < W) (ht : 1 ≤ t) (hH : 45 ≤ H) (hrH : H ≤ r) (hv_pos : 1 ≤ v_num)
    (hU_card : ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) ≤ (U.card : ℝ))
    (hE_avg : 2 * (E_pairs.card : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) * (U.card : ℝ))
    (hQ_avg : 3 * (Q_tri.card : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ))
    (hR_avg : 4 * (R_quad.card : ℝ) ≤ ((m_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) ^ 3 * (U.card : ℝ))
    (hcert : qCert W v_num d_num l_num m_num = true) :
    ∃ O ⊆ U, t ≤ O.card ∧ (∀ e ∈ E_pairs, ¬ supp2 e ⊆ O) ∧ (∀ q ∈ Q_tri, ¬ supp3 q ⊆ O) ∧ (∀ q ∈ R_quad, ¬ supp4 q ⊆ O) := by
  classical
  have hU_pos : 0 < U.card := by
    have hpos : (0 : ℝ) < (U.card : ℝ) := by
      have hv : (0 : ℝ) < (v_num : ℝ) := Nat.cast_pos.mpr (by omega)
      have hHr : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have htr : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (0 : ℝ) < ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) :=
        mul_pos (mul_pos (div_pos hv hHr) hrr) htr
      linarith
    exact Nat.cast_pos.mp hpos
  let M : ℕ := 128 * unitBin * r
  have hM_pos : 0 < M := by dsimp only [M, unitBin]; omega
  have hM_ge : 1024 * unitBin ≤ M := by dsimp only [M, unitBin]; omega
  let O_of := fourOmit U E_pairs supp2 Q_tri supp3 R_quad supp4 (M := M)
  have hO_valid : ∀ π : {x : α // x ∈ U} → Fin M,
      O_of π ⊆ U ∧ (∀ e ∈ E_pairs, ¬ supp2 e ⊆ O_of π) ∧ (∀ q ∈ Q_tri, ¬ supp3 q ⊆ O_of π) ∧ (∀ q ∈ R_quad, ¬ supp4 q ⊆ O_of π) := by
    intro π
    refine ⟨Finset.filter_subset _ U, ?_, ?_, ?_⟩
    · intro e he hsub
      have hne : (supp2 e).Nonempty := Finset.card_pos.mp (by rw [(h2 e he).2]; omega)
      obtain ⟨u, hu, hu_max⟩ := (supp2 e).exists_max_image
        (fun x ↦ if hx : x ∈ U then (π ⟨x, hx⟩).val else 0) hne
      have huU : u ∈ U := (h2 e he).1 hu
      obtain ⟨w, hwU, hw_e, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.1 e he hu
      have hle := hu_max w hw_e
      simp only [huU, hwU, ↓reduceDIte] at hle
      exact Nat.not_lt_of_ge hle (hlt huU)
    · intro q hq hsub
      have hne : (supp3 q).Nonempty := Finset.card_pos.mp (by rw [(h3 q hq).2]; omega)
      obtain ⟨u, hu, hu_max⟩ := (supp3 q).exists_max_image
        (fun x ↦ if hx : x ∈ U then (π ⟨x, hx⟩).val else 0) hne
      have huU : u ∈ U := (h3 q hq).1 hu
      obtain ⟨w, hwU, hw_q, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.2.1 q hq hu
      have hle := hu_max w hw_q
      simp only [huU, hwU, ↓reduceDIte] at hle
      exact Nat.not_lt_of_ge hle (hlt huU)
    · intro q hq hsub
      have hne : (supp4 q).Nonempty := Finset.card_pos.mp (by rw [(h4 q hq).2]; omega)
      obtain ⟨u, hu, hu_max⟩ := (supp4 q).exists_max_image
        (fun x ↦ if hx : x ∈ U then (π ⟨x, hx⟩).val else 0) hne
      have huU : u ∈ U := (h4 q hq).1 hu
      obtain ⟨w, hwU, hw_q, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.2.2 q hq hu
      have hle := hu_max w hw_q
      simp only [huU, hwU, ↓reduceDIte] at hle
      exact Nat.not_lt_of_ge hle (hlt huU)
  let deg2 (u : α) : ℕ := (E_pairs.filter fun e ↦ u ∈ supp2 e).card
  let deg3 (u : α) : ℕ := (Q_tri.filter fun q ↦ u ∈ supp3 q).card
  let deg4 (u : α) : ℕ := (R_quad.filter fun q ↦ u ∈ supp4 q).card
  have hsum_deg2 : ∑ u ∈ U, deg2 u = 2 * E_pairs.card := by
    have h1 : ∀ u ∈ U, deg2 u = ∑ e ∈ E_pairs, if u ∈ supp2 e then 1 else 0 := fun u _ ↦ by
      dsimp only [deg2]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2' : ∀ e ∈ E_pairs, (∑ u ∈ U, if u ∈ supp2 e then 1 else 0) = 2 := fun e he ↦ by
      rw [← Finset.card_filter]
      have heq : U.filter (fun u ↦ u ∈ supp2 e) = supp2 e := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h2 e he).1 h, h⟩⟩
      rw [heq, (h2 e he).2]
    rw [Finset.sum_congr rfl h2', Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_deg3 : ∑ u ∈ U, deg3 u = 3 * Q_tri.card := by
    have h1 : ∀ u ∈ U, deg3 u = ∑ q ∈ Q_tri, if u ∈ supp3 q then 1 else 0 := fun u _ ↦ by
      dsimp only [deg3]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h3' : ∀ q ∈ Q_tri, (∑ u ∈ U, if u ∈ supp3 q then 1 else 0) = 3 := fun q hq ↦ by
      rw [← Finset.card_filter]
      have heq : U.filter (fun u ↦ u ∈ supp3 q) = supp3 q := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h3 q hq).1 h, h⟩⟩
      rw [heq, (h3 q hq).2]
    rw [Finset.sum_congr rfl h3', Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_deg4 : ∑ u ∈ U, deg4 u = 4 * R_quad.card := by
    have h1 : ∀ u ∈ U, deg4 u = ∑ q ∈ R_quad, if u ∈ supp4 q then 1 else 0 := fun u _ ↦ by
      dsimp only [deg4]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h4' : ∀ q ∈ R_quad, (∑ u ∈ U, if u ∈ supp4 q then 1 else 0) = 4 := fun q hq ↦ by
      rw [← Finset.card_filter]
      have heq : U.filter (fun u ↦ u ∈ supp4 q) = supp4 q := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h4 q hq).1 h, h⟩⟩
      rw [heq, (h4 q hq).2]
    rw [Finset.sum_congr rfl h4', Finset.sum_const, smul_eq_mul, mul_comm]
  have hd_sum : ((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) * (U.card : ℝ) := by
    rw [hsum_deg2, Nat.cast_mul]; simpa using hE_avg
  have hl_sum : ((∑ u ∈ U, deg3 u : ℕ) : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) := by
    rw [hsum_deg3, Nat.cast_mul]; simpa using hQ_avg
  have hm_sum : ((∑ u ∈ U, deg4 u : ℕ) : ℝ) ≤ ((m_num : ℝ) / (D_SCALE : ℝ)) * (1-8/(H:ℝ)) * (r : ℝ) ^ 3 * (U.card : ℝ) := by
    rw [hsum_deg4, Nat.cast_mul]; simpa using hR_avg
  let N_tot : ℝ := (M : ℝ) ^ U.card
  have hcond_fkg := fun u a ↦ fourFKG U E_pairs supp2 Q_tri supp3 R_quad supp4 h2 h3 h4 hM_pos u a
  have hbin_lb : ∀ i ∈ Finset.range 1024,
      ((U.card : ℝ) * (unitBin : ℝ)) * ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ)) ≤
        ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range unitBin,
          (1 - (((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
            (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 *
              (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3)) ^ deg4 u.1 :=
    fun i hi ↦ qPriority U deg2 deg3 deg4 hU_pos hH hrH (Finset.mem_range.mp hi) hd_sum hl_sum hm_sum
  have hE_sum : (∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ)) =
      ∑ u : {x : α // x ∈ U}, ∑ a : Fin M,
        ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 := by
    have hcard : ∀ π : {x : α // x ∈ U} → Fin M,
        ((O_of π).card : ℝ) = ∑ u : {x : α // x ∈ U}, if u.1 ∈ O_of π then (1 : ℝ) else 0 := by
      intro π
      symm
      rw [Finset.sum_coe_sort U (fun u ↦ if u ∈ O_of π then (1 : ℝ) else 0)]
      have h1 : (∑ u ∈ U, if u ∈ O_of π then (1 : ℝ) else 0) = ((U.filter fun u ↦ u ∈ O_of π).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by by_cases h : u ∈ O_of π <;> simp [h]
      rw [h1]
      congr 2; ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hO_valid π).1 h, h⟩⟩
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Finset.sum_eq_single (π u)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim

  have hsum_gt : (t : ℝ) * N_tot < ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) := by

    have hrestrict : ∀ u : {x : α // x ∈ U},
        (∑ i ∈ Finset.range 1024, ∑ s ∈ Finset.range unitBin,
          ((M : ℝ) ^ (U.card - 1)) *
            ((1 - (((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
              (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 *
              (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3)) ^ deg4 u.1)) ≤
        ∑ a : Fin M, ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 := by
      intro u
      let f_a (a : Fin M) : ℝ :=
        ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0
      have hfa_nn : ∀ a : Fin M, 0 ≤ f_a a := fun a ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      refine sum_blocks_le_univ hM_pos hM_ge f_a hfa_nn _ fun i _ s _ hlt ↦ ?_
      have hfkg := hcond_fkg u ⟨i * unitBin + s, hlt⟩
      rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hM_pos) _)] at hfkg
      dsimp only [f_a]; linarith
    have hcert_nat : 128 * W * CERT_SCALE < v_num * ∑ i ∈ Finset.range 1024, qBin d_num l_num m_num i := by
      have h1 := of_decide_eq_true hcert
      rw [qTree_eq] at h1
      have h28 : (2 : ℕ) ^ 10 = 1024 := by decide
      rw [h28] at h1
      have hzero : (∑ i ∈ Finset.range 1024, qBin d_num l_num m_num (0 + i)) =
          ∑ i ∈ Finset.range 1024, qBin d_num l_num m_num i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.zero_add]
      rwa [hzero] at h1
    have hcert_R : (128 : ℝ) * (W : ℝ) * (CERT_SCALE : ℝ) <
        (v_num : ℝ) * ∑ i ∈ Finset.range 1024, (qBin d_num l_num m_num i : ℝ) := by
      have h1 : ((128 * W * CERT_SCALE : ℕ) : ℝ) <
          ((v_num * ∑ i ∈ Finset.range 1024, qBin d_num l_num m_num i : ℕ) : ℝ) := by exact_mod_cast hcert_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h1
      norm_num at h1 ⊢
      exact h1
    have hM_pow_eq : (M : ℝ) * (M : ℝ) ^ (U.card - 1) = N_tot := by
      dsimp only [N_tot]; conv_rhs => rw [show U.card = (U.card - 1) + 1 by omega, pow_succ']
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hH_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_pos : (0 : ℝ) < (unitBin : ℝ) := by norm_num [unitBin]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMp_pos : (0 : ℝ) < (M : ℝ) ^ (U.card - 1) := pow_pos (Nat.cast_pos.mpr hM_pos) _
    have hstep_sum :
        ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (unitBin : ℝ)) *
          (∑ i ∈ Finset.range 1024, ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ))) ≤
        ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) := by
      rw [hE_sum]
      calc ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (unitBin : ℝ)) *
              (∑ i ∈ Finset.range 1024, ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ)))
          = ((M : ℝ) ^ (U.card - 1)) * ∑ i ∈ Finset.range 1024,
              ((U.card : ℝ) * (unitBin : ℝ)) * ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ)) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ ≤ ((M : ℝ) ^ (U.card - 1)) * ∑ i ∈ Finset.range 1024, ∑ u : {x : α // x ∈ U}, ∑ s ∈ Finset.range unitBin,
              (1 - (((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
                (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 *
              (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3)) ^ deg4 u.1 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbin_lb) hMp_pos.le
        _ = ∑ u : {x : α // x ∈ U}, ∑ i ∈ Finset.range 1024, ∑ s ∈ Finset.range unitBin,
              ((M : ℝ) ^ (U.card - 1)) *
                ((1 - (((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ))) ^ deg2 u.1 *
                  (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2)) ^ deg3 u.1 *
              (1 - ((((i * unitBin + s + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 3)) ^ deg4 u.1) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ u : {x : α // x ∈ U}, ∑ a : Fin M,
              ∑ π : {x : α // x ∈ U} → Fin M, if π u = a ∧ u.1 ∈ O_of π then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun u _ ↦ hrestrict u
    have hstrict : (t : ℝ) * N_tot <
        ((M : ℝ) ^ (U.card - 1)) * ((U.card : ℝ) * (unitBin : ℝ)) *
          (∑ i ∈ Finset.range 1024, ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ))) := by
      have hU_mul : ((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ) ≤ (U.card : ℝ) * (unitBin : ℝ) :=
        mul_le_mul_of_nonneg_right hU_card hK_pos.le
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 1024, ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ)) :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) hS_pos.le
      have h1 : (t : ℝ) * N_tot <
          ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ)) *
            (∑ i ∈ Finset.range 1024, ((qBin d_num l_num m_num i : ℝ) / (CERT_SCALE : ℝ))) := by
        have hM_R : (M : ℝ) = 128 * (unitBin : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
        have hN_rew : (t : ℝ) * N_tot =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) *
              (128 * (W : ℝ) * (CERT_SCALE : ℝ)) := by
          rw [← hM_pow_eq]
          have h1' : (t : ℝ) * ((M : ℝ) * (M : ℝ) ^ (U.card - 1)) =
              (t : ℝ) * ((128 * (unitBin : ℝ) * (r : ℝ)) * (M : ℝ) ^ (U.card - 1)) := by
            congr 2
          rw [h1']
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        have hfac2 : ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (W : ℝ)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ)) *
              ((∑ i ∈ Finset.range 1024, (qBin d_num l_num m_num i : ℝ)) / (CERT_SCALE : ℝ)) =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) *
              ((v_num : ℝ) * ∑ i ∈ Finset.range 1024, (qBin d_num l_num m_num i : ℝ)) := by
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        rw [hN_rew, ← Finset.sum_div, hfac2]
        have hcoef_pos : 0 < ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (unitBin : ℝ) / ((W : ℝ) * (CERT_SCALE : ℝ)) :=
          div_pos (mul_pos (mul_pos (mul_pos hMp_pos hr_pos) ht_pos) hK_pos) (mul_pos hH_pos hS_pos)
        exact mul_lt_mul_of_pos_left hcert_R hcoef_pos
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU_mul hMp_pos.le) hsum_nn)
    exact lt_of_lt_of_le hstrict hstep_sum

  have hex_π : ∃ π : {x : α // x ∈ U} → Fin M, t ≤ (O_of π).card := by
    by_contra hall
    push Not at hall
    have hle_sum : ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) ≤ (t : ℝ) * N_tot := by
      calc ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ)
          ≤ ∑ _π : {x : α // x ∈ U} → Fin M, (t : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ by exact_mod_cast Nat.le_of_lt (hall π)
        _ = (t : ℝ) * N_tot := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
              Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
              Nat.cast_pow, mul_comm]
    linarith
  obtain ⟨π, hπ_card⟩ := hex_π
  exact ⟨O_of π, (hO_valid π).1, hπ_card, (hO_valid π).2.1, (hO_valid π).2.2⟩

/- Conversion of quartic test counts to a decomposition. -/

private def triples {n : ℕ} (r : ℕ) (P Q : Finset (Finset (Fin n))) :=
  (Q \ P).filter fun B ↦ (nbr r P B).card = 3

private def leftTriples {n : ℕ} (r : ℕ) (P Q U Z : Finset (Finset (Fin n))) :=
  (triples r P Q).filter fun S ↦
    (P.biUnion fun C ↦ C.powersetCard r) ∩ S.powersetCard r ⊆ U ∧ Disjoint Z (S.powersetCard r)

private lemma qMaster {r n H W v d l m : ℕ} (hH : 45 ≤ H) (hrH : H ≤ r)
    (hw : 0 < W) (hv : 1 ≤ v) (hc : qCert W v d l m = true)
    (reduce : ∀ G P U₀ : Finset (Finset (Fin n)),
      let Q := cliquesOf n r G
      P ⊆ Q → IsFaceDisjoint r P →
      (∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card) →
      0 < P.card → U₀ ⊆ P.biUnion (fun C ↦ C.powersetCard r) →
      (r-3)*P.card ≤ U₀.card →
      ∃ U ⊆ U₀, ∃ Z ⊆ G,
        (v:ℝ) / W * r * ((P.card:ℝ) + Z.card) ≤ U.card ∧
        2 * ((leftPairs r P Q U Z).card:ℝ) ≤ (d:ℝ) / 1000000000 * (1-8/(H:ℝ)) * r * U.card ∧
        3 * ((leftTriples r P Q U Z).card:ℝ) ≤ (l:ℝ) / 1000000000 * (1-8/(H:ℝ)) * r^2 * U.card ∧
        4 * (n:ℝ) * P.card ≤ (m:ℝ) / 1000000000 * (1-8/(H:ℝ)) * r^3 * U.card) :
    Goal r n := by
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

  obtain ⟨U,hU_sub_U₀,Z,hZ,hV,hD,hT,hL⟩ :=
    reduce G P U₀ hP_sub hP_disj hP_max hP_pos hU₀_sub hU₀_card
  let E_final := leftPairs r P Q U Z
  have hU_sub_base : U ⊆ P.biUnion fun C ↦ C.powersetCard r := hU_sub_U₀.trans hU₀_sub
  have hQ_gs : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
  let baseFaces := P.biUnion fun C ↦ C.powersetCard r
  let supp2 (B : Finset (Fin n)) : Finset (Finset (Fin n)) := U ∩ B.powersetCard r
  have h2_spec : ∀ B ∈ E_final, supp2 B ⊆ U ∧ (supp2 B).card = 2 := fun B hB ↦
    ⟨Finset.inter_subset_left, inducedTwoBridges_inter_card P Q U hQ_card hP_sub hP_disj hU_sub_base (mem_filter.mp hB).1⟩

  let T := leftTriples r P Q U Z
  have hT_spec : ∀ B ∈ T, supp2 B ⊆ U ∧ (supp2 B).card = 3 := by
    intro B hB
    obtain ⟨hb,hs,_⟩ := mem_filter.mp hB
    obtain ⟨hq,h3⟩ := mem_filter.mp hb
    obtain ⟨hQ,hn⟩ := mem_sdiff.mp hq
    have eq : supp2 B = baseFaces ∩ B.powersetCard r :=
      Subset.antisymm (inter_subset_inter hU_sub_base (Subset.refl _))
        (subset_inter hs inter_subset_right)
    refine ⟨inter_subset_left,?_⟩
    rw [eq]
    exact (baseEq P B (fun C hC ↦ hQ_card C (hP_sub hC)) hP_disj (hQ_card _ hQ) hn).trans h3
  let Q_tri := Q.filter fun S ↦ 4 ≤ (U ∩ S.powersetCard r).card
  have htri_ex : ∀ S ∈ Q_tri, ∃ T ⊆ U ∩ S.powersetCard r, T.card = 4 := fun S hS ↦
    Finset.exists_subset_card_eq (Finset.mem_filter.mp hS).2
  let supp4 (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    if h : S ∈ Q_tri then Classical.choose (htri_ex S h) else ∅
  have h4_spec : ∀ S ∈ Q_tri, supp4 S ⊆ U ∧ (supp4 S).card = 4 := fun S hS ↦ by
    simp only [supp4, hS, ↓reduceDIte]
    have hs := Classical.choose_spec (htri_ex S hS)
    exact ⟨hs.1.trans Finset.inter_subset_left, hs.2⟩
  have h4_sub_S : ∀ S ∈ Q_tri, supp4 S ⊆ S.powersetCard r := fun S hS ↦ by
    simp only [supp4, hS, ↓reduceDIte]
    exact (Classical.choose_spec (htri_ex S hS)).1.trans Finset.inter_subset_right

  have hL' : 4 * (Q_tri.card:ℝ) ≤ (m:ℝ) / D_SCALE * (1-8/(H:ℝ)) * r^3 * U.card := by
    have h : Q_tri.card ≤ n * P.card := (card_le_card (filter_subset _ Q)).trans hQ_gs
    have hh : (Q_tri.card:ℝ) ≤ (n:ℝ)*P.card := by exact_mod_cast h
    exact (by linarith : 4 * (Q_tri.card:ℝ) ≤ 4 * (n:ℝ) * P.card).trans hL
  obtain ⟨O,hO_sub_U,hO_card,hO_no2,hO_no3,hO_no4⟩ :=
    fourOmission U E_final supp2 T supp2 Q_tri supp4 h2_spec hT_spec h4_spec hw
      (show 1 ≤ P.card + Z.card by omega) hH hrH hv (by push_cast; exact hV) hD hT hL' hc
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
    by_cases hz : Disjoint Z (S.powersetCard r)
    swap
    · obtain ⟨f,hf,hs⟩ := not_disjoint_iff.mp hz
      exact ⟨f,mem_union_right _ hf,hs⟩
    suffices ∃ f ∈ F, f ∈ S.powersetCard r by
      obtain ⟨f,hf,hs⟩ := this
      exact ⟨f,mem_union_left _ hf,hs⟩
    by_cases hout : ∃ e ∈ baseFaces \ U, e ∈ S.powersetCard r
    · obtain ⟨e, heDiff, heS⟩ := hout
      obtain ⟨heBase, heNotU⟩ := Finset.mem_sdiff.mp heDiff
      exact ⟨e, Finset.mem_sdiff.mpr ⟨heBase, fun heO ↦ heNotU (hO_sub_U heO)⟩, heS⟩
    · push Not at hout
      have hS_base_sub_U : baseFaces ∩ S.powersetCard r ⊆ U := fun e he ↦ by
        by_contra heNotU
        exact hout e (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp he).1, heNotU⟩) (Finset.mem_inter.mp he).2
      have hS_inter_eq : U ∩ S.powersetCard r = baseFaces ∩ S.powersetCard r := by
        ext e; simp only [Finset.mem_inter]
        exact ⟨fun ⟨heU, heS⟩ ↦ ⟨hU_sub_base heU, heS⟩, fun ⟨heB, heS⟩ ↦ ⟨hS_base_sub_U (Finset.mem_inter.mpr ⟨heB, heS⟩), heS⟩⟩
      by_cases hSP : S ∈ P
      · have hS_sub_U : S.powersetCard r ⊆ U := fun e he ↦
          hS_base_sub_U (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he⟩, he⟩)
        have hS_tri : S ∈ Q_tri := by
          refine Finset.mem_filter.mpr ⟨hSQ, ?_⟩
          rw [Finset.inter_eq_right.mpr hS_sub_U, Finset.card_powersetCard, hQ_card S hSQ]
          simp only [Nat.choose_succ_self_right]; omega
        have hnot_sub := hO_no4 S hS_tri
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨e, he4, heNotO⟩ := hnot_sub
        exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base ((h4_spec S hS_tri).1 he4), heNotO⟩, h4_sub_S S hS_tri he4⟩
      · let S_nbr := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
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
          exact (hout e (Finset.mem_sdiff.mpr ⟨heBase, fun heU ↦ heNotU₀ (hU_sub_U₀ heU)⟩) heS).elim
        · by_cases h2 : S_nbr.card = 2
          · have hS_E : S ∈ E_final := mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩, h2⟩, hS_base_sub_U⟩, hz⟩
            have hnot_sub := hO_no2 S hS_E
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨e, he2, heNotO⟩ := hnot_sub
            exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base (Finset.mem_inter.mp he2).1, heNotO⟩,
              (Finset.mem_inter.mp he2).2⟩
          · by_cases h3 : S_nbr.card = 3
            · have hST : S ∈ T := mem_filter.mpr
                ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hSQ,hSP⟩,h3⟩,hS_base_sub_U,hz⟩
              obtain ⟨e,he,hn⟩ := not_subset.mp (hO_no3 S hST)
              exact ⟨e,mem_sdiff.mpr ⟨hU_sub_base (mem_inter.mp he).1,hn⟩,(mem_inter.mp he).2⟩
            have hS_tri : S ∈ Q_tri := by
              refine mem_filter.mpr ⟨hSQ,?_⟩
              rw [hS_inter_eq,baseEq P S (fun C hC ↦ hQ_card C (hP_sub hC)) hP_disj (hQ_card _ hSQ) hSP]
              change 4 ≤ S_nbr.card
              omega
            have hnot_sub := hO_no4 S hS_tri
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨e, he4, heNotO⟩ := hnot_sub
            exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base ((h4_spec S hS_tri).1 he4), heNotO⟩, h4_sub_S S hS_tri he4⟩
  exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj _ (union_subset hF_sub hZ) hF_hit hF_card

/- Combined pair and triple reduction. -/

private lemma scaleDegree {r t e u b v d : ℝ} (k : ℕ) (j : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hj : 0 ≤ j) (hd : 0 ≤ d) (hv : v*r*t ≤ u)
    (he : e ≤ b*r^(k+1)*t) (hb : j*b ≤ d*v) :
    j*e ≤ d*r^k*u := by
  rw [pow_succ] at he
  linarith only [mul_le_mul_of_nonneg_left he hj,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ r^k*r*t by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ d*r^k by positivity)]

private lemma qHigh (H k j V d l m : ℕ) (b a z c : ℝ) (hH : 45 ≤ H)
    (hb : 0 < b) (hbh : 40 ≤ b*H) (ha : 0 < a) (hah : 60 ≤ a*H^2)
    (hbig : 14400 ≤ a*H^3) (hz : 0 < z) (hz' : z^2 ≤ a*H)
    (hk : (20:ℝ) ≤ 1+10*(7/10*k)) (hN : c*H^2 ≤ b*2^k)
    (hj : (20:ℝ) ≤ 1+20*(7/10*j)) (hM : c*H ≤ a*2^j)
    (hv : 1 ≤ V)
    (hc : let v := 1-(3+((1+10*(7/10*(k:ℝ)))+(1+20*(7/10*(j:ℝ)))))/H
          (V:ℝ)/1000000000*(1+((16/(b*H^2)^2*H + 16/(b*H))+(4/(a*H^3*z)+8/z))) ≤ v ∧
          2*b ≤ (d:ℝ)/1000000000*(1-8/(H:ℝ))*v ∧
          3*a ≤ (l:ℝ)/1000000000*(1-8/(H:ℝ))*v ∧
          4*c ≤ (m:ℝ)/1000000000*(1-8/(H:ℝ))*v)
    (cert : qCert 1000000000 V d l m = true)
    {r n : ℕ} (hr : H ≤ r) (hn : (n:ℝ) ≤ c*r^4) :
    Goal r n := by
  apply qMaster hH hr (by decide) hv cert
  intro G P U₀ Q hp hdis hmax ht hu hs
  have hQ : ∀ B ∈ Q, B.card = r+1 :=
    fun _ h ↦ (mem_powersetCard.mp (mem_filter.mp h).1).2
  have hH' : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hr' : (H:ℝ) ≤ r := by exact_mod_cast hr
  have hrp := hH'.trans_le hr'
  have ht' : (0:ℝ) < P.card := by exact_mod_cast ht
  have hgs := graham_sloane_card_le Q P hQ hmax
  let E := twoBridges r P Q
  let T := triples r P Q
  have he : E.card ≤ n*P.card :=
    (card_le_card ((filter_subset _ _).trans Finset.sdiff_subset)).trans hgs
  have hte : T.card ≤ n*P.card :=
    (card_le_card ((filter_subset _ _).trans Finset.sdiff_subset)).trans hgs
  have hn' : (n:ℝ) ≤ b*r^2*2^k*((r:ℝ)/H)^2 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg (H:ℝ)),
      mul_le_mul_of_nonneg_right hN (show 0 ≤ (r:ℝ)^4 by positivity)]
  have hn'' : (n:ℝ) ≤ a*r^3*2^j*((r:ℝ)/H)^1 := by
    rw [pow_one,← mul_div_assoc,le_div_iff₀ hH']
    linarith only [mul_le_mul_of_nonneg_right hn hH'.le,
      mul_le_mul_of_nonneg_right hM (show 0 ≤ (r:ℝ)^4 by positivity)]
  obtain ⟨U,hu',Z,hZ,hec,huc,hzc⟩ :=
    pairReduce (by omega) G P E hp hdis hmax (Subset.refl _) ht k 2
      hH' hr' hb hbh (by norm_num; linarith)
      (le_trans (by exact_mod_cast he) (mul_le_mul_of_nonneg_right hn' ht'.le))
  obtain ⟨W,hw,Y,hY,htc,hwc,hyc⟩ :=
    tripleReduce (by omega) G P T hp hdis hmax (filter_subset _ _)
      (fun B h ↦ (mem_filter.mp h).2) ht j 1 hH' hr' ha hah hbig hz hz' (by simpa using hj)
      (le_trans (by exact_mod_cast hte) (mul_le_mul_of_nonneg_right hn'' ht'.le))
  let R := U₀ \ (U ∪ W)
  have hsize : ((r:ℝ)-3)*P.card ≤ (R.card:ℝ) +
      ((1+10*(7/10*k))+(1+20*(7/10*j)))/(H:ℝ)*r*P.card := by
    have hcc : U₀.card ≤ R.card + (U.card + W.card) := by
      unfold R
      rw [card_sdiff]
      have := (card_le_card (inter_subset_left (s₁ := U ∪ W) (s₂ := U₀))).trans (card_union_le U W)
      omega
    have h1 : (((r-3:ℕ):ℝ))*P.card ≤ (R.card:ℝ) + (U.card + (W.card:ℝ)) :=
      by exact_mod_cast hs.trans hcc
    rw [Nat.cast_sub (by omega : 3 ≤ r),Nat.cast_ofNat] at h1
    rw [add_div]
    linarith only [h1,huc,hwc]
  have hcost : ((Z ∪ Y).card:ℝ) ≤
      ((16/(b*H^2)^2*H + 16/(b*H))+(4/(a*H^3*z)+8/z))*P.card := by
    rw [add_mul]
    exact le_trans (by exact_mod_cast card_union_le Z Y) (add_le_add hzc hyc)
  obtain ⟨hv',hv''⟩ := reserve hH' hrp ht' hsize hr' hcost (by positivity) hc.1
  refine ⟨R,sdiff_subset,Z ∪ Y,union_subset hZ hY,hv'',?_⟩
  have hh : 0 ≤ 1-8/(H:ℝ) := sub_nonneg.mpr ((div_le_one hH').mpr
    (by exact_mod_cast (show 8 ≤ H by omega)))
  refine ⟨?_,?_,?_⟩
  · have hle : ((leftPairs r P Q R (Z ∪ Y)).card:ℝ) ≤ b*r^2*P.card := by
      apply le_trans _ hec
      apply Nat.cast_le.mpr
      apply card_le_card
      intro B hB
      obtain ⟨h,hz'⟩ := mem_filter.mp hB
      obtain ⟨hb',hsub⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hb',disjoint_left.mpr ?_⟩
      intro f hf hfB
      rcases mem_union.mp hf with h|h
      · exact (mem_sdiff.mp (hsub (mem_inter.mpr ⟨hu' h,hfB⟩))).2 (mem_union_left _ h)
      · exact disjoint_left.mp hz' (mem_union_left _ h) hfB
    simpa only [pow_one] using scaleDegree 1 2 hrp ht' (by norm_num)
      (by positivity) hv' hle hc.2.1
  · refine scaleDegree 2 3 hrp ht' (by norm_num) (by positivity) hv' ?_ hc.2.2.1
    apply le_trans _ htc
    apply Nat.cast_le.mpr
    apply card_le_card
    intro B hB
    obtain ⟨hb',hsub,hz'⟩ := mem_filter.mp hB
    refine mem_filter.mpr ⟨hb',disjoint_left.mpr ?_⟩
    intro f hf hfB
    rcases mem_union.mp hf with h|h
    · exact (mem_sdiff.mp (hsub (mem_inter.mpr ⟨hw h,hfB⟩))).2 (mem_union_right _ h)
    · exact disjoint_left.mp hz' (mem_union_right _ h) hfB
  · rw [mul_assoc]
    exact scaleDegree 3 4 hrp ht' (by norm_num) (by positivity) hv'
      (mul_le_mul_of_nonneg_right hn ht'.le) hc.2.2.2

end Erdos719.SharperCubic

namespace Erdos719

open SharperCubic

/-- Erdős problem #719 holds whenever 10 ≤ r and n ≤ 4 r. -/
theorem erdos_719_four_r_ge_ten :
    ∀ r : ℕ, 10 ≤ r → ∀ n : ℕ, n ≤ 4 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  apply ThreeRGe8.erdos_719_universal_d0_three_cone r (by omega) n
  nlinarith

/-- Erdős problem #719 holds whenever 20 ≤ r and 100000 n ≤ 1048 r³. -/
theorem erdos_719_cubic_01048_ge_20 :
    ∀ r : ℕ, 20 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1048 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  by_cases h : r ≤ 44
  · apply ThreeRGe8.erdos_719_universal_d0_three_cone r (by omega) n
    by_cases h39 : r ≤ 39
    · nlinarith [Nat.mul_le_mul_right (r^2) h39]
    · nlinarith [Nat.mul_le_mul_right (r^2) h]
  exact from45 (by omega) hn

/-- Erdős problem #719 holds whenever 20 ≤ r and 10000 n ≤ 93 r³. -/
theorem erdos_719_cubic_0093_ge_20 :
    ∀ r : ℕ, 20 ≤ r → ∀ n : ℕ, 10000 * n ≤ 93 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  exact erdos_719_cubic_01048_ge_20 r hr n (by omega)

/-- Erdős problem #719 holds whenever 58 ≤ r and 100000 n ≤ 1071 r³. -/
theorem erdos_719_cubic_01071_ge_58 :
    ∀ r : ℕ, 58 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1071 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  exact from58 hr hn

/-- Erdős problem #719 holds whenever 83 ≤ r and 100000 n ≤ 1235 r³. -/
theorem erdos_719_cubic_01235_ge_83 :
    ∀ r : ℕ, 83 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1235 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  exact from83 hr hn

/-- Erdős problem #719 holds whenever 137 ≤ r and 100000 n ≤ 1482 r³. -/
theorem erdos_719_cubic_01482_ge_137 :
    ∀ r : ℕ, 137 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1482 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  exact from137 hr hn

/-- Erdős problem #719 holds whenever 150 ≤ r and 100000 n ≤ 1500 r³. -/
theorem erdos_719_cubic_01500_ge_150 :
    ∀ r : ℕ, 150 ≤ r → ∀ n : ℕ, 100000 * n ≤ 1500 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  exact from150 hr hn

/-- Erdős problem #719 holds whenever 50 ≤ r and 2 n ≤ (r + 1)². -/
theorem erdos_719_quadratic_050_ge_50 :
    ∀ r : ℕ, 50 ≤ r → ∀ n : ℕ, 2 * n ≤ (r + 1) ^ 2 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  apply erdos_719_cubic_01048_ge_20 r (by omega) n
  nlinarith [Nat.mul_le_mul_right (r^2) hr]

/-- Erdős problem #719 holds whenever 58 ≤ r and 5 n ≤ 3 (r + 1)². -/
theorem erdos_719_quadratic_060_ge_58 :
    ∀ r : ℕ, 58 ≤ r → ∀ n : ℕ, 5 * n ≤ 3 * (r + 1) ^ 2 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  apply erdos_719_cubic_01071_ge_58 r (by omega) n
  nlinarith [Nat.mul_le_mul_right (r^2) hr]

/-- Erdős problem #719 holds whenever 83 ≤ r and n ≤ (r + 1)². -/
theorem erdos_719_quadratic_100_ge_83 :
    ∀ r : ℕ, 83 ≤ r → ∀ n : ℕ, n ≤ (r + 1) ^ 2 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  apply erdos_719_cubic_01235_ge_83 r (by omega) n
  nlinarith [Nat.mul_le_mul_right (r^2) hr]

/-- Erdős problem #719 holds whenever 137 ≤ r and n ≤ 2 (r + 1)². -/
theorem erdos_719_quadratic_200_ge_137 :
    ∀ r : ℕ, 137 ≤ r → ∀ n : ℕ, n ≤ 2 * (r + 1) ^ 2 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  apply erdos_719_cubic_01482_ge_137 r (by omega) n
  nlinarith [Nat.mul_le_mul_right (r^2) hr]

/-- Erdős problem #719 holds whenever 300 ≤ r and 1000 n ≤ 25 r³. -/
theorem erdos_719_cubic_025_ge_300 :
    ∀ r : ℕ, 300 ≤ r → ∀ n : ℕ, 1000 * n ≤ 25 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (1000:ℝ)*n ≤ 25*r^3 := by exact_mod_cast hn
  exact high 300 6 648895485 413385828 88582679 (175/1000) (25/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 500 ≤ r and 1000 n ≤ 53 r³. -/
theorem erdos_719_cubic_053_ge_500 :
    ∀ r : ℕ, 500 ≤ r → ∀ n : ℕ, 1000 * n ≤ 53 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (1000:ℝ)*n ≤ 53*r^3 := by exact_mod_cast hn
  exact high 500 8 725271323 340909092 180681820 (150/1000) (53/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 1000 ≤ r and 10 n ≤ r³. -/
theorem erdos_719_cubic_100_ge_1000 :
    ∀ r : ℕ, 1000 ≤ r → ∀ n : ℕ, 10 * n ≤ r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (10:ℝ)*n ≤ 1*r^3 := by simpa using (show (10:ℝ)*n ≤ (r:ℝ)^3 by exact_mod_cast hn)
  exact high 1000 11 786530337 206746465 326441786 (95/1000) (100/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 3000 ≤ r and 20 n ≤ 3 r³. -/
theorem erdos_719_cubic_150_ge_3000 :
    ∀ r : ℕ, 3000 ≤ r → ∀ n : ℕ, 20 * n ≤ 3 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (20:ℝ)*n ≤ 3*r^3 := by exact_mod_cast hn
  exact high 3000 13 889285578 123924270 464716008 (60/1000) (150/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 10000 ≤ r and 5 n ≤ r³. -/
theorem erdos_719_cubic_200_ge_10000 :
    ∀ r : ℕ, 10000 ≤ r → ∀ n : ℕ, 5 * n ≤ r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (5:ℝ)*n ≤ 1*r^3 := by simpa using (show (5:ℝ)*n ≤ (r:ℝ)^3 by exact_mod_cast hn)
  exact high 10000 16 950384605 80938893 607041685 (40/1000) (200/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 2500 ≤ r and 1000 n ≤ r⁴. -/
theorem erdos_719_quartic_001_ge_2500 :
    ∀ r : ℕ, 2500 ≤ r → ∀ n : ℕ, 1000 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (1000:ℝ)*n ≤ (r:ℝ)^4 := by exact_mod_cast hn
  exact qHigh 2500 18 7 425063011 66262239 99393357 4417484 (30/1000) (30/1000) (8660254/1000000) (1/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 10000 ≤ r and 1000 n ≤ 15 r⁴. -/
theorem erdos_719_quartic_015_ge_10000 :
    ∀ r : ℕ, 10000 ≤ r → ∀ n : ℕ, 1000 * n ≤ 15 * r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (1000:ℝ)*n ≤ 15*(r:ℝ)^4 := by exact_mod_cast hn
  exact qHigh 10000 27 13 624172982 41596038 93591084 62394056 (20/1000) (30/1000) (17320508/1000000) (15/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 50000 ≤ r and 20 n ≤ r⁴. -/
theorem erdos_719_quartic_050_ge_50000 :
    ∀ r : ℕ, 50000 ≤ r → ∀ n : ℕ, 20 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (20:ℝ)*n ≤ (r:ℝ)^4 := by exact_mod_cast hn
  exact qHigh 50000 34 17 790444344 24237002 75740628 201975006 (12/1000) (25/1000) (35355339/1000000) (50/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) rfl hr (by linarith)

/-- Erdős problem #719 holds whenever 1000000 ≤ r and 8 n ≤ r⁴. -/
theorem erdos_719_quartic_125_ge_1000000 :
    ∀ r : ℕ, 1000000 ≤ r → ∀ n : ℕ, 8 * n ≤ r ^ 4 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn
  have hh : (8:ℝ)*n ≤ (r:ℝ)^4 := by exact_mod_cast hn
  exact qHigh 1000000 45 24 914611868 10006646 24015948 500332219 (5/1000) (8/1000) (89442719/1000000) (125/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by norm_num) rfl hr (by linarith)

end Erdos719
