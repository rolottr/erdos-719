module

public import Erdos719.Definitions
public import Erdos719.Lemmas

/-!
# Erdős Problem #719 — Quadratic Pure-Covering Cone (`8(n - 1) ≤ (r + 1)(r - 2)`)

Pure-kernel Lean 4 (`v4.37.0` / Mathlib `v4.37.0`, zero `sorry`, zero `native_decide`,
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Proves via exact finite double-counting over `Fintype.piFinset` (pure `ℕ`, zero measure theory):
1. `Erdos719.Quad.heavy_heavy_impossible`: no degree-2 non-packing member can avoid the special
   columns of two heavy (`≥ 4` private neighbors) packing members.
2. `Erdos719.Quad.quadratic_density_cover_bound`: `(r+1)(r-2) * C.card ≤ (r+1)(r-2)(r-1) * P.card + 8 * (G.card - P.card)`.
3. `Erdos719.Quad.erdos_719_quadratic_cone : Erdos719.erdos_719_quadratic_cone_stmt` (`r ≥ 5`).
4. `Erdos719.Quad.erdos_719_three_r_ge_25 : Erdos719.erdos_719_three_r_ge_25_stmt` (`r ≥ 25`, `n ≤ 3r`).
5. `Erdos719.Quad.quadratic_implies_linear_4047_1120_ge_24` & `erdos_719_linear_4047_1120_ge_24`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos719.Quad

open Finset Erdos719Prep

/-! ## Section 1: Conflict Coordinates, Star/Column Trichotomy, and Binomial Counting -/

/-- Conflict relation on `(k - 1)`-sets: distinct sets sharing at least `k - 2` elements. -/
def conflict (k : ℕ) {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A ≠ B ∧ ¬ (A ∩ B).card + 2 < k

instance instDecidableConflict (k : ℕ) {n : ℕ} (A B : Finset (Fin n)) :
    Decidable (conflict k A B) :=
  inferInstanceAs (Decidable (A ≠ B ∧ ¬ (A ∩ B).card + 2 < k))

private lemma conflict_symm {n k : ℕ} {A B : Finset (Fin n)} (h : conflict k A B) :
    conflict k B A :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩

private lemma shared_k_sub_two {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (hne : A ≠ B)
    (h : ¬ (A ∩ B).card + 2 < k) : (A ∩ B).card = k - 2 := by
  by_contra h2
  have ea := eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)
  have eb := eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)
  exact hne (ea.symm.trans eb)

/-- Two conflicting `(k - 1)`-sets differ by replacing one column element `x ∈ A` with one row
element `a ∈ complSet A`, uniquely determined as `B \ A = {a}` and `A \ B = {x}`. -/
private lemma conflict_rep {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (h : conflict k A B) :
    ∃ a ∈ complSet A, ∃ x ∈ A, B = insert a (A.erase x) := by
  have hi := shared_k_sub_two hk ha hb h.1 h.2
  have hsa : (A \ (A ∩ B)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_left, ha, hi]; omega
  have hsb : (B \ (A ∩ B)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, hb, hi]; omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hsa
  obtain ⟨a, ha'⟩ := card_eq_one.mp hsb
  have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
  have hxnB : x ∉ B := fun hB ↦ (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2 (mem_inter.mpr ⟨hxA, hB⟩)
  have haB : a ∈ B := (mem_sdiff.mp (ha' ▸ mem_singleton_self a)).1
  have hanA : a ∉ A := fun hA ↦ (mem_sdiff.mp (ha' ▸ mem_singleton_self a)).2 (mem_inter.mpr ⟨hA, haB⟩)
  have hAB : A ∩ B = A.erase x := by
    ext z; simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hzA, hzB⟩; exact ⟨fun hzx ↦ hxnB (hzx ▸ hzB), hzA⟩
    · rintro ⟨hznx, hzA⟩
      refine ⟨hzA, ?_⟩
      by_contra hznB
      have : z ∈ A \ (A ∩ B) := mem_sdiff.mpr ⟨hzA, fun hI ↦ hznB (mem_inter.mp hI).2⟩
      rw [hx, mem_singleton] at this
      exact hznx this
  have hBeq : B = insert a (A.erase x) := by
    calc B = (B \ (A ∩ B)) ∪ (A ∩ B) := (sdiff_union_of_subset inter_subset_right).symm
      _ = {a} ∪ A.erase x := by rw [ha', hAB]
      _ = insert a (A.erase x) := singleton_union a (A.erase x)
  exact ⟨a, mem_complSet.mpr hanA, x, hxA, hBeq⟩

/-- Two neighbors of `A` in different rows AND different columns do NOT conflict. -/
private lemma not_conflict_of_diff_row_col {n k : ℕ} (hk : 2 ≤ k) {A : Finset (Fin n)}
    (hA : A.card = k - 1) {a₁ a₂ x₁ x₂ : Fin n}
    (ha₁ : a₁ ∉ A) (ha₂ : a₂ ∉ A) (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (ha : a₁ ≠ a₂) (hx : x₁ ≠ x₂) :
    ¬ conflict k (insert a₁ (A.erase x₁)) (insert a₂ (A.erase x₂)) := by
  intro hc
  have hsub : insert a₁ (A.erase x₁) ∩ insert a₂ (A.erase x₂) ⊆ (A.erase x₁).erase x₂ := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_inter.mp hy
    rcases mem_insert.mp h1 with rfl | h1'
    · rcases mem_insert.mp h2 with h2' | h2'
      · exact False.elim (ha h2')
      · exact False.elim (ha₁ (mem_erase.mp h2').2)
    · rcases mem_insert.mp h2 with rfl | h2'
      · exact False.elim (ha₂ (mem_erase.mp h1').2)
      · exact mem_erase.mpr ⟨(mem_erase.mp h2').1, h1'⟩
  have hk3 : 3 ≤ k := by
    have hpair : ({x₁, x₂} : Finset (Fin n)) ⊆ A := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have h2 := card_le_card hpair
    rw [card_pair hx, hA] at h2; omega
  have hcard : ((A.erase x₁).erase x₂).card = k - 3 := by
    have hx2' : x₂ ∈ A.erase x₁ := mem_erase.mpr ⟨hx.symm, hx₂⟩
    rw [card_erase_of_mem hx2', card_erase_of_mem hx₁, hA]; omega
  have hle := card_le_card hsub
  have := hc.2
  omega

/-- If every two pairs in a nonempty `S` agree in coordinate 1 or coordinate 2, then all pairs in
`S` share a common coordinate 1 or share a common coordinate 2. -/
private lemma pair_star_or_col {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (hSne : S.Nonempty)
    (hS : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2) :
    (∃ a, ∀ p ∈ S, p.1 = a) ∨ (∃ b, ∀ p ∈ S, p.2 = b) := by
  obtain ⟨⟨a0, b0⟩, h0⟩ := hSne
  by_cases ha : ∀ p ∈ S, p.1 = a0
  · exact Or.inl ⟨a0, ha⟩
  · right
    push Not at ha
    obtain ⟨⟨a1, b1⟩, h1, ha1⟩ := ha
    have hb1 : b1 = b0 := by
      rcases hS ⟨a1, b1⟩ h1 ⟨a0, b0⟩ h0 with h | h
      · exact False.elim (ha1 h)
      · exact h
    refine ⟨b0, fun ⟨a, b⟩ hab ↦ ?_⟩
    rcases hS ⟨a, b⟩ hab ⟨a0, b0⟩ h0 with ha0 | hb0
    · rcases hS ⟨a, b⟩ hab ⟨a1, b1⟩ h1 with ha' | hb'
      · exact False.elim (ha1 (ha'.symm.trans ha0))
      · exact hb'.trans hb1
    · exact hb0

/-- Covering a column `{insert a (A.erase x0) | a ∈ O}` with at most `⌈|O|/2⌉` `k`-sets (so `≤ 2`
when `|O| = 4`). -/
private lemma pair_cover_col {n k : ℕ} (hk : 2 ≤ k) {A : Finset (Fin n)} (hA : A.card = k - 1)
    {x0 : Fin n} (hx0 : x0 ∈ A) (O : Finset (Fin n)) (hO : O ⊆ complSet A) :
    ∃ C : Finset (Finset (Fin n)),
      (∀ Q ∈ C, Q.card = k) ∧
      (∀ a ∈ O, ∃ Q ∈ C, insert a (A.erase x0) ⊆ Q) ∧
      2 * C.card ≤ O.card + 1 := by
  induction O using Finset.strongInductionOn with
  | _ O ih =>
    rcases O.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩
    rcases (O.erase a).eq_empty_or_nonempty with h1 | ⟨b, hb⟩
    · have hanA : a ∉ A := mem_complSet.mp (hO ha)
      refine ⟨{insert a A}, ?_, ?_, ?_⟩
      · intro Q hQ; rw [mem_singleton.mp hQ, card_insert_of_notMem hanA, hA]; omega
      · intro z hz
        have hza : z = a := by
          by_contra hne
          have : z ∈ O.erase a := mem_erase.mpr ⟨hne, hz⟩
          rw [h1] at this; simp at this
        rw [hza]
        exact ⟨insert a A, mem_singleton_self _, insert_subset_insert a (erase_subset x0 A)⟩
      · rw [card_singleton]
        have : 1 ≤ O.card := card_pos.mpr ⟨a, ha⟩
        omega
    · have hab : b ≠ a := (mem_erase.mp hb).1
      have hbO : b ∈ O := (mem_erase.mp hb).2
      have hanA : a ∉ A := mem_complSet.mp (hO ha)
      have hbnA : b ∉ A := mem_complSet.mp (hO hbO)
      let O' := (O.erase a).erase b
      have hO'sub : O' ⊂ O := (erase_ssubset hb).trans (erase_ssubset ha)
      have hO'card : O'.card + 2 = O.card := by
        unfold O'
        rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hb, card_erase_add_one ha]
      obtain ⟨C', hC'u, hC'cov, hC'sz⟩ := ih O' hO'sub (hO'sub.1.trans hO)
      let Qab : Finset (Fin n) := insert a (insert b (A.erase x0))
      have hQab : Qab.card = k := by
        have h1 : a ∉ insert b (A.erase x0) := by
          intro h; rcases mem_insert.mp h with h' | h'
          · exact hab h'.symm
          · exact hanA (mem_erase.mp h').2
        have h2 : b ∉ A.erase x0 := fun h ↦ hbnA (mem_erase.mp h).2
        unfold Qab
        rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_erase_of_mem hx0, hA]
        omega
      refine ⟨insert Qab C', ?_, ?_, ?_⟩
      · intro Q hQ; rcases mem_insert.mp hQ with rfl | hQ'
        · exact hQab
        · exact hC'u Q hQ'
      · intro z hz
        by_cases hza : z = a
        · rw [hza]
          exact ⟨Qab, mem_insert_self _ _, insert_subset_insert a (subset_insert b (A.erase x0))⟩
        by_cases hzb : z = b
        · rw [hzb]
          exact ⟨Qab, mem_insert_self _ _, subset_insert a (insert b (A.erase x0))⟩
        obtain ⟨Q, hQ, hsub⟩ := hC'cov z (mem_erase.mpr ⟨hzb, mem_erase.mpr ⟨hza, hz⟩⟩)
        exact ⟨Q, mem_insert_of_mem hQ, hsub⟩
      · have := card_insert_le Qab C'
        omega

/-- Number of `j`-subsets of `S` containing a given `a ∈ S` is `(S.card - 1).choose (j - 1)`. -/
private lemma card_powersetCard_filter_mem {α : Type*} [DecidableEq α]
    (S : Finset α) {a : α} (ha : a ∈ S) {j : ℕ} (hj : 1 ≤ j) :
    ((S.powersetCard j).filter fun O ↦ a ∈ O).card = (S.card - 1).choose (j - 1) := by
  have hbij : ((S.powersetCard j).filter fun O ↦ a ∈ O).card =
      ((S.erase a).powersetCard (j - 1)).card := by
    refine card_bij (fun O _ ↦ O.erase a) ?_ ?_ ?_
    · intro O hO
      obtain ⟨hOp, haO⟩ := mem_filter.mp hO
      obtain ⟨hOS, hOj⟩ := mem_powersetCard.mp hOp
      refine mem_powersetCard.mpr ⟨erase_subset_erase a hOS, ?_⟩
      rw [card_erase_of_mem haO, hOj]
    · intro O₁ hO₁ O₂ hO₂ heq
      have h1 : a ∈ O₁ := (mem_filter.mp hO₁).2
      have h2 : a ∈ O₂ := (mem_filter.mp hO₂).2
      rw [← insert_erase h1, ← insert_erase h2, heq]
    · intro O' hO'
      obtain ⟨hO'sub, hO'card⟩ := mem_powersetCard.mp hO'
      have hanO' : a ∉ O' := fun h ↦ (mem_erase.mp (hO'sub h)).1 rfl
      refine ⟨insert a O', mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self a O'⟩,
        erase_insert hanO'⟩
      · exact insert_subset ha (hO'sub.trans (erase_subset a S))
      · rw [card_insert_of_notMem hanO', hO'card]; omega
  rw [hbij, card_powersetCard, card_erase_of_mem ha]

/-- Absorption identity `s * (s - 1).choose (j - 1) = j * s.choose j` for `1 ≤ s`, `1 ≤ j`. -/
private lemma mul_choose_pred {s j : ℕ} (hs : 1 ≤ s) (hj : 1 ≤ j) :
    s * (s - 1).choose (j - 1) = j * s.choose j := by
  have haux : ∀ m i : ℕ, (m + 1) * m.choose i = (i + 1) * (m + 1).choose (i + 1) := by
    intro m
    induction m with
    | zero =>
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.choose_eq_zero_of_lt (by omega : 0 < i + 1),
          Nat.choose_eq_zero_of_lt (by omega : 1 < i + 1 + 1)]
        simp
    | succ m ih =>
      intro i
      cases i with
      | zero => simp
      | succ i =>
        have h1 := ih i
        have h2 := ih (i + 1)
        rw [Nat.choose_succ_succ (m + 1) (i + 1)]
        rw [Nat.choose_succ_succ m i] at h1 ⊢
        linarith
  rcases s with _ | m; · omega
  rcases j with _ | i; · omega
  exact haux m i

/-- Exact fraction bound for light choices (`2`-subsets of `S` with `|S| ≥ h - 3`, `h ≥ 6`). -/
private lemma light_filter_bounds {α : Type*} [DecidableEq α]
    {h : ℕ} (hh : 6 ≤ h) (S : Finset α) (hS : h - 3 ≤ S.card) (a : α) :
    (h - 3) * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card ≤ 2 * (S.powersetCard 2).card ∧
    h * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card ≤ 4 * (S.powersetCard 2).card := by
  have hSpos : 1 ≤ S.card := by omega
  have h1 : (h - 3) * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card ≤
      2 * (S.powersetCard 2).card := by
    by_cases ha : a ∈ S
    · rw [card_powersetCard_filter_mem S ha (by omega), card_powersetCard]
      calc (h - 3) * (S.card - 1).choose 1
          ≤ S.card * (S.card - 1).choose 1 := Nat.mul_le_mul_right _ hS
        _ = 2 * S.card.choose 2 := mul_choose_pred (j := 2) hSpos (by omega)
    · have hempty : ((S.powersetCard 2).filter fun O ↦ a ∈ O) = ∅ := by
        rw [filter_eq_empty_iff]
        intro O hO haO
        exact ha ((mem_powersetCard.mp hO).1 haO)
      rw [hempty, card_empty]; simp
  refine ⟨h1, ?_⟩
  have h2 : (h - 3) * (h * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card) ≤
      (h - 3) * (4 * (S.powersetCard 2).card) := by
    calc (h - 3) * (h * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card)
        = h * ((h - 3) * ((S.powersetCard 2).filter fun O ↦ a ∈ O).card) := by ring
      _ ≤ h * (2 * (S.powersetCard 2).card) := Nat.mul_le_mul_left h h1
      _ = (2 * h) * (S.powersetCard 2).card := by ring
      _ ≤ (4 * (h - 3)) * (S.powersetCard 2).card := Nat.mul_le_mul_right _ (by omega)
      _ = (h - 3) * (4 * (S.powersetCard 2).card) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Exact fraction bound for heavy choices (`4`-subsets of `S` with `|S| = h ≥ 6`). -/
private lemma heavy_filter_bound {α : Type*} [DecidableEq α]
    {h : ℕ} (hh : 6 ≤ h) (S : Finset α) (hS : S.card = h) (a : α) :
    h * ((S.powersetCard 4).filter fun O ↦ a ∈ O).card ≤ 4 * (S.powersetCard 4).card := by
  by_cases ha : a ∈ S
  · rw [card_powersetCard_filter_mem S ha (by omega), card_powersetCard, hS]
    exact le_of_eq (mul_choose_pred (by omega) (by omega))
  · have hempty : ((S.powersetCard 4).filter fun O ↦ a ∈ O) = ∅ := by
      rw [filter_eq_empty_iff]
      intro O hO haO
      exact ha ((mem_powersetCard.mp hO).1 haO)
    rw [hempty, card_empty]; simp

/-- Two-coordinate product bound on `Fintype.piFinset`. -/
private lemma piFinset_card_bound_two {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {T Sub : ι → Finset β} {i j : ι} (hij : i ≠ j)
    (heq : ∀ k, k ≠ i → k ≠ j → Sub k = T k)
    {c₁ d₁ c₂ d₂ : ℕ}
    (h₁ : c₁ * (Sub i).card ≤ d₁ * (T i).card)
    (h₂ : c₂ * (Sub j).card ≤ d₂ * (T j).card) :
    (c₁ * c₂) * (Fintype.piFinset Sub).card ≤ (d₁ * d₂) * (Fintype.piFinset T).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  have hrest :
      ∏ k ∈ (univ.erase i).erase j, (Sub k).card = ∏ k ∈ (univ.erase i).erase j, (T k).card := by
    refine prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [heq k hki hkj]
  have hpS : ∏ k : ι, (Sub k).card =
      (Sub i).card * ((Sub j).card * ∏ k ∈ (univ.erase i).erase j, (Sub k).card) := by
    rw [← mul_prod_erase univ (fun k ↦ (Sub k).card) (mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ (Sub k).card) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  have hpT : ∏ k : ι, (T k).card =
      (T i).card * ((T j).card * ∏ k ∈ (univ.erase i).erase j, (T k).card) := by
    rw [← mul_prod_erase univ (fun k ↦ (T k).card) (mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ (T k).card) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  rw [hpS, hpT, hrest]
  calc (c₁ * c₂) * ((Sub i).card * ((Sub j).card * ∏ k ∈ (univ.erase i).erase j, (T k).card))
      = (c₁ * (Sub i).card) * (c₂ * (Sub j).card) * ∏ k ∈ (univ.erase i).erase j, (T k).card := by ring
    _ ≤ (d₁ * (T i).card) * (d₂ * (T j).card) * ∏ k ∈ (univ.erase i).erase j, (T k).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = (d₁ * d₂) * ((T i).card * ((T j).card * ∏ k ∈ (univ.erase i).erase j, (T k).card)) := by ring

/-- Three-coordinate product bound on `Fintype.piFinset`. -/
private lemma piFinset_card_bound_three {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {T Sub : ι → Finset β} {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (heq : ∀ k, k ≠ i → k ≠ j → k ≠ l → Sub k = T k)
    {c₁ d₁ c₂ d₂ c₃ d₃ : ℕ}
    (h₁ : c₁ * (Sub i).card ≤ d₁ * (T i).card)
    (h₂ : c₂ * (Sub j).card ≤ d₂ * (T j).card)
    (h₃ : c₃ * (Sub l).card ≤ d₃ * (T l).card) :
    (c₁ * c₂ * c₃) * (Fintype.piFinset Sub).card ≤
      (d₁ * d₂ * d₃) * (Fintype.piFinset T).card := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset]
  let R := ((univ.erase i).erase j).erase l
  have hrest : ∏ k ∈ R, (Sub k).card = ∏ k ∈ R, (T k).card := by
    refine prod_congr rfl fun k hk ↦ ?_
    have hkl : k ≠ l := (mem_erase.mp hk).1
    have hkj : k ≠ j := (mem_erase.mp (mem_erase.mp hk).2).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk).2).2).1
    rw [heq k hki hkj hkl]
  have hl_mem : l ∈ (univ.erase i).erase j :=
    mem_erase.mpr ⟨hjl.symm, mem_erase.mpr ⟨hil.symm, mem_univ l⟩⟩
  have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hpS : ∏ k : ι, (Sub k).card =
      (Sub i).card * ((Sub j).card * ((Sub l).card * ∏ k ∈ R, (Sub k).card)) := by
    rw [← mul_prod_erase univ (fun k ↦ (Sub k).card) (mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ (Sub k).card) hj_mem,
      ← mul_prod_erase ((univ.erase i).erase j) (fun k ↦ (Sub k).card) hl_mem]
  have hpT : ∏ k : ι, (T k).card =
      (T i).card * ((T j).card * ((T l).card * ∏ k ∈ R, (T k).card)) := by
    rw [← mul_prod_erase univ (fun k ↦ (T k).card) (mem_univ i),
      ← mul_prod_erase (univ.erase i) (fun k ↦ (T k).card) hj_mem,
      ← mul_prod_erase ((univ.erase i).erase j) (fun k ↦ (T k).card) hl_mem]
  rw [hpS, hpT, hrest]
  calc (c₁ * c₂ * c₃) * ((Sub i).card * ((Sub j).card * ((Sub l).card * ∏ k ∈ R, (T k).card)))
      = ((c₁ * (Sub i).card) * (c₂ * (Sub j).card) * (c₃ * (Sub l).card)) * ∏ k ∈ R, (T k).card := by
        ring
    _ ≤ ((d₁ * (T i).card) * (d₂ * (T j).card) * (d₃ * (T l).card)) * ∏ k ∈ R, (T k).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃)
    _ = (d₁ * d₂ * d₃) * ((T i).card * ((T j).card * ((T l).card * ∏ k ∈ R, (T k).card))) := by
        ring

/-! ## Section 2: Heavy-Heavy No-Common-Neighbor Lemma -/

/-- The private neighbors of `A ∈ P` in `G`: members of `G \ P` conflicting ONLY with `A` in `P`. -/
def privOf (k : ℕ) {n : ℕ} (G P : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (G \ P).filter fun X ↦ conflict k A X ∧ ∀ C ∈ P, C ≠ A → ¬ conflict k C X

private lemma mem_privOf {n k : ℕ} {G P : Finset (Finset (Fin n))} {A X : Finset (Fin n)} :
    X ∈ privOf k G P A ↔
      X ∈ G \ P ∧ conflict k A X ∧ ∀ C ∈ P, C ≠ A → ¬ conflict k C X := by
  simp [privOf, mem_filter]

/-- **Heavy-Heavy Lemma:** Suppose `P ⊆ G` is a maximum `k`-packing and `Q ∈ G \ P` has EXACTLY
two packing neighbors `A, B ∈ P`. If both `A` and `B` are heavy (`≥ 4` private neighbors lying in
columns `xA ∈ A`, `xB ∈ B`), then `Q` CANNOT avoid both special columns (`xA ∈ Q` and `xB ∈ Q` is
impossible — otherwise `A', B', Q` replace `A, B` to enlarge `P`). -/
theorem heavy_heavy_impossible {n k : ℕ} (hk : 2 ≤ k)
    {G P : Finset (Finset (Fin n))} (hG : ∀ X ∈ G, X.card = k - 1)
    (hPG : P ⊆ G) (hPpack : Packing k P) (hPmax : PackingBound k G P.card)
    {A B Q : Finset (Fin n)} (hAP : A ∈ P) (hBP : B ∈ P) (hAB : A ≠ B)
    (hQG : Q ∈ G) (hQnP : Q ∉ P)
    (hQnbrs : ∀ C ∈ P, conflict k C Q ↔ C = A ∨ C = B)
    {xA xB : Fin n} (hxA : xA ∈ A) (hxB : xB ∈ B)
    (hprivA_card : 4 ≤ (privOf k G P A).card)
    (hprivB_card : 4 ≤ (privOf k G P B).card)
    (hprivA_col : ∀ X ∈ privOf k G P A, ∃ a ∈ complSet A, X = insert a (A.erase xA))
    (hprivB_col : ∀ X ∈ privOf k G P B, ∃ b ∈ complSet B, X = insert b (B.erase xB))
    (hxAQ : xA ∈ Q) (hxBQ : xB ∈ Q) : False := by
  have hAQ : conflict k A Q := (hQnbrs A hAP).mpr (Or.inl rfl)
  have hBQ : conflict k B Q := (hQnbrs B hBP).mpr (Or.inr rfl)
  obtain ⟨aQ, haQ_c, yA, hyA, hQ_A⟩ := conflict_rep hk (hG A (hPG hAP)) (hG Q hQG) hAQ
  obtain ⟨bQ, hbQ_c, yB, hyB, hQ_B⟩ := conflict_rep hk (hG B (hPG hBP)) (hG Q hQG) hBQ
  have hxA_ne_yA : xA ≠ yA := by
    intro heq
    rw [heq, hQ_A, mem_insert] at hxAQ
    rcases hxAQ with h | h
    · exact mem_complSet.mp haQ_c (h ▸ hyA)
    · exact (mem_erase.mp h).1 rfl
  have hxB_ne_yB : xB ≠ yB := by
    intro heq
    rw [heq, hQ_B, mem_insert] at hxBQ
    rcases hxBQ with h | h
    · exact mem_complSet.mp hbQ_c (h ▸ hyB)
    · exact (mem_erase.mp h).1 rfl
  -- Step 1: Pick `A' ∈ privOf k G P A` non-conflicting with `Q` (at most 1 element of `privOf A`
  -- has row `aQ`, since `xA ≠ yA`).
  let badA : Finset (Finset (Fin n)) := {insert aQ (A.erase xA)}
  have hA'_ex : (privOf k G P A \ badA).Nonempty := by
    have hcard : 3 ≤ (privOf k G P A \ badA).card := by
      have := card_sdiff_add_card_inter (privOf k G P A) badA
      have hi : (privOf k G P A ∩ badA).card ≤ badA.card := card_le_card inter_subset_right
      have hb : badA.card = 1 := card_singleton _
      omega
    exact card_pos.mp (by omega)
  obtain ⟨A', hA'mem⟩ := hA'_ex
  obtain ⟨hA'priv, hA'nbad⟩ := mem_sdiff.mp hA'mem
  obtain ⟨a', ha'_c, hA'eq⟩ := hprivA_col A' hA'priv
  have ha'_ne : a' ≠ aQ := fun h ↦ hA'nbad (mem_singleton.mpr (by rw [hA'eq, h]))
  have hA'nQ : ¬ conflict k A' Q := by
    rw [hA'eq, hQ_A]
    exact not_conflict_of_diff_row_col hk (hG A (hPG hAP))
      (mem_complSet.mp ha'_c) (mem_complSet.mp haQ_c) hxA hyA ha'_ne hxA_ne_yA
  have hA'G : A' ∈ G := (mem_sdiff.mp (mem_privOf.mp hA'priv).1).1
  have hA'nP : A' ∉ P := (mem_sdiff.mp (mem_privOf.mp hA'priv).1).2
  have hA'only : ∀ C ∈ P, C ≠ A → ¬ conflict k C A' := (mem_privOf.mp hA'priv).2.2
  have hA'neB : A' ≠ B := fun h ↦ hA'nP (h ▸ hBP)
  have hA'interB : (A' ∩ B).card + 2 < k := by
    by_contra h
    exact hA'only B hBP hAB.symm ⟨hA'neB.symm, by rwa [inter_comm]⟩
  -- Step 2: At most 1 member of `privOf B` conflicts with `Q`, and at most 2 conflict with `A'`.
  let badBQ : Finset (Finset (Fin n)) := {insert bQ (B.erase xB)}
  let confBA' : Finset (Finset (Fin n)) := (privOf k G P B).filter fun B' ↦ conflict k B' A'
  have hconfBA'_card : confBA'.card ≤ 2 := by
    by_cases hlt : (A' ∩ B).card + 3 < k
    · -- No `B' = insert b (B.erase xB)` can share `k - 2` vertices with `A'`!
      have hempty : confBA' = ∅ := by
        rw [filter_eq_empty_iff]
        intro B' hB' hc
        obtain ⟨b, _, hB'eq⟩ := hprivB_col B' hB'
        have hsub : B' ∩ A' ⊆ insert b (A' ∩ B) := by
          intro z hz
          obtain ⟨hzB', hzA'⟩ := mem_inter.mp hz
          rw [hB'eq, mem_insert] at hzB'
          rcases hzB' with rfl | hzBe
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hzA', (mem_erase.mp hzBe).2⟩)
        have hle := card_le_card hsub
        have hci := card_insert_le b (A' ∩ B)
        have := hc.2
        omega
      rw [hempty, card_empty]; omega
    · -- `(A' ∩ B).card = k - 3`, so `(A' \ B).card = 2`, and every `B' ∈ confBA'` has its added
      -- element `b ∈ A' \ B`!
      have hAB3 : (A' ∩ B).card = k - 3 := by omega
      have hsd2 : (A' \ B).card = 2 := by
        have h1 : A' \ B = A' \ (A' ∩ B) := by ext z; simp
        rw [h1, card_sdiff_of_subset inter_subset_left, hG A' hA'G, hAB3]; omega
      have hsub : confBA' ⊆ (A' \ B).image fun b ↦ insert b (B.erase xB) := by
        intro B' hB'
        obtain ⟨hB'priv, hB'c⟩ := mem_filter.mp hB'
        obtain ⟨b, hb_c, hB'eq⟩ := hprivB_col B' hB'priv
        have hbnB : b ∉ B := mem_complSet.mp hb_c
        have hbA' : b ∈ A' := by
          by_contra hbnA'
          have hI : B' ∩ A' ⊆ A' ∩ B := by
            intro z hz
            obtain ⟨hzB', hzA'⟩ := mem_inter.mp hz
            rw [hB'eq, mem_insert] at hzB'
            rcases hzB' with rfl | hzBe
            · exact False.elim (hbnA' hzA')
            · exact mem_inter.mpr ⟨hzA', (mem_erase.mp hzBe).2⟩
          have hle := card_le_card hI
          have := hB'c.2
          omega
        exact mem_image.mpr ⟨b, mem_sdiff.mpr ⟨hbA', hbnB⟩, hB'eq.symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq hsd2))
  -- Step 3: Pick `B' ∈ privOf k G P B \ (badBQ ∪ confBA')` (size ≥ 4 - 3 = 1).
  have hB'_ex : (privOf k G P B \ (badBQ ∪ confBA')).Nonempty := by
    have hcard : 1 ≤ (privOf k G P B \ (badBQ ∪ confBA')).card := by
      have hs := card_sdiff_add_card_inter (privOf k G P B) (badBQ ∪ confBA')
      have hi : (privOf k G P B ∩ (badBQ ∪ confBA')).card ≤ (badBQ ∪ confBA').card :=
        card_le_card inter_subset_right
      have hu := card_union_le badBQ confBA'
      have hb : badBQ.card = 1 := card_singleton _
      omega
    exact card_pos.mp (by omega)
  obtain ⟨B', hB'mem⟩ := hB'_ex
  obtain ⟨hB'priv, hB'nbad⟩ := mem_sdiff.mp hB'mem
  have hB'nbadQ : B' ∉ badBQ := fun h ↦ hB'nbad (mem_union_left confBA' h)
  have hB'nconfA' : ¬ conflict k B' A' := fun h ↦ hB'nbad (mem_union_right badBQ (mem_filter.mpr ⟨hB'priv, h⟩))
  obtain ⟨b', hb'_c, hB'eq⟩ := hprivB_col B' hB'priv
  have hb'_ne : b' ≠ bQ := fun h ↦ hB'nbadQ (mem_singleton.mpr (by rw [hB'eq, h]))
  have hB'nQ : ¬ conflict k B' Q := by
    rw [hB'eq, hQ_B]
    exact not_conflict_of_diff_row_col hk (hG B (hPG hBP))
      (mem_complSet.mp hb'_c) (mem_complSet.mp hbQ_c) hxB hyB hb'_ne hxB_ne_yB
  have hB'G : B' ∈ G := (mem_sdiff.mp (mem_privOf.mp hB'priv).1).1
  have hB'nP : B' ∉ P := (mem_sdiff.mp (mem_privOf.mp hB'priv).1).2
  have hB'only : ∀ C ∈ P, C ≠ B → ¬ conflict k C B' := (mem_privOf.mp hB'priv).2.2
  -- Step 4: Form `P' := insert A' (insert B' (insert Q ((P.erase A).erase B)))` of size `P.card + 1`.
  have hA'neQ : A' ≠ Q := by
    intro heq; rw [heq] at hA'only; exact hA'only B hBP hAB.symm hBQ
  have hB'neQ : B' ≠ Q := by
    intro heq; rw [heq] at hB'only; exact hB'only A hAP hAB hAQ
  have hA'neB' : A' ≠ B' := by
    intro heq
    have hAA' : conflict k A A' := (mem_privOf.mp hA'priv).2.1
    rw [heq] at hAA'
    exact hB'only A hAP hAB hAA'
  let P0 : Finset (Finset (Fin n)) := (P.erase A).erase B
  let P' : Finset (Finset (Fin n)) := insert A' (insert B' (insert Q P0))
  have hP0sub : P0 ⊆ P := (erase_subset B _).trans (erase_subset A P)
  have hP'G : P' ⊆ G := by
    intro X hX
    simp only [P', mem_insert] at hX
    rcases hX with rfl | rfl | rfl | hX0
    · exact hA'G
    · exact hB'G
    · exact hQG
    · exact hPG (hP0sub hX0)
  have hnot_conf_iff : ∀ X Y : Finset (Fin n), X ≠ Y → ¬ conflict k X Y → (X ∩ Y).card + 2 < k := by
    intro X Y hne hnc
    by_contra h; exact hnc ⟨hne, h⟩
  have hP'pack : Packing k P' := by
    intro X hX Y hY hne
    simp only [P', mem_insert] at hX hY
    rcases hX with hX | hX | hX | hX0 <;> rcases hY with hY | hY | hY | hY0
    · rw [hX, hY] at hne; exact False.elim (hne rfl)
    · rw [hX, hY, inter_comm]; exact hnot_conf_iff B' A' hA'neB'.symm hB'nconfA'
    · rw [hX, hY]; exact hnot_conf_iff A' Q hA'neQ hA'nQ
    · rw [hX] at hne ⊢
      have hYneA : Y ≠ A := (mem_erase.mp (mem_erase.mp hY0).2).1
      rw [inter_comm]; exact hnot_conf_iff Y A' hne.symm (hA'only Y (hP0sub hY0) hYneA)
    · rw [hX, hY]; exact hnot_conf_iff B' A' hA'neB'.symm hB'nconfA'
    · rw [hX, hY] at hne; exact False.elim (hne rfl)
    · rw [hX, hY]; exact hnot_conf_iff B' Q hB'neQ hB'nQ
    · rw [hX] at hne ⊢
      have hYneB : Y ≠ B := (mem_erase.mp hY0).1
      rw [inter_comm]; exact hnot_conf_iff Y B' hne.symm (hB'only Y (hP0sub hY0) hYneB)
    · rw [hX, hY, inter_comm]; exact hnot_conf_iff A' Q hA'neQ hA'nQ
    · rw [hX, hY, inter_comm]; exact hnot_conf_iff B' Q hB'neQ hB'nQ
    · rw [hX, hY] at hne; exact False.elim (hne rfl)
    · rw [hX] at hne ⊢
      have hYneA : Y ≠ A := (mem_erase.mp (mem_erase.mp hY0).2).1
      have hYneB : Y ≠ B := (mem_erase.mp hY0).1
      rw [inter_comm]
      exact hnot_conf_iff Y Q hne.symm fun hc ↦ by
        rcases (hQnbrs Y (hP0sub hY0)).mp hc with rfl | rfl
        · exact hYneA rfl
        · exact hYneB rfl
    · rw [hY] at hne ⊢
      have hXneA : X ≠ A := (mem_erase.mp (mem_erase.mp hX0).2).1
      exact hnot_conf_iff X A' hne (hA'only X (hP0sub hX0) hXneA)
    · rw [hY] at hne ⊢
      have hXneB : X ≠ B := (mem_erase.mp hX0).1
      exact hnot_conf_iff X B' hne (hB'only X (hP0sub hX0) hXneB)
    · rw [hY] at hne ⊢
      have hXneA : X ≠ A := (mem_erase.mp (mem_erase.mp hX0).2).1
      have hXneB : X ≠ B := (mem_erase.mp hX0).1
      exact hnot_conf_iff X Q hne fun hc ↦ by
        rcases (hQnbrs X (hP0sub hX0)).mp hc with rfl | rfl
        · exact hXneA rfl
        · exact hXneB rfl
    · exact hPpack X (hP0sub hX0) Y (hP0sub hY0) hne
  have hP0card : P0.card + 2 = P.card := by
    have hBP' : B ∈ P.erase A := mem_erase.mpr ⟨hAB.symm, hBP⟩
    unfold P0
    rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hBP', card_erase_add_one hAP]
  have hP'card : P'.card = P.card + 1 := by
    have hQn0 : Q ∉ P0 := fun h ↦ hQnP (hP0sub h)
    have hB'n0 : B' ∉ insert Q P0 := by
      simp only [mem_insert, not_or]
      exact ⟨hB'neQ, fun h ↦ hB'nP (hP0sub h)⟩
    have hA'n0 : A' ∉ insert B' (insert Q P0) := by
      simp only [mem_insert, not_or]
      exact ⟨hA'neB', hA'neQ, fun h ↦ hA'nP (hP0sub h)⟩
    unfold P'
    rw [card_insert_of_notMem hA'n0, card_insert_of_notMem hB'n0, card_insert_of_notMem hQn0]
    omega
  have hle := hPmax P' hP'G hP'pack
  omega

/-! ## Section 3: Exact Finite Face-Omission Double Counting & Quadratic Cone Theorems -/

/-- Structural dichotomy for the private neighbors of any `A ∈ P` in a maximum `k`-packing `P`:
- Either **light**: there is a subset `banned ⊆ complSet A` of card `≤ 3` containing the row of
  every `X ∈ privOf k G P A`, OR
- **Heavy**: `4 ≤ (privOf k G P A).card` and all `X ∈ privOf k G P A` lie in a single column
  `xA ∈ A`. -/
private lemma priv_light_or_heavy {n k : ℕ} (hk : 2 ≤ k)
    {G P : Finset (Finset (Fin n))} (hG : ∀ X ∈ G, X.card = k - 1)
    (hPG : P ⊆ G) (hPpack : Packing k P) (hPmax : PackingBound k G P.card)
    {A : Finset (Fin n)} (hAP : A ∈ P) :
    (∃ banned ⊆ complSet A, banned.card ≤ 3 ∧
      ∀ X ∈ privOf k G P A, ∃ a ∈ banned, ∃ x ∈ A, X = insert a (A.erase x)) ∨
    (4 ≤ (privOf k G P A).card ∧ ∃ xA ∈ A,
      ∀ X ∈ privOf k G P A, ∃ a ∈ complSet A, X = insert a (A.erase xA)) := by
  classical
  have hAc : A.card = k - 1 := hG A (hPG hAP)
  -- Any two distinct private neighbors of `A` must conflict (else they replace `A` in `P`).
  have hpriv_clique : ∀ X₁ ∈ privOf k G P A, ∀ X₂ ∈ privOf k G P A, X₁ ≠ X₂ →
      conflict k X₁ X₂ := by
    intro X₁ hX₁ X₂ hX₂ hne
    by_contra hnc
    have hlt : (X₁ ∩ X₂).card + 2 < k := by by_contra h; exact hnc ⟨hne, h⟩
    have h1G : X₁ ∈ G := (mem_sdiff.mp (mem_privOf.mp hX₁).1).1
    have h1nP : X₁ ∉ P := (mem_sdiff.mp (mem_privOf.mp hX₁).1).2
    have h1o : ∀ C ∈ P, C ≠ A → ¬ conflict k C X₁ := (mem_privOf.mp hX₁).2.2
    have h2G : X₂ ∈ G := (mem_sdiff.mp (mem_privOf.mp hX₂).1).1
    have h2nP : X₂ ∉ P := (mem_sdiff.mp (mem_privOf.mp hX₂).1).2
    have h2o : ∀ C ∈ P, C ≠ A → ¬ conflict k C X₂ := (mem_privOf.mp hX₂).2.2
    let P' := insert X₁ (insert X₂ (P.erase A))
    have hP'G : P' ⊆ G := by
      intro Y hY; simp only [P', mem_insert] at hY
      rcases hY with rfl | rfl | hYe
      · exact h1G
      · exact h2G
      · exact hPG (mem_erase.mp hYe).2
    have hP'p : Packing k P' := by
      intro U hU V hV hUV
      simp only [P', mem_insert] at hU hV
      rcases hU with rfl | rfl | hUe <;> rcases hV with rfl | rfl | hVe
      · exact False.elim (hUV rfl)
      · exact hlt
      · obtain ⟨hVnA, hVP⟩ := mem_erase.mp hVe
        rw [inter_comm]; by_contra h; exact h1o V hVP hVnA ⟨hUV.symm, h⟩
      · rwa [inter_comm]
      · exact False.elim (hUV rfl)
      · obtain ⟨hVnA, hVP⟩ := mem_erase.mp hVe
        rw [inter_comm]; by_contra h; exact h2o V hVP hVnA ⟨hUV.symm, h⟩
      · obtain ⟨hUnA, hUP⟩ := mem_erase.mp hUe
        by_contra h; exact h1o U hUP hUnA ⟨hUV, h⟩
      · obtain ⟨hUnA, hUP⟩ := mem_erase.mp hUe
        by_contra h; exact h2o U hUP hUnA ⟨hUV, h⟩
      · exact hPpack U (mem_erase.mp hUe).2 V (mem_erase.mp hVe).2 hUV
    have hP'c : P'.card = P.card + 1 := by
      have h2ne : X₂ ∉ P.erase A := fun h ↦ h2nP (mem_erase.mp h).2
      have h1ne : X₁ ∉ insert X₂ (P.erase A) := by
        simp only [mem_insert, not_or]; exact ⟨hne, fun h ↦ h1nP (mem_erase.mp h).2⟩
      have he := card_erase_add_one hAP
      unfold P'
      rw [card_insert_of_notMem h1ne, card_insert_of_notMem h2ne]; omega
    have := hPmax P' hP'G hP'p; omega
  -- Extract row/column coordinates `(a, x)` for each `X ∈ privOf k G P A`.
  have hex_rc (X : privOf k G P A) :
      ∃ p : Fin n × Fin n, p.1 ∈ complSet A ∧ p.2 ∈ A ∧ X.val = insert p.1 (A.erase p.2) := by
    have hAX : conflict k A X.val := (mem_privOf.mp X.property).2.1
    have hXG : X.val ∈ G := (mem_sdiff.mp (mem_privOf.mp X.property).1).1
    obtain ⟨a, ha, x, hx, hXeq⟩ := conflict_rep hk hAc (hG X.val hXG) hAX
    exact ⟨(a, x), ha, hx, hXeq⟩
  choose φ hφ1 hφ2 hφeq using hex_rc
  -- If `|privOf| ≤ 3`, collect all rows of `privOf` into `banned` (size ≤ 3).
  by_cases hcard3 : (privOf k G P A).card ≤ 3
  · left
    let banned := (univ : Finset (privOf k G P A)).image fun X ↦ (φ X).1
    refine ⟨banned, ?_, ?_, ?_⟩
    · intro a ha; obtain ⟨X, _, rfl⟩ := mem_image.mp ha; exact hφ1 X
    · exact card_image_le.trans (by simpa using hcard3)
    · intro X hX
      exact ⟨(φ ⟨X, hX⟩).1, mem_image_of_mem _ (mem_univ _), (φ ⟨X, hX⟩).2, hφ2 ⟨X, hX⟩, hφeq ⟨X, hX⟩⟩
  -- Otherwise `4 ≤ |privOf|`. Apply `pair_star_or_col` to `S = image φ univ`.
  have hcard4 : 4 ≤ (privOf k G P A).card := by omega
  let S : Finset (Fin n × Fin n) := (univ : Finset (privOf k G P A)).image φ
  have hSstar : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2 := by
    intro p hp q hq
    obtain ⟨X, _, rfl⟩ := mem_image.mp hp
    obtain ⟨Y, _, rfl⟩ := mem_image.mp hq
    by_cases hXY : X.val = Y.val
    · have : X = Y := Subtype.ext hXY; rw [this]; exact Or.inl rfl
    · have hconf := hpriv_clique X.val X.property Y.val Y.property hXY
      by_contra hboth
      push Not at hboth
      rw [hφeq X, hφeq Y] at hconf
      exact not_conflict_of_diff_row_col hk hAc (mem_complSet.mp (hφ1 X)) (mem_complSet.mp (hφ1 Y))
        (hφ2 X) (hφ2 Y) hboth.1 hboth.2 hconf
  have hne : (privOf k G P A).Nonempty := card_pos.mp (by omega)
  obtain ⟨X0, hX0⟩ := hne
  have hSne : S.Nonempty := ⟨φ ⟨X0, hX0⟩, mem_image_of_mem φ (mem_univ _)⟩
  rcases pair_star_or_col S hSne hSstar with ⟨a0, ha0⟩ | ⟨x0, hx0⟩
  · left
    have ha0_c : a0 ∈ complSet A := by
      have : (φ ⟨X0, hX0⟩).1 = a0 := ha0 _ (mem_image_of_mem φ (mem_univ _))
      exact this ▸ hφ1 ⟨X0, hX0⟩
    refine ⟨{a0}, singleton_subset_iff.mpr ha0_c, by simp, fun X hX ↦ ?_⟩
    have haX : (φ ⟨X, hX⟩).1 = a0 := ha0 _ (mem_image_of_mem φ (mem_univ _))
    exact ⟨a0, mem_singleton_self a0, (φ ⟨X, hX⟩).2, hφ2 ⟨X, hX⟩, haX ▸ hφeq ⟨X, hX⟩⟩
  · right
    have hx0_A : x0 ∈ A := by
      have : (φ ⟨X0, hX0⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
      exact this ▸ hφ2 ⟨X0, hX0⟩
    refine ⟨hcard4, x0, hx0_A, fun X hX ↦ ?_⟩
    have hxX : (φ ⟨X, hX⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
    exact ⟨(φ ⟨X, hX⟩).1, hφ1 ⟨X, hX⟩, hxX ▸ hφeq ⟨X, hX⟩⟩

/-- **Quadratic Face-Omission Density Cover Bound:**
For every `r ≥ 5`, `k ≥ 2`, `(k - 1)`-uniform family `G` on `Fin (r + k)`, and maximum `k`-packing
`P ⊆ G`, there exists a `k`-set cover `C` of `G` with
`(r + 1) * (r - 2) * C.card ≤ (r + 1) * (r - 2) * (r - 1) * P.card + 8 * (G.card - P.card)`. -/
theorem quadratic_density_cover_bound {r k : ℕ} (hr : 5 ≤ r) (hk : 2 ≤ k)
    {G P : Finset (Finset (Fin (r + k)))} (hG : ∀ X ∈ G, X.card = k - 1)
    (hPG : P ⊆ G) (hPpack : Packing k P) (hPmax : PackingBound k G P.card) :
    ∃ C, Covers k C G ∧
      (r + 1) * (r - 2) * C.card ≤
        (r + 1) * (r - 2) * (r - 1) * P.card + 8 * (G.card - P.card) := by
  classical
  let h := r + 1
  have hh : 6 ≤ h := by omega
  have hh3 : h - 3 = r - 2 := by omega
  -- Empty packing forces `G = ∅`.
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · have hG0 : G = ∅ := by
      rcases G.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
      · rfl
      · have h1 := hPmax {X} (singleton_subset_iff.mpr hX)
          (fun U hU V hV hne ↦ False.elim (hne ((mem_singleton.mp hU).trans (mem_singleton.mp hV).symm)))
        simp at h1
    rw [hG0]
    exact ⟨∅, ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩, by simp⟩
  -- Classify each `A : P` as light (`isLight A`) or heavy (`¬ isLight A`).
  let isLight (A : P) : Prop :=
    ∃ banned ⊆ complSet A.val, banned.card ≤ 3 ∧
      ∀ X ∈ privOf k G P A.val, ∃ a ∈ banned, ∃ x ∈ A.val, X = insert a (A.val.erase x)
  have hheavy_spec (A : P) (hnl : ¬ isLight A) :
      4 ≤ (privOf k G P A.val).card ∧ ∃ xA ∈ A.val,
        ∀ X ∈ privOf k G P A.val, ∃ a ∈ complSet A.val, X = insert a (A.val.erase xA) := by
    rcases priv_light_or_heavy hk hG hPG hPpack hPmax A.property with hl | hh'
    · exact False.elim (hnl hl)
    · exact hh'
  -- Build per-`A` choice sets `Choices A` and base face families `baseFaces A O` (of card `≤ r - 1`).
  -- Also record `specialCol A : Option (Fin (r + k))` (`some xA` when heavy, `none` when light).
  have hbuild (A : P) :
      ∃ (Choices : Finset (Finset (Fin (r + k))))
        (faces : Finset (Fin (r + k)) → Finset (Finset (Fin (r + k))))
        (xOpt : Option (Fin (r + k))),
        Choices.Nonempty ∧
        (∀ O ∈ Choices, O ⊆ complSet A.val ∧
          (∀ B ∈ faces O, B.card = k) ∧
          (faces O).card ≤ r - 1 ∧
          (∃ B ∈ faces O, A.val ⊆ B) ∧
          (∀ X ∈ privOf k G P A.val, ∃ B ∈ faces O, X ⊆ B) ∧
          (∀ a ∈ complSet A.val, ∀ x ∈ A.val, a ∉ O →
            ∃ B ∈ faces O, insert a (A.val.erase x) ⊆ B) ∧
          (∀ xA, xOpt = some xA → ∀ a ∈ complSet A.val,
            ∃ B ∈ faces O, insert a (A.val.erase xA) ⊆ B)) ∧
        (∀ a : Fin (r + k), h * (Choices.filter fun O ↦ a ∈ O).card ≤ 4 * Choices.card) ∧
        (isLight A → ∀ a : Fin (r + k),
          (h - 3) * (Choices.filter fun O ↦ a ∈ O).card ≤ 2 * Choices.card) ∧
        (¬ isLight A → ∃ xA ∈ A.val, xOpt = some xA ∧
          4 ≤ (privOf k G P A.val).card ∧
          ∀ X ∈ privOf k G P A.val, ∃ a ∈ complSet A.val, X = insert a (A.val.erase xA)) := by
    have hAc : A.val.card = k - 1 := hG A.val (hPG A.property)
    have hcAc : (complSet A.val).card = h := by rw [complSet_card, hAc]; omega
    by_cases hl : isLight A
    · have ⟨banned, hbsub, hbcard, hbcov⟩ := hl
      let avail := complSet A.val \ banned
      have hav_sub : avail ⊆ complSet A.val := sdiff_subset
      have hav_card : h - 3 ≤ avail.card := by
        rw [card_sdiff_of_subset hbsub, hcAc]; omega
      let Choices := avail.powersetCard 2
      have hCh_ne : Choices.Nonempty := by
        refine card_pos.mp ?_
        rw [card_powersetCard]
        have : 3 ≤ avail.card := by omega
        have h3 : Nat.choose 3 2 ≤ avail.card.choose 2 := Nat.choose_le_choose 2 this
        have : Nat.choose 3 2 = 3 := by decide
        omega
      let faces (O : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
        (complSet A.val \ O).image fun b ↦ insert b A.val
      refine ⟨Choices, faces, none, hCh_ne, ?_, ?_, ?_, fun hnl ↦ False.elim (hnl hl)⟩
      · intro O hO
        obtain ⟨hOav, hO2⟩ := mem_powersetCard.mp hO
        have hOc : O ⊆ complSet A.val := hOav.trans hav_sub
        refine ⟨hOc, ?_, ?_, ?_, ?_, ?_, fun _ h ↦ by simp at h⟩
        · intro B hB
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
          rw [card_insert_of_notMem (mem_complSet.mp (mem_sdiff.mp hb).1), hAc]; omega
        · have hcard : (complSet A.val \ O).card = r - 1 := by
            rw [card_sdiff_of_subset hOc, hcAc, hO2]; omega
          exact card_image_le.trans (le_of_eq hcard)
        · have hne : (complSet A.val \ O).Nonempty := by
            refine card_pos.mp ?_
            rw [card_sdiff_of_subset hOc, hcAc, hO2]; omega
          obtain ⟨b, hb⟩ := hne
          exact ⟨insert b A.val, mem_image_of_mem _ hb, subset_insert b A.val⟩
        · intro X hX
          obtain ⟨a, ha_b, x, _, rfl⟩ := hbcov X hX
          have ha_nO : a ∉ O := fun haO ↦ (mem_sdiff.mp (hOav haO)).2 ha_b
          refine ⟨insert a A.val, mem_image_of_mem _ (mem_sdiff.mpr ⟨hbsub ha_b, ha_nO⟩), ?_⟩
          exact insert_subset_insert a (erase_subset x A.val)
        · intro a ha x _ hanO
          exact ⟨insert a A.val, mem_image_of_mem _ (mem_sdiff.mpr ⟨ha, hanO⟩),
            insert_subset_insert a (erase_subset x A.val)⟩
      · intro a; exact (light_filter_bounds hh avail hav_card a).2
      · intro _ a; exact (light_filter_bounds hh avail hav_card a).1
    · obtain ⟨hpriv4, xA, hxA, hpriv_col⟩ := hheavy_spec A hl
      let Choices := (complSet A.val).powersetCard 4
      have hCh_ne : Choices.Nonempty := by
        refine card_pos.mp ?_
        rw [card_powersetCard, hcAc]
        have h6 : Nat.choose 6 4 ≤ h.choose 4 := Nat.choose_le_choose 4 hh
        have : Nat.choose 6 4 = 15 := by decide
        omega
      let colCov (O : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
        if hO : O ⊆ complSet A.val then
          Classical.choose (pair_cover_col hk hAc hxA O hO)
        else ∅
      let faces (O : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
        ((complSet A.val \ O).image fun b ↦ insert b A.val) ∪ colCov O
      refine ⟨Choices, faces, some xA, hCh_ne, ?_, ?_, fun hl' ↦ False.elim (hl hl'),
        fun _ ↦ ⟨xA, hxA, rfl, hpriv4, hpriv_col⟩⟩
      · intro O hO
        obtain ⟨hOc, hO4⟩ := mem_powersetCard.mp hO
        have hcol_spec := Classical.choose_spec (pair_cover_col hk hAc hxA O hOc)
        have hcol_eq : colCov O = Classical.choose (pair_cover_col hk hAc hxA O hOc) := by
          simp [colCov, hOc]
        obtain ⟨hcol_u, hcol_cov, hcol_sz⟩ := hcol_spec
        have hcol_le2 : (colCov O).card ≤ 2 := by rw [hcol_eq]; omega
        refine ⟨hOc, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro B hB
          rcases mem_union.mp hB with h1 | h2
          · obtain ⟨b, hb, rfl⟩ := mem_image.mp h1
            rw [card_insert_of_notMem (mem_complSet.mp (mem_sdiff.mp hb).1), hAc]; omega
          · rw [hcol_eq] at h2; exact hcol_u B h2
        · have hcu := card_union_le ((complSet A.val \ O).image fun b ↦ insert b A.val) (colCov O)
          have hrem : (complSet A.val \ O).card = h - 4 := by
            rw [card_sdiff_of_subset hOc, hcAc, hO4]
          have him : ((complSet A.val \ O).image fun b ↦ insert b A.val).card ≤ h - 4 :=
            card_image_le.trans (le_of_eq hrem)
          change ((complSet A.val \ O).image (fun b ↦ insert b A.val) ∪ colCov O).card ≤ r - 1
          omega
        · have hne : (complSet A.val \ O).Nonempty := by
            refine card_pos.mp ?_
            rw [card_sdiff_of_subset hOc, hcAc, hO4]; omega
          obtain ⟨b, hb⟩ := hne
          exact ⟨insert b A.val, mem_union_left _ (mem_image_of_mem _ hb), subset_insert b A.val⟩
        · intro X hX
          obtain ⟨a, ha_c, rfl⟩ := hpriv_col X hX
          by_cases haO : a ∈ O
          · obtain ⟨B, hB, hsub⟩ := hcol_cov a haO
            exact ⟨B, mem_union_right _ (hcol_eq.symm ▸ hB), hsub⟩
          · exact ⟨insert a A.val, mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha_c, haO⟩)),
              insert_subset_insert a (erase_subset xA A.val)⟩
        · intro a ha x _ hanO
          exact ⟨insert a A.val, mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha, hanO⟩)),
            insert_subset_insert a (erase_subset x A.val)⟩
        · intro xA' hxA' a ha_c
          injection hxA' with hx_eq; subst hx_eq
          by_cases haO : a ∈ O
          · obtain ⟨B, hB, hsub⟩ := hcol_cov a haO
            exact ⟨B, mem_union_right _ (hcol_eq.symm ▸ hB), hsub⟩
          · exact ⟨insert a A.val, mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha_c, haO⟩)),
              insert_subset_insert a (erase_subset xA A.val)⟩
      · intro a; exact heavy_filter_bound hh (complSet A.val) hcAc a
  choose Choices faces xOpt hCh_ne hfaces_spec hheavy_bd hlight_bd hheavy_col using hbuild
  -- Finite product sample space `Ω := Fintype.piFinset Choices`.
  let Ω : Finset (∀ A : P, Finset (Fin (r + k))) := Fintype.piFinset Choices
  have hΩpos : 0 < Ω.card := by
    rw [Fintype.card_piFinset]
    exact prod_pos fun A _ ↦ card_pos.mpr (hCh_ne A)
  have hΩne : Ω.Nonempty := card_pos.mp hΩpos
  -- Base cover `Cbase ω` and uncovered remainder `Uncov ω ⊆ G \ P`.
  let Cbase (ω : ∀ A : P, Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
    (univ : Finset P).biUnion fun A ↦ faces A (ω A)
  let Uncov (ω : ∀ A : P, Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
    (G \ P).filter fun Q ↦ ¬ ∃ B ∈ Cbase ω, Q ⊆ B
  -- Key pointwise survival bound: for EVERY `Q ∈ G \ P`,
  -- `h * (h - 3) * (Ω.filter fun ω ↦ Q ∈ Uncov ω).card ≤ 8 * Ω.card`.
  have hsurv (Q : Finset (Fin (r + k))) (hQ : Q ∈ G \ P) :
      h * (h - 3) * (Ω.filter fun ω ↦ Q ∈ Uncov ω).card ≤ 8 * Ω.card := by
    obtain ⟨hQG, hQnP⟩ := mem_sdiff.mp hQ
    let SQ := Ω.filter fun ω ↦ Q ∈ Uncov ω
    -- Packing neighbors of `Q` in `P`.
    let NQ : Finset P := univ.filter fun A : P ↦ conflict k A.val Q
    -- Helper: if `A ∈ NQ` and `ω ∈ SQ`, then `row(A, Q) ∈ ω A`!
    have hrow_omitted (A : P) (hANQ : A ∈ NQ) :
        ∃ a ∈ complSet A.val, ∃ x ∈ A.val, Q = insert a (A.val.erase x) ∧
          ∀ ω ∈ SQ, a ∈ ω A := by
      have hAQ : conflict k A.val Q := (mem_filter.mp hANQ).2
      obtain ⟨a, ha_c, x, hxA, hQeq⟩ := conflict_rep hk (hG A.val (hPG A.property)) (hG Q hQG) hAQ
      refine ⟨a, ha_c, x, hxA, hQeq, fun ω hω ↦ ?_⟩
      have hωΩ : ω ∈ Ω := (mem_filter.mp hω).1
      have hQunc : ¬ ∃ B ∈ Cbase ω, Q ⊆ B := (mem_filter.mp (mem_filter.mp hω).2).2
      have hωA : ω A ∈ Choices A := Fintype.mem_piFinset.mp hωΩ A
      by_contra hanO
      obtain ⟨B, hBf, hsub⟩ := (hfaces_spec A (ω A) hωA).2.2.2.2.2.1 a ha_c x hxA hanO
      exact hQunc ⟨B, mem_biUnion.mpr ⟨A, mem_univ A, hBf⟩, hQeq ▸ hsub⟩
    -- Helper: `NQ` is nonempty (since `P` is a maximum packing and `Q ∈ G \ P`).
    have hNQ_ne : NQ.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hno : ∀ C ∈ P, ¬ conflict k C Q := by
        intro C hCP hc
        have : (⟨C, hCP⟩ : P) ∈ NQ := mem_filter.mpr ⟨mem_univ _, hc⟩
        rw [hempty] at this; simp at this
      let P' := insert Q P
      have hP'pack : Packing k P' := by
        intro U hU V hV hne
        rcases mem_insert.mp hU with rfl | hUP <;> rcases mem_insert.mp hV with rfl | hVP
        · exact False.elim (hne rfl)
        · rw [inter_comm]; by_contra h; exact hno V hVP ⟨hne.symm, h⟩
        · by_contra h; exact hno U hUP ⟨hne, h⟩
        · exact hPpack U hUP V hVP hne
      have hle := hPmax P' (insert_subset hQG hPG) hP'pack
      rw [card_insert_of_notMem hQnP] at hle; omega
    -- Split on `NQ.card = 1`, `NQ.card = 2`, or `3 ≤ NQ.card`!
    rcases show NQ.card = 1 ∨ NQ.card = 2 ∨ 3 ≤ NQ.card by
        have := card_pos.mpr hNQ_ne; omega with h1 | h2 | h3
    · -- Case 1: `NQ.card = 1` → `Q ∈ privOf k G P A.val` → `SQ = ∅`!
      obtain ⟨A, hANQ⟩ := card_eq_one.mp h1
      have hA_in : A ∈ NQ := hANQ ▸ mem_singleton_self A
      have hQpriv : Q ∈ privOf k G P A.val := by
        refine mem_privOf.mpr ⟨hQ, (mem_filter.mp hA_in).2, fun C hCP hCne hc ↦ ?_⟩
        have hC_in : (⟨C, hCP⟩ : P) ∈ NQ := mem_filter.mpr ⟨mem_univ _, hc⟩
        rw [hANQ, mem_singleton] at hC_in
        exact hCne (congrArg Subtype.val hC_in)
      have hSQ0 : SQ = ∅ := by
        rw [filter_eq_empty_iff]
        intro ω hω hQunc
        have hωA : ω A ∈ Choices A := Fintype.mem_piFinset.mp hω A
        obtain ⟨B, hBf, hsub⟩ := (hfaces_spec A (ω A) hωA).2.2.2.2.1 Q hQpriv
        exact (mem_filter.mp hQunc).2 ⟨B, mem_biUnion.mpr ⟨A, mem_univ A, hBf⟩, hsub⟩
      change h * (h - 3) * SQ.card ≤ 8 * Ω.card
      rw [hSQ0, card_empty]; simp
    · -- Case 2: `NQ.card = 2` (`NQ = {A, B}`)!
      obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp h2
      have hA_in : A ∈ NQ := hABeq ▸ mem_insert_self A {B}
      have hB_in : B ∈ NQ := hABeq ▸ mem_insert_of_mem (mem_singleton_self B)
      have hQnbrs : ∀ C ∈ P, conflict k C Q ↔ C = A.val ∨ C = B.val := by
        intro C hCP
        constructor
        · intro hc
          have hC_in : (⟨C, hCP⟩ : P) ∈ NQ := mem_filter.mpr ⟨mem_univ _, hc⟩
          rw [hABeq, mem_insert, mem_singleton] at hC_in
          rcases hC_in with hCA | hCB
          · exact Or.inl (congrArg Subtype.val hCA)
          · exact Or.inr (congrArg Subtype.val hCB)
        · rintro (rfl | rfl)
          · exact (mem_filter.mp hA_in).2
          · exact (mem_filter.mp hB_in).2
      obtain ⟨aA, haA_c, x1, hx1, hQ_A, haA_om⟩ := hrow_omitted A hA_in
      obtain ⟨aB, haB_c, x2, hx2, hQ_B, haB_om⟩ := hrow_omitted B hB_in
      -- Helper for when `A` is light and `B` is arbitrary: `h * (h - 3) * SQ.card ≤ 8 * Ω.card`.
      have hlight_pair (U V : P) (hUV : U ≠ V) (hlU : isLight U)
          (aU aV : Fin (r + k)) (hUom : ∀ ω ∈ SQ, aU ∈ ω U) (hVom : ∀ ω ∈ SQ, aV ∈ ω V) :
          h * (h - 3) * SQ.card ≤ 8 * Ω.card := by
        let Sub (C : P) : Finset (Finset (Fin (r + k))) :=
          if C = U then (Choices U).filter fun O ↦ aU ∈ O
          else if C = V then (Choices V).filter fun O ↦ aV ∈ O
          else Choices C
        have hSQ_sub : SQ ⊆ Fintype.piFinset Sub := by
          intro ω hω
          have hωΩ : ω ∈ Ω := (mem_filter.mp hω).1
          rw [Fintype.mem_piFinset]
          intro C
          dsimp only [Sub]
          by_cases hCU : C = U
          · subst hCU; simp only [↓reduceIte]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hωΩ C, hUom ω hω⟩
          by_cases hCV : C = V
          · subst hCV; simp only [hCU, ↓reduceIte]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hωΩ C, hVom ω hω⟩
          simp only [hCU, hCV, ↓reduceIte]; exact Fintype.mem_piFinset.mp hωΩ C
        have hSubU : Sub U = (Choices U).filter fun O ↦ aU ∈ O := by simp [Sub]
        have hSubV : Sub V = (Choices V).filter fun O ↦ aV ∈ O := by simp [Sub, hUV.symm]
        have hpi := piFinset_card_bound_two (T := Choices) (Sub := Sub) hUV
          (fun C hCU hCV ↦ by simp [Sub, hCU, hCV])
          (hSubU.symm ▸ hlight_bd U hlU aU) (hSubV.symm ▸ hheavy_bd V aV)
        have hle := card_le_card hSQ_sub
        calc h * (h - 3) * SQ.card
            = ((h - 3) * h) * SQ.card := by ring
          _ ≤ ((h - 3) * h) * (Fintype.piFinset Sub).card := Nat.mul_le_mul_left _ hle
          _ ≤ (2 * 4) * Ω.card := hpi
          _ = 8 * Ω.card := by ring
      by_cases hlA : isLight A
      · exact hlight_pair A B hAB hlA aA aB haA_om haB_om
      by_cases hlB : isLight B
      · exact hlight_pair B A hAB.symm hlB aB aA haB_om haA_om
      -- Both `A` and `B` are heavy! Then `SQ = ∅` (if `SQ` had some `ω`, then `Q` avoids both
      -- special columns `xA, xB`, contradicting `heavy_heavy_impossible`!).
      obtain ⟨xA, hxA, hxAopt, hprivA4, hprivAcol⟩ := hheavy_col A hlA
      obtain ⟨xB, hxB, hxBopt, hprivB4, hprivBcol⟩ := hheavy_col B hlB
      have hSQ0 : SQ = ∅ := by
        rw [filter_eq_empty_iff]
        intro ω hω hQunc
        have hωA : ω A ∈ Choices A := Fintype.mem_piFinset.mp hω A
        have hωB : ω B ∈ Choices B := Fintype.mem_piFinset.mp hω B
        have hxAQ : xA ∈ Q := by
          by_contra hxAnQ
          -- Then `x1 = xA`, so `Q = insert aA (A.val.erase xA)` is covered by `faces A (ω A)`!
          have hx1eq : x1 = xA := by
            by_contra hne
            exact hxAnQ (hQ_A ▸ mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hxA⟩))
          obtain ⟨F, hFf, hsub⟩ := (hfaces_spec A (ω A) hωA).2.2.2.2.2.2 xA hxAopt aA haA_c
          exact (mem_filter.mp hQunc).2 ⟨F, mem_biUnion.mpr ⟨A, mem_univ A, hFf⟩, (hx1eq ▸ hQ_A) ▸ hsub⟩
        have hxBQ : xB ∈ Q := by
          by_contra hxBnQ
          have hx2eq : x2 = xB := by
            by_contra hne
            exact hxBnQ (hQ_B ▸ mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hxB⟩))
          obtain ⟨F, hFf, hsub⟩ := (hfaces_spec B (ω B) hωB).2.2.2.2.2.2 xB hxBopt aB haB_c
          exact (mem_filter.mp hQunc).2 ⟨F, mem_biUnion.mpr ⟨B, mem_univ B, hFf⟩, (hx2eq ▸ hQ_B) ▸ hsub⟩
        exact heavy_heavy_impossible hk hG hPG hPpack hPmax A.property B.property
          (fun heq ↦ hAB (Subtype.ext heq)) hQG hQnP hQnbrs hxA hxB hprivA4 hprivB4
          hprivAcol hprivBcol hxAQ hxBQ
      change h * (h - 3) * SQ.card ≤ 8 * Ω.card
      rw [hSQ0, card_empty]; simp
    · -- Case 3: `3 ≤ NQ.card` → pick 3 distinct packing neighbors `A₁, A₂, A₃ ∈ NQ`!
      obtain ⟨T, hTNQ, hT3⟩ := exists_subset_card_eq h3
      obtain ⟨A₁, A₂, A₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hT3
      have hA1 : A₁ ∈ NQ := hTNQ (by simp)
      have hA2 : A₂ ∈ NQ := hTNQ (by simp)
      have hA3 : A₃ ∈ NQ := hTNQ (by simp)
      obtain ⟨a1, _, _, _, _, ha1_om⟩ := hrow_omitted A₁ hA1
      obtain ⟨a2, _, _, _, _, ha2_om⟩ := hrow_omitted A₂ hA2
      obtain ⟨a3, _, _, _, _, ha3_om⟩ := hrow_omitted A₃ hA3
      let Sub (C : P) : Finset (Finset (Fin (r + k))) :=
        if C = A₁ then (Choices A₁).filter fun O ↦ a1 ∈ O
        else if C = A₂ then (Choices A₂).filter fun O ↦ a2 ∈ O
        else if C = A₃ then (Choices A₃).filter fun O ↦ a3 ∈ O
        else Choices C
      have hSQ_sub : SQ ⊆ Fintype.piFinset Sub := by
        intro ω hω
        have hωΩ : ω ∈ Ω := (mem_filter.mp hω).1
        rw [Fintype.mem_piFinset]
        intro C
        dsimp only [Sub]
        by_cases hC1 : C = A₁
        · subst hC1; simp only [↓reduceIte]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hωΩ C, ha1_om ω hω⟩
        by_cases hC2 : C = A₂
        · subst hC2; simp only [hC1, ↓reduceIte]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hωΩ C, ha2_om ω hω⟩
        by_cases hC3 : C = A₃
        · subst hC3; simp only [hC1, hC2, ↓reduceIte]; exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hωΩ C, ha3_om ω hω⟩
        simp only [hC1, hC2, hC3, ↓reduceIte]; exact Fintype.mem_piFinset.mp hωΩ C
      have hSub1 : Sub A₁ = (Choices A₁).filter fun O ↦ a1 ∈ O := by simp [Sub]
      have hSub2 : Sub A₂ = (Choices A₂).filter fun O ↦ a2 ∈ O := by simp [Sub, h12.symm]
      have hSub3 : Sub A₃ = (Choices A₃).filter fun O ↦ a3 ∈ O := by simp [Sub, h13.symm, h23.symm]
      have hpi := piFinset_card_bound_three (T := Choices) (Sub := Sub) h12 h13 h23
        (fun C h1 h2 h3 ↦ by simp [Sub, h1, h2, h3])
        (hSub1.symm ▸ hheavy_bd A₁ a1) (hSub2.symm ▸ hheavy_bd A₂ a2) (hSub3.symm ▸ hheavy_bd A₃ a3)
      have hle := card_le_card hSQ_sub
      have hcube : (h * h * h) * SQ.card ≤ 64 * Ω.card := by
        calc (h * h * h) * SQ.card
            ≤ (h * h * h) * (Fintype.piFinset Sub).card := Nat.mul_le_mul_left _ hle
          _ ≤ (4 * 4 * 4) * Ω.card := hpi
          _ = 64 * Ω.card := by ring
      -- Compare `64 / h^3 ≤ 8 / (h * (h - 3))` via `8 * (h - 3) ≤ h^2` (true for all `h ≥ 6`!).
      have hquad_h : 64 * (h - 3) ≤ 8 * (h * h) := by
        obtain ⟨m, hm⟩ : ∃ m, h = m + 6 := ⟨h - 6, by omega⟩
        have hsub3 : h - 3 = m + 3 := by omega
        rw [hsub3, hm]; nlinarith
      have hscaled : (h * h * h) * (h * (h - 3) * SQ.card) ≤ (h * h * h) * (8 * Ω.card) := by
        calc (h * h * h) * (h * (h - 3) * SQ.card)
            = h * (h - 3) * ((h * h * h) * SQ.card) := by ring
          _ ≤ h * (h - 3) * (64 * Ω.card) := Nat.mul_le_mul_left _ hcube
          _ = (64 * (h - 3)) * h * Ω.card := by ring
          _ ≤ (8 * (h * h)) * h * Ω.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hquad_h)
          _ = (h * h * h) * (8 * Ω.card) := by ring
      exact Nat.le_of_mul_le_mul_left hscaled (by positivity)
  -- Swap double sum to bound `∑ ω ∈ Ω, (Uncov ω).card`.
  have hsum_swap : ∑ ω ∈ Ω, (Uncov ω).card = ∑ Q ∈ G \ P, (Ω.filter fun ω ↦ Q ∈ Uncov ω).card := by
    simp only [Uncov, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Q hQ ↦ ?_
    refine sum_congr rfl fun ω _ ↦ ?_
    simp [hQ]
  have hsum_bound :
      ∑ ω ∈ Ω, (h * (h - 3) * (Uncov ω).card) ≤ ∑ _ω ∈ Ω, (8 * (G \ P).card) := by
    rw [← mul_sum, hsum_swap, mul_sum]
    calc ∑ Q ∈ G \ P, h * (h - 3) * (Ω.filter fun ω ↦ Q ∈ Uncov ω).card
        ≤ ∑ _Q ∈ G \ P, (8 * Ω.card) := sum_le_sum fun Q hQ ↦ hsurv Q hQ
      _ = (G \ P).card * (8 * Ω.card) := by rw [sum_const, smul_eq_mul]
      _ = Ω.card * (8 * (G \ P).card) := by ring
      _ = ∑ _ω ∈ Ω, (8 * (G \ P).card) := by rw [sum_const, smul_eq_mul]
  -- Pigeonhole on nonempty `Ω`: there exists `ω₀ ∈ Ω` achieving at most the average!
  obtain ⟨ω₀, hω₀Ω, hω₀le⟩ : ∃ ω ∈ Ω, h * (h - 3) * (Uncov ω).card ≤ 8 * (G \ P).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _ω ∈ Ω, (8 * (G \ P).card) < ∑ ω ∈ Ω, (h * (h - 3) * (Uncov ω).card) :=
      sum_lt_sum_of_nonempty hΩne fun ω hω ↦ hall ω hω
    omega
  -- Extend each `Q ∈ Uncov ω₀` by one vertex to a `k`-set and unite with `Cbase ω₀`.
  have hext (Q : Uncov ω₀) : ∃ B : Finset (Fin (r + k)), Q.val ⊆ B ∧ B.card = k := by
    have hQG : Q.val ∈ G := (mem_sdiff.mp (mem_filter.mp Q.property).1).1
    obtain ⟨B, hQB, _, hBk⟩ := exists_subsuperset_card_eq (subset_univ Q.val)
      (show Q.val.card ≤ k by rw [hG _ hQG]; omega)
      (show k ≤ (univ : Finset (Fin (r + k))).card by simp)
    exact ⟨B, hQB, hBk⟩
  choose extB hext_sub hext_card using hext
  let Cext : Finset (Finset (Fin (r + k))) := (Uncov ω₀).attach.image extB
  have hCext_card : Cext.card ≤ (Uncov ω₀).card := card_image_le.trans card_attach.le
  have hCbase_card : (Cbase ω₀).card ≤ (r - 1) * P.card := by
    calc (Cbase ω₀).card
        ≤ ∑ A : P, (faces A (ω₀ A)).card := card_biUnion_le
      _ ≤ ∑ _A : P, (r - 1) := sum_le_sum fun A _ ↦
          (hfaces_spec A (ω₀ A) (Fintype.mem_piFinset.mp hω₀Ω A)).2.2.1
      _ = P.card * (r - 1) := by simp
      _ = (r - 1) * P.card := Nat.mul_comm _ _
  refine ⟨Cbase ω₀ ∪ Cext, ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    rcases mem_union.mp hB with h1 | h2
    · obtain ⟨A, _, hBf⟩ := mem_biUnion.mp h1
      exact (hfaces_spec A (ω₀ A) (Fintype.mem_piFinset.mp hω₀Ω A)).2.1 B hBf
    · obtain ⟨Q, _, rfl⟩ := mem_image.mp h2
      exact hext_card Q
  · intro X hXG
    by_cases hXP : X ∈ P
    · obtain ⟨B, hBf, hsub⟩ :=
        (hfaces_spec ⟨X, hXP⟩ (ω₀ ⟨X, hXP⟩) (Fintype.mem_piFinset.mp hω₀Ω ⟨X, hXP⟩)).2.2.2.1
      exact ⟨B, mem_union_left Cext (mem_biUnion.mpr ⟨⟨X, hXP⟩, mem_univ _, hBf⟩), hsub⟩
    · by_cases hcov : ∃ B ∈ Cbase ω₀, X ⊆ B
      · obtain ⟨B, hB, hsub⟩ := hcov
        exact ⟨B, mem_union_left Cext hB, hsub⟩
      · have hXunc : X ∈ Uncov ω₀ := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hXG, hXP⟩, hcov⟩
        exact ⟨extB ⟨X, hXunc⟩,
          mem_union_right (Cbase ω₀) (mem_image_of_mem extB (mem_attach _ ⟨X, hXunc⟩)),
          hext_sub ⟨X, hXunc⟩⟩
  · have hcu := card_union_le (Cbase ω₀) Cext
    have hGP : (G \ P).card = G.card - P.card := card_sdiff_of_subset hPG
    rw [hGP] at hω₀le
    have hcard_le : (Cbase ω₀ ∪ Cext).card ≤ (r - 1) * P.card + (Uncov ω₀).card := by omega
    calc (r + 1) * (r - 2) * (Cbase ω₀ ∪ Cext).card
        ≤ (r + 1) * (r - 2) * ((r - 1) * P.card + (Uncov ω₀).card) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = (r + 1) * (r - 2) * (r - 1) * P.card + h * (h - 3) * (Uncov ω₀).card := by
          rw [hh3]; ring
      _ ≤ (r + 1) * (r - 2) * (r - 1) * P.card + 8 * (G.card - P.card) :=
          Nat.add_le_add_left hω₀le _

/-- **Quadratic Cone Cover Bound:**
For `r ≥ 5`, `k ≥ 2`, and `8 * (r + k - 1) ≤ (r + 1) * (r - 2)`, every `(k - 1)`-uniform family
`G` on `Fin (r + k)` with `PackingBound k G t` has a `k`-set cover of size at most `r * t`. -/
theorem quadratic_cover_bound {r k t : ℕ} (hr : 5 ≤ r) (hk : 2 ≤ k)
    (hquad : 8 * (r + k - 1) ≤ (r + 1) * (r - 2))
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ X ∈ G, X.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ C.card ≤ r * t := by
  obtain ⟨P, hPG, hPpack, hPmax⟩ := exists_max_packing k G
  have hPt : P.card ≤ t := ht P hPG hPpack
  have hGcard : G.card ≤ (r + k) * P.card := residue_card_bound hk (by omega) hG hPmax
  have hdiff : G.card - P.card ≤ (r + k - 1) * P.card := by
    have hmul : (r + k) * P.card = (r + k - 1) * P.card + P.card := by
      have heq : r + k = (r + k - 1) + 1 := by omega
      calc (r + k) * P.card = ((r + k - 1) + 1) * P.card := congrArg (· * P.card) heq
        _ = (r + k - 1) * P.card + P.card := by rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨C, hC, hbd⟩ := quadratic_density_cover_bound hr hk hG hPG hPpack hPmax
  have hscaled : (r + 1) * (r - 2) * C.card ≤ (r + 1) * (r - 2) * (r * P.card) := by
    calc (r + 1) * (r - 2) * C.card
        ≤ (r + 1) * (r - 2) * (r - 1) * P.card + 8 * (G.card - P.card) := hbd
      _ ≤ (r + 1) * (r - 2) * (r - 1) * P.card + 8 * ((r + k - 1) * P.card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 8 hdiff) _
      _ = (r + 1) * (r - 2) * (r - 1) * P.card + (8 * (r + k - 1)) * P.card := by ring
      _ ≤ (r + 1) * (r - 2) * (r - 1) * P.card + ((r + 1) * (r - 2)) * P.card :=
          Nat.add_le_add_left (Nat.mul_le_mul_right P.card hquad) _
      _ = (r + 1) * (r - 2) * ((r - 1 + 1) * P.card) := by ring
      _ = (r + 1) * (r - 2) * (r * P.card) := by
          have : r - 1 + 1 = r := by omega
          rw [this]
  have hCP : C.card ≤ r * P.card :=
    Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos (by omega) (by omega))
  exact ⟨C, hC, hCP.trans (Nat.mul_le_mul_left r hPt)⟩

/-- **Quadratic Pure-Covering Cone (`r ≥ 5`, `8 * (n - 1) ≤ (r + 1) * (r - 2)`):**
proves `Erdos719.erdos_719_quadratic_cone_stmt`. -/
theorem erdos_719_quadratic_cone : Erdos719.erdos_719_quadratic_cone_stmt := by
  intro r hr n hquad H hH
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    exact quadratic_cover_bound hr (by omega) hquad (uncovered_isUniform H) ht

/-- **Linear `n ≤ 3 * r` Regime (`r ≥ 25`):** proves `Erdos719.erdos_719_three_r_ge_25_stmt`. -/
theorem erdos_719_three_r_ge_25 : Erdos719.erdos_719_three_r_ge_25_stmt := by
  intro r hr n hn H hH
  have hquad : 8 * (n - 1) ≤ (r + 1) * (r - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hsub : 25 + m - 2 = m + 23 := by omega
    rw [hsub]
    have h1 : 8 * (n - 1) ≤ 8 * (3 * (25 + m) - 1) :=
      Nat.mul_le_mul_left 8 (Nat.sub_le_sub_right hn 1)
    have h2 : 8 * (3 * (25 + m) - 1) ≤ (25 + m + 1) * (m + 23) := by
      have : 3 * (25 + m) - 1 = 3 * m + 74 := by omega
      rw [this]; nlinarith
    exact h1.trans h2
  exact erdos_719_quadratic_cone r (by omega) n hquad H hH

private lemma quadratic_bound_of_linear_4047_1120 {r n : ℕ} (hr : 24 ≤ r)
    (hn : 1120 * n + 19263 ≤ 4047 * r) :
    8 * (n - 1) ≤ (r + 1) * (r - 2) := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hsub : 24 + k - 2 = k + 22 := by omega
    rw [hsub]
    have hscaled : 140 * (8 * m) ≤ 140 * ((24 + k + 1) * (k + 22)) := by
      have hlin : 140 * (8 * m) + 20383 ≤ 4047 * (24 + k) := by omega
      have hquad : 4047 * (24 + k) ≤ 140 * ((24 + k + 1) * (k + 22)) + 20383 := by nlinarith
      omega
    exact Nat.le_of_mul_le_mul_left hscaled (by omega)

/-- Exact crossover against the heavy-private linear cone `1120 * n + 19263 ≤ 4047 * r`:
for every `r ≥ 24`, `erdos_719_quadratic_cone_stmt` completely subsumes it. -/
theorem quadratic_implies_linear_4047_1120_ge_24 (h : Erdos719.erdos_719_quadratic_cone_stmt) :
    ∀ r : ℕ, 24 ≤ r → ∀ n : ℕ, 1120 * n + 19263 ≤ 4047 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  fun r hr n hn H hH ↦ h r (by omega) n (quadratic_bound_of_linear_4047_1120 hr hn) H hH

/-- **Heavy-Private Linear Cone (`r ≥ 24`, `1120 * n + 19263 ≤ 4047 * r`):** corollary of the
quadratic cone via `quadratic_implies_linear_4047_1120_ge_24`. -/
theorem erdos_719_linear_4047_1120_ge_24 :
    ∀ r : ℕ, 24 ≤ r → ∀ n : ℕ, 1120 * n + 19263 ≤ 4047 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  quadratic_implies_linear_4047_1120_ge_24 erdos_719_quadratic_cone

end Erdos719.Quad
