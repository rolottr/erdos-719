module

public import Erdos719.Definitions
public import Erdos719.R5Reduction

/-!
# Erdős Problem #719 at `r = 5`, `n ≤ 15`

`Erdos719.R5N15.priceBound_all` proves the local price estimate `PriceBound G t` of
`R5Reduction.lean` for every `6`-uniform family `G` of `6`-subsets of `Fin 15` with packing bound
`t`. With `rankFiveReduction` this gives the headline theorems:

* `Erdos719.erdos_719_r5_le_15`: Erdős #719 at `r = 5` for every `n ≤ 15`;
* `Erdos719.erdos_719_r5_n13`, `erdos_719_r5_n14`, `erdos_719_r5_n15`: its instances at
  `n = 13, 14, 15`, the three pairs with `n ≤ 3r` that earlier versions left open.

`Erdos719.erdos_719_pure_r5_n15` is not a statement of #719. It is the covering inequality at
`(r, N) = (5, 15)`: every family of `6`-subsets of `Fin 15` whose packings (no two members sharing
a `5`-subset) have at most `t` members has a set of at most `5t` five-sets such that every member
contains one of them. Finite checks use `decide +kernel` (kernel evaluation, no extra
axiom).
-/

@[expose] public section

namespace Erdos719.R5N15
open Finset R4N12 R5Reduction
open scoped Classical
noncomputable section

/-! ## Greedy face cover

At multiplicity two, the same potential step buys a shared face for a pair.
At multiplicity one the whole remainder is a packing. -/

private abbrev V := Fin 15
private def level (i : ℕ) : Layer := (univ : Six).powersetCard i
@[simp] private lemma memLevel {i : ℕ} {A : Six} : A ∈ level i ↔ A.card = i := by
  simp [level]
private lemma levelCard (i : ℕ) : (level i).card = Nat.choose 15 i := by
  simp [level]

private def deg (G : Layer) (E : Six) := (G.filter (E ⊆ ·)).card

private lemma incidence (G : Layer) (k : ℕ) (f : Six → ℕ) :
    ∑ E ∈ level k, deg G E * f E = ∑ A ∈ G, ∑ E ∈ A.powersetCard k, f E := by
  simp only [deg, ← smul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter]
  congr 1
  ext
  simp [and_comm]

private lemma mass {G : Layer} (h : G.IsUniform 6) :
    ∑ E ∈ level 5, deg G E = G.card * 6 := by
  have e := incidence G 5 (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul,card_powersetCard] at e
  rw [e]
  simpa using sum_congr (s₁ := G) (s₂ := G) (f := fun A => A.card.choose 5)
    (g := fun _ => 6) rfl (fun A ha => by rw [h A ha]; decide)

private def pot (k : ℕ) := 31*k - 72
private def slope (d : ℕ) := if d < 2 then 0 else if d = 2 then 21 else 31
private def beta (d : ℕ) := if d < 2 then 0 else if d = 2 then 42 else 72

private lemma drop {i j k : ℕ} (hj : j ≤ i) (hi : i ≤ k) :
    pot i + j * slope (k-1) ≤ pot j + i * slope (k-1) := by
  unfold pot slope
  split_ifs <;> omega

private lemma budget {k : ℕ} (hk : 2 ≤ k) :
    672 + pot k + 5*k*slope (k-1) ≤ 336*k := by
  unfold pot slope
  split_ifs <;> omega

private def potential (G : Layer) := ∑ E ∈ level 5, pot (deg G E)

private lemma potentialStep {G : Layer} (hu : G.IsUniform 6) {E : Six} (he : E ∈ level 5)
    (hm : ∀ F ∈ level 5, deg G F ≤ deg G E) (hk : 2 ≤ deg G E) :
    let R := G \ G.filter (E ⊆ ·)
    672 + potential G ≤ potential R + 336 * deg G E := by
  intro R
  let k := deg G E
  let s := slope (k-1)
  have hr : R ⊆ G := sdiff_subset
  have hz : deg R E = 0 := by
    simp [deg,R,filter_eq_empty_iff]
    exact fun _ hx h => h hx
  have hc : R.card + k = G.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h := sum_le_sum (s := (level 5).erase E) fun F hf =>
    drop (show deg R F ≤ deg G F from card_le_card (filter_subset_filter _ hr))
      (hm F (mem_erase.mp hf).2)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul] at h
  have aux (T : Layer) (ht : T ⊆ G) :
      (∑ F ∈ (level 5).erase E, deg T F) + deg T E = T.card*6 :=
    (sum_erase_add _ _ he).trans (mass (fun A ha => hu A (ht ha)))
  have eq := congrArg (· * s) (show (∑ F ∈ (level 5).erase E, deg G F) =
      (∑ F ∈ (level 5).erase E, deg R F) + 5*k by
        have := aux G Subset.rfl
        have := aux R hr
        omega)
  rw [add_mul] at eq
  unfold potential
  rw [← sum_erase_add _ _ he,← sum_erase_add (level 5) (fun F => pot (deg R F)) he,hz]
  have hb : 672 + pot k + 5*k*s ≤ 336*k := budget hk
  change _ + _ * s ≤ _ + _ * s at h
  rw [eq] at h
  have : pot 0 = 0 := rfl
  unfold k at *
  omega

private lemma greedy (G : Layer) (t : ℕ) (hu : G.IsUniform 6) (ht : PackingBound 7 G t) :
    ∃ b, Faces G b ∧ 672*b + potential G ≤ 336*(G.card+t) := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    obtain ⟨E,he,hm⟩ := exists_max_image (level 5) (deg G)
      (card_pos.mp (by rw [levelCard]; decide))
    by_cases hk : 2 ≤ deg G E
    · let S := G.filter (E ⊆ ·)
      have hs : S ⊆ G := filter_subset _ _
      obtain ⟨b,⟨L,hl,hL,hC⟩,hb⟩ := ih _ (sdiff_ssubset hs (card_pos.mp (by
        change 0 < deg G E; omega))) (fun A ha => hu A (sdiff_subset ha))
        (fun P hp => ht P (hp.trans sdiff_subset))
      refine ⟨b+1,⟨insert E L,(card_insert_le _ _).trans (by omega),?_,?_⟩,?_⟩
      · intro F hf
        rcases mem_insert.mp hf with rfl|h
        · exact memLevel.mp he
        exact hL _ h
      · intro A ha
        by_cases h : E ⊆ A
        · exact ⟨E,mem_insert_self _ _,h⟩
        obtain ⟨F,hf,hfa⟩ := hC A (mem_sdiff.mpr ⟨ha,fun x => h (mem_filter.mp x).2⟩)
        exact ⟨F,mem_insert_of_mem hf,hfa⟩
      · have hp : 672 + potential G ≤ potential (G \ S) + 336 * deg G E := potentialStep hu he hm hk
        have hc : (G \ S).card + deg G E = G.card := card_sdiff_add_card_eq_card hs
        omega
    have hp : Packing 7 G := by
      intro A ha B hb ne
      by_contra! h
      obtain ⟨F,hf,hc⟩ := exists_subset_card_eq (show 5 ≤ (A ∩ B).card by omega)
      have hle := hm F (memLevel.mpr hc)
      exact ne (card_le_one.mp (show (G.filter (F ⊆ ·)).card ≤ 1 by
        change deg G F ≤ 1; omega) A (mem_filter.mpr ⟨ha,hf.trans inter_subset_left⟩)
          B (mem_filter.mpr ⟨hb,hf.trans inter_subset_right⟩))
    have hz : potential G = 0 := sum_eq_zero fun F hf => by
      have := hm F hf
      unfold pot
      omega
    have := ht G Subset.rfl hp
    have ex (A) (ha : A ∈ G) : ∃ F, F ⊆ A ∧ F.card = 5 :=
      exists_subset_card_eq (by rw [hu A ha]; decide)
    choose! f hf hc using ex
    refine ⟨G.card,⟨G.image f,card_image_le,?_,fun A ha =>
      ⟨f A,mem_image_of_mem f ha,hf A ha⟩⟩,by omega⟩
    intro F hF
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hF
    exact hc A ha

/-! ## Face purchases and conditional expectation

The objective is scaled by 16^6. Each coordinate enters linearly, so one
endpoint can be fixed without increasing the objective. Tangency bounds
the cost for the surviving family after the last choice. -/

private lemma oneMore {E A : Six} (hs : E ⊆ A) (hc : A.card = E.card + 1) :
    ∃ x ∉ E, insert x E = A := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ E).card by rw [card_sdiff_of_subset hs]; omega)
  obtain ⟨ha,he⟩ := mem_sdiff.mp hx
  exact ⟨x,he,eq_of_subset_of_card_le (insert_subset ha hs) (by rw [card_insert_of_notMem he,hc])⟩

private lemma extensions (E : Six) (i : ℕ) (he : E.card = i) :
    deg (level (i+1)) E = 15-i := by
  have eq : (level (i+1)).filter (E ⊆ ·) = (complSet E).image (fun x => insert x E) := by
    ext A
    simp only [mem_filter,memLevel,mem_image,mem_complSet]
    constructor
    · exact fun h => oneMore h.2 (by rw [he,h.1])
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by rw [card_insert_of_notMem hx,he],subset_insert _ _⟩
  rw [deg,eq,card_image_of_injOn,complSet_card,he]
  intro x hx y _ h
  change insert x E = insert y E at h
  exact (mem_insert.mp (h ▸ mem_insert_self x E : x ∈ insert y E)).resolve_right
    (mem_complSet.mp hx)

private def marks (G : Layer) (E : Six) := deg G E - 1
private def offer (d : ℕ) := d-3
private def fee (d q : ℕ) := 672*q + (16-q)*beta d
private def share (d : ℕ) := fee d (offer d) * (2520/(d+1))
private def rest (G : Layer) (A : Six) := 336 - ∑ E ∈ A.powersetCard 5, slope (marks G E)
private def weight (G : Layer) (A : Six) :=
  (∑ E ∈ A.powersetCard 5, share (marks G E))*16^5 +
  (∏ E ∈ A.powersetCard 5, (16-offer (marks G E))) * rest G A * 2520

private def obj (G : Layer) (q : Six → ℕ) :=
  (∑ E ∈ level 5, fee (marks G E) (q E))*16^5 +
  ∑ A ∈ G, (∏ E ∈ A.powersetCard 5, (16-q E)) * rest G A

private lemma maxDeg {G : Layer} (hu : G.IsUniform 6) {E : Six} (he : E ∈ level 5) :
    deg G E ≤ 10 := by
  rw [show 10 = 15-5 from rfl,← extensions E 5 (memLevel.mp he)]
  exact card_le_card (filter_subset_filter _ fun A ha => memLevel.mpr (hu A ha))

private lemma initial {G : Layer} (hu : G.IsUniform 6) :
    obj G (fun E => offer (marks G E)) * 2520 = ∑ A ∈ G, weight G A := by
  unfold obj weight
  rw [add_mul,sum_add_distrib,sum_mul (a := 2520),← sum_mul (a := 16^5),
    ← incidence G 5 (fun E => share (marks G E)),mul_right_comm]
  refine congrArg₂ Nat.add (congrArg (· * 16^5) ?_) rfl
  rw [sum_mul]
  refine sum_congr rfl fun E he => ?_
  have h := maxDeg hu he
  simp only [marks]
  generalize deg G E = i at *
  interval_cases i <;> decide

private def put (q : Six → ℕ) (e : Six) (n : ℕ) (f : Six) := if f = e then n else q f

private lemma mixProd (q : Six → ℕ) (e : Six) (h : q e ≤ 16) (S : Layer) :
    q e * (∏ f ∈ S, (16-put q e 16 f)) + (16-q e) * (∏ f ∈ S, (16-put q e 0 f)) =
    16 * (∏ f ∈ S, (16-q f)) := by
  have same (T : Layer) (ht : e ∉ T) (n : ℕ) :
      (∏ f ∈ T, (16-put q e n f)) = ∏ f ∈ T, (16-q f) :=
    prod_congr rfl fun _ hf => by rw [put,ite_eq_right (by rintro rfl; contradiction)]
  by_cases he : e ∈ S
  · rw [prod_eq_zero he (by simp [put]),← prod_erase_mul _ _ he,
      ← prod_erase_mul S (fun f => 16-q f) he,same _ (notMem_erase _ _)]
    simp [put]
    ring
  rw [same _ he,same _ he,← add_mul,Nat.add_sub_of_le h]

private lemma mix (G : Layer) (q : Six → ℕ) (e : Six) (h : q e ≤ 16) :
    q e * obj G (put q e 16) + (16-q e) * obj G (put q e 0) = 16 * obj G q := by
  unfold obj
  rw [mul_add,mul_add,mul_add,add_add_add_comm]
  apply congrArg₂ (· + ·)
  · rw [← mul_assoc,← mul_assoc,← mul_assoc,← add_mul]
    apply congrArg (· * 16^5)
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    unfold put
    split
    · subst f
      simp only [fee,Nat.sub_self,zero_mul,add_zero,mul_zero,Nat.sub_zero,zero_add]
      ring
    rw [← add_mul,Nat.add_sub_of_le h]
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,mixProd q e h]

private lemma roundOffers (G S : Layer) (q : Six → ℕ) (h : ∀ e ∈ S, q e ≤ 16) :
    ∃ p, obj G p ≤ obj G q ∧ (∀ e ∈ S, p e = 0 ∨ p e = 16) ∧ ∀ e ∉ S, p e = q e := by
  induction S using Finset.induction_on generalizing q with
  | empty => exact ⟨q,le_rfl,by simp,by simp⟩
  | @insert e S he ih =>
    have hq := h e (mem_insert_self _ _)
    have ex : ∃ n, (n = 0 ∨ n = 16) ∧ obj G (put q e n) ≤ obj G q := by
      by_cases hl : obj G (put q e 0) ≤ obj G q
      · exact ⟨0,Or.inl rfl,hl⟩
      refine ⟨16,Or.inr rfl,?_⟩
      by_contra! hh
      have hh' := Nat.add_le_add (Nat.mul_le_mul_left (q e) (Nat.succ_le_of_lt hh))
        (Nat.mul_le_mul_left (16-q e) (Nat.succ_le_of_lt (not_le.mp hl)))
      rw [mix G q e hq,← add_mul,Nat.add_sub_of_le hq] at hh'
      omega
    obtain ⟨n,hn,hle⟩ := ex
    obtain ⟨p,hp,hs,hb⟩ := ih (put q e n) fun f hf => by
      rw [put,ite_eq_right (by rintro rfl; contradiction)]
      exact h f (mem_insert_of_mem hf)
    refine ⟨p,hp.trans hle,?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|ha
      · simpa [hb _ he,put] using hn
      exact hs _ ha
    intro f hf
    rw [hb f (fun a => hf (mem_insert_of_mem a)),put,ite_eq_right (by rintro rfl; simp at hf)]

private def scale := 336*16^6*2520

private lemma tangent (G R X : Layer) (p : Six → ℕ)
    (hx : X = (level 5).filter (fun E => p E = 16))
    (hr : ∀ A ∈ R, ∀ E ∈ X, ¬ E ⊆ A)
    (hp : ∀ E ∈ level 5, p E = 0 ∨ p E = 16) :
    16*(672*X.card + ∑ A ∈ R, ∑ E ∈ A.powersetCard 5, slope (marks G E)) ≤
    16*potential R + ∑ E ∈ level 5, fee (marks G E) (p E) := by
  rw [← incidence R 5 (fun E => slope (marks G E)),hx,card_filter,potential]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro E he
  rcases hp E he with h|h
  · simp only [h, show (0:ℕ) ≠ 16 by decide, ↓reduceIte]
    unfold fee beta slope pot
    split_ifs <;> omega
  have hz : deg R E = 0 := by
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun A ha => hr A ha E (hx.symm ▸ mem_filter.mpr ⟨he,h⟩)
  simp [h,hz,pot,fee]

private lemma coverCost (G : Layer) (t : ℕ) (hu : G.IsUniform 6) (ht : PackingBound 7 G t) :
    ∃ b, Faces G b ∧ 2*scale*b ≤ scale*t + ∑ A ∈ G, weight G A := by
  obtain ⟨p,hp,he,_⟩ := roundOffers G (level 5) (fun E => offer (marks G E))
    (fun E h => by have := maxDeg hu h; unfold offer marks; omega)
  let X := (level 5).filter (fun E => p E = 16)
  let R := G.filter (fun A => ∀ E ∈ X, ¬ E ⊆ A)
  have hr : R ⊆ G := filter_subset _ _
  obtain ⟨b,⟨L,hl,hL,hC⟩,hb⟩ := greedy R t (fun A h => hu A (hr h))
    (fun P h => ht P (h.trans hr))
  refine ⟨X.card+b,⟨X ∪ L,(card_union_le _ _).trans (by omega),?_,?_⟩,?_⟩
  · intro E h
    rcases mem_union.mp h with h|h
    · exact memLevel.mp (mem_filter.mp h).1
    exact hL E h
  · intro A ha
    by_cases h : ∀ E ∈ X, ¬ E ⊆ A
    · obtain ⟨E,hE,hs⟩ := hC A (mem_filter.mpr ⟨ha,h⟩)
      exact ⟨E,mem_union_right _ hE,hs⟩
    push Not at h
    obtain ⟨E,hE,hs⟩ := h
    exact ⟨E,mem_union_left _ hE,hs⟩
  have htan := tangent G R X p rfl (fun _ h => (mem_filter.mp h).2) he
  have hsum : (∑ A ∈ R, rest G A) + (∑ A ∈ R, ∑ E ∈ A.powersetCard 5, slope (marks G E)) =
      R.card * 336 := by
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro A ha
    apply Nat.sub_add_cancel
    have h := sum_le_sum (s := A.powersetCard 5) (fun E _ =>
      show slope (marks G E) ≤ 31 by unfold slope; split_ifs <;> decide)
    rw [sum_const,smul_eq_mul,card_powersetCard,hu A (hr ha)] at h
    exact h.trans (by decide)
  have lo : 16^6 * (∑ A ∈ R, rest G A) ≤
      ∑ A ∈ G, (∏ E ∈ A.powersetCard 5, (16-p E)) * rest G A := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset hr)
    refine sum_le_sum fun A ha => le_of_eq ?_
    have hprod : (∏ E ∈ A.powersetCard 5, (16-p E)) = ∏ _E ∈ A.powersetCard 5, 16 := by
      refine prod_congr rfl fun E h => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      have hh := memLevel.mpr hc
      rw [(he E hh).resolve_right (fun a =>
        (mem_filter.mp ha).2 E (mem_filter.mpr ⟨hh,a⟩) hs)]
    rw [hprod,prod_const,card_powersetCard,hu A (hr ha)]
    rfl
  rw [← initial hu]
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)
  unfold obj scale
  omega

/-! ## The two moments of the shadow

Two distinct five-sets have as many common six-set supersets as common
four-set subsets. On the diagonal the difference is five. -/

section

private lemma codeFacts : design.card = 399 ∧ design.IsUniform 6 ∧ Packing 7 design := by
  obtain ⟨hc,hu,hp⟩ := wordsSound words399 valid399
  exact ⟨hc.trans (by decide +kernel),hu,hp⟩


variable (D : Layer) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
private def shadow : Layer := (level 5).filter (fun E => 0 < deg D E)
private def outside : Layer := level 6 \ D
private def below (S : Layer) (A : Six) := (S.filter (· ⊆ A)).card

include facts in
private lemma uniqueFace {E : Six} (he : E.card = 5) : deg D E ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨hb,k⟩ := mem_filter.mp hb
  by_contra ne
  have := facts.2.2 _ ha _ hb ne
  have := card_le_card (subset_inter h k)
  omega

include facts in
private lemma shadowSum (f : Six → ℕ) :
    ∑ E ∈ (shadow D), f E = ∑ A ∈ D, ∑ E ∈ A.powersetCard 5, f E := by
  rw [← incidence,shadow,sum_filter]
  refine sum_congr rfl fun E he => ?_
  have h := (uniqueFace D facts) (memLevel.mp he)
  exact (show ∀ i j : ℕ, i ≤ 1 → (if 0 < i then j else 0) = i*j by
    intro i j hi; interval_cases i <;> simp) _ _ h

private lemma shadowU : (shadow D).IsUniform 5 := fun _ h => memLevel.mp (mem_filter.mp h).1

include facts in
private lemma shadowCard : (shadow D).card = 2394 := by
  have h := (shadowSum D facts) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,card_powersetCard] at h
  rw [h,show 2394 = D.card * 6 by rw [facts.1],← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun A ha => by rw [facts.2.1 A ha]; decide

private lemma fiveRows {A : Six} (ha : A.card = 6) :
    A.powersetCard 5 = A.image (fun r => A.erase r) := by
  ext E
  constructor
  · intro h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    obtain ⟨r,hr,hA⟩ := oneMore hs (by omega)
    exact mem_image.mpr ⟨r,hA ▸ mem_insert_self _ _,by rw [← hA,erase_insert hr]⟩
  intro h
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hr,ha]⟩

private lemma eraseInj (A : Six) : Set.InjOn (fun r => A.erase r) A := by
  intro x hx y _ h
  by_contra ne
  exact notMem_erase x A (show x ∈ A.erase x by
    change A.erase x = A.erase y at h
    rw [h]; exact mem_erase.mpr ⟨ne,hx⟩)

include facts in
private lemma shadowEven {T : Six} (ht : T ∈ level 4) :
    deg (shadow D) T = 2 * deg D T := by
  rw [deg,card_filter,(shadowSum D facts),deg,card_filter,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  have hc := facts.2.1 A ha
  rw [fiveRows hc,sum_image (eraseInj A),← card_filter]
  by_cases hs : T ⊆ A
  · have eq : A.filter (fun r => T ⊆ A.erase r) = A \ T := by
      ext r
      simp only [mem_sdiff,mem_filter]
      exact and_congr_right fun _ => ⟨fun h a => notMem_erase _ _ (h a),
        fun h _ hu => mem_erase.mpr ⟨by rintro rfl; contradiction,hs hu⟩⟩
    rw [eq,card_sdiff_of_subset hs,hc,memLevel.mp ht,ite_eq_left hs]
    decide
  simp [hs,filter_eq_empty_iff]
  exact fun _ _ h => hs (h.trans (erase_subset _ _))

private lemma common {E F : Six} (he : E.card = 5) (hf : F.card = 5) :
    deg (level 6) (E ∪ F) = ((E ∩ F).powersetCard 4).card + if E = F then 5 else 0 := by
  rw [card_powersetCard]
  by_cases h : E = F
  · subst F
    rw [union_self,inter_self,extensions E 5 he,he,ite_eq_left rfl]
    decide
  rw [ite_eq_right h,add_zero]
  have hl : (E ∩ F).card < 5 := by
    by_contra! hle
    exact h ((eq_of_subset_of_card_le inter_subset_left (by omega : E.card ≤ (E ∩ F).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have hh := card_union_add_card_inter E F
  by_cases hi : (E ∩ F).card = 4
  · rw [hi,Nat.choose_self]
    have hu : (E ∪ F).card = 6 := by omega
    rw [deg,show (level 6).filter (E ∪ F ⊆ ·) = {E ∪ F} by
      ext A
      simp only [mem_filter,memLevel,mem_singleton]
      exact ⟨fun h => (eq_of_subset_of_card_le h.2 (by rw [h.1,hu])).symm,
        by rintro rfl; exact ⟨hu,Subset.rfl⟩⟩,card_singleton]
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro A ha hs
  have := memLevel.mp ha
  have := card_le_card hs
  omega

private lemma squareCount {α β : Type} (S : Finset α) (T : Finset β) (p : α → β → Prop) [∀ a, DecidablePred (p a)] :
    ∑ a ∈ S, (T.filter (p a)).card ^ 2 =
      ∑ b ∈ T, ∑ c ∈ T, (S.filter (fun a => p a b ∧ p a c)).card := by
  simp only [card_filter,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by
    by_cases h : p a b <;> simp [h]

private lemma squares :
    ∑ A ∈ level 6, below (shadow D) A ^ 2 = (∑ T ∈ level 4, deg (shadow D) T ^ 2) + (shadow D).card*5 := by
  unfold below deg
  rw [squareCount (level 6) (shadow D) (fun A E => E ⊆ A),
    squareCount (level 4) (shadow D) (fun T E => T ⊆ E),← smul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun E he => ?_
  rw [← show (∑ F ∈ (shadow D), if E = F then 5 else 0) = 5 by simp [he],← sum_add_distrib]
  refine sum_congr rfl fun F hf => ?_
  have h := common (shadowU D E he) (shadowU D F hf)
  rw [deg] at h
  rw [show (level 4).filter (fun T => T ⊆ E ∧ T ⊆ F) = (E ∩ F).powersetCard 4 by
    ext; simp [subset_inter_iff,and_comm]]
  simpa only [union_subset_iff] using h

include facts in
private lemma codeBelow {A : Six} (ha : A ∈ D) : below (shadow D) A = 6 := by
  have eq : (shadow D).filter (· ⊆ A) = A.powersetCard 5 := by
    ext E
    simp only [shadow,mem_filter,memLevel,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,
      card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h.1⟩⟩⟩,h.1⟩⟩
  rw [below,eq,card_powersetCard,facts.2.1 A ha]
  decide

include facts in
private lemma moments : (outside D).card = 4606 ∧ (∑ A ∈ (outside D), below (shadow D) A) = 21546 ∧
    103866 ≤ ∑ A ∈ (outside D), below (shadow D) A ^ 2 := by
  have sub : D ⊆ level 6 := fun A h => memLevel.mpr (facts.2.1 A h)
  have hc : (outside D).card = 4606 := by
    rw [outside,card_sdiff_of_subset sub,levelCard,facts.1]; decide
  have h1 : (∑ A ∈ level 6, below (shadow D) A) = 23940 := by
    simp only [below,card_filter]
    rw [sum_comm, show 23940 = (shadow D).card*10 by rw [(shadowCard D facts)],← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro E he
    rw [← card_filter]
    exact extensions E 5 (shadowU D E he)
  have hd : (∑ T ∈ level 4, deg (shadow D) T) = 11970 := by
    have h := incidence (shadow D) 4 (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,card_powersetCard] at h
    rw [h,show 11970 = (shadow D).card*5 by rw [(shadowCard D facts)],← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun E he => by rw [shadowU D E he]; decide
  have h2 := sum_le_sum (s := level 4) (fun T ht =>
    show 18 * deg (shadow D) T ≤ deg (shadow D) T ^ 2 + 80 by
      rw [(shadowEven D facts) ht]
      have h : deg D T ≤ 4 ∨ 5 ≤ deg D T := by omega
      rcases h with h|h <;> nlinarith)
  rw [← mul_sum,hd,sum_add_distrib,sum_const,smul_eq_mul,levelCard] at h2
  have hs := (squares D)
  have aux (n : ℕ) : (∑ A ∈ D, below (shadow D) A ^ n) = 399 * 6^n := by
    rw [← facts.1,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun A ha => by rw [(codeBelow D facts) ha]
  have a := aux 1
  simp only [pow_one] at a
  rw [← sum_sdiff sub,a] at h1
  rw [← sum_sdiff sub,aux 2,(shadowCard D facts)] at hs
  rw [show Nat.choose 15 4 = 1365 by decide] at h2
  exact ⟨hc,by unfold outside; omega,by unfold outside; omega⟩

end

/-! ## Integer quadratic minorant

prob is on the scale 181440. Minor bounds twice this quantity from below
by the quadratic through positions 4, 5 and 6. The test only checks the
other four positions and the sign of the curvature. -/

private def rook (a : Account) : ℕ → ℕ
  | 0 => 1
  | 1 => a.r1
  | 2 => a.r2
  | 3 => a.r3
  | 4 => a.r4
  | 5 => a.r5
  | 6 => a.r6
  | _ => 0

private def factor : ℕ → ℕ
  | 0 => 181440
  | 1 => 3360
  | 2 => 168
  | 3 => 18
  | 4 => 4
  | 5 => 2
  | 6 => 3
  | _ => 0

private def prob (a : Account) (i : ℕ) := factor i * rook a i
private def curve (a : Account) := 4*a.r4 + 3*a.r6 - 4*a.r5
private abbrev Minor (a : Account) (i : ℕ) :=
  (40*a.r4 + 20*curve a) + i*(4*a.r5) + i^2*curve a ≤
    2*prob a i + 16*a.r5 + i*(8*a.r4 + 9*curve a)

private def test (a : Account) : Bool :=
  decide (4*a.r5 ≤ 4*a.r4 + 3*a.r6) &&
  (List.range 4).all fun i => decide (Minor a i)

private def tests : ℕ → ℕ → Account → Bool
  | 0, _, a => test a
  | k+1, m, a => (List.range (m+1)).all fun d => tests k d (a.row d)

private lemma testsPass : tests 6 9 startAccount = true := by decide +kernel

private lemma minorant {a : Account} (h : test a = true) {i : ℕ} (hi : i ≤ 6) : Minor a i := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  by_cases hh : i < 4
  · exact h.2 _ hh
  have he : 4*a.r5 ≤ 4*a.r4 + 3*a.r6 := h.1
  interval_cases i <;> norm_num [Minor,prob,rook,factor,curve] <;> omega

private lemma sumMinor (D : Layer) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
    {a : Account} (h : test a = true) :
    a.missed ≤ ∑ C ∈ outside D, prob a (below (shadow D) C) := by
  obtain ⟨hc,h1,h2⟩ := moments D facts
  have hm := sum_le_sum (s := outside D) fun C hC => show Minor a (below (shadow D) C) by
    apply minorant h
    have hu := memLevel.mp (mem_sdiff.mp hC).1
    have hs : (shadow D).filter (· ⊆ C) ⊆ C.powersetCard 5 := fun E he =>
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2,shadowU D E (mem_filter.mp he).1⟩
    exact (card_le_card hs).trans (by rw [card_powersetCard,hu]; decide)
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,smul_eq_mul,hc,h1] at hm
  have hl := Nat.mul_le_mul_right (curve a) h2
  have hz : curve a + 4*a.r5 = 4*a.r4 + 3*a.r6 :=
    Nat.sub_add_cancel (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
  unfold Account.missed
  omega

private inductive Score (d : V → ℕ) : Six → ℕ → Prop
  | empty : Score d ∅ 1
  | step {H n} (x : V) (hx : x ∉ H) (h : Score d H n) :
      Score d (insert x H) (n*(9-d x-H.card))

private def extend (F : Six → ℕ) (x : V) (d : ℕ) (H : Six) :=
  if x ∈ H then F (H.erase x)*(9-d-(H.erase x).card) else F H

private lemma splitSum {S : Six} {x : V} (hx : x ∉ S) (F : Six → ℕ) (d i : ℕ) :
    (∑ H ∈ (insert x S).powersetCard (i+1), extend F x d H) =
      (∑ H ∈ S.powersetCard (i+1), F H) + (∑ H ∈ S.powersetCard i, F H)*(9-d-i) := by
  have hn {j : ℕ} {H} (hh : H ∈ S.powersetCard j) : x ∉ H :=
    fun h => hx ((mem_powersetCard.mp hh).1 h)
  rw [powersetCard_succ_insert hx,sum_union,sum_image,sum_mul]
  · refine congrArg₂ Nat.add (sum_congr rfl fun H h => by simp [extend,hn h]) ?_
    exact sum_congr rfl fun H h => by simp [extend,erase_insert (hn h),(mem_powersetCard.mp h).2]
  · intro U hu W hw e
    simpa [erase_insert (hn hu),erase_insert (hn hw)] using congrArg (fun T : Six => T.erase x) e
  apply disjoint_left.mpr
  intro H hh hi
  obtain ⟨T,_,rfl⟩ := mem_image.mp hi
  exact hn hh (mem_insert_self _ _)

private lemma rookStep (a : Account) (d i : ℕ) (hi : i < 6) :
    rook (a.row d) (i+1) = rook a (i+1) + rook a i * (9-d-i) := by
  interval_cases i <;> norm_num [Account.row,rook] <;>
    omega

/-! ## Construction of a sorted profile

The function F records one product for each subset of rows. Its sums by
cardinality are the six entries of the account. -/

private def Profile (d : V → ℕ) (S : Six) (a : Account) (F : Six → ℕ) :=
  (∀ H ⊆ S, Score d H (F H)) ∧
  (∀ i ≤ 6, (∑ H ∈ S.powersetCard i, F H) = rook a i) ∧
  a.fixed = ∑ x ∈ S, share (d x) ∧
  a.alive = ∏ x ∈ S, (16-offer (d x)) ∧
  a.left = 336 - (∑ x ∈ S, slope (d x))

private lemma extendProfile {d : V → ℕ} {S : Six} {a : Account} {F : Six → ℕ} (h : Profile d S a F)
    {x : V} (hx : x ∉ S) : Profile d (insert x S) (a.row (d x)) (extend F x (d x)) := by
  obtain ⟨hs,hr,hf,ha,hl⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro H hh
    by_cases h : x ∈ H
    · have hsub : H.erase x ⊆ S := fun y hy =>
        (mem_insert.mp (hh (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      rw [extend,ite_eq_left h]
      have hhx27 := Score.step x (notMem_erase x H) (hs _ hsub)
      rw [insert_erase h] at hhx27
      exact hhx27
    rw [extend,ite_eq_right h]
    exact hs H fun y hy => (mem_insert.mp (hh hy)).resolve_left (by rintro rfl; contradiction)
  · intro i hi
    cases i with
    | zero =>
      have he := hr 0 (by decide)
      simpa [extend,rook] using he
    | succ i =>
      rw [splitSum hx,hr _ hi,hr _ (by omega),rookStep a _ i (by omega)]
  · rw [sum_insert hx,add_comm,← hf]; rfl
  · rw [prod_insert hx,mul_comm,← ha]; rfl
  · rw [sum_insert hx,add_comm,← Nat.sub_sub,← hl]; rfl

private lemma profileExists (d : V → ℕ) (S : Six) (hc : S.card ≤ 6) (hd : ∀ x ∈ S, d x ≤ 9) :
    ∃ a F, Profile d S a F ∧ ∃ m, (∀ l ≤ 9, (∀ x ∈ S, l ≤ d x) → l ≤ m) ∧
      allAccounts (6-S.card) m a = true ∧ tests (6-S.card) m a = true := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hh
    · subst S
      refine ⟨startAccount,fun _ => 1,⟨?_,?_,rfl,rfl,rfl⟩,9,fun _ h _ => h,accounts_checked,testsPass⟩
      · intro H h
        rw [subset_empty.mp h]
        exact .empty
      intro i hi
      interval_cases i <;> simp [rook,startAccount]
    obtain ⟨x,hx,hm⟩ := exists_min_image S d hh
    obtain ⟨a,F,hp,m,hmin,ha,hb⟩ := ih _ (erase_ssubset hx)
      ((card_le_card (erase_subset _ _)).trans hc) (fun y hy => hd y (mem_erase.mp hy).2)
    have hstep := extendProfile hp (notMem_erase x S)
    rw [insert_erase hx] at hstep
    have hsize : 6-(S.erase x).card = 6-S.card+1 := by
      have := card_erase_add_one hx
      omega
    rw [hsize] at ha hb
    have hle := hmin (d x) (hd x hx) (fun y hy => hm y (mem_erase.mp hy).2)
    refine ⟨_,_,hstep,d x,fun _ _ h => h x hx,nextAccount ha hle,?_⟩
    rw [tests,List.all_eq_true] at hb
    exact hb _ (List.mem_range.mpr (by omega))

/-! ## Sampling distinct columns

For each permutation in a part, g reads the assigned columns. The
involution trade exchanges a proposed safe column with the current one.
Counting its domain and codomain proves the product bound for Score. -/

private structure Draw (S : Finset Perm15) (K U : Six) (g : Perm15 → V → V) : Prop where
  mem : ∀ π ∈ S, ∀ x ∈ K, g π x ∈ U
  inj : ∀ π ∈ S, Set.InjOn (g π) K
  swap : ∀ π ∈ S, ∀ y ∈ U, ∀ z ∈ U,
    (Equiv.swap y z).trans π ∈ S ∧
      ∀ x ∈ K, g ((Equiv.swap y z).trans π) x = Equiv.swap y z (g π x)

private def clean (S : Finset Perm15) (g : Perm15 → V → V) (R : V → Six) (H : Six) :=
  S.filter (fun π => ∀ x ∈ H, g π x ∈ R x)

private abbrev Pairing := (Σ _ : Perm15, V)

private def trade (g : Perm15 → V → V) (x : V) (p : Pairing) : Pairing :=
  ⟨(Equiv.swap (g p.1 x) p.2).trans p.1, g p.1 x⟩

private lemma drawStep {S : Finset Perm15} {K U : Six} {g : Perm15 → V → V}
    (h : Draw S K U g) (R : V → Six) {H : Six} {x : V}
    (hx : x ∉ H) (hk : insert x H ⊆ K) (hr : R x ⊆ U) :
    (clean S g R H).card * ((R x).card-H.card) ≤
    (clean S g R (insert x H)).card * (U.card-H.card) := by
  let L : Finset Pairing := (clean S g R H).sigma fun π => R x \ H.image (g π)
  let T : Finset Pairing := (clean S g R (insert x H)).sigma fun π => U \ H.image (g π)
  have hK : H ⊆ K := (subset_insert _ _).trans hk
  have hxk := hk (mem_insert_self _ _)
  have move (p : Pairing) (hp : p ∈ L) :
      trade g x p ∈ T ∧ trade g x (trade g x p) = p := by
    obtain ⟨π,y⟩ := p
    obtain ⟨ha,hb⟩ := mem_sigma.mp hp
    obtain ⟨hπ,hs⟩ := mem_filter.mp ha
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hb
    let σ := Equiv.swap (g π x) y
    have hz := h.mem π hπ x hxk
    obtain ⟨hw,he⟩ := h.swap π hπ _ hz _ (hr hy)
    have eq : g (σ.trans π) x = y := (he x hxk).trans (Equiv.swap_apply_left _ _)
    have ne (r) (ha : r ∈ H) : g π r ≠ g π x :=
      fun e => hx (h.inj π hπ (hK ha) hxk e ▸ ha)
    have same (r) (ha : r ∈ H) : g (σ.trans π) r = g π r :=
      (he r (hK ha)).trans (Equiv.swap_apply_of_ne_of_ne (ne r ha)
        (fun e => hn (mem_image.mpr ⟨r,ha,e⟩)))
    constructor
    · change (⟨σ.trans π,g π x⟩ : Pairing) ∈ T
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,mem_sdiff.mpr ⟨hz,?_⟩⟩
      · intro r hh
        rcases mem_insert.mp hh with rfl|a
        · exact eq.symm ▸ hy
        exact (same _ a).symm ▸ hs r a
      intro hm
      obtain ⟨r,ha,heq⟩ := mem_image.mp hm
      exact ne _ ha ((same _ ha).symm.trans heq)
    change (⟨(Equiv.swap (g (σ.trans π) x) (g π x)).trans (σ.trans π),
      g (σ.trans π) x⟩ : Pairing) = ⟨π,y⟩
    rw [eq,Equiv.swap_comm]
    have hi : σ.trans (σ.trans π) = π := by ext; simp [σ]
    rw [show Equiv.swap (g π x) y = σ from rfl,hi]
  calc
    _ ≤ L.card := by
      rw [← smul_eq_mul,← sum_const,card_sigma]
      refine sum_le_sum fun π _ => ?_
      rw [card_sdiff]
      exact Nat.sub_le_sub_left ((card_le_card inter_subset_left).trans card_image_le) _
    _ ≤ T.card := card_le_card_of_injOn (trade g x) (fun p hp => (move p hp).1)
      (fun p hp q hq e => (move p hp).2.symm.trans ((congrArg (trade g x) e).trans (move q hq).2))
    _ = _ := by
      rw [card_sigma,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun π hπ => ?_
      have hs := (mem_filter.mp hπ).1
      have hsub : H.image (g π) ⊆ U := by
        intro z hz
        obtain ⟨r,ha,rfl⟩ := mem_image.mp hz
        exact h.mem _ hs _ (hK ha)
      rw [card_sdiff_of_subset hsub,card_image_of_injOn ((h.inj π hs).mono hK)]

private lemma drawBound {S : Finset Perm15} {K U : Six} {g : Perm15 → V → V}
    (h : Draw S K U g) (hu : U.card = 9) (R : V → Six) (d : V → ℕ)
    (hr : ∀ x ∈ K, R x ⊆ U ∧ (R x).card = 9-d x)
    {H : Six} {n : ℕ} (hs : Score d H n) (hk : H ⊆ K) :
    S.card * n ≤ (clean S g R H).card * Nat.descFactorial 9 H.card := by
  induction hs with
  | empty => simp [clean]
  | @step H n x hx _ ih =>
    obtain ⟨ha,hb⟩ := hr x (hk (mem_insert_self _ _))
    have hh := drawStep h R hx hk ha
    rw [hu,hb] at hh
    rw [card_insert_of_notMem hx,Nat.descFactorial_succ,← mul_assoc,← mul_assoc]
    apply (Nat.mul_le_mul_right _ (ih ((subset_insert _ _).trans hk))).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hh

/-! ## Equal permutation fibers and equal parts within each fiber -/

private def act (π : Perm15) (A : Six) := A.map π.toEmbedding

@[simp] private lemma actCard (π : Perm15) (A : Six) : (act π A).card = A.card := card_map _

private lemma inAct {π : Perm15} {A : Six} {x : V} : π x ∈ act π A ↔ x ∈ A :=
  mem_map' _

private lemma actTrans (π σ : Perm15) (A : Six) :
    act (π.trans σ) A = act σ (act π A) := (map_map π.toEmbedding σ.toEmbedding A).symm

private lemma invAct {π : Perm15} {A B : Six} : act π A = B ↔ act π.symm B = A := by
  constructor
  · rintro rfl
    ext x
    simp [act,mem_map_equiv]
  rintro rfl
  ext x
  simp [act,mem_map_equiv]

private lemma stabilize {A H J : Six} (hh : H ⊆ A) (hj : J ⊆ A) (he : H.card = J.card) :
    ∃ σ : Perm15, act σ A = A ∧ act σ H = J := by
  let L (T : Six) := (univ : Finset A).filter (fun x => x.val ∈ T)
  have hc (T : Six) (ht : T ⊆ A) : (L T).card = T.card := by
    refine card_bij (fun i _ => i.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Subtype.ext h) ?_
    exact fun y hy => ⟨⟨y,ht hy⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_map_finset_eq (L H) (L J)
    (by rw [hc _ hh,hc _ hj,he])
  let σ : Perm15 := Equiv.Perm.ofSubtype ρ
  have ha (x) (hx : x ∈ A) : σ x = (ρ ⟨x,hx⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem ρ hx
  refine ⟨σ,eq_of_subset_of_card_le ?_ (actCard σ A).ge,eq_of_subset_of_card_le ?_
    (by rw [actCard,he])⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change σ x ∈ A
    rw [ha x hx]
    exact Subtype.property _
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  change σ x ∈ J
  rw [ha x (hh hx)]
  have hs : ρ ⟨x,hh hx⟩ ∈ L J := by
    rw [← hρ]
    exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  exact (mem_filter.mp hs).2

private def fiber (A C : Six) := (univ : Finset Perm15).filter (fun π => act π A = C)
private def part (A C U H : Six) := (fiber A C).filter (fun π => act π.symm U = H)

@[simp] private lemma inFiber {π : Perm15} {A C : Six} : π ∈ fiber A C ↔ act π A = C := by
  simp [fiber]

private lemma inPart {π : Perm15} {A C U H : Six} :
    π ∈ part A C U H ↔ act π A = C ∧ act π H = U := by
  rw [part,mem_filter,inFiber,← invAct]

private lemma fiberEq (A : Six) {C B : Six} (he : C.card = B.card) :
    (fiber A C).card = (fiber A B).card := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq C B he
  change act σ C = B at hσ
  refine card_bij' (fun π _ => π.trans σ) (fun π _ => π.trans σ.symm) ?_ ?_ ?_ ?_
  · intro π h
    rw [inFiber,actTrans,inFiber.mp h,hσ]
  · intro π h
    rw [inFiber,actTrans,inFiber.mp h,invAct.mp hσ]
  · intro π _; ext; simp
  intro π _; ext; simp

private lemma partEq (C U : Six) {A H J : Six} (hh : H ⊆ A) (hj : J ⊆ A) (he : H.card = J.card) :
    (part A C U H).card = (part A C U J).card := by
  obtain ⟨σ,ha,hσ⟩ := stabilize hh hj he
  refine card_bij' (fun π _ => σ.symm.trans π) (fun π _ => σ.trans π) ?_ ?_ ?_ ?_
  · intro π h
    rw [inPart,actTrans,actTrans,invAct.mp ha,invAct.mp hσ]
    exact inPart.mp h
  · intro π h
    rw [inPart,actTrans,actTrans,ha,hσ]
    exact inPart.mp h
  · intro π _; ext; simp
  intro π _; ext; simp

private lemma splitFiber {A C U : Six} (hu : U ⊆ C) (f : Perm15 → ℕ) :
    ∑ H ∈ A.powersetCard U.card, ∑ π ∈ part A C U H, f π =
      ∑ π ∈ fiber A C, f π := by
  apply sum_fiberwise_of_maps_to (g := fun π : Perm15 => act π.symm U)
  intro π hπ
  exact mem_powersetCard.mpr ⟨(invAct.mp (inFiber.mp hπ)) ▸
    (show act π.symm U ⊆ act π.symm C from map_subset_map.mpr hu),actCard _ _⟩

private lemma partSize {A C U H : Six} (hu : U ⊆ C) (hh : H ∈ A.powersetCard U.card)
    (ha : A.card = 6) :
    (fiber A C).card = Nat.choose 6 U.card * (part A C U H).card := by
  have h := splitFiber (A := A) hu (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  rw [← h,← ha,← card_powersetCard,← smul_eq_mul,← sum_const]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  exact sum_congr rfl fun J hj => partEq _ _ (mem_powersetCard.mp hj).1 hs
    ((mem_powersetCard.mp hj).2.trans hc.symm)

/-! ## The board of a six-set outside the packing

Each occupied row has a unique completion in the packing. Their tips are
distinct and lie outside the six-set. -/

private def occupied (D : Layer) (C : Six) := C.filter (fun r => C.erase r ∈ shadow D)

private lemma occSize (D : Layer) {C : Six} (hc : C.card = 6) :
    (occupied D C).card = below (shadow D) C := by
  have eq : (shadow D).filter (· ⊆ C) = (C.powersetCard 5).filter (· ∈ shadow D) := by
    ext E
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2,shadowU D E h.1⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  rw [below,eq,fiveRows hc,filter_image,card_image_of_injOn ((eraseInj C).mono (filter_subset _ _))]
  rfl

private structure Board (D : Layer) (C : Six) (y : V → V) : Prop where
  out : ∀ r ∈ occupied D C, y r ∉ C
  hit : ∀ r ∈ occupied D C, insert (y r) (C.erase r) ∈ D
  inj : Set.InjOn y (occupied D C)

private lemma boardExists (D : Layer) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
    {C : Six} (hC : C ∈ outside D) : ∃ y, Board D C y := by
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hC
  have h6 := memLevel.mp hc
  have ex (r) (hr : r ∈ occupied D C) :
      ∃ z ∉ C, insert z (C.erase r) ∈ D := by
    obtain ⟨hm,he⟩ := mem_filter.mp hr
    obtain ⟨B,hb⟩ := card_pos.mp (mem_filter.mp he).2
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    obtain ⟨z,hz,eq⟩ := oneMore hs (by rw [facts.2.1 B hb,shadowU D _ he])
    refine ⟨z,fun a => ?_,eq.symm ▸ hb⟩
    have := eq_of_subset_of_card_le (insert_subset a (erase_subset r C))
      (show C.card ≤ (insert z (C.erase r)).card by rw [eq,h6,facts.2.1 B hb])
    exact hn ((eq.symm.trans this) ▸ hb)
  choose! y hy ht using ex
  refine ⟨y,hy,ht,?_⟩
  intro r hr s hs he
  have ha := (mem_filter.mp hr).1
  have hb := (mem_filter.mp hs).1
  have eq : insert (y r) (C.erase r) = insert (y s) (C.erase s) := by
    by_contra ne
    have hp := facts.2.2 _ (ht r hr) _ (ht s hs) ne
    have sub : insert (y r) ((C.erase r).erase s) ⊆
        insert (y r) (C.erase r) ∩ insert (y s) (C.erase s) := by
      apply insert_subset
      · simp [he]
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      exact mem_inter.mpr ⟨mem_insert_of_mem hx,mem_insert_of_mem
        (mem_erase.mpr ⟨hne,(mem_erase.mp hx).2⟩)⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem (fun a => hy r hr (erase_subset _ _ (erase_subset _ _ a)))] at h
    have hl := card_insert_le s ((C.erase r).erase s)
    have hsub : C.erase r ⊆ insert s ((C.erase r).erase s) := by simp
    have hle := card_le_card hsub
    rw [card_erase_of_mem ha] at hle
    omega
  by_contra ne
  have hr' : r ∈ insert (y s) (C.erase s) := mem_insert_of_mem (mem_erase.mpr ⟨ne,ha⟩)
  rw [← eq] at hr'
  exact hy r hr (((mem_insert.mp hr').resolve_right (notMem_erase _ _)) ▸ ha)

private def pull (y : V → V) (π : Perm15) (r : V) := π.symm (y (π r))

private lemma boardDraw {D : Layer} {C A H : Six} {y : V → V} (b : Board D C y)
    (hs : H ⊆ A) : Draw (part A C (occupied D C) H) H (complSet A) (pull y) := by
  have row (π : Perm15) (hπ : π ∈ part A C (occupied D C) H) (r) (hr : r ∈ H) :
      π r ∈ occupied D C := by rw [← (inPart.mp hπ).2,inAct]; exact hr
  constructor
  · intro π hπ r hr
    apply mem_complSet.mpr
    intro h
    apply b.out _ (row π hπ r hr)
    rw [← (inPart.mp hπ).1]
    exact mem_map_equiv.mpr h
  · intro π hπ r hr s ht eq
    exact π.injective (b.inj (row π hπ r hr) (row π hπ s ht) (π.symm.injective eq))
  intro π hπ v hv w hw
  have same (r) (hr : r ∈ A) : Equiv.swap v w r = r :=
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact mem_complSet.mp hv hr)
      (by rintro rfl; exact mem_complSet.mp hw hr)
  have eq (T : Six) (ht : T ⊆ A) : act (Equiv.swap v w) T = T := by
    apply eq_of_subset_of_card_le _ (actCard _ _).ge
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hr
    change Equiv.swap v w x ∈ T
    rwa [same x (ht hx)]
  constructor
  · rw [inPart,actTrans,actTrans,eq A Subset.rfl,eq H hs]
    exact inPart.mp hπ
  intro r hr
  simp [pull,same r (hs hr)]

private def safe (G : Layer) (A : Six) (r : V) :=
  (complSet A).filter (fun x => insert x (A.erase r) ∉ G)

private def degree (G : Layer) (A : Six) (r : V) := marks G (A.erase r)

private lemma safeCard {A : Six} {G : Layer} (hu : G.IsUniform 6) (ha : A ∈ G)
    {r : V} (hr : r ∈ A) : (safe G A r).card = 9-degree G A r := by
  let T := (complSet A).filter (fun x => insert x (A.erase r) ∈ G)
  have eq : G.filter (A.erase r ⊆ ·) = insert A (T.image (fun x => insert x (A.erase r))) := by
    ext B
    constructor
    · intro hb
      obtain ⟨hb,hs⟩ := mem_filter.mp hb
      obtain ⟨x,hx,rfl⟩ := oneMore hs (by rw [hu B hb,card_erase_of_mem hr,hu A ha])
      by_cases h : x ∈ A
      · have : x = r := Classical.byContradiction fun ne => hx (mem_erase.mpr ⟨ne,h⟩)
        rw [this,insert_erase hr]; simp
      exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_complSet.mpr h,hb⟩,rfl⟩)
    intro hb
    rcases mem_insert.mp hb with rfl|h
    · exact mem_filter.mpr ⟨ha,erase_subset _ _⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert _ _⟩
  have hn (x) (hx : x ∈ T) : x ∉ A := mem_complSet.mp (mem_filter.mp hx).1
  have hi : Set.InjOn (fun x => insert x (A.erase r)) T := by
    intro x hx y _ h
    change insert x (A.erase r) = insert y (A.erase r) at h
    exact (mem_insert.mp (h ▸ mem_insert_self x (A.erase r) : x ∈ insert y (A.erase r))).resolve_right
      (fun a => hn x hx (erase_subset _ _ a))
  have nh : A ∉ T.image (fun x => insert x (A.erase r)) := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    exact hn x hx (by rw [← h]; simp)
  have hc : T.card + (safe G A r).card = (complSet A).card :=
    card_filter_add_card_filter_not _
  rw [complSet_card,hu A ha] at hc
  rw [degree,marks,deg,eq,card_insert_of_notMem nh,card_image_of_injOn hi]
  omega

/-! ## Counting the unblocked permutations in one fiber -/

private lemma unblocked {D G : Layer} {A C H : Six} {y : V → V} (hu : G.IsUniform 6)
    (ha : A ∈ G) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
    (hc : C ∈ outside D) (b : Board D C y) {π : Perm15}
    (hπ : π ∈ clean (part A C (occupied D C) H) (pull y) (safe G A) H) :
    ¬ blocked G D π A := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hπ
  obtain ⟨he,hH⟩ := inPart.mp hp
  rintro ⟨B,hb,hsel,hge⟩
  change act π B ∈ D at hsel
  have hn : A ≠ B := by rintro rfl; exact (mem_sdiff.mp hc).2 (he ▸ hsel)
  have hc5 : (A ∩ B).card = 5 := by
    by_contra h
    have h1 := hu A ha
    have h2 := hu B hb
    exact hn ((eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  obtain ⟨r,hr,her⟩ := mem_image.mp ((fiveRows (hu A ha)) ▸
    (show A ∩ B ∈ A.powersetCard 5 from mem_powersetCard.mpr ⟨inter_subset_left,hc5⟩))
  have er : act π (A.erase r) = C.erase (π r) := by
    unfold act at *
    rw [map_erase,he]; rfl
  have hsub : C.erase (π r) ⊆ act π B := by
    rw [← er,her]
    exact map_subset_map.mpr inter_subset_right
  have h5 : (C.erase (π r)).card = 5 := by rw [← er,actCard,her,hc5]
  have ho : π r ∈ occupied D C := mem_filter.mpr ⟨he ▸ (inAct.mpr hr : π r ∈ act π A),
    mem_filter.mpr ⟨memLevel.mpr h5,card_pos.mpr ⟨_,mem_filter.mpr ⟨hsel,hsub⟩⟩⟩⟩
  have hrow : r ∈ H := inAct.mp (hH.symm ▸ ho : π r ∈ act π H)
  have eq : insert (y (π r)) (C.erase (π r)) = act π B :=
    card_le_one.mp (uniqueFace D facts h5) _ (mem_filter.mpr ⟨b.hit _ ho,subset_insert _ _⟩)
      _ (mem_filter.mpr ⟨hsel,hsub⟩)
  apply (mem_filter.mp (hs r hrow)).2
  have ee : insert (pull y π r) (A.erase r) = B := by
    apply map_injective π.toEmbedding
    rw [map_insert]
    change insert (π (π.symm (y (π r)))) (act π (A.erase r)) = act π B
    rw [π.apply_symm_apply,er,eq]
  rwa [ee]

private def avoided (G D : Layer) (A : Six) (π : Perm15) : ℕ :=
  if blocked G D π A then 0 else 1

private lemma normalize {i : ℕ} (hi : i ≤ 6) :
    Nat.descFactorial 9 i * Nat.choose 6 i * factor i = 181440 := by
  interval_cases i <;> decide

private lemma fiberLower {D G : Layer} {A C : Six} (hu : G.IsUniform 6)
    (ha : A ∈ G) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
    (hc : C ∈ outside D) {a : Account} {F : Six → ℕ} (p : Profile (degree G A) A a F) :
    (fiber A C).card * prob a (below (shadow D) C) ≤
      (∑ π ∈ fiber A C, avoided G D A π) * 181440 := by
  obtain ⟨y,b⟩ := boardExists D facts hc
  let U := occupied D C
  have sub : U ⊆ C := filter_subset _ _
  have h6 := memLevel.mp (mem_sdiff.mp hc).1
  have hu6 : U.card ≤ 6 := (card_le_card sub).trans h6.le
  rw [← occSize D h6,prob,← p.2.1 U.card hu6,← splitFiber sub,
    mul_sum,mul_sum,sum_mul]
  refine sum_le_sum fun H hh => ?_
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hh
  have hb := drawBound (boardDraw b hs) (by rw [complSet_card,hu A ha])
    (safe G A) (degree G A) (fun r hr => ⟨filter_subset _ _,safeCard hu ha (hs hr)⟩)
    (p.1 H hs) Subset.rfl
  rw [he] at hb
  have hle : (clean (part A C U H) (pull y) (safe G A) H).card ≤
      ∑ π ∈ part A C U H, avoided G D A π := by
    rw [clean,card_filter]
    refine sum_le_sum fun π hπ => ?_
    unfold avoided
    split
    · rename_i h
      rw [ite_eq_right (unblocked hu ha facts hc b (mem_filter.mpr ⟨hπ,h⟩))]
    exact Nat.zero_le _
  rw [partSize sub hh (hu A ha)]
  calc
    _ = (part A C U H).card * F H * (Nat.choose 6 U.card * factor U.card) := by
      change Nat.choose 6 U.card * _ * (factor U.card * _) = _
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_right _ hle))
    _ = _ := by rw [mul_assoc,← mul_assoc (Nat.descFactorial 9 U.card),normalize hu6]

/-! ## Summation over all images and the price inequality -/

private lemma profileCost {G : Layer} {A : Six} (hu : G.IsUniform 6) (ha : A ∈ G)
    {a : Account} {F : Six → ℕ} (p : Profile (degree G A) A a F) :
    a.cost = weight G A := by
  obtain ⟨_,_,hf,hl,hr⟩ := p
  rw [Account.cost,hf,hl,hr,weight,rest,fiveRows (hu A ha),
    sum_image (eraseInj A),prod_image (eraseInj A),sum_image (eraseInj A)]
  rfl

private lemma sumFiber {A : Six} (ha : A.card = 6) (f : Perm15 → ℕ) :
    ∑ C ∈ level 6, ∑ π ∈ fiber A C, f π = ∑ π, f π :=
  sum_fiberwise_of_maps_to (g := fun π : Perm15 => act π A)
    (fun π _ => memLevel.mpr ((actCard π A).trans ha)) f

private lemma totalFiber {A : Six} (ha : A.card = 6) :
    (univ : Finset Perm15).card = 5005 * (fiber A A).card := by
  refine (card_eq_sum_card_fiberwise (s := (univ : Finset Perm15)) (t := level 6)
    (f := fun π => act π A) (fun π _ => memLevel.mpr ((actCard π A).trans ha))).trans ?_
  refine (sum_congr rfl (g := fun _ => (fiber A A).card)
    (fun C hc => fiberEq A ((memLevel.mp hc).trans ha.symm))).trans ?_
  rw [sum_const,smul_eq_mul,levelCard,show Nat.choose 15 6 = 5005 by decide]

private lemma selectedCount {A : Six} (ha : A.card = 6) (D : Layer) (hd : D.IsUniform 6) (u : ℕ) :
    (∑ π : Perm15, if selected D π A then u else 0) = D.card * ((fiber A A).card * u) := by
  rw [← sumFiber ha,← smul_eq_mul,← sum_const]
  have sub : D ⊆ level 6 := fun C hc => memLevel.mpr (hd C hc)
  symm
  apply sum_subset_zero_on_sdiff sub
  · intro C hc
    exact sum_eq_zero fun π hπ => by
      rw [selected,show A.map π.toEmbedding = C from inFiber.mp hπ,ite_eq_right (mem_sdiff.mp hc).2]
  intro C hc
  rw [← fiberEq A ((hd C hc).trans ha.symm),← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun π hπ => by
    rw [selected,show A.map π.toEmbedding = C from inFiber.mp hπ,ite_eq_left hc]

private lemma avoidLower {D G : Layer} {A : Six} (hu : G.IsUniform 6)
    (ha : A ∈ G) (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D)
    {a : Account} {F : Six → ℕ} (p : Profile (degree G A) A a F) (ht : test a = true) :
    (fiber A A).card * a.missed ≤ (∑ π : Perm15, avoided G D A π) * 181440 := by
  rw [← sumFiber (hu A ha)]
  apply (Nat.mul_le_mul_left _ (sumMinor D facts ht)).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (sum_le_sum_of_subset
    (show outside D ⊆ level 6 from sdiff_subset)))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun C hc => ?_
  rw [fiberEq A ((hu A ha).trans (memLevel.mp (mem_sdiff.mp hc).1).symm)]
  exact fiberLower hu ha facts hc p

private lemma chargeArith (w m f b l : ℕ) (ht : b+l = 5005*f) (hl : f*m ≤ l*181440)
    (hg : 2*w*(5005*181440-m) ≤ 9*399*181440*(672*2520*16^6)) :
    b*w ≤ 399*(f*(9*scale)) := by
  have hb : b*181440 ≤ f*(5005*181440-m) := by
    rw [Nat.mul_sub]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*181440 by decide)
  calc
    _ = 2*w*(b*181440) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = f*(2*w*(5005*181440-m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg
    _ = _ := by unfold scale; ring

private lemma chargeAll (G D : Layer) (hu : G.IsUniform 6)
    (facts : D.card = 399 ∧ D.IsUniform 6 ∧ Packing 7 D) :
    Charge G D (weight G) (9*scale) := by
  intro A ha
  have hh := hu A ha
  have hd (x) (hx : x ∈ A) : degree G A x ≤ 9 := by
    have := maxDeg hu (memLevel.mpr (show (A.erase x).card = 5 by
      rw [card_erase_of_mem hx,hh]))
    unfold degree marks
    omega
  obtain ⟨a,F,p,m,_,hg,ht⟩ := profileExists _ A hh.le hd
  rw [hh] at hg ht
  change a.good = true at hg
  rw [Account.good,decide_eq_true_eq,profileCost hu ha p] at hg
  have hl := avoidLower hu ha facts p ht
  rw [selectedCount hh _ facts.2.1,facts.1,← sum_filter,sum_const,smul_eq_mul]
  refine chargeArith _ _ _ _ _ ?_ hl hg
  apply Eq.trans _ (totalFiber hh)
  have he : (∑ π : Perm15, avoided G D A π) =
      ((univ : Finset Perm15).filter (fun π => ¬ blocked G D π A)).card := by
    rw [card_filter]
    exact sum_congr rfl fun π _ => by simp [avoided]
  rw [he]
  exact card_filter_add_card_filter_not _

/-- The local price estimate `PriceBound G t` holds for every `6`-uniform family `G` on `Fin 15`
with packing bound `t`. This discharges the hypothesis of `R5Reduction.rankFiveReduction`. -/
theorem priceBound_all (G : Layer) (t : ℕ) (hG : G.IsUniform 6) (ht : PackingBound 7 G t) :
    PriceBound G t :=
  ⟨weight G,scale,by decide,chargeAll G design hG codeFacts,coverCost G t hG ht⟩

end
end Erdos719.R5N15

namespace Erdos719
open Finset R4N12 R5Reduction R5N15

/-- Covering inequality at `(r, N) = (5, 15)`, not a statement of Erdős #719: if every packing
(members pairwise sharing fewer than `5` points) of the `6`-uniform family `G` on `Fin 15` has at
most `t` members, then there is a set of at most `5t` five-sets such that every member of `G`
contains one of them. -/
theorem erdos_719_pure_r5_n15 (G : Layer) (t : ℕ) (hu : G.IsUniform 6)
    (ht : PackingBound 7 G t) : Faces G (5*t) :=
  coverOfPrices hu ht (priceBound_all G t hu ht)

/-- Erdős #719 at `r = 5` for every `n ≤ 15`: every `5`-uniform hypergraph `H` on `Fin n` has a
decomposition into single edges and copies of `K_6^5`, no two sharing a `5`-edge, with at most
`Hypergraph.cliqueExtremalNumber n 5 6` pieces. -/
theorem erdos_719_r5_le_15 (n : ℕ) (hn : n ≤ 15) (H : Finset (Finset (Fin n)))
    (hu : H.IsUniform 5) : ∃ D, H.IsCompleteHypergraphDecomposition 5 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 5 6 := by
  by_cases h : n < 6
  · refine ⟨H,isCompleteHypergraphDecomposition_self hu,card_le_cliqueExtremalNumber hu ?_⟩
    rintro ⟨S,hs,_⟩
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  by_cases he : n = 6
  · subst n
    apply exists_decomp_of_cover_bound (k := 1) (r := 5) (by decide) hu
    intro t ht
    rcases (uncovered 5 1 H).eq_empty_or_nonempty with hz|⟨E,hE⟩
    · exact ⟨∅,by simp [hz,Covers]⟩
    have ht' := ht {E} (singleton_subset_iff.mpr hE) (by simp [Packing])
    rw [card_singleton] at ht'
    refine ⟨{{0}},⟨by simp,?_⟩,by rw [card_singleton]; omega⟩
    intro A ha
    have hz : A = ∅ := card_eq_zero.mp (uncovered_isUniform (r := 5) (k := 1) H A ha)
    exact ⟨{0},mem_singleton_self _,by rw [hz]; simp⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
  exact rankFiveReduction (k := k) (by omega) hn priceBound_all H hu

/-- Erdős #719 at `(r, n) = (5, 13)`. -/
theorem erdos_719_r5_n13 (H : Finset (Finset (Fin 13))) (hu : H.IsUniform 5) :
    ∃ D, H.IsCompleteHypergraphDecomposition 5 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 13 5 6 :=
  erdos_719_r5_le_15 13 (by decide) H hu

/-- Erdős #719 at `(r, n) = (5, 14)`. -/
theorem erdos_719_r5_n14 (H : Finset (Finset (Fin 14))) (hu : H.IsUniform 5) :
    ∃ D, H.IsCompleteHypergraphDecomposition 5 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 14 5 6 :=
  erdos_719_r5_le_15 14 (by decide) H hu

/-- Erdős #719 at `(r, n) = (5, 15)`. -/
theorem erdos_719_r5_n15 (H : Finset (Finset (Fin 15))) (hu : H.IsUniform 5) :
    ∃ D, H.IsCompleteHypergraphDecomposition 5 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber 15 5 6 :=
  erdos_719_r5_le_15 15 (by decide) H hu

end Erdos719
