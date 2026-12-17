module

public import Erdos719.RankThreeClosing

@[expose] public section

namespace Erdos719.RankThreeClosing
open Finset
set_option autoImplicit false
variable {n : ℕ} {H : Family n} {b : Finset (Fin n)}

def Link (H : Family n) (b : Finset (Fin n)) (x y : Fin n) : Prop :=
  insert x (insert y b) ∈ blocks H

open scoped Classical in
noncomputable def nbr (H : Family n) (b I : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun y ↦ ∃ x ∈ I, Link H b x y

private lemma mem_nbr {I : Finset (Fin n)} {y : Fin n} :
    y ∈ nbr H b I ↔ ∃ x ∈ I, Link H b x y := by
  classical
  simp [nbr]

private lemma hall_sub {I : Finset (Fin n)}
    (hi : I.Nonempty) (hd : (nbr H b I).card ≤ I.card) :
    ∃ J ⊆ I, J.Nonempty ∧ ∃ f : ↥(nbr H b J) → Fin n, Function.Injective f ∧
      ∀ y, f y ∈ J ∧ Link H b (f y) y := by
  classical
  let d := fun J : Finset (Fin n) ↦ (J.card : ℤ) - (nbr H b J).card
  obtain ⟨J,hj,hmax⟩ := exists_max_image (I.powerset.filter Finset.Nonempty) d
    ⟨I,mem_filter.mpr ⟨mem_powerset_self _,hi⟩⟩
  obtain ⟨hs,hne⟩ := mem_filter.mp hj
  refine ⟨J,mem_powerset.mp hs,hne,?_⟩
  let N := nbr H b J
  let t := fun y : ↥N ↦ J.filter fun x ↦ Link H b x y
  suffices ∀ U : Finset ↥N, U.card ≤ (U.biUnion t).card by
    obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp this
    exact ⟨f,hf,fun y ↦ mem_filter.mp (ht y)⟩
  intro U
  let D := U.biUnion t
  let Y := U.image Subtype.val
  have hY : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
  have hy : Y ⊆ N := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have hD : D ⊆ J := by
    intro x hx
    obtain ⟨y,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  have hsmall : nbr H b (J \ D) ⊆ N \ Y := by
    intro y hy'
    obtain ⟨x,hx,hxy⟩ := mem_nbr.mp hy'
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_nbr.mpr ⟨x,ha,hxy⟩,fun h ↦ hb ?_⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨ha,hxy⟩⟩
  have h1 := card_sdiff_add_card_eq_card hD
  have h2 := card_sdiff_add_card_eq_card hy
  have h3 := card_le_card hsmall
  have hm := hmax I (mem_filter.mpr ⟨mem_powerset_self _,hi⟩)
  unfold d at hm
  change U.card ≤ D.card
  change _ ≤ (J.card : ℤ) - N.card at hm
  by_contra! h
  have hpos : (J \ D).Nonempty := card_pos.mp (by omega)
  have he := hmax (J \ D) (mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans sdiff_subset (mem_powerset.mp hs)),hpos⟩)
  unfold d at he
  unfold N at *
  omega

private lemma link_data (hb : b.card = 2) {x y : Fin n} (h : Link H b x y) :
    x ∉ insert y b ∧ y ∉ b ∧ (insert x b).card = 3 ∧ (insert y b).card = 3 := by
  have hc := block_size h
  have h1 := card_insert_le x (insert y b)
  have h2 := card_insert_le y b
  have hx : x ∉ insert y b := by
    intro hx
    rw [insert_eq_of_mem hx] at hc
    omega
  have hy : y ∉ b := by
    intro hy
    rw [insert_eq_of_mem hy] at h1 hc
    omega
  exact ⟨hx,hy,by rw [card_insert_of_notMem (fun h ↦ hx (mem_insert_of_mem h)),hb],
    by rw [card_insert_of_notMem hy,hb]⟩

private lemma survivor {T : Family n} {R : Finset (Fin n)} (hr : R ∈ blocks (H \ T)) :
    R ∈ blocks H ∧ ∀ e ∈ R.powersetCard 3, e ∉ T := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  exact ⟨mem_filter.mpr ⟨h1,Subset.trans h2 sdiff_subset⟩,
    fun _ he ↦ (mem_sdiff.mp (h2 he)).2⟩

/-- The vertex set of the link consists only of endpoints of edges. -/
theorem hall_link_peel (hb : b.card = 2) {I : Finset (Fin n)} (hi : I.Nonempty)
    (hv : ∀ x ∈ I, ∃ y, Link H b x y) (hind : Disjoint I (nbr H b I))
    (hd : (nbr H b I).card ≤ I.card) : Peel H := by
  obtain ⟨J,hj,⟨x,hx⟩,f,hf,ht⟩ := hall_sub hi hd
  let N := nbr H b J
  obtain ⟨y,hy⟩ := hv x (hj hx)
  let y₀ : ↥N := ⟨y,mem_nbr.mpr ⟨x,hx,hy⟩⟩
  let Q := fun i : ↥N ↦ insert (f i) (insert i.val b)
  let U := fun i : ↥N ↦ insert (f i) b
  let C := fun i : ↥N ↦ ((Q i).powersetCard 3).erase (U i)
  let P := univ.image Q
  let T := univ.biUnion C
  have hq (i : ↥N) : Q i ∈ blocks H := (ht i).2
  have data (i : ↥N) := link_data hb (ht i).2
  have sep (i j : ↥N) : f i ≠ j.val := by
    intro he
    obtain ⟨z,hz,hzy⟩ := mem_nbr.mp j.property
    exact disjoint_left.mp hind (hj (ht i).1)
      (he.symm ▸ (mem_nbr.mpr ⟨z,hj hz,hzy⟩ : j.val ∈ nbr H b I))
  have inter {i j : ↥N} (hne : i ≠ j) : Disjoint ((Q i).powersetCard 3)
      ((Q j).powersetCard 3) := by
    refine disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp he
    have hd' := (mem_powersetCard.mp he').1
    have hsub : e ⊆ b := by
      intro z hz
      have h1 : z ∈ Q i := ha hz
      have h2 : z ∈ Q j := hd' hz
      simp only [Q,mem_insert] at h1 h2
      have := sep i j
      have := sep j i
      have := hf.ne hne
      have := Subtype.val_injective.ne hne
      grind
    have := card_le_card hsub
    omega
  have hu (i : ↥N) : U i ∈ (Q i).powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_,(data i).2.2.1⟩
    simp [Q,U]
  have hinj : Function.Injective Q := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (inter hne) (hu i) (he ▸ hu i)
  have pay (i : ↥N) : insert i.val b ∈ T := by
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨?_,
      mem_powersetCard.mpr ⟨subset_insert _ _,(data i).2.2.2⟩⟩⟩
    intro he
    exact (data i).1 (he.symm ▸ (mem_insert_self _ _ : f i ∈ U i))
  refine ⟨P,T,⟨?_,?_⟩,⟨b,hb,?_⟩,?_,⟨_,pay y₀⟩,?_,?_⟩
  · intro R hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact hq i
  · intro A ha B hc hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact inter (fun h ↦ hne (congrArg Q h))
  · intro R hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact Subset.trans (subset_insert _ _) (subset_insert _ _)
  · intro e he
    obtain ⟨i,_,hi'⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (hq i)).2 (mem_erase.mp hi').2
  · have hc (i : ↥N) : (C i).card = 3 := by
      unfold C
      rw [card_erase_of_mem (hu i),card_powersetCard,block_size (hq i)]
      decide
    unfold T P
    rw [card_image_of_injective _ hinj]
    apply (card_biUnion_le).trans
    simp [hc,Nat.mul_comm]
  · refine disjoint_left.mpr fun e he he' ↦ ?_
    obtain ⟨A,ha,hA⟩ := mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨R,hr,hR⟩ := mem_biUnion.mp he'
    obtain ⟨hr',avoid⟩ := survivor hr
    have heq : e = U i := by
      by_contra hne
      exact avoid _ hR (mem_biUnion.mpr ⟨i,mem_univ _,mem_erase.mpr ⟨hne,hA⟩⟩)
    subst e
    obtain ⟨hs,hsize⟩ := mem_powersetCard.mp hR
    obtain ⟨z,hz,hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (U i).card < R.card by rw [hsize,block_size hr]; decide)
    have hez : insert z (U i) = R := eq_of_subset_of_card_le
      (insert_subset hz hs) (by rw [card_insert_of_notMem hout,hsize,block_size hr])
    have hl : Link H b (f i) z := by
      unfold Link
      rw [insert_comm]; change insert z (U i) ∈ blocks H; rwa [hez]
    let j : ↥N := ⟨z,mem_nbr.mpr ⟨f i,(ht i).1,hl⟩⟩
    exact avoid _ (mem_powersetCard.mpr
      ⟨insert_subset hz (Subset.trans (subset_insert _ _) hs),(data j).2.2.2⟩) (pay j)

def Other (H : Family n) (Q e R : Finset (Fin n)) : Prop :=
  R ∈ blocks H ∧ R ≠ Q ∧ e ∈ R.powersetCard 3

private lemma common_face {Q e g R S w : Finset (Fin n)}
    (hq : Q ∈ blocks H) (he : e ∈ Q.powersetCard 3) (hg : g ∈ Q.powersetCard 3)
    (hne : e ≠ g) (hr : Other H Q e R)
    (hu : ∀ A, Other H Q e A → A = R) (hv : ∀ A, Other H Q g A → A = S)
    (hw : w ∈ R.powersetCard 3) (hw' : w ∈ S.powersetCard 3) : Peel H := by
  let D := ((Q.powersetCard 3).erase e).erase g
  have hc : D.card = 2 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hg⟩),card_erase_of_mem he,
      card_powersetCard,block_size hq]
    decide
  obtain ⟨b,hb,hsize⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ Q.card by rw [block_size hq]; decide)
  have hs : D ⊆ Q.powersetCard 3 := Subset.trans (erase_subset _ _) (erase_subset _ _)
  refine ⟨{Q},insert w D,⟨singleton_subset_iff.mpr hq,by simp⟩,⟨b,hsize,by simpa⟩,
    insert_subset ((mem_filter.mp hr.1).2 hw) (Subset.trans hs (mem_filter.mp hq).2),
    insert_nonempty _ _,?_,?_⟩
  · simpa [hc] using card_insert_le w D
  refine disjoint_left.mpr fun f hf hf' ↦ ?_
  have hface : f ∈ Q.powersetCard 3 := by simpa [shadow] using hf
  obtain ⟨A,ha,hfa⟩ := mem_biUnion.mp hf'
  obtain ⟨ha',avoid⟩ := survivor ha
  have hne' : A ≠ Q := by
    rintro rfl
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < D.card by omega)
    exact avoid _ (hs hd) (mem_insert_of_mem hd)
  by_cases h : f = e
  · subst f
    exact avoid w ((hu A ⟨ha',hne',hfa⟩).symm ▸ hw) (mem_insert_self _ _)
  by_cases h' : f = g
  · subst f
    exact avoid w ((hv A ⟨ha',hne',hfa⟩).symm ▸ hw') (mem_insert_self _ _)
  exact avoid _ hfa (mem_insert_of_mem (mem_erase.mpr ⟨h',mem_erase.mpr ⟨h,hface⟩⟩))

theorem deg_two_shared_tip_peel {Q e g : Finset (Fin n)} {z : Fin n}
    (hq : Q ∈ blocks H) (he : e ∈ Q.powersetCard 3) (hg : g ∈ Q.powersetCard 3)
    (hne : e ≠ g) (hz : z ∉ Q)
    (hr : Other H Q e (insert z e)) (_hs : Other H Q g (insert z g))
    (hu : ∀ A, Other H Q e A → A = insert z e)
    (hv : ∀ A, Other H Q g A → A = insert z g) : Peel H := by
  obtain ⟨heq,hce⟩ := mem_powersetCard.mp he
  obtain ⟨hgq,hcg⟩ := mem_powersetCard.mp hg
  have hle := card_le_card (union_subset heq hgq)
  have := block_size hq
  have := card_union_add_card_inter e g
  obtain ⟨a,ha,hca⟩ := Finset.exists_subset_card_eq (show 2 ≤ (e ∩ g).card by omega)
  have hae := Subset.trans ha inter_subset_left
  have hag := Subset.trans ha inter_subset_right
  have hc : (insert z a).card = 3 := by
    rw [card_insert_of_notMem (fun h ↦ hz (heq (hae h))),hca]
  exact common_face hq he hg hne hr hu hv
    (mem_powersetCard.mpr ⟨insert_subset_insert z hae,hc⟩)
    (mem_powersetCard.mpr ⟨insert_subset_insert z hag,hc⟩)

/-- In a block, every face admits at most one other extension. -/
def DegreeTwo (H : Family n) : Prop :=
  ∀ Q ∈ blocks H, ∀ e ∈ Q.powersetCard 3, ∀ R S, Other H Q e R → Other H Q e S → R = S

private def touch (P : Family n) (R : Finset (Fin n)) :=
  P.filter fun Q ↦ ((Q.powersetCard 3) ∩ (R.powersetCard 3)).Nonempty

private lemma touches {P : Family n} {Q R : Finset (Fin n)} :
    Q ∈ touch P R ↔ Q ∈ P ∧ ∃ e ∈ Q.powersetCard 3, e ∈ R.powersetCard 3 := by
  simp [touch,Finset.Nonempty]

private lemma add_pack {P : Family n} {R : Finset (Fin n)}
    (hp : Pack H P) (hr : R ∈ blocks H) (h : touch P R = ∅) : Pack H (insert R P) := by
  have hd {Q} (hq : Q ∈ P) : Disjoint (Q.powersetCard 3) (R.powersetCard 3) := by
    refine disjoint_left.mpr fun e he he' ↦ ?_
    have : Q ∈ touch P R := touches.mpr ⟨hq,e,he,he'⟩
    simp [h] at this
  refine ⟨insert_subset hr hp.1,?_⟩
  intro A ha B hb hne
  rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
  · exact (hne rfl).elim
  · exact (hd hb').symm
  · exact hd ha'
  · exact hp.2 ha' hb' hne

private lemma unique_private {P : Family n} (hp : Pack H P)
    (hmax : ∀ L, Pack H L → L.card ≤ P.card) (hd : DegreeTwo H) (hn : ¬Peel H)
    {Q R S : Finset (Fin n)} (hr : R ∈ blocks H \ P) (hs : S ∈ blocks H \ P)
    (h1 : touch P R = {Q}) (h2 : touch P S = {Q}) : R = S := by
  obtain ⟨hr,hrp⟩ := mem_sdiff.mp hr
  obtain ⟨hs,hsp⟩ := mem_sdiff.mp hs
  obtain ⟨hq,e,he,he'⟩ := touches.mp (show Q ∈ touch P R by simp [h1])
  obtain ⟨_,g,hg,hg'⟩ := touches.mp (show Q ∈ touch P S by simp [h2])
  have hr' : Other H Q e R := ⟨hr,fun h ↦ hrp (h.symm ▸ hq),he'⟩
  have hs' : Other H Q g S := ⟨hs,fun h ↦ hsp (h.symm ▸ hq),hg'⟩
  have hq' := hp.1 hq
  by_cases heq : e = g
  · subst g
    exact hd Q hq' e he R S hr' hs'
  have sep {w} (hw : w ∈ R.powersetCard 3) (hw' : w ∈ S.powersetCard 3) : False :=
    hn (common_face hq' he hg heq hr' (fun A h ↦ hd Q hq' e he A R h hr')
      (fun A h ↦ hd Q hq' g hg A S h hs') hw hw')
  have hp' : Pack H (P.erase Q) :=
    ⟨Subset.trans (erase_subset _ _) hp.1,fun _ ha _ hb ↦
      hp.2 (mem_erase.mp ha).2 (mem_erase.mp hb).2⟩
  have no {A} (h : touch P A = {Q}) : touch (P.erase Q) A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun B hb ↦ ?_
    obtain ⟨hb,w⟩ := touches.mp hb
    have : B ∈ touch P A := touches.mpr ⟨(mem_erase.mp hb).2,w⟩
    rw [h] at this
    exact (mem_erase.mp hb).1 (mem_singleton.mp this)
  have no' : touch (insert R (P.erase Q)) S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun B hb ↦ ?_
    obtain ⟨hb,w,hw,hw'⟩ := touches.mp hb
    rcases mem_insert.mp hb with rfl|hb
    · exact sep hw hw'
    have : B ∈ touch (P.erase Q) S := touches.mpr ⟨hb,w,hw,hw'⟩
    simp [no h2] at this
  have hle := hmax _ (add_pack (add_pack hp' hr (no h1)) hs no')
  by_contra hne
  rw [card_insert_of_notMem (by simp [Ne.symm hne,hsp]),
      card_insert_of_notMem (by simp [hrp]),card_erase_of_mem hq] at hle
  omega

private lemma block_bound {P : Family n} (hp : Pack H P)
    (hmax : ∀ L, Pack H L → L.card ≤ P.card) (hd : DegreeTwo H) (hn : ¬Peel H) :
    2 * (blocks H).card ≤ 7 * P.card := by
  let B := blocks H \ P
  let U := B.filter fun R ↦ (touch P R).card = 1
  have one (R) (hr : R ∈ B) : 1 ≤ (touch P R).card := by
    by_contra! h
    obtain ⟨hr,hrp⟩ := mem_sdiff.mp hr
    have hc := hmax _ (add_pack hp hr (card_eq_zero.mp (by omega)))
    rw [card_insert_of_notMem hrp] at hc
    omega
  have hu : U.card ≤ P.card := by
    let V := fun Q ↦ B.filter fun R ↦ touch P R = {Q}
    have hsub : U ⊆ P.biUnion V := by
      intro R hr
      obtain ⟨hr,hc⟩ := mem_filter.mp hr
      obtain ⟨Q,hq⟩ := card_eq_one.mp hc
      exact mem_biUnion.mpr ⟨Q,(touches.mp (show Q ∈ touch P R by simp [hq])).1,
        mem_filter.mpr ⟨hr,hq⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    apply (sum_le_sum (g := fun _ ↦ 1) ?_).trans (by simp)
    intro Q _
    refine card_le_one.mpr fun R hr S hs ↦ ?_
    exact unique_private hp hmax hd hn (mem_filter.mp hr).1 (mem_filter.mp hs).1
      (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have upper (Q) (hq : Q ∈ P) : (B.filter fun R ↦ Q ∈ touch P R).card ≤ 4 := by
    let V := fun e ↦ B.filter fun R ↦ e ∈ R.powersetCard 3
    have hsub : (B.filter fun R ↦ Q ∈ touch P R) ⊆ (Q.powersetCard 3).biUnion V := by
      intro R hr
      obtain ⟨hr,ht⟩ := mem_filter.mp hr
      obtain ⟨_,e,he,he'⟩ := touches.mp ht
      exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hr,he'⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    apply (sum_le_sum (g := fun _ ↦ 1) ?_).trans
      (by simp [card_powersetCard,block_size (hp.1 hq)])
    intro e he
    have other {R} (hr : R ∈ V e) : Other H Q e R := by
      obtain ⟨hr,he'⟩ := mem_filter.mp hr
      obtain ⟨hr,hrp⟩ := mem_sdiff.mp hr
      exact ⟨hr,fun h ↦ hrp (h.symm ▸ hq),he'⟩
    exact card_le_one.mpr fun R hr S hs ↦ hd Q (hp.1 hq) e he R S (other hr) (other hs)
  have hc : (∑ R ∈ B, (touch P R).card) ≤ 4 * P.card := by
    calc
      _ = ∑ R ∈ B, ∑ Q ∈ P, if Q ∈ touch P R then 1 else 0 := by
        apply sum_congr rfl
        intro R _
        rw [← card_filter]
        congr 1
        ext Q
        simp [touches]
      _ = ∑ Q ∈ P, (B.filter fun R ↦ Q ∈ touch P R).card := by
        rw [sum_comm]
        simp only [card_filter]
      _ ≤ ∑ _Q ∈ P, 4 := sum_le_sum upper
      _ = _ := by simp [Nat.mul_comm]
  have low : 2 * B.card ≤ (∑ R ∈ B, (touch P R).card) + U.card := by
    unfold U
    rw [card_filter,← sum_add_distrib]
    apply le_trans (b := ∑ _R ∈ B, 2) (by simp [Nat.mul_comm])
    apply sum_le_sum
    intro R hr
    have := one R hr
    split <;> omega
  have he : B.card + P.card = (blocks H).card := card_sdiff_add_card_eq_card hp.1
  omega

private lemma buy {p : ℕ} (hm : ∀ L, Pack H L → L.card ≤ p)
    (hne : (blocks H).Nonempty) :
    ∃ e ∈ H, (blocks (H \ {e})).card < (blocks H).card ∧
      (p < (blocks H).card → (blocks (H \ {e})).card + 2 ≤ (blocks H).card) := by
  have drop {Q e} (hq : Q ∈ blocks H) (he : e ∈ Q.powersetCard 3) :
      blocks (H \ {e}) ⊆ (blocks H).erase Q := by
    intro R hr
    refine mem_erase.mpr ⟨?_,(survivor hr).1⟩
    rintro rfl
    exact (survivor hr).2 _ he (mem_singleton_self _)
  by_cases h : Pack H (blocks H)
  · obtain ⟨Q,hq⟩ := hne
    obtain ⟨e,he,hc⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ Q.card by rw [block_size hq]; decide)
    have hf := mem_powersetCard.mpr ⟨he,hc⟩
    exact ⟨e,(mem_filter.mp hq).2 hf,(card_le_card (drop hq hf)).trans_lt
      (card_erase_lt_of_mem hq),fun hlt ↦ (Nat.not_lt_of_ge (hm _ h) hlt).elim⟩
  have bad : ¬ (blocks H : Set (Finset (Fin n))).Pairwise
      (fun A B ↦ Disjoint (A.powersetCard 3) (B.powersetCard 3)) :=
    fun hp ↦ h ⟨Subset.refl _,hp⟩
  unfold Set.Pairwise at bad
  push Not at bad
  obtain ⟨Q,hq,R,hr,hne',hbad⟩ := bad
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hbad
  have hsub : blocks (H \ {e}) ⊆ ((blocks H).erase Q).erase R :=
    fun _ ha ↦ mem_erase.mpr ⟨(mem_erase.mp (drop hr he' ha)).1,drop hq he ha⟩
  have h1 := card_le_card hsub
  have h2 := card_erase_lt_of_mem (mem_erase.mpr ⟨hne'.symm,hr⟩ : R ∈ (blocks H).erase Q)
  have h3 := card_erase_lt_of_mem (show Q ∈ blocks H from hq)
  exact ⟨e,(mem_filter.mp hq).2 he,by omega,fun _ ↦ by omega⟩

private lemma reduce_blocks {p : ℕ} (budget : ℕ) (hm : ∀ L, Pack H L → L.card ≤ p)
    (hc : 2 * ((blocks H).card + min p (blocks H).card) ≤ 4 * budget + p) :
    ∃ S ⊆ H, S.card ≤ budget ∧ 4 * (blocks (H \ S)).card ≤ p := by
  induction budget generalizing H with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by rw [sdiff_empty]; omega⟩
  | succ k ih =>
    obtain h|h := (blocks H).eq_empty_or_nonempty
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
    obtain ⟨e,he,hlt,hpair⟩ := buy hm h
    have hm' : ∀ L, Pack (H \ {e}) L → L.card ≤ p := fun L hp ↦
      hm L ⟨fun _ hq ↦ (survivor (hp.1 hq)).1,hp.2⟩
    obtain ⟨S,hs,hc',hf⟩ := ih hm' (by
      by_cases h' : p < (blocks H).card
      · have := hpair h'
        omega
      · omega)
    rw [sdiff_sdiff_left] at hf
    exact ⟨{e} ∪ S,union_subset (singleton_subset_iff.mpr he) (Subset.trans hs sdiff_subset),
      (card_union_le _ _).trans (by rw [card_singleton]; omega),hf⟩

/-- The budget left after buying D can still pay for the two-at-a-time
    reduction, followed by single purchases once at most p blocks remain. -/
def Affordable (H : Family n) (p : ℕ) : Prop :=
  ∃ D ⊆ H, D.card ≤ 2 * p ∧
    2 * ((blocks (H \ D)).card + min p (blocks (H \ D)).card) + 4 * D.card ≤ 9 * p

theorem prepaid_block_discharge (hne : (blocks H).Nonempty)
    {P : Family n} (hP : Pack H P) (hmax : ∀ L, Pack H L → L.card ≤ P.card)
    (bound : Affordable H P.card) :
    ∃ P S M : Family n, Pack H P ∧ S ⊆ H ∧ S.card ≤ 2 * P.card ∧ Template M ∧
      (shadow (blocks (H \ S))).card * M.card < n.choose 3 * (3 * P.card - S.card + 1) := by
  obtain ⟨D,hd,hdc,hb⟩ := bound
  have hm : ∀ L, Pack (H \ D) L → L.card ≤ P.card := fun L hp ↦
    hmax L ⟨fun _ hq ↦ (survivor (hp.1 hq)).1,hp.2⟩
  obtain ⟨T,ht,htc,hf⟩ := reduce_blocks (2 * P.card - D.card) hm (by omega)
  let S := D ∪ T
  have hs : S ⊆ H := union_subset hd (Subset.trans ht sdiff_subset)
  have hc : S.card ≤ 2 * P.card := (card_union_le _ _).trans (by omega)
  rw [sdiff_sdiff_left] at hf
  change 4 * (blocks (H \ S)).card ≤ P.card at hf
  let M := (univ : Finset (Fin n)).powersetCard 3
  have temp : Template M := by
    refine ⟨fun _ he ↦ (mem_powersetCard.mp he).2,fun Q hq ↦ ?_⟩
    obtain ⟨e,he,hsize⟩ := Finset.exists_subset_card_eq (show 3 ≤ Q.card by omega)
    exact ⟨e,mem_powersetCard.mpr ⟨he,hsize⟩,mem_powersetCard.mpr ⟨subset_univ _,hsize⟩⟩
  obtain ⟨Q,hq⟩ := hne
  obtain ⟨e,_,he⟩ := temp.2 Q (block_size hq)
  have hM : M.card = n.choose 3 := by simp [M,card_powersetCard]
  have ha : (shadow (blocks (H \ S))).card ≤ P.card := by
    refine card_biUnion_le.trans (le_trans ?_ hf)
    rw [← Nat.mul_comm]
    apply (sum_le_sum (g := fun _ ↦ 4) ?_).trans (by simp)
    intro R hr
    rw [card_powersetCard,block_size hr]
    decide
  refine ⟨P,S,M,hP,hs,hc,temp,?_⟩
  rw [hM,Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (hM ▸ card_pos.mpr ⟨e,he⟩)

/-- The deletion argument needs no degree bound once the block count is known. -/
theorem sparse_block_discharge (hne : (blocks H).Nonempty)
    (bound : ∀ P, Pack H P → (∀ L, Pack H L → L.card ≤ P.card) →
      2 * (blocks H).card ≤ 7 * P.card) :
    ∃ P S M : Family n, Pack H P ∧ S ⊆ H ∧ S.card ≤ 2 * P.card ∧ Template M ∧
      (shadow (blocks (H \ S))).card * M.card < n.choose 3 * (3 * P.card - S.card + 1) := by
  classical
  obtain ⟨P,hp,hm⟩ := exists_max_image ((blocks H).powerset.filter (Pack H)) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_subset _,by simp⟩⟩
  have hmax : ∀ L, Pack H L → L.card ≤ P.card := fun L h ↦
    hm L (mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩)
  have hP := (mem_filter.mp hp).2
  have hb := bound P hP hmax
  apply prepaid_block_discharge hne hP hmax
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rw [sdiff_empty,card_empty]
  omega

theorem active_shadow_discharge (hne : (blocks H).Nonempty) (hn : ¬Peel H)
    (hd : DegreeTwo H) :
    ∃ P S M : Family n, Pack H P ∧ S ⊆ H ∧ S.card ≤ 2 * P.card ∧ Template M ∧
      (shadow (blocks (H \ S))).card * M.card < n.choose 3 * (3 * P.card - S.card + 1) :=
  sparse_block_discharge hne (fun _ hp hm ↦ block_bound hp hm hd hn)

/-- An upper certificate also decides the strict comparison at the exact
    minimum, even if the extremal number itself is unknown. -/
theorem minimum_template {M : Family n} (hm : Template M) :
    ∃ D : Family n, Template D ∧ (∀ T : Family n, Template T → D.card ≤ T.card) ∧
      ∀ a c : ℕ, a * M.card < c → a * D.card < c := by
  classical
  let V := (univ : Family n).powerset.filter Template
  have mem (T : Family n) (ht : Template T) : T ∈ V :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ht⟩
  obtain ⟨D,hd,hmin⟩ := exists_min_image V Finset.card ⟨M,mem M hm⟩
  exact ⟨D,(mem_filter.mp hd).2,fun T ht ↦ hmin T (mem T ht),
    fun a _ h ↦ lt_of_le_of_lt (Nat.mul_le_mul_left a (hmin M (mem M hm))) h⟩

/-- The outstanding estimate is needed only above both structural cutoffs. -/
def ResidualBlocking : Prop :=
  ∀ (n : ℕ) (H : Family n), H.IsUniform 3 → (blocks H).Nonempty → ¬Peel H →
    ¬DegreeTwo H → (∃ L, Pack H L ∧ (∀ R, Pack H R → R.card ≤ L.card) ∧
      7 * L.card < 2 * (blocks H).card ∧ ¬Affordable H L.card) →
    ∃ P S M : Family n, Pack H P ∧ S ⊆ H ∧ S.card ≤ 2 * P.card ∧ Template M ∧
      (shadow (blocks (H \ S))).card * M.card < n.choose 3 * (3 * P.card - S.card + 1)

theorem residual_imp_erdos_719_r3 (h : ResidualBlocking) : Erdos719Rank3Stmt := by
  apply blocking_lemma_imp_erdos_719_r3
  intro n H hu he hn
  by_cases hd : DegreeTwo H
  · exact active_shadow_discharge he hn hd
  by_cases hb : ∀ L, Pack H L → (∀ R, Pack H R → R.card ≤ L.card) →
      2 * (blocks H).card ≤ 7 * L.card
  · exact sparse_block_discharge he hb
  push Not at hb
  obtain ⟨L,hl,hm,hlt⟩ := hb
  by_cases ha : Affordable H L.card
  · exact prepaid_block_discharge he hl hm ha
  exact h n H hu he hn hd ⟨L,hl,hm,hlt,ha⟩

#print axioms residual_imp_erdos_719_r3
#print axioms prepaid_block_discharge
#print axioms sparse_block_discharge
#print axioms minimum_template
#print axioms hall_link_peel
#print axioms deg_two_shared_tip_peel
#print axioms active_shadow_discharge
end Erdos719.RankThreeClosing
