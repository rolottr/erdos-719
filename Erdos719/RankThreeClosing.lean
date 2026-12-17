module

public import Erdos719.Definitions

@[expose] public section

/-! Pair-supported peeling and averaging on the remaining active shadow. -/
namespace Erdos719.RankThreeClosing
open Finset
set_option autoImplicit false

def Erdos719Rank3Stmt : Prop :=
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H.IsUniform 3 →
    ∃ D : Finset (Finset (Fin n)), H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}

def blocks (H : Family n) : Family n :=
  (univ.powersetCard 4).filter fun Q ↦ Q.powersetCard 3 ⊆ H

def shadow (P : Family n) : Family n := P.biUnion fun Q ↦ Q.powersetCard 3

def Pack (H P : Family n) : Prop :=
  P ⊆ blocks H ∧ (P : Set (Finset (Fin n))).Pairwise
    fun A B ↦ Disjoint (A.powersetCard 3) (B.powersetCard 3)

def Peel (H : Family n) : Prop :=
  ∃ P T : Family n, Pack H P ∧ (∃ b : Finset (Fin n), b.card = 2 ∧ ∀ Q ∈ P, b ⊆ Q) ∧
    T ⊆ H ∧ T.Nonempty ∧ T.card ≤ 3 * P.card ∧
    Disjoint (shadow P) (shadow (blocks (H \ T)))

def Template (M : Family n) : Prop :=
  M.IsUniform 3 ∧ ∀ Q : Finset (Fin n), Q.card = 4 → ∃ e ∈ Q.powersetCard 3, e ∈ M

/-- Only the packing versus active support estimate is conjectural. -/
def BlockingLemma : Prop :=
  ∀ (n : ℕ) (H : Family n), H.IsUniform 3 → (blocks H).Nonempty → ¬ Peel H →
    ∃ P S M : Family n, Pack H P ∧ S ⊆ H ∧ S.card ≤ 2 * P.card ∧ Template M ∧
      (shadow (blocks (H \ S))).card * M.card < n.choose 3 * (3 * P.card - S.card + 1)

lemma block_size {H : Family n} {Q : Finset (Fin n)} (h : Q ∈ blocks H) : Q.card = 4 :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

lemma shadow_sub {H P : Family n} (h : P ⊆ blocks H) : shadow P ⊆ H := by
  intro e he
  obtain ⟨Q,hQ,hf⟩ := mem_biUnion.mp he
  exact (mem_filter.mp (h hQ)).2 hf

/-- A face of degree one lets a single block be peeled for three triples. -/
theorem second_extension {H : Family n} (hp : ¬ Peel H) {Q e : Finset (Fin n)}
    (hq : Q ∈ blocks H) (he : e ∈ Q.powersetCard 3) :
    ∃ R ∈ blocks H, R ≠ Q ∧ e ∈ R.powersetCard 3 := by
  by_contra! h
  let T := (Q.powersetCard 3).erase e
  have hc : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem he,card_powersetCard,block_size hq]
    decide
  obtain ⟨b,hb,hsize⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ Q.card by rw [block_size hq]; decide)
  apply hp
  refine ⟨{Q}, T, ⟨singleton_subset_iff.mpr hq, by simp⟩, ⟨b,hsize,by simpa⟩,
    Subset.trans (erase_subset _ _) (mem_filter.mp hq).2,
    card_pos.mp (by omega), by simp [hc], ?_⟩
  refine disjoint_left.mpr fun f hf hg ↦ ?_
  obtain ⟨A,ha,hfa⟩ := mem_biUnion.mp hf
  obtain rfl := mem_singleton.mp ha
  obtain ⟨R,hr,hfr⟩ := mem_biUnion.mp hg
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  have hfe : f = e := by
    by_contra hne
    exact (mem_sdiff.mp (h2 hfr)).2 (mem_erase.mpr ⟨hne,hfa⟩)
  subst f
  have hr' : R ∈ blocks H := mem_filter.mpr ⟨h1,Subset.trans h2 sdiff_subset⟩
  by_cases hne : R ≠ A
  · exact h R hr' hne hfr
  have := not_not.mp hne
  subst R
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < T.card by omega)
  exact (mem_sdiff.mp (h2 (mem_erase.mp hg).2)).2 hg

open scoped Classical in
private theorem extremal_bound {F : Family n → Prop} {G : Family n}
    (hu : G.IsUniform 3) (hf : F G) :
    G.card ≤ Hypergraph.extremalNumber n 3 F := by
  unfold Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr ?_,hf⟩)
  intro e he
  exact mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩

theorem free_core_bound {H T : Family n} (hu : H.IsUniform 3)
    (ht : T ⊆ H) (hf : blocks (H \ T) = ∅) :
    H.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 + T.card := by
  classical
  rw [← card_sdiff_add_card_eq_card ht]
  apply Nat.add_le_add_right
  unfold Hypergraph.cliqueExtremalNumber
  refine extremal_bound (fun e he ↦ hu e (mem_sdiff.mp he).1) ?_
  · rintro ⟨Q,hq,hsub⟩
    have : Q ∈ blocks (H \ T) :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hq⟩,hsub⟩
    simp [hf] at this

/-- Add the local packing back after recursive deletion, even when some
    of its faces survive as inactive triples. -/
theorem pack_lift {H T P R : Family n} (hp : Pack H P) (hr : Pack (H \ T) R)
    (hd : Disjoint (shadow P) (shadow (blocks (H \ T)))) :
    Pack H (P ∪ R) ∧ (P ∪ R).card = P.card + R.card := by
  have cross {A B : Finset (Fin n)} (ha : A ∈ P) (hb : B ∈ R) :
      Disjoint (A.powersetCard 3) (B.powersetCard 3) :=
    disjoint_left.mpr fun _ he hf ↦ disjoint_left.mp hd
      (mem_biUnion.mpr ⟨A,ha,he⟩) (mem_biUnion.mpr ⟨B,hr.1 hb,hf⟩)
  refine ⟨⟨union_subset hp.1 ?_, ?_⟩, card_union_of_disjoint ?_⟩
  · intro Q hQ
    obtain ⟨ha,hb⟩ := mem_filter.mp (hr.1 hQ)
    exact mem_filter.mpr ⟨ha, Subset.trans hb sdiff_subset⟩
  · intro A ha B hb hne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hp.2 ha hb hne
    · exact cross ha hb
    · exact (cross hb ha).symm
    · exact hr.2 ha hb hne
  · refine disjoint_left.mpr fun Q ha hb ↦ ?_
    have he := disjoint_self.mp (cross ha hb)
    have hc := congrArg Finset.card he
    rw [card_powersetCard, block_size (hp.1 ha)] at hc
    exact (by decide : (4 : ℕ).choose 3 ≠ 0) hc

-- The permutation counts specialize the averaging argument in Erdos719/Lemmas.
private def hits {n : ℕ} (D : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), if A.map π.toEmbedding ∈ D then 1 else 0

private lemma hits_eq {n : ℕ} (D : Finset (Finset (Fin n))) {A B : Finset (Fin n)}
    (h : A.card = B.card) : hits D A = hits D B := by
  obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B h
  unfold hits
  simp only [map_map]
  exact (Equiv.sum_comp (Equiv.mulRight σ)
    (fun π : Equiv.Perm (Fin n) ↦ if A.map π.toEmbedding ∈ D then (1 : ℕ) else 0)).symm

private lemma count_hits {n k : ℕ} {G : Finset (Finset (Fin n))}
    (hG : ∀ A ∈ G, A.card = k - 1) (D : Finset (Finset (Fin n)))
    {R : Finset (Fin n)} (hr : R.card = k - 1) :
    G.card * hits D R = ∑ π : Equiv.Perm (Fin n),
      (G.filter fun A ↦ A.map π.toEmbedding ∈ D).card := by
  calc G.card * hits D R = ∑ A ∈ G, hits D A :=
        (sum_const_nat fun A ha ↦ hits_eq D ((hG A ha).trans hr.symm)).symm
    _ = _ := by
      unfold hits
      rw [sum_comm]
      exact sum_congr rfl fun π _ ↦ (card_filter _ _).symm

private lemma all_sets_hits {n k : ℕ} {D : Finset (Finset (Fin n))}
    (hD : ∀ A ∈ D, A.card = k - 1) (π : Equiv.Perm (Fin n)) :
    (((univ : Finset (Fin n)).powersetCard (k - 1)).filter
      fun A ↦ A.map π.toEmbedding ∈ D).card = D.card := by
  refine card_bij (fun A _ ↦ A.map π.toEmbedding) (fun _ ha ↦ (mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ map_injective _ h) ?_
  intro B hb
  have he : (B.map π.symm.toEmbedding).map π.toEmbedding = B := by
    ext x
    simp
  refine ⟨B.map π.symm.toEmbedding, mem_filter.mpr ⟨?_, he.symm ▸ hb⟩, he⟩
  exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (hD _ hb)⟩

theorem template_average {H M : Family n} (hm : Template M) {b : ℕ}
    (h : (shadow (blocks H)).card * M.card < n.choose 3 * (b + 1)) :
    ∃ T ⊆ H, T.card ≤ b ∧ blocks (H \ T) = ∅ := by
  let G := shadow (blocks H)
  have hg : ∀ A ∈ G, A.card = 4 - 1 := by
    intro A ha
    obtain ⟨Q,_,he⟩ := mem_biUnion.mp ha
    exact (mem_powersetCard.mp he).2
  obtain h0|⟨R,hr⟩ := G.eq_empty_or_nonempty
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [sdiff_empty]
    refine eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ ?_
    obtain ⟨e,he,_⟩ := hm.2 Q (block_size hQ)
    have : e ∈ G := mem_biUnion.mpr ⟨Q,hQ,he⟩
    simp [h0] at this
  let m := Fintype.card (Equiv.Perm (Fin n))
  have hall : n.choose 3 * hits M R = m * M.card := by
    have hu : ∀ A ∈ (univ : Finset (Fin n)).powersetCard 3, A.card = 4 - 1 :=
      fun _ ha ↦ (mem_powersetCard.mp ha).2
    simpa [card_powersetCard, m] using
      (count_hits (k := 4) hu M (hg R hr)).trans
        (sum_const_nat fun π _ ↦ all_sets_hits (k := 4) hm.1 π)
  have hav : ∃ π : Equiv.Perm (Fin n),
      (G.filter fun A ↦ A.map π.toEmbedding ∈ M).card ≤ b := by
    by_contra! hbad
    have ht : m * (b + 1) ≤ G.card * hits M R := by
      rw [count_hits (k := 4) hg M (hg R hr)]
      simpa [m] using sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n))))
        (fun π _ ↦ Nat.succ_le_of_lt (hbad π))
    apply (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left h
      (show 0 < m from Fintype.card_pos)))
    change m * (n.choose 3 * (b + 1)) ≤ m * (G.card * M.card)
    calc
      _ = n.choose 3 * (m * (b + 1)) := by ring
      _ ≤ n.choose 3 * (G.card * hits M R) := Nat.mul_le_mul_left _ ht
      _ = G.card * (n.choose 3 * hits M R) := by ring
      _ = _ := by rw [hall]; ring
  obtain ⟨π,hπ⟩ := hav
  refine ⟨_, Subset.trans (filter_subset _ G) (shadow_sub (Subset.refl _)), hπ, ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp hQ
  have hQ' : Q ∈ blocks H := mem_filter.mpr ⟨h1,Subset.trans h2 sdiff_subset⟩
  obtain ⟨e,he,hM⟩ := hm.2 (Q.map π.toEmbedding) (by rw [card_map,block_size hQ'])
  let f := e.map π.symm.toEmbedding
  have hf : f ∈ Q.powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_, (card_map _).trans (mem_powersetCard.mp he).2⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    simpa using (mem_powersetCard.mp he).1 hy
  have hfm : f.map π.toEmbedding = e := by ext; simp [f]
  exact (mem_sdiff.mp (h2 hf)).2 (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨Q,hQ',hf⟩, by rwa [hfm]⟩)

theorem packing_cover (hb : BlockingLemma) (H : Family n) (hu : H.IsUniform 3) :
    ∃ P T : Family n, Pack H P ∧ T ⊆ H ∧ T.card ≤ 3 * P.card ∧ blocks (H \ T) = ∅ := by
  by_cases he : (blocks H).Nonempty
  · by_cases hp : Peel H
    · obtain ⟨P,T,hP,_,ht,hne,hcost,hd⟩ := hp
      have hlt : (H \ T).card < H.card := by
        have := card_sdiff_add_card_eq_card ht
        have := card_pos.mpr hne
        omega
      obtain ⟨R,U,hR,hu',hc,hf⟩ := packing_cover hb (H \ T)
        (fun e he ↦ hu e (mem_sdiff.mp he).1)
      obtain ⟨hpack,heq⟩ := pack_lift hP hR hd
      refine ⟨_, T ∪ U, hpack, union_subset ht (Subset.trans hu' sdiff_subset), ?_, ?_⟩
      · have := card_union_le T U
        omega
      · rw [sdiff_sdiff_left] at hf; exact hf
    · obtain ⟨P,S,M,hP,hs,hc,hm,ha⟩ := hb n H hu he hp
      obtain ⟨T,ht,hb',hf⟩ := template_average hm ha
      refine ⟨_, S ∪ T, hP, union_subset hs (Subset.trans ht sdiff_subset), ?_, ?_⟩
      · have := card_union_le S T
        omega
      · rw [sdiff_sdiff_left] at hf; exact hf
  · refine ⟨∅,∅,⟨empty_subset _, by simp⟩,empty_subset _,by simp,?_⟩
    rw [sdiff_empty]
    exact not_nonempty_iff_eq_empty.mp he
termination_by H.card

-- Direct shadow construction adapted from Erdos719Prep.decomposition_of_packing.
theorem decompose {H P : Family n} (hH : H.IsUniform 3) (hp : Pack H P) :
    ∃ D : Family n, H.IsCompleteHypergraphDecomposition 3 D ∧
      D.card + 3 * P.card = H.card := by
  have hKsize : ∀ S ∈ P, S.card = 3 + 1 := fun _ h ↦ block_size (hp.1 h)
  have hKdisj := hp.2
  have single {e : Finset (Fin n)} (he : e.card = 3) : e.powersetCard 3 = {e} := by
    ext f
    simp only [mem_powersetCard, mem_singleton]
    constructor
    · rintro ⟨hsub,hcard⟩
      exact eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl
      exact ⟨Subset.refl _, he⟩
  let EK := shadow P
  have hEKsub : EK ⊆ H := shadow_sub hp.1
  have hEKcard : EK.card = (3 + 1) * P.card := by
    unfold EK shadow
    rw [card_biUnion hKdisj]
    have hconst : ∀ S ∈ P, (S.powersetCard 3).card = 3 + 1 := by
      intro S hS
      rw [card_powersetCard, hKsize S hS, Nat.choose_succ_self_right]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul, Nat.mul_comm]
  let H0 : Family n := H \ EK
  have hH0card : H0.card + EK.card = H.card := card_sdiff_add_card_eq_card hEKsub
  have hdisjKH0 : Disjoint P H0 := by
    rw [disjoint_left]
    intro S hSK hSH0
    have h1 := hKsize S hSK
    have h2 := hH S (mem_sdiff.mp hSH0).1
    omega
  refine ⟨P ∪ H0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS
    rcases mem_union.mp hS with hSK | hSH0
    · exact Or.inr (hKsize S hSK)
    · exact Or.inl (hH S (mem_sdiff.mp hSH0).1)
  · rw [union_biUnion]
    have hH0bi : H0.biUnion (fun S ↦ S.powersetCard 3) = H0 := by
      ext e
      simp only [mem_biUnion]
      constructor
      · rintro ⟨S, hSH0, heS⟩
        rw [single (hH S (mem_sdiff.mp hSH0).1), mem_singleton] at heS
        exact heS ▸ hSH0
      · intro heH0
        refine ⟨e, heH0, ?_⟩
        rw [single (hH e (mem_sdiff.mp heH0).1)]
        exact mem_singleton_self e
    rw [hH0bi]
    exact (union_sdiff_of_subset hEKsub).symm
  · intro S hS T hT hne
    rcases mem_union.mp hS with hSK | hSH0 <;> rcases mem_union.mp hT with hTK | hTH0
    · exact hKdisj hSK hTK hne
    · rw [single (hH T (mem_sdiff.mp hTH0).1), disjoint_singleton_right]
      intro hTS
      exact (mem_sdiff.mp hTH0).2 (mem_biUnion.mpr ⟨S, hSK, hTS⟩)
    · rw [single (hH S (mem_sdiff.mp hSH0).1), disjoint_singleton_left]
      intro hST
      exact (mem_sdiff.mp hSH0).2 (mem_biUnion.mpr ⟨T, hTK, hST⟩)
    · rw [single (hH S (mem_sdiff.mp hSH0).1),
          single (hH T (mem_sdiff.mp hTH0).1),
          disjoint_singleton]
      exact hne
  · rw [card_union_of_disjoint hdisjKH0]
    have : (3 + 1) * P.card = P.card + 3 * P.card := by ring
    omega

theorem blocking_lemma_imp_erdos_719_r3 (hb : BlockingLemma) : Erdos719Rank3Stmt := by
  intro n H hu
  obtain ⟨P,T,hp,ht,hc,hf⟩ := packing_cover hb H hu
  obtain ⟨D,hd,he⟩ := decompose hu hp
  have := free_core_bound hu ht hf
  exact ⟨D,hd,by omega⟩

#print axioms second_extension
#print axioms free_core_bound
#print axioms pack_lift
#print axioms template_average
#print axioms packing_cover
#print axioms decompose
#print axioms blocking_lemma_imp_erdos_719_r3
end Erdos719.RankThreeClosing
