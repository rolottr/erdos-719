import Erdos719.Definitions

/-!
# Erdős Problem #719 for `(6, 0..18)`, `(7, 0..21)`, `(8, 0..27)`, and `∀ r ≥ 6, ∀ n ≤ 3r`

Pure-Mathlib (`v4.34.1`) Lean 4 module importing only `Erdos719.Definitions`,
compiling cleanly under
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`,
with zero `sorry`, zero `admit`, zero `native_decide`, default heartbeats, and strictly
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results (`Erdos719.SmallThreeR`)
1. **Embedding Monotonicity & Code Averaging (`exists_decomp_of_pure_cover_le`,
   `code_averaging_card_le`):** pure covering `τ(Q) ≤ r * ν(Q)` on `Fin N` implies Erdős #719
   for all `n ≤ N`, and any `r`-face-disjoint code `C` gives `C.card * Q.card ≤ C(n, r+1) * P.card`.
2. **Exact Partition-Code Zero-Collision Theorem & Pure-Kernel `BitTrie` Reflection:**
   Constructs and verifies zero-collision constant-weight codes in pure kernel `rfl`:
   - `(r = 6, n = 18, w = 7)`: `|C| = 2,039` (`ρ = 31824 / 2039 ≈ 15.6077`)
   - `(r = 7, n = 21, w = 8)`: `|C| = 10,676` (`ρ = 203490 / 10676 ≈ 19.0605`)
3. **Pure-`ℚ` Permutation-Averaging Weighted Caro–Wei (`weighted_caro_wei_q`)** and
   **Theorem D2 Verified `QInt` / `D2Tree` Soundness (`checkD2Tree_sound`)**, unifying
   Strategy I (pure `V₁`), Strategy III (uniform Caro–Wei on `V₁ ∪ V₂`), and Strategy II-F2
   (adaptive heavy pairing on `d ≥ 3` with `c_s = 1/2` + filtered weighted Caro–Wei on `V₁'`).
4. **Headline Unconditional Pure-Kernel Theorems:**
   - `erdos_719_pure_r6_n18` (covering inequality `τ ≤ r ν`, not a #719 statement) & `erdos_719_r6_le_18` (`∀ n ≤ 18` at `r = 6`)
   - `erdos_719_pure_r7_n21` & `erdos_719_r7_le_21` (`∀ n ≤ 21` at `r = 7`)
   - `erdos_719_r8_le_27` (`∀ n ≤ 27` at `r = 8`, plain Graham–Sloane + Theorem D2)
   - `erdos_719_three_r_ge_six` (`∀ r ≥ 6, ∀ n ≤ 3 * r`)
-/

namespace Erdos719.SmallThreeR

open Finset

/-! ### Section 1: Primal Bridge, Embedding Monotonicity, Code Averaging, & Weighted Caro–Wei -/

/-- All `(r + 1)`-cliques (`K_{r+1}^r`) contained in `H`. -/
def cliquesOf (n r : ℕ) (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (r + 1)).filter fun S ↦ S.powersetCard r ⊆ H

/-- A family of cliques is `r`-face-disjoint if distinct cliques share no `r`-subset. -/
def IsFaceDisjoint (r : ℕ) {n : ℕ} (P : Finset (Finset (Fin n))) : Prop :=
  (P : Set (Finset (Fin n))).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

/-- A family `F` of `r`-edges hits a family `Q` of `(r + 1)`-cliques if every clique in `Q`
contains at least one `r`-face from `F`. -/
def HitsCliques (r : ℕ) {n : ℕ} (F Q : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ Q, ∃ e ∈ F, e ∈ S.powersetCard r

/-- Pure covering statement on `Fin N` for rank `r`: every `(r + 1)`-family `Q` admits a
face-disjoint packing `P ⊆ Q` and a hitting set `F` of `r`-faces of `Q` with `F.card ≤ r * P.card`. -/
def PureCover (N r : ℕ) : Prop :=
  ∀ Q : Finset (Finset (Fin N)), (∀ S ∈ Q, S.card = r + 1) →
    ∃ P ⊆ Q, IsFaceDisjoint r P ∧
      ∃ F ⊆ Q.biUnion (fun S ↦ S.powersetCard r),
        HitsCliques r F Q ∧ F.card ≤ r * P.card

open scoped Classical in
/-- Direct primal bridge from a face-disjoint packing `P` and hitting set `F ⊆ H` with
`F.card ≤ r * P.card` to an Erdős #719 decomposition. -/
theorem exists_decomp_of_primal_packing_and_hit {n r : ℕ}
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r)
    (P : Finset (Finset (Fin n))) (hP_sub : P ⊆ cliquesOf n r H) (hP_disj : IsFaceDisjoint r P)
    (F : Finset (Finset (Fin n))) (hF_sub : F ⊆ H) (hF_hit : HitsCliques r F (cliquesOf n r H))
    (hbound : F.card ≤ r * P.card) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  let covered : Finset (Finset (Fin n)) := P.biUnion fun S ↦ S.powersetCard r
  let rem : Finset (Finset (Fin n)) := H \ covered
  let D : Finset (Finset (Fin n)) := P ∪ rem
  have hP_card : ∀ S ∈ P, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hP_sub hS)).1).2
  have hcov_sub : covered ⊆ H := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨S, hS, heS⟩
    exact (Finset.mem_filter.mp (hP_sub hS)).2 heS
  have hcov_card : covered.card = (r + 1) * P.card := by
    rw [Finset.card_biUnion hP_disj]
    have hterm : ∀ S ∈ P, (S.powersetCard r).card = r + 1 := by
      intro S hS
      rw [Finset.card_powersetCard, hP_card S hS]
      simp [Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_disj_rem : Disjoint P rem := by
    rw [Finset.disjoint_left]
    intro S hSP hSrem
    have h1 := hP_card S hSP
    have h2 := hH S (Finset.mem_sdiff.mp hSrem).1
    omega
  have hdecomp : H.IsCompleteHypergraphDecomposition r D := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_union.mp hS with hSP | hSrem
      · exact Or.inr (hP_card S hSP)
      · exact Or.inl (hH S (Finset.mem_sdiff.mp hSrem).1)
    · ext e
      constructor
      · intro heH
        by_cases hecov : e ∈ covered
        · rcases Finset.mem_biUnion.mp hecov with ⟨S, hSP, heS⟩
          exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_union_left rem hSP, heS⟩
        · refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_union_right P (Finset.mem_sdiff.mpr ⟨heH, hecov⟩), ?_⟩
          exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl e, hH e heH⟩
      · intro he
        rcases Finset.mem_biUnion.mp he with ⟨S, hSD, heS⟩
        rcases Finset.mem_union.mp hSD with hSP | hSrem
        · exact (Finset.mem_filter.mp (hP_sub hSP)).2 heS
        · have heq : e = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heS).1
            (by rw [(Finset.mem_powersetCard.mp heS).2, hH S (Finset.mem_sdiff.mp hSrem).1])
          subst heq
          exact (Finset.mem_sdiff.mp hSrem).1
    · intro S hSD T hTD hne
      rcases Finset.mem_union.mp hSD with hSP | hSrem <;>
      rcases Finset.mem_union.mp hTD with hTP | hTrem
      · exact hP_disj hSP hTP hne
      · rw [Finset.disjoint_left]
        intro e heS heT
        have heq : e = T := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heT).1
          (by rw [(Finset.mem_powersetCard.mp heT).2, hH T (Finset.mem_sdiff.mp hTrem).1])
        subst heq
        exact (Finset.mem_sdiff.mp hTrem).2 (Finset.mem_biUnion.mpr ⟨S, hSP, heS⟩)
      · rw [Finset.disjoint_left]
        intro e heS heT
        have heq : e = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heS).1
          (by rw [(Finset.mem_powersetCard.mp heS).2, hH S (Finset.mem_sdiff.mp hSrem).1])
        subst heq
        exact (Finset.mem_sdiff.mp hSrem).2 (Finset.mem_biUnion.mpr ⟨T, hTP, heT⟩)
      · rw [Finset.disjoint_left]
        intro e heS heT
        have h1 : e = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heS).1
          (by rw [(Finset.mem_powersetCard.mp heS).2, hH S (Finset.mem_sdiff.mp hSrem).1])
        have h2 : e = T := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heT).1
          (by rw [(Finset.mem_powersetCard.mp heT).2, hH T (Finset.mem_sdiff.mp hTrem).1])
        exact hne (h1.symm.trans h2)
  have hD_card : D.card = H.card - r * P.card := by
    have hcov_le : covered.card ≤ H.card := Finset.card_le_card hcov_sub
    have hrem_card : rem.card = H.card - covered.card := Finset.card_sdiff_of_subset hcov_sub
    rw [Finset.card_union_of_disjoint hP_disj_rem, hrem_card, hcov_card]
    have hmul : (r + 1) * P.card = P.card + r * P.card := by ring
    omega
  let H' : Finset (Finset (Fin n)) := H \ F
  have hH'_sub : H' ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e (Finset.mem_sdiff.mp he).1⟩
  have hH'_free : ¬ H'.ContainsCompleteHypergraph r (r + 1) := by
    rintro ⟨S, hScard, hSsub⟩
    have hSinQ : S ∈ cliquesOf n r H := by
      rw [cliquesOf, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ S, hScard⟩, fun e he ↦ (Finset.mem_sdiff.mp (hSsub he)).1⟩
    rcases hF_hit S hSinQ with ⟨e, heF, heS⟩
    exact (Finset.mem_sdiff.mp (hSsub heS)).2 heF
  have hH'_le : H'.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    refine Finset.le_sup (f := Finset.card) (b := H') ?_
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hH'_sub, hH'_free⟩
  have hD_le_H' : D.card ≤ H'.card := by
    rw [hD_card, Finset.card_sdiff_of_subset hF_sub]
    exact Nat.sub_le_sub_left hbound H.card
  exact ⟨D, hdecomp, hD_le_H'.trans hH'_le⟩

open scoped Classical in
/-- Monotonicity embedding: `PureCover N r` implies Erdős Problem #719 for ALL `n ≤ N`. -/
theorem exists_decomp_of_pure_cover_le {N r : ℕ} (hpure : PureCover N r)
    {n : ℕ} (hle : n ≤ N) (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  let ι : Fin n ↪ Fin N := (Fin.castLEOrderEmb hle).toEmbedding
  let lift : Finset (Fin n) ↪ Finset (Fin N) := (Finset.mapEmbedding ι).toEmbedding
  let Q : Finset (Finset (Fin n)) := cliquesOf n r H
  let Q' : Finset (Finset (Fin N)) := Q.map lift
  have hQ'_card : ∀ S' ∈ Q', S'.card = r + 1 := by
    intro S' hS'
    rcases Finset.mem_map.mp hS' with ⟨S, hSQ, rfl⟩
    change (S.map ι).card = r + 1
    rw [Finset.card_map]
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSQ).1).2
  obtain ⟨P', hP'_sub, hP'_disj, F', hF'_sub, hF'_hit, hF'_bound⟩ := hpure Q' hQ'_card
  let P : Finset (Finset (Fin n)) := Q.filter fun S ↦ lift S ∈ P'
  have hP_map : P.map lift = P' := by
    ext S'
    simp only [Finset.mem_map, P, Finset.mem_filter]
    constructor
    · rintro ⟨S, ⟨_, hSP'⟩, rfl⟩; exact hSP'
    · intro hSP'
      rcases Finset.mem_map.mp (hP'_sub hSP') with ⟨S, hSQ, rfl⟩
      exact ⟨S, ⟨hSQ, hSP'⟩, rfl⟩
  have hP_card : P.card = P'.card := by rw [← Finset.card_map lift, hP_map]
  have hP_sub : P ⊆ Q := Finset.filter_subset _ Q
  have hP_disj : IsFaceDisjoint r P := by
    intro S₁ hS₁ S₂ hS₂ hne
    have hdisj' : Disjoint ((lift S₁).powersetCard r) ((lift S₂).powersetCard r) :=
      hP'_disj (Finset.mem_filter.mp hS₁).2 (Finset.mem_filter.mp hS₂).2
        (fun h ↦ hne (lift.injective h))
    rw [Finset.disjoint_left] at hdisj' ⊢
    intro e he₁ he₂
    have he₁' : lift e ∈ (lift S₁).powersetCard r := by
      rcases Finset.mem_powersetCard.mp he₁ with ⟨hsub, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hsub, by
        change (e.map ι).card = r; rw [Finset.card_map, hcard]⟩
    have he₂' : lift e ∈ (lift S₂).powersetCard r := by
      rcases Finset.mem_powersetCard.mp he₂ with ⟨hsub, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hsub, by
        change (e.map ι).card = r; rw [Finset.card_map, hcard]⟩
    exact hdisj' he₁' he₂'
  let F : Finset (Finset (Fin n)) := H.filter fun e ↦ lift e ∈ F'
  have hF_sub : F ⊆ H := Finset.filter_subset _ H
  have hF_map_sub : F.map lift ⊆ F' := by
    intro e' he'
    rcases Finset.mem_map.mp he' with ⟨e, heF, rfl⟩
    exact (Finset.mem_filter.mp heF).2
  have hF_card_le : F.card ≤ F'.card := by
    rw [← Finset.card_map lift]
    exact Finset.card_le_card hF_map_sub
  have hF_hit : HitsCliques r F Q := by
    intro S hSQ
    have hS'_mem : lift S ∈ Q' := Finset.mem_map.mpr ⟨S, hSQ, rfl⟩
    rcases hF'_hit (lift S) hS'_mem with ⟨e', he'F', he'S'⟩
    rcases Finset.mem_powersetCard.mp he'S' with ⟨he'_sub, he'_card⟩
    let e : Finset (Fin n) := S.filter fun x ↦ ι x ∈ e'
    have he_map : lift e = e' := by
      ext y
      change y ∈ e.map ι ↔ y ∈ e'
      simp only [Finset.mem_map, e, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxe'⟩, rfl⟩; exact hxe'
      · intro hye'
        have hyS' : y ∈ S.map ι := he'_sub hye'
        rcases Finset.mem_map.mp hyS' with ⟨x, hxS, rfl⟩
        exact ⟨x, ⟨hxS, hye'⟩, rfl⟩
    have he_card : e.card = r := by
      have : (e.map ι).card = r := by
        change (lift e).card = r
        rw [he_map, he'_card]
      rwa [Finset.card_map] at this
    have he_in_S : e ∈ S.powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ S, he_card⟩
    have he_in_H : e ∈ H := (Finset.mem_filter.mp hSQ).2 he_in_S
    exact ⟨e, Finset.mem_filter.mpr ⟨he_in_H, he_map ▸ he'F'⟩, he_in_S⟩
  exact exists_decomp_of_primal_packing_and_hit H hH P hP_sub hP_disj F hF_sub hF_hit
    (by rw [hP_card]; exact hF_card_le.trans hF'_bound)

open scoped Classical in
/-- Auxiliary symmetry lemma: for any two `k`-subsets `S₁, S₂` of `Fin n`, there exists a
permutation `τ : Equiv.Perm (Fin n)` mapping `S₁` onto `S₂`. -/
private lemma exists_perm_map_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card) :
    ∃ τ : Equiv.Perm (Fin n), S₁.map τ.toEmbedding = S₂ := by
  have hcomp_card : S₁ᶜ.card = S₂ᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have h1 : Fintype.card {x : Fin n // x ∈ S₁} = Fintype.card {x : Fin n // x ∈ S₂} := by
    rw [Fintype.card_coe, Fintype.card_coe, hcard]
  have h2 : Fintype.card {x : Fin n // x ∈ S₁ᶜ} = Fintype.card {x : Fin n // x ∈ S₂ᶜ} := by
    rw [Fintype.card_coe, Fintype.card_coe, hcomp_card]
  let e1 : {x : Fin n // x ∈ S₁} ≃ {x : Fin n // x ∈ S₂} := Fintype.equivOfCardEq h1
  let e2 : {x : Fin n // x ∈ S₁ᶜ} ≃ {x : Fin n // x ∈ S₂ᶜ} := Fintype.equivOfCardEq h2
  let split1 : Fin n ≃ {x : Fin n // x ∈ S₁} ⊕ {x : Fin n // x ∈ S₁ᶜ} :=
    { toFun := fun x ↦ if hx : x ∈ S₁ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s ↦ match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : b.1 ∉ S₁ := Finset.mem_compl.mp b.2
          simp [hnot] }
  let split2 : Fin n ≃ {x : Fin n // x ∈ S₂} ⊕ {x : Fin n // x ∈ S₂ᶜ} :=
    { toFun := fun x ↦ if hx : x ∈ S₂ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      invFun := fun s ↦ match s with | Sum.inl a => a.1 | Sum.inr b => b.1
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : b.1 ∉ S₂ := Finset.mem_compl.mp b.2
          simp [hnot] }
  let τ : Equiv.Perm (Fin n) := (split1.trans (Equiv.sumCongr e1 e2)).trans split2.symm
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hxS₁, rfl⟩
    have hτx : τ x = (e1 ⟨x, hxS₁⟩).1 := by
      change split2.symm ((Equiv.sumCongr e1 e2) (split1 x)) = (e1 ⟨x, hxS₁⟩).1
      have hs1 : split1 x = Sum.inl ⟨x, hxS₁⟩ := by
        show (if hx : x ∈ S₁ then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩ :
          {y : Fin n // y ∈ S₁} ⊕ {y : Fin n // y ∈ S₁ᶜ}) = Sum.inl ⟨x, hxS₁⟩
        simp only [hxS₁, ↓reduceDIte]
      rw [hs1, Equiv.sumCongr_apply, Sum.map_inl]
      rfl
    rw [hτx]
    exact (e1 ⟨x, hxS₁⟩).2
  · intro hyS₂
    let a := e1.symm ⟨y, hyS₂⟩
    refine ⟨a.1, a.2, ?_⟩
    change split2.symm ((Equiv.sumCongr e1 e2) (split1 a.1)) = y
    have hstep : split1 a.1 = Sum.inl a := by
      show (if hx : a.1 ∈ S₁ then Sum.inl ⟨a.1, hx⟩ else Sum.inr ⟨a.1, Finset.mem_compl.mpr hx⟩ :
        {y : Fin n // y ∈ S₁} ⊕ {y : Fin n // y ∈ S₁ᶜ}) = Sum.inl a
      simp only [a.2, ↓reduceDIte]
    rw [hstep, Equiv.sumCongr_apply, Sum.map_inl]
    change (e1 a).1 = y
    simp only [a, Equiv.apply_symm_apply]

open scoped Classical in
/-- **Constant-Weight Code Averaging Bound (`|C| * |Q| ≤ C(n, r+1) * |P|`):**
If `C` is any `r`-face-disjoint family of `(r + 1)`-subsets of `Fin n`, then any `(r + 1)`-family
`Q` with maximum face-disjoint packing `P ⊆ Q` satisfies
`C.card * Q.card ≤ Nat.choose n (r + 1) * P.card`. -/
theorem code_averaging_card_le {n r : ℕ}
    (C Q P : Finset (Finset (Fin n)))
    (hC_card : ∀ W ∈ C, W.card = r + 1) (hC_disj : IsFaceDisjoint r C)
    (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    C.card * Q.card ≤ Nat.choose n (r + 1) * P.card := by
  by_cases hCe : C = ∅
  · subst hCe; simp
  · have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCe
    obtain ⟨W₀, hW₀C⟩ := hCne
    let allP : Finset (Equiv.Perm (Fin n)) := Finset.univ
    let layer : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (r + 1)
    let cnt : Finset (Fin n) → Finset (Fin n) → ℕ := fun W S ↦
      (allP.filter fun σ ↦ W.map σ.toEmbedding = S).card
    have hcnt_const : ∀ W ∈ layer, ∀ S ∈ layer, cnt W S = cnt W₀ W₀ := by
      intro W hW S hS
      have hW_c : W.card = r + 1 := (Finset.mem_powersetCard.mp hW).2
      have hS_c : S.card = r + 1 := (Finset.mem_powersetCard.mp hS).2
      have hW₀_c : W₀.card = r + 1 := hC_card W₀ hW₀C
      obtain ⟨τ₁, hτ₁⟩ := exists_perm_map_eq (hW₀_c.trans hW_c.symm)
      obtain ⟨τ₂, hτ₂⟩ := exists_perm_map_eq (hS_c.trans hW₀_c.symm)
      refine Finset.card_bij (fun σ _ ↦ (τ₁.trans σ).trans τ₂) ?_ ?_ ?_
      · intro σ hσ
        have hmap : W.map σ.toEmbedding = S := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
        constructor
        · rintro ⟨x, hxW₀, rfl⟩
          have h1 : τ₁ x ∈ W := hτ₁ ▸ Finset.mem_map.mpr ⟨x, hxW₀, rfl⟩
          have h2 : σ (τ₁ x) ∈ S := hmap ▸ Finset.mem_map.mpr ⟨τ₁ x, h1, rfl⟩
          exact hτ₂ ▸ Finset.mem_map.mpr ⟨σ (τ₁ x), h2, rfl⟩
        · intro hyW₀
          have hy' : y ∈ S.map τ₂.toEmbedding := hτ₂.symm ▸ hyW₀
          rcases Finset.mem_map.mp hy' with ⟨z, hzS, rfl⟩
          have hz' : z ∈ W.map σ.toEmbedding := hmap.symm ▸ hzS
          rcases Finset.mem_map.mp hz' with ⟨u, huW, rfl⟩
          have hu' : u ∈ W₀.map τ₁.toEmbedding := hτ₁.symm ▸ huW
          rcases Finset.mem_map.mp hu' with ⟨x, hxW₀, rfl⟩
          exact ⟨x, hxW₀, rfl⟩
      · intro σ₁ _ σ₂ _ heq
        ext1 x
        have h1 := Equiv.congr_fun heq (τ₁.symm x)
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1
        exact τ₂.injective h1
      · intro ρ hρ
        have hmap : W₀.map ρ.toEmbedding = W₀ := (Finset.mem_filter.mp hρ).2
        let σ := (τ₁.symm.trans ρ).trans τ₂.symm
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext y
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, σ, Equiv.trans_apply]
          constructor
          · rintro ⟨u, huW, rfl⟩
            have hu' : u ∈ W₀.map τ₁.toEmbedding := hτ₁.symm ▸ huW
            rcases Finset.mem_map.mp hu' with ⟨x, hxW₀, rfl⟩
            have h1 : τ₁.symm (τ₁.toEmbedding x) = x := τ₁.symm_apply_apply x
            rw [h1]
            have hrx : ρ x ∈ W₀ := hmap ▸ Finset.mem_map.mpr ⟨x, hxW₀, rfl⟩
            have hrx' : ρ x ∈ S.map τ₂.toEmbedding := hτ₂.symm ▸ hrx
            rcases Finset.mem_map.mp hrx' with ⟨z, hzS, hzeq⟩
            have hz2 : τ₂.symm (ρ x) = z := by
              rw [← hzeq]; exact τ₂.symm_apply_apply z
            rwa [hz2]
          · intro hyS
            have hty : τ₂ y ∈ W₀ := hτ₂ ▸ Finset.mem_map.mpr ⟨y, hyS, rfl⟩
            have hty' : τ₂ y ∈ W₀.map ρ.toEmbedding := hmap.symm ▸ hty
            rcases Finset.mem_map.mp hty' with ⟨x, hxW₀, hxeq⟩
            refine ⟨τ₁ x, hτ₁ ▸ Finset.mem_map.mpr ⟨x, hxW₀, rfl⟩, ?_⟩
            rw [τ₁.symm_apply_apply x]
            change τ₂.symm (ρ x) = y
            rw [Equiv.toEmbedding_apply] at hxeq
            rw [hxeq, τ₂.symm_apply_apply y]
        · ext1 x; simp [σ]
    let c₀ : ℕ := cnt W₀ W₀
    have hsum_allP : ∑ S ∈ layer, cnt W₀ S = allP.card := by
      have hpart : allP = layer.biUnion (fun S ↦ allP.filter fun σ ↦ W₀.map σ.toEmbedding = S) := by
        ext σ
        simp only [allP, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        refine ⟨W₀.map σ.toEmbedding, ?_, rfl⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_map, hC_card W₀ hW₀C]⟩
      have hdisj : (layer : Set (Finset (Fin n))).PairwiseDisjoint
          (fun S ↦ allP.filter fun σ ↦ W₀.map σ.toEmbedding = S) := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hpart, Finset.card_biUnion hdisj]
    have hallP_eq : Nat.choose n (r + 1) * c₀ = allP.card := by
      have h1 : ∑ S ∈ layer, cnt W₀ S = layer.card * c₀ := by
        have hW₀_layer : W₀ ∈ layer :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hC_card W₀ hW₀C⟩
        rw [Finset.sum_congr rfl (fun S hS ↦ hcnt_const W₀ hW₀_layer S hS),
          Finset.sum_const, smul_eq_mul]
      have hlayer_card : layer.card = Nat.choose n (r + 1) := by
        simp [layer]
      rw [← hlayer_card, ← h1, hsum_allP]
    have hc₀_pos : 0 < c₀ := by
      have hallP_pos : 0 < allP.card := Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_univ _⟩
      by_contra h0
      have hc0 : c₀ = 0 := by omega
      rw [hc0, mul_zero] at hallP_eq
      omega
    -- Double-count pairs (σ, W) with σ(W) ∈ Q!
    let emb : Equiv.Perm (Fin n) → (Finset (Fin n) ↪ Finset (Fin n)) :=
      fun σ ↦ (Finset.mapEmbedding σ.toEmbedding).toEmbedding
    have hupper : ∑ σ ∈ allP, (Q ∩ C.map (emb σ)).card ≤
        allP.card * P.card := by
      calc ∑ σ ∈ allP, (Q ∩ C.map (emb σ)).card
          ≤ ∑ _σ ∈ allP, P.card := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            refine hP_max _ Finset.inter_subset_left ?_
            intro S₁ hS₁ S₂ hS₂ hne
            rcases Finset.mem_map.mp (Finset.mem_inter.mp hS₁).2 with ⟨W₁, hW₁C, rfl⟩
            rcases Finset.mem_map.mp (Finset.mem_inter.mp hS₂).2 with ⟨W₂, hW₂C, rfl⟩
            have hneW : W₁ ≠ W₂ := fun h ↦ hne (congrArg _ h)
            have hdisjW : Disjoint (W₁.powersetCard r) (W₂.powersetCard r) :=
              hC_disj hW₁C hW₂C hneW
            rw [Finset.disjoint_left] at hdisjW ⊢
            intro e he₁ he₂
            rcases Finset.mem_powersetCard.mp he₁ with ⟨he₁_sub, he_card⟩
            rcases Finset.mem_powersetCard.mp he₂ with ⟨he₂_sub, _⟩
            let e' := e.map σ.symm.toEmbedding
            have he'1 : e' ∈ W₁.powersetCard r := by
              refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, he_card]⟩
              intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, hye, rfl⟩
              have hy1 : y ∈ W₁.map σ.toEmbedding := he₁_sub hye
              rcases Finset.mem_map.mp hy1 with ⟨z, hzW₁, rfl⟩
              simpa using hzW₁
            have he'2 : e' ∈ W₂.powersetCard r := by
              refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_map, he_card]⟩
              intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, hye, rfl⟩
              have hy2 : y ∈ W₂.map σ.toEmbedding := he₂_sub hye
              rcases Finset.mem_map.mp hy2 with ⟨z, hzW₂, rfl⟩
              simpa using hzW₂
            exact hdisjW he'1 he'2
        _ = allP.card * P.card := by rw [Finset.sum_const, smul_eq_mul]
    have hlower : ∑ σ ∈ allP, (Q ∩ C.map (emb σ)).card =
        C.card * Q.card * c₀ := by
      have hterm : ∀ σ ∈ allP, (Q ∩ C.map (emb σ)).card =
          ∑ W ∈ C, ∑ S ∈ Q, if W.map σ.toEmbedding = S then 1 else 0 := by
        intro σ _
        have heq_filter : Q ∩ C.map (emb σ) =
            (C.filter fun W ↦ W.map σ.toEmbedding ∈ Q).map (emb σ) := by
          ext S
          simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter]
          constructor
          · rintro ⟨hSQ, ⟨W, hWC, rfl⟩⟩; exact ⟨W, ⟨hWC, hSQ⟩, rfl⟩
          · rintro ⟨W, ⟨hWC, hWQ⟩, rfl⟩; exact ⟨hWQ, ⟨W, hWC, rfl⟩⟩
        rw [heq_filter, Finset.card_map, Finset.card_filter]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        by_cases hWQ : W.map σ.toEmbedding ∈ Q
        · simp [hWQ]
        · simp only [hWQ, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun S hSQ ↦ ?_
          have hne : W.map σ.toEmbedding ≠ S := fun h ↦ hWQ (h ▸ hSQ)
          simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap : ∑ W ∈ C, ∑ σ ∈ allP, ∑ S ∈ Q, (if W.map σ.toEmbedding = S then 1 else 0) =
          ∑ W ∈ C, ∑ S ∈ Q, cnt W S := by
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [cnt, Finset.card_filter]
      rw [hswap]
      have hval : ∀ W ∈ C, ∑ S ∈ Q, cnt W S = Q.card * c₀ := by
        intro W hWC
        have hW_layer : W ∈ layer :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hC_card W hWC⟩
        have hinner : ∀ S ∈ Q, cnt W S = c₀ := fun S hSQ ↦
          hcnt_const W hW_layer S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ_card S hSQ⟩)
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_assoc]
    have hmul_le : (C.card * Q.card) * c₀ ≤ (Nat.choose n (r + 1) * P.card) * c₀ := by
      calc (C.card * Q.card) * c₀
          = ∑ σ ∈ allP, (Q ∩ C.map (emb σ)).card := hlower.symm
        _ ≤ allP.card * P.card := hupper
        _ = (Nat.choose n (r + 1) * c₀) * P.card := by rw [← hallP_eq]
        _ = (Nat.choose n (r + 1) * P.card) * c₀ := by ring
    exact Nat.le_of_mul_le_mul_right hmul_le hc₀_pos

/-- Standalone rational Cauchy–Schwarz identity for inverse positive weights. -/
private lemma cauchy_schwarz_inv_q {α : Type*} (S : Finset α) (w d : α → ℚ)
    (hw : ∀ v ∈ S, 0 ≤ w v) (hd : ∀ v ∈ S, 0 < d v) :
    (∑ v ∈ S, w v) ^ 2 ≤ (∑ v ∈ S, w v / d v) * (∑ v ∈ S, w v * d v) := by
  have hnonneg : (0 : ℚ) ≤
      ∑ u ∈ S, ∑ v ∈ S, w u * w v * (d u - d v) ^ 2 / (d u * d v) := by
    refine Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun v hv ↦ ?_
    exact div_nonneg (mul_nonneg (mul_nonneg (hw u hu) (hw v hv)) (sq_nonneg _))
      (le_of_lt (mul_pos (hd u hu) (hd v hv)))
  have hterm : ∀ u ∈ S, ∀ v ∈ S,
      w u * w v * (d u - d v) ^ 2 / (d u * d v) =
      (w u / d u) * (w v * d v) + (w v / d v) * (w u * d u) - 2 * (w u * w v) := by
    intro u hu v hv
    have hdu : d u ≠ 0 := ne_of_gt (hd u hu)
    have hdv : d v ≠ 0 := ne_of_gt (hd v hv)
    field_simp [hdu, hdv]
    ring
  have h1 : ∑ u ∈ S, ∑ v ∈ S, w u * w v * (d u - d v) ^ 2 / (d u * d v) =
      ∑ u ∈ S, ∑ v ∈ S,
        ((w u / d u) * (w v * d v) + (w v / d v) * (w u * d u) - 2 * (w u * w v)) :=
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
  have hA : ∑ u ∈ S, ∑ v ∈ S, (w u / d u) * (w v * d v) =
      (∑ u ∈ S, w u / d u) * (∑ v ∈ S, w v * d v) := by
    rw [Finset.sum_mul_sum]
  have hB : ∑ u ∈ S, ∑ v ∈ S, (w v / d v) * (w u * d u) =
      (∑ v ∈ S, w v / d v) * (∑ u ∈ S, w u * d u) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have hC : ∑ u ∈ S, ∑ v ∈ S, (w u * w v) = (∑ v ∈ S, w v) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h2C : ∑ u ∈ S, ∑ v ∈ S, 2 * (w u * w v) = 2 * (∑ v ∈ S, w v) ^ 2 := by
    have hmul : ∀ u ∈ S, ∑ v ∈ S, 2 * (w u * w v) = 2 * ∑ v ∈ S, w u * w v := fun u _ ↦
      (Finset.mul_sum S (fun v ↦ w u * w v) 2).symm
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, hC]
  have h2 : ∑ u ∈ S, ∑ v ∈ S,
        ((w u / d u) * (w v * d v) + (w v / d v) * (w u * d u) - 2 * (w u * w v)) =
      2 * ((∑ v ∈ S, w v / d v) * (∑ v ∈ S, w v * d v) - (∑ v ∈ S, w v) ^ 2) := by
    have hsub1 : ∀ u ∈ S,
        ∑ v ∈ S, ((w u / d u) * (w v * d v) + (w v / d v) * (w u * d u) - 2 * (w u * w v)) =
        (∑ v ∈ S, (w u / d u) * (w v * d v)) + (∑ v ∈ S, (w v / d v) * (w u * d u)) -
          (∑ v ∈ S, 2 * (w u * w v)) := by
      intro u _
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hsub1, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, h2C]
    ring
  linarith

open scoped Classical in
/-- **Exact Permutation-Averaging Weighted Caro–Wei Theorem (`ℚ`):**
For any symmetric irreflexive relation `adj` on a finite set `S` and nonnegative rational weights
`w : α → ℚ` (`∀ v ∈ S, 0 ≤ w v`), there exists an independent set `I ⊆ S` satisfying
`(∑ v ∈ S, w v) ^ 2 ≤ (∑ v ∈ I, w v) * (∑ v ∈ S, w v * (1 + (S.filter (adj v)).card))`. -/
theorem weighted_caro_wei_q {α : Type*} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (S : Finset α) (w : α → ℚ) (hw : ∀ v ∈ S, 0 ≤ w v) :
    ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      (∑ v ∈ S, w v) ^ 2 ≤
        (∑ v ∈ I, w v) * (∑ v ∈ S, w v * (1 + ((S.filter (adj v)).card : ℚ))) := by
  let m : ℕ := S.card
  let eFin : {x // x ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let deg : α → ℕ := fun v ↦ (S.filter (adj v)).card
  let allP : Finset (Equiv.Perm (Fin m)) := Finset.univ
  let indOf : Equiv.Perm (Fin m) → Finset α := fun σ ↦
    S.filter fun v ↦ ∀ u, (hu : u ∈ S) → adj v u →
      ∀ (hv : v ∈ S), σ (eFin ⟨v, hv⟩) < σ (eFin ⟨u, hu⟩)
  have hind_sub : ∀ σ, indOf σ ⊆ S := fun _ ↦ Finset.filter_subset _ S
  have hind_ind : ∀ σ, ∀ u ∈ indOf σ, ∀ v ∈ indOf σ, ¬ adj u v := by
    intro σ u hu v hv hadj
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    have h1 : σ (eFin ⟨u, huS⟩) < σ (eFin ⟨v, hvS⟩) := (Finset.mem_filter.mp hu).2 v hvS hadj huS
    have h2 : σ (eFin ⟨v, hvS⟩) < σ (eFin ⟨u, huS⟩) :=
      (Finset.mem_filter.mp hv).2 u huS (hsym u v hadj) hvS
    exact lt_asymm h1 h2
  -- For each v ∈ S, exactly |Perm (Fin m)| / (1 + deg v) permutations put v ahead of all neighbors!
  have hcount : ∀ v ∈ S,
      ((allP.filter fun σ ↦ v ∈ indOf σ).card : ℚ) * (1 + (deg v : ℚ)) = (allP.card : ℚ) := by
    intro v hvS
    let Nv : Finset α := insert v (S.filter (adj v))
    have hv_not_nbr : v ∉ S.filter (adj v) := fun h ↦ hirr v (Finset.mem_filter.mp h).2
    have hNv_card : Nv.card = 1 + deg v := by
      rw [Finset.card_insert_of_notMem hv_not_nbr, add_comm]
    have hNv_sub : Nv ⊆ S := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hvS
      · exact (Finset.mem_filter.mp hu').1
    let minAt : α → Finset (Equiv.Perm (Fin m)) := fun u ↦
      allP.filter fun σ ↦ ∃ hu : u ∈ Nv, ∀ z, (hz : z ∈ Nv) → z ≠ u →
        σ (eFin ⟨u, hNv_sub hu⟩) < σ (eFin ⟨z, hNv_sub hz⟩)
    have hmin_v : minAt v = allP.filter fun σ ↦ v ∈ indOf σ := by
      ext σ
      simp only [minAt, Finset.mem_filter, allP, Finset.mem_univ, true_and, indOf]
      constructor
      · rintro ⟨_, hmin⟩
        refine ⟨hvS, fun u huS hadj _ ↦ ?_⟩
        have huNv : u ∈ Nv := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huS, hadj⟩)
        have hne : u ≠ v := fun h ↦ hirr v (h ▸ hadj)
        exact hmin u huNv hne
      · rintro ⟨_, hlt⟩
        refine ⟨Finset.mem_insert_self v _, fun z hz hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact False.elim (hne rfl)
        · exact hlt z (Finset.mem_filter.mp hz').1 (Finset.mem_filter.mp hz').2 hvS
    have hsame : ∀ u ∈ Nv, (minAt u).card = (minAt v).card := by
      intro u huNv
      let sw : Equiv.Perm (Fin m) := Equiv.swap (eFin ⟨u, hNv_sub huNv⟩) (eFin ⟨v, hvS⟩)
      refine Finset.card_bij (fun σ _ ↦ sw.trans σ) ?_ ?_ ?_
      · intro σ hσ
        rcases (Finset.mem_filter.mp hσ).2 with ⟨_, hmin⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self v _, fun z hz hzv ↦ ?_⟩
        simp only [Equiv.trans_apply, sw, Equiv.swap_apply_right]
        by_cases hzu : z = u
        · subst hzu
          rw [Equiv.swap_apply_left]
          exact hmin v (Finset.mem_insert_self v _) (Ne.symm hzv)
        · have hne1 : eFin ⟨z, hNv_sub hz⟩ ≠ eFin ⟨u, hNv_sub huNv⟩ := fun h ↦
            hzu (congrArg Subtype.val (eFin.injective h))
          have hne2 : eFin ⟨z, hNv_sub hz⟩ ≠ eFin ⟨v, hvS⟩ := fun h ↦
            hzv (congrArg Subtype.val (eFin.injective h))
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact hmin z hz hzu
      · intro σ₁ _ σ₂ _ heq
        ext1 i
        have h1 := Equiv.congr_fun heq (sw.symm i)
        simpa [Equiv.trans_apply] using h1
      · intro ρ hρ
        rcases (Finset.mem_filter.mp hρ).2 with ⟨_, hmin⟩
        refine ⟨sw.trans ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huNv, fun z hz hzu ↦ ?_⟩, ?_⟩
        · simp only [Equiv.trans_apply, sw, Equiv.swap_apply_left]
          by_cases hzv : z = v
          · subst hzv
            rw [Equiv.swap_apply_right]
            exact hmin u huNv (Ne.symm hzu)
          · have hne1 : eFin ⟨z, hNv_sub hz⟩ ≠ eFin ⟨u, hNv_sub huNv⟩ := fun h ↦
              hzu (congrArg Subtype.val (eFin.injective h))
            have hne2 : eFin ⟨z, hNv_sub hz⟩ ≠ eFin ⟨v, hvS⟩ := fun h ↦
              hzv (congrArg Subtype.val (eFin.injective h))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            exact hmin z hz hzv
        · ext i
          simp [Equiv.trans_apply, sw]
    have hpart : allP = Nv.biUnion minAt := by
      ext σ
      simp only [allP, Finset.mem_univ, Finset.mem_biUnion, true_iff]
      let img : Finset (Fin m) := Nv.attach.image fun z ↦ σ (eFin ⟨z.1, hNv_sub z.2⟩)
      have himg_ne : img.Nonempty :=
        ⟨σ (eFin ⟨v, hvS⟩), Finset.mem_image.mpr ⟨⟨v, Finset.mem_insert_self v _⟩, Finset.mem_attach _ _, rfl⟩⟩
      let y₀ := img.min' himg_ne
      rcases Finset.mem_image.mp (Finset.min'_mem img himg_ne) with ⟨⟨u, huNv⟩, _, hu_eq⟩
      refine ⟨u, huNv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huNv, fun z hz hzu ↦ ?_⟩⟩
      have hle : σ (eFin ⟨u, hNv_sub huNv⟩) ≤ σ (eFin ⟨z, hNv_sub hz⟩) := by
        rw [hu_eq]
        exact Finset.min'_le img _ (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
      have hne : σ (eFin ⟨u, hNv_sub huNv⟩) ≠ σ (eFin ⟨z, hNv_sub hz⟩) := fun h ↦
        hzu (congrArg Subtype.val (eFin.injective (σ.injective h))).symm
      exact lt_of_le_of_ne hle hne
    have hdisj : (Nv : Set α).PairwiseDisjoint minAt := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hu₁, hmin₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hu₂, hmin₂⟩
      exact lt_asymm (hmin₁ u₂ hu₂ (Ne.symm hne)) (hmin₂ u₁ hu₁ hne)
    have hcard_nat : (minAt v).card * (1 + deg v) = allP.card := by
      calc (minAt v).card * (1 + deg v)
          = Nv.card * (minAt v).card := by rw [hNv_card, mul_comm]
        _ = ∑ _u ∈ Nv, (minAt v).card := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ u ∈ Nv, (minAt u).card := Finset.sum_congr rfl fun u hu ↦ (hsame u hu).symm
        _ = (Nv.biUnion minAt).card := (Finset.card_biUnion hdisj).symm
        _ = allP.card := by rw [← hpart]
    rw [← hmin_v]
    exact_mod_cast hcard_nat
  -- Average ∑_{v ∈ indOf σ} w v over all σ ∈ allP!
  have hallP_ne : allP.Nonempty := ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_max⟩ := Finset.exists_max_image allP (fun σ ↦ ∑ v ∈ indOf σ, w v) hallP_ne
  have hsum_avg : ∑ σ ∈ allP, ∑ v ∈ indOf σ, w v =
      (allP.card : ℚ) * ∑ v ∈ S, w v / (1 + (deg v : ℚ)) := by
    have h1 : ∀ σ ∈ allP, ∑ v ∈ indOf σ, w v = ∑ v ∈ S, if v ∈ indOf σ then w v else 0 := by
      intro σ _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨hind_sub σ hv, hv⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvS ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hden_pos : (0 : ℚ) < 1 + (deg v : ℚ) := by
      have : (0 : ℚ) ≤ (deg v : ℚ) := Nat.cast_nonneg _
      linarith
    have hden_ne : (1 + (deg v : ℚ)) ≠ 0 := ne_of_gt hden_pos
    have hc : ((allP.filter fun a ↦ v ∈ indOf a).card : ℚ) * (1 + (deg v : ℚ)) = (allP.card : ℚ) :=
      hcount v hvS
    have hstep : (((allP.filter fun a ↦ v ∈ indOf a).card : ℚ) * w v) * (1 + (deg v : ℚ)) =
        ((allP.card : ℚ) * (w v / (1 + (deg v : ℚ)))) * (1 + (deg v : ℚ)) := by
      rw [mul_assoc, mul_comm (w v), ← mul_assoc, hc, mul_assoc, div_mul_cancel₀ _ hden_ne]
    exact mul_right_cancel₀ hden_ne hstep
  have havg_le : ∑ v ∈ S, w v / (1 + (deg v : ℚ)) ≤ ∑ v ∈ indOf σ₀, w v := by
    have hallP_pos : (0 : ℚ) < (allP.card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr hallP_ne
    have hle : (allP.card : ℚ) * ∑ v ∈ S, w v / (1 + (deg v : ℚ)) ≤
        (allP.card : ℚ) * ∑ v ∈ indOf σ₀, w v := by
      rw [← hsum_avg]
      calc ∑ σ ∈ allP, ∑ v ∈ indOf σ, w v
          ≤ ∑ _σ ∈ allP, ∑ v ∈ indOf σ₀, w v := Finset.sum_le_sum fun σ hσ ↦ hσ₀_max σ hσ
        _ = (allP.card : ℚ) * ∑ v ∈ indOf σ₀, w v := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hle hallP_pos
  have hdeg_pos : ∀ v ∈ S, (0 : ℚ) < 1 + (deg v : ℚ) := fun v _ ↦ by
    have : (0 : ℚ) ≤ (deg v : ℚ) := Nat.cast_nonneg _
    linarith
  have hcs : (∑ v ∈ S, w v) ^ 2 ≤
      (∑ v ∈ S, w v / (1 + (deg v : ℚ))) * (∑ v ∈ S, w v * (1 + (deg v : ℚ))) :=
    cauchy_schwarz_inv_q S w (fun v ↦ 1 + (deg v : ℚ)) hw hdeg_pos
  have hden_nonneg : 0 ≤ ∑ v ∈ S, w v * (1 + (deg v : ℚ)) :=
    Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw v hv) (le_of_lt (hdeg_pos v hv))
  refine ⟨indOf σ₀, hind_sub σ₀, hind_ind σ₀, ?_⟩
  exact hcs.trans (mul_le_mul_of_nonneg_right havg_le hden_nonneg)

/-! ### Section 2: Partition-Code Zero-Collision Theorem & Pure-Kernel `BitTrie` Reflection -/

/-- A list of color classes of `a`-subsets of `Fin n` is a valid `(n, a)`-coloring if every
word has size `a`, distinct words in the same class share at most `a - 2` elements, and
distinct classes are pairwise disjoint. -/
def IsValidColoring (n a : ℕ) (cs : List (Finset (Finset (Fin n)))) : Prop :=
  (∀ S ∈ cs, ∀ x ∈ S, x.card = a) ∧
  (∀ S ∈ cs, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x ∩ y).card + 2 ≤ a) ∧
  ∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j → Disjoint cs[i] cs[j]

/-- Two `w`-sets (`w ≥ 2`) are `(w - 1)`-face-disjoint iff they share at most `w - 2` vertices. -/
private lemma disjoint_powersetCard_iff_inter_le {n w : ℕ} {A B : Finset (Fin n)}
    (hw : 2 ≤ w) (hA : A.card = w) (hB : B.card = w) (hne : A ≠ B) :
    Disjoint (A.powersetCard (w - 1)) (B.powersetCard (w - 1)) ↔ (A ∩ B).card + 2 ≤ w := by
  constructor
  · intro hdisj
    by_contra hlt
    have hge : w - 1 ≤ (A ∩ B).card := by omega
    have hle : (A ∩ B).card ≤ w := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hA)
    by_cases heq : (A ∩ B).card = w
    · have hAeq : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hBeq : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (hAeq.symm.trans hBeq)
    · have hcard : (A ∩ B).card = w - 1 := by omega
      have h1 : A ∩ B ∈ A.powersetCard (w - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcard⟩
      have h2 : A ∩ B ∈ B.powersetCard (w - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard⟩
      exact Finset.disjoint_left.mp hdisj h1 h2
  · intro hle
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_powersetCard.mp heA with ⟨hsubA, hcard⟩
    rcases Finset.mem_powersetCard.mp heB with ⟨hsubB, _⟩
    have hsub : e ⊆ A ∩ B := Finset.subset_inter hsubA hsubB
    have h1 : e.card ≤ (A ∩ B).card := Finset.card_le_card hsub
    omega

/-- Lifting a pair `(x, y)` from `Fin n₁ × Fin n₂` into `Fin (n₁ + n₂)`. -/
def joinPair (n₁ n₂ : ℕ) (x : Finset (Fin n₁)) (y : Finset (Fin n₂)) : Finset (Fin (n₁ + n₂)) :=
  x.map (Fin.castAddEmb n₂) ∪ y.map (Fin.natAddEmb n₁)

private lemma joinPair_disjoint (n₁ n₂ : ℕ) (x : Finset (Fin n₁)) (y : Finset (Fin n₂)) :
    Disjoint (x.map (Fin.castAddEmb n₂)) (y.map (Fin.natAddEmb n₁)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases Finset.mem_map.mp hz1 with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hz2 with ⟨b, _, heq⟩
  have hval := congrArg Fin.val heq
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma joinPair_card (n₁ n₂ : ℕ) (x : Finset (Fin n₁)) (y : Finset (Fin n₂)) :
    (joinPair n₁ n₂ x y).card = x.card + y.card := by
  rw [joinPair, Finset.card_union_of_disjoint (joinPair_disjoint n₁ n₂ x y),
    Finset.card_map, Finset.card_map]

private lemma joinPair_inter_card (n₁ n₂ : ℕ) (x₁ x₂ : Finset (Fin n₁)) (y₁ y₂ : Finset (Fin n₂)) :
    (joinPair n₁ n₂ x₁ y₁ ∩ joinPair n₁ n₂ x₂ y₂).card = (x₁ ∩ x₂).card + (y₁ ∩ y₂).card := by
  have hset : joinPair n₁ n₂ x₁ y₁ ∩ joinPair n₁ n₂ x₂ y₂ =
      (x₁ ∩ x₂).map (Fin.castAddEmb n₂) ∪ (y₁ ∩ y₂).map (Fin.natAddEmb n₁) := by
    ext z
    simp only [joinPair, Finset.mem_inter, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨⟨a₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩, ⟨a₂, ha₂, h2⟩ | ⟨b₂, hb₂, h2⟩⟩
      · left; exact ⟨a₁, ⟨ha₁, (Fin.castAddEmb n₂).injective h2 ▸ ha₂⟩, rfl⟩
      · exfalso; have hv := congrArg Fin.val h2; simp at hv; omega
      · exfalso; have hv := congrArg Fin.val h2; simp at hv; omega
      · right; exact ⟨b₁, ⟨hb₁, (Fin.natAddEmb n₁).injective h2 ▸ hb₂⟩, rfl⟩
    · rintro (⟨a, ⟨ha₁, ha₂⟩, rfl⟩ | ⟨b, ⟨hb₁, hb₂⟩, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha₁, rfl⟩, Or.inl ⟨a, ha₂, rfl⟩⟩
      · exact ⟨Or.inr ⟨b, hb₁, rfl⟩, Or.inr ⟨b, hb₂, rfl⟩⟩
  rw [hset, Finset.card_union_of_disjoint (joinPair_disjoint n₁ n₂ (x₁ ∩ x₂) (y₁ ∩ y₂)),
    Finset.card_map, Finset.card_map]

private lemma joinPair_inj {n₁ n₂ : ℕ} {x₁ x₂ : Finset (Fin n₁)} {y₁ y₂ : Finset (Fin n₂)}
    (heq : joinPair n₁ n₂ x₁ y₁ = joinPair n₁ n₂ x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · ext a
    have hmem : (Fin.castAddEmb n₂) a ∈ joinPair n₁ n₂ x₁ y₁ ↔
        (Fin.castAddEmb n₂) a ∈ joinPair n₁ n₂ x₂ y₂ := by rw [heq]
    have hL : ∀ x y, (Fin.castAddEmb n₂) a ∈ joinPair n₁ n₂ x y ↔ a ∈ x := by
      intro x y
      simp only [joinPair, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨a', ha', h1⟩ | ⟨b, _, h1⟩)
        · exact (Fin.castAddEmb n₂).injective h1 ▸ ha'
        · exfalso; have hv := congrArg Fin.val h1; simp at hv; omega
      · intro ha; exact Or.inl ⟨a, ha, rfl⟩
    rwa [hL, hL] at hmem
  · ext b
    have hmem : (Fin.natAddEmb n₁) b ∈ joinPair n₁ n₂ x₁ y₁ ↔
        (Fin.natAddEmb n₁) b ∈ joinPair n₁ n₂ x₂ y₂ := by rw [heq]
    have hR : ∀ x y, (Fin.natAddEmb n₁) b ∈ joinPair n₁ n₂ x y ↔ b ∈ y := by
      intro x y
      simp only [joinPair, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro (⟨a, _, h1⟩ | ⟨b', hb', h1⟩)
        · exfalso; have hv := congrArg Fin.val h1; simp at hv; omega
        · exact (Fin.natAddEmb n₁).injective h1 ▸ hb'
      · intro hb; exact Or.inr ⟨b, hb, rfl⟩
    rwa [hR, hR] at hmem

/-- Product code of a single odd-`a` layer `(As, Bs)`. -/
def layerCode (n₁ n₂ : ℕ) (As : List (Finset (Finset (Fin n₁))))
    (Bs : List (Finset (Finset (Fin n₂)))) : Finset (Finset (Fin (n₁ + n₂))) :=
  (As.zip Bs).foldr
    (fun (p : Finset (Finset (Fin n₁)) × Finset (Finset (Fin n₂))) acc ↦
      ((p.1 ×ˢ p.2).image fun q ↦ joinPair n₁ n₂ q.1 q.2) ∪ acc) ∅

private lemma mem_layerCode_iff {n₁ n₂ : ℕ} {As : List (Finset (Finset (Fin n₁)))}
    {Bs : List (Finset (Finset (Fin n₂)))} {S : Finset (Fin (n₁ + n₂))} :
    S ∈ layerCode n₁ n₂ As Bs ↔
      ∃ (i : ℕ) (hiA : i < As.length) (hiB : i < Bs.length),
        ∃ x ∈ As[i], ∃ y ∈ Bs[i], S = joinPair n₁ n₂ x y := by
  induction As generalizing Bs with
  | nil => simp [layerCode]
  | cons A As ih =>
    cases Bs with
    | nil => simp [layerCode]
    | cons B Bs =>
      simp only [layerCode, List.zip_cons_cons, List.foldr_cons, Finset.mem_union,
        Finset.mem_image, Finset.mem_product]
      constructor
      · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ | hrest)
        · exact ⟨0, by simp, by simp, x, hx, y, hy, rfl⟩
        · rcases (ih (Bs := Bs)).mp hrest with ⟨i, hiA, hiB, x, hx, y, hy, rfl⟩
          exact ⟨i + 1, by simp [hiA], by simp [hiB], x, hx, y, hy, rfl⟩
      · rintro ⟨i, hiA, hiB, x, hx, y, hy, rfl⟩
        cases i with
        | zero => exact Or.inl ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        | succ i =>
          right
          exact (ih (Bs := Bs)).mpr ⟨i, by simp at hiA; exact hiA, by simp at hiB; exact hiB,
            x, hx, y, hy, rfl⟩

private lemma layerCode_card {n₁ n₂ a b : ℕ} {As : List (Finset (Finset (Fin n₁)))}
    {Bs : List (Finset (Finset (Fin n₂)))}
    (hA : IsValidColoring n₁ a As) (hB : IsValidColoring n₂ b Bs) :
    (layerCode n₁ n₂ As Bs).card = ((As.zip Bs).map fun p ↦ p.1.card * p.2.card).sum := by
  induction As generalizing Bs with
  | nil => simp [layerCode]
  | cons A As ih =>
    cases Bs with
    | nil => simp [layerCode]
    | cons B Bs =>
      simp only [layerCode, List.zip_cons_cons, List.foldr_cons, List.map_cons, List.sum_cons]
      have hA' : IsValidColoring n₁ a As := by
        refine ⟨fun S hS ↦ hA.1 S (List.mem_cons_of_mem _ hS),
          fun S hS ↦ hA.2.1 S (List.mem_cons_of_mem _ hS),
          fun i j hi hj hne ↦ hA.2.2 (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)⟩
      have hB' : IsValidColoring n₂ b Bs := by
        refine ⟨fun S hS ↦ hB.1 S (List.mem_cons_of_mem _ hS),
          fun S hS ↦ hB.2.1 S (List.mem_cons_of_mem _ hS),
          fun i j hi hj hne ↦ hB.2.2 (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)⟩
      have hdisj : Disjoint ((A ×ˢ B).image fun q ↦ joinPair n₁ n₂ q.1 q.2)
          (layerCode n₁ n₂ As Bs) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨x₁, y₁⟩, hxy₁, rfl⟩
        rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, _⟩
        rcases mem_layerCode_iff.mp h2 with ⟨i, hiA, _, x₂, hx₂, _, _, heq⟩
        have hx_eq : x₁ = x₂ := (joinPair_inj heq).1
        have hdisjA := hA.2.2 0 (i + 1) (by simp) (by simp [hiA]) (by omega)
        exact Finset.disjoint_left.mp hdisjA hx₁ (hx_eq ▸ hx₂)
      have hinj : Function.Injective (fun q : Finset (Fin n₁) × Finset (Fin n₂) ↦
          joinPair n₁ n₂ q.1 q.2) := by
        intro q₁ q₂ h
        have ⟨h1, h2⟩ := joinPair_inj h
        exact Prod.ext h1 h2
      change (((A ×ˢ B).image fun q ↦ joinPair n₁ n₂ q.1 q.2) ∪ layerCode n₁ n₂ As Bs).card = _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        Finset.card_product, ih hA' hB']

/-- **General Odd-`a` Partition-Code Zero-Collision Theorem:**
Given pairwise distinct odd left-weights `a ≤ w` (`2 ≤ w`) and valid `(n₁, a)` / `(n₂, w - a)`
colorings for each layer, the union of layer codes is `(w - 1)`-face-disjoint with exact size
equal to the sum of `|A_i| * |B_i|` across all layers. -/
theorem partition_code_valid {n₁ n₂ w : ℕ} (hw : 2 ≤ w)
    (layers : List (ℕ × List (Finset (Finset (Fin n₁))) × List (Finset (Finset (Fin n₂)))))
    (hnodup : (layers.map Prod.fst).Nodup)
    (hvalid : ∀ L ∈ layers, Odd L.1 ∧ L.1 ≤ w ∧
      IsValidColoring n₁ L.1 L.2.1 ∧ IsValidColoring n₂ (w - L.1) L.2.2) :
    ∃ C : Finset (Finset (Fin (n₁ + n₂))),
      (∀ S ∈ C, S.card = w) ∧ IsFaceDisjoint (w - 1) C ∧
      C.card = (layers.map fun L ↦ ((L.2.1.zip L.2.2).map fun p ↦ p.1.card * p.2.card).sum).sum := by
  have hmem_fold : ∀ (ls : List (ℕ × List (Finset (Finset (Fin n₁))) × List (Finset (Finset (Fin n₂)))))
      (S : Finset (Fin (n₁ + n₂))),
      S ∈ ls.foldr (fun L acc ↦ layerCode n₁ n₂ L.2.1 L.2.2 ∪ acc) ∅ ↔
        ∃ L ∈ ls, S ∈ layerCode n₁ n₂ L.2.1 L.2.2 := by
    intro ls S
    induction ls with
    | nil => simp
    | cons L ls ih => simp [ih]
  have hcard_S : ∀ S ∈ layers.foldr (fun L acc ↦ layerCode n₁ n₂ L.2.1 L.2.2 ∪ acc) ∅, S.card = w := by
    intro S hS
    rcases (hmem_fold layers S).mp hS with ⟨L, hL, hSL⟩
    rcases mem_layerCode_iff.mp hSL with ⟨i, hiA, hiB, x, hx, y, hy, rfl⟩
    obtain ⟨_, hle, hA, hB⟩ := hvalid L hL
    rw [joinPair_card, hA.1 _ (List.getElem_mem hiA) x hx, hB.1 _ (List.getElem_mem hiB) y hy]
    omega
  have hdisj_all : IsFaceDisjoint (w - 1)
      (layers.foldr (fun L acc ↦ layerCode n₁ n₂ L.2.1 L.2.2 ∪ acc) ∅) := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [disjoint_powersetCard_iff_inter_le hw (hcard_S S₁ hS₁) (hcard_S S₂ hS₂) hne]
    rcases (hmem_fold layers S₁).mp hS₁ with ⟨L₁, hL₁, hS₁L⟩
    rcases (hmem_fold layers S₂).mp hS₂ with ⟨L₂, hL₂, hS₂L⟩
    rcases mem_layerCode_iff.mp hS₁L with ⟨i₁, hiA₁, hiB₁, x₁, hx₁, y₁, hy₁, rfl⟩
    rcases mem_layerCode_iff.mp hS₂L with ⟨i₂, hiA₂, hiB₂, x₂, hx₂, y₂, hy₂, rfl⟩
    obtain ⟨hodd₁, hle₁, hA₁, hB₁⟩ := hvalid L₁ hL₁
    obtain ⟨hodd₂, hle₂, hA₂, hB₂⟩ := hvalid L₂ hL₂
    have hx₁_c : x₁.card = L₁.1 := hA₁.1 _ (List.getElem_mem hiA₁) x₁ hx₁
    have hy₁_c : y₁.card = w - L₁.1 := hB₁.1 _ (List.getElem_mem hiB₁) y₁ hy₁
    have hx₂_c : x₂.card = L₂.1 := hA₂.1 _ (List.getElem_mem hiA₂) x₂ hx₂
    have hy₂_c : y₂.card = w - L₂.1 := hB₂.1 _ (List.getElem_mem hiB₂) y₂ hy₂
    rw [joinPair_inter_card]
    have hx_le1 : (x₁ ∩ x₂).card ≤ L₁.1 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hx₁_c)
    have hx_le2 : (x₁ ∩ x₂).card ≤ L₂.1 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hx₂_c)
    have hy_le1 : (y₁ ∩ y₂).card ≤ w - L₁.1 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hy₁_c)
    have hy_le2 : (y₁ ∩ y₂).card ≤ w - L₂.1 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hy₂_c)
    by_cases ha_eq : L₁.1 = L₂.1
    · -- Same odd left-weight -> same layer L₁ = L₂ by hnodup!
      have hL_eq : L₁ = L₂ := by
        obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hL₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hL₂
        have hk₁' : k₁ < (layers.map Prod.fst).length := by simp [hk₁]
        have hk₂' : k₂ < (layers.map Prod.fst).length := by simp [hk₂]
        have hk_eq : k₁ = k₂ :=
          (List.Nodup.getElem_inj_iff hnodup (i := k₁) (j := k₂) (hi := hk₁') (hj := hk₂')).mp (by
            rw [List.getElem_map, List.getElem_map]; exact ha_eq)
        subst hk_eq; rfl
      subst hL_eq
      by_cases hx_eq : x₁ = x₂
      · subst hx_eq
        have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (by rw [h])
        have hi_eq : i₁ = i₂ := by
          by_contra hne_i
          exact Finset.disjoint_left.mp (hA₁.2.2 i₁ i₂ hiA₁ hiA₂ hne_i) hx₁ hx₂
        subst hi_eq
        have hy_bound := hB₁.2.1 _ (List.getElem_mem hiB₁) y₁ hy₁ y₂ hy₂ hy_ne
        omega
      · by_cases hy_eq : y₁ = y₂
        · subst hy_eq
          have hi_eq : i₁ = i₂ := by
            by_contra hne_i
            exact Finset.disjoint_left.mp (hB₁.2.2 i₁ i₂ hiB₁ hiB₂ hne_i) hy₁ hy₂
          subst hi_eq
          have hx_bound := hA₁.2.1 _ (List.getElem_mem hiA₁) x₁ hx₁ x₂ hx₂ hx_eq
          omega
        · have hx_lt : (x₁ ∩ x₂).card < L₁.1 := by
            by_contra hge
            have h1 : x₁ ∩ x₂ = x₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2 : x₁ ∩ x₂ = x₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hx_eq (h1.symm.trans h2)
          have hy_lt : (y₁ ∩ y₂).card < w - L₁.1 := by
            by_contra hge
            have h1 : y₁ ∩ y₂ = y₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have h2 : y₁ ∩ y₂ = y₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact hy_eq (h1.symm.trans h2)
          omega
    · -- Different odd left-weights -> |L₁.1 - L₂.1| ≥ 2!
      obtain ⟨k₁, hk₁⟩ := hodd₁
      obtain ⟨k₂, hk₂⟩ := hodd₂
      omega
  -- Exact total cardinality by induction on layers
  have hcard_tot : ∀ (ls : List (ℕ × List (Finset (Finset (Fin n₁))) × List (Finset (Finset (Fin n₂))))),
      (ls.map Prod.fst).Nodup →
      (∀ L ∈ ls, L.1 ≤ w ∧ IsValidColoring n₁ L.1 L.2.1 ∧ IsValidColoring n₂ (w - L.1) L.2.2) →
      (ls.foldr (fun L acc ↦ layerCode n₁ n₂ L.2.1 L.2.2 ∪ acc) ∅).card =
        (ls.map fun L ↦ ((L.2.1.zip L.2.2).map fun p ↦ p.1.card * p.2.card).sum).sum := by
    intro ls
    induction ls with
    | nil => intro _ _; simp
    | cons L ls ih =>
      intro hnd hv
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hL := hv L (List.mem_cons_self ..)
      have hls : ∀ L' ∈ ls, L'.1 ≤ w ∧ IsValidColoring n₁ L'.1 L'.2.1 ∧ IsValidColoring n₂ (w - L'.1) L'.2.2 :=
        fun L' hL' ↦ hv L' (List.mem_cons_of_mem _ hL')
      have hdisj : Disjoint (layerCode n₁ n₂ L.2.1 L.2.2)
          (ls.foldr (fun L' acc ↦ layerCode n₁ n₂ L'.2.1 L'.2.2 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        rcases mem_layerCode_iff.mp h1 with ⟨i₁, hiA₁, _, x₁, hx₁, y₁, _, rfl⟩
        rcases (hmem_fold ls _).mp h2 with ⟨L', hL', hS2⟩
        rcases mem_layerCode_iff.mp hS2 with ⟨i₂, hiA₂, _, x₂, hx₂, y₂, _, heq⟩
        have hx_eq : x₁ = x₂ := (joinPair_inj heq).1
        have hL'_v := hls L' hL'
        have hc1 : x₁.card = L.1 := hL.2.1.1 _ (List.getElem_mem hiA₁) x₁ hx₁
        have hc2 : x₂.card = L'.1 := hL'_v.2.1.1 _ (List.getElem_mem hiA₂) x₂ hx₂
        have ha_eq : L.1 = L'.1 := by rw [← hc1, hx_eq, hc2]
        exact hnd.1 (List.mem_map.mpr ⟨L', hL', ha_eq.symm⟩)
      rw [Finset.card_union_of_disjoint hdisj, layerCode_card hL.2.1 hL.2.2, ih hnd.2 hls]
  exact ⟨layers.foldr (fun L acc ↦ layerCode n₁ n₂ L.2.1 L.2.2 ∪ acc) ∅,
    hcard_S, hdisj_all, hcard_tot layers hnodup fun L hL ↦ ⟨(hvalid L hL).2.1, (hvalid L hL).2.2⟩⟩

/-! ### Section 2.1: Algebraic Builders (Singletons, Complements, Modular Classes) -/

/-- Singleton coloring of `Fin n`: `n` disjoint classes `{{0}}, {{1}}, ..., {{n-1}}` of weight `1`. -/
def singletonColoring (n : ℕ) : List (Finset (Finset (Fin n))) :=
  List.ofFn fun i : Fin n ↦ ({({i} : Finset (Fin n))} : Finset (Finset (Fin n)))

private lemma singletonColoring_valid (n : ℕ) : IsValidColoring n 1 (singletonColoring n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS x hx
    rcases List.mem_ofFn.mp hS with ⟨i, rfl⟩
    rw [Finset.mem_singleton.mp hx]
    simp
  · intro S hS x hx y hy hne
    rcases List.mem_ofFn.mp hS with ⟨i, rfl⟩
    exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  · intro i j hi hj hne
    simp only [singletonColoring, List.getElem_ofFn]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_singleton.mp hx1
    have h2 := Finset.mem_singleton.mp hx2
    have hfi : (⟨i, by simpa [singletonColoring] using hi⟩ : Fin n) =
        ⟨j, by simpa [singletonColoring] using hj⟩ :=
      Finset.singleton_injective (h1.symm.trans h2)
    exact hne (congrArg Fin.val hfi)

/-- Complement of a valid `(n, a)`-coloring is a valid `(n, n - a)`-coloring with identical sizes. -/
def complementColoring {n : ℕ} (cs : List (Finset (Finset (Fin n)))) :
    List (Finset (Finset (Fin n))) :=
  cs.map fun S ↦ S.image fun x ↦ Finset.univ \ x

private lemma complementColoring_valid {n a : ℕ} (ha : a ≤ n)
    {cs : List (Finset (Finset (Fin n)))} (hv : IsValidColoring n a cs) :
    IsValidColoring n (n - a) (complementColoring cs) := by
  have hcomp_inj : Function.Injective (fun x : Finset (Fin n) ↦ Finset.univ \ x) := by
    intro x y h
    dsimp only at h
    ext z
    have hz : z ∈ Finset.univ \ x ↔ z ∈ Finset.univ \ y := by rw [h]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
    tauto
  refine ⟨?_, ?_, ?_⟩
  · intro S hS y hy
    rcases List.mem_map.mp hS with ⟨T, hT, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ x), Finset.card_univ, Fintype.card_fin,
      hv.1 T hT x hx]
  · intro S hS y₁ hy₁ y₂ hy₂ hne
    rcases List.mem_map.mp hS with ⟨T, hT, rfl⟩
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, rfl⟩
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
    have hinter : (Finset.univ \ x₁) ∩ (Finset.univ \ x₂) = Finset.univ \ (x₁ ∪ x₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
    rw [hinter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hunion := Finset.card_union_add_card_inter x₁ x₂
    have hc1 := hv.1 T hT x₁ hx₁
    have hc2 := hv.1 T hT x₂ hx₂
    have hbound := hv.2.1 T hT x₁ hx₁ x₂ hx₂ hx_ne
    have hle_u : (x₁ ∪ x₂).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (x₁ ∪ x₂)
    omega
  · intro i j hi hj hne
    simp only [complementColoring, List.getElem_map]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, heq⟩
    have hx_eq : x₁ = x₂ := hcomp_inj heq.symm
    exact Finset.disjoint_left.mp
      (hv.2.2 i j (by simpa [complementColoring] using hi) (by simpa [complementColoring] using hj) hne)
      hx₁ (hx_eq ▸ hx₂)

/-- Modular coloring on `Fin n` of weight `a`: `n` classes indexed by `(∑ i ∈ x, i.val) % n`. -/
def modularColoring (n a : ℕ) : List (Finset (Finset (Fin n))) :=
  List.ofFn fun s : Fin n ↦
    ((Finset.univ : Finset (Fin n)).powersetCard a).filter fun x ↦ (∑ i ∈ x, i.val) % n = s.val

private lemma modularColoring_valid (n a : ℕ) (_hn : 1 ≤ n) :
    IsValidColoring n a (modularColoring n a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS x hx
    rcases List.mem_ofFn.mp hS with ⟨s, rfl⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1).2
  · intro S hS x hx y hy hne
    rcases List.mem_ofFn.mp hS with ⟨s, rfl⟩
    have hx_c : x.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1).2
    have hy_c : y.card = a := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
    have hx_m : (∑ i ∈ x, i.val) % n = s.val := (Finset.mem_filter.mp hx).2
    have hy_m : (∑ i ∈ y, i.val) % n = s.val := (Finset.mem_filter.mp hy).2
    by_contra hlt
    have hge : a - 1 ≤ (x ∩ y).card := by omega
    have hle : (x ∩ y).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hx_c)
    have hne_a : (x ∩ y).card ≠ a := by
      intro heq
      have h1 : x ∩ y = x := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : x ∩ y = y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    have hcard_i : (x ∩ y).card = a - 1 := by omega
    have hs1 : (x \ (x ∩ y)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hx_c, hcard_i]; omega
    have hs2 : (y \ (x ∩ y)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hy_c, hcard_i]; omega
    rcases Finset.card_eq_one.mp hs1 with ⟨u, hu⟩
    rcases Finset.card_eq_one.mp hs2 with ⟨v, hv⟩
    have hu_in : u ∈ x \ (x ∩ y) := hu ▸ Finset.mem_singleton_self u
    have hv_in : v ∈ y \ (x ∩ y) := hv ▸ Finset.mem_singleton_self v
    have hux : u ∈ x := (Finset.mem_sdiff.mp hu_in).1
    have huy : u ∉ y := fun h ↦ (Finset.mem_sdiff.mp hu_in).2 (Finset.mem_inter.mpr ⟨hux, h⟩)
    have hvy : v ∈ y := (Finset.mem_sdiff.mp hv_in).1
    have hsum_x : ∑ i ∈ x, i.val = u.val + ∑ i ∈ x ∩ y, i.val := by
      have hunion : (x \ (x ∩ y)) ∪ (x ∩ y) = x := Finset.sdiff_union_of_subset Finset.inter_subset_left
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union Finset.sdiff_disjoint, hu, Finset.sum_singleton]
    have hsum_y : ∑ i ∈ y, i.val = v.val + ∑ i ∈ x ∩ y, i.val := by
      have hunion : (y \ (x ∩ y)) ∪ (x ∩ y) = y := Finset.sdiff_union_of_subset Finset.inter_subset_right
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union Finset.sdiff_disjoint, hv, Finset.sum_singleton]
    rw [hsum_x] at hx_m
    rw [hsum_y] at hy_m
    have hmod : (u.val + ∑ i ∈ x ∩ y, i.val) % n = (v.val + ∑ i ∈ x ∩ y, i.val) % n :=
      hx_m.trans hy_m.symm
    have hval_eq : u.val = v.val := by
      have h1 : ((u.val + ∑ i ∈ x ∩ y, i.val : ℕ) : ℤ) ≡
          ((v.val + ∑ i ∈ x ∩ y, i.val : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hmod
      have h2 : (u.val : ℤ) ≡ (v.val : ℤ) [ZMOD (n : ℤ)] :=
        Int.ModEq.add_right_cancel' ((∑ i ∈ x ∩ y, i.val : ℕ) : ℤ) h1
      rw [Int.ModEq] at h2
      have h3 : u.val % n = v.val % n := by exact_mod_cast h2
      rwa [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at h3
    exact huy (Fin.ext hval_eq ▸ hvy)
  · intro i j hi hj hne
    simp only [modularColoring, List.getElem_ofFn]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)

private lemma modularColoring_sum_card (n a : ℕ) (hn : 1 ≤ n) :
    ((modularColoring n a).map Finset.card).sum = Nat.choose n a := by
  have hn_pos : 0 < n := by omega
  have h1 : ((modularColoring n a).map Finset.card).sum =
      ∑ s : Fin n, (((Finset.univ : Finset (Fin n)).powersetCard a).filter
        fun x ↦ (∑ i ∈ x, i.val) % n = s.val).card := by
    simp only [modularColoring, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [h1]
  have hpart : (Finset.univ : Finset (Fin n)).powersetCard a =
      Finset.univ.biUnion (fun s : Fin n ↦
        ((Finset.univ : Finset (Fin n)).powersetCard a).filter
          fun x ↦ (∑ i ∈ x, i.val) % n = s.val) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · intro hx
      exact ⟨⟨(∑ i ∈ x, i.val) % n, Nat.mod_lt _ hn_pos⟩, hx, rfl⟩
    · rintro ⟨_, hx, _⟩; exact hx
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun s : Fin n ↦
      ((Finset.univ : Finset (Fin n)).powersetCard a).filter
        fun x ↦ (∑ i ∈ x, i.val) % n = s.val) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- On `Fin 11` with weight `7`, cyclic shift `i ↦ i + 1 (mod 11)` shifts the sum by `+7 (mod 11)`,
so all 11 modular classes have the exact same size `30`, and the first 10 classes have size `30` each! -/
private lemma modularColoring_11_7_each_30 (s : Fin 11) :
    (((Finset.univ : Finset (Fin 11)).powersetCard 7).filter
      fun x ↦ (∑ i ∈ x, i.val) % 11 = s.val).card = 30 := by
  let cls : Fin 11 → Finset (Finset (Fin 11)) := fun t ↦
    ((Finset.univ : Finset (Fin 11)).powersetCard 7).filter fun x ↦ (∑ i ∈ x, i.val) % 11 = t.val
  let sh : Equiv.Perm (Fin 11) :=
    { toFun := fun i ↦ ⟨(i.val + 1) % 11, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + 10) % 11, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  have hshift_card : ∀ t : Fin 11, (cls t).card =
      (cls ⟨(t.val + 7) % 11, Nat.mod_lt _ (by omega)⟩).card := by
    intro t
    refine Finset.card_bij (fun x _ ↦ x.map sh.toEmbedding) ?_ ?_ ?_
    · intro x hx
      have hx_c : x.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1).2
      have hx_m : (∑ i ∈ x, i.val) % 11 = t.val := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, hx_c]⟩, ?_⟩
      rw [Finset.sum_map]
      have hcong : ∀ S : Finset (Fin 11),
          (∑ i ∈ S, (i.val + 1) % 11) % 11 = (∑ i ∈ S, (i.val + 1)) % 11 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          omega
      change (∑ i ∈ x, (i.val + 1) % 11) % 11 = (t.val + 7) % 11
      rw [hcong x, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hx_c]
      omega
    · intro x₁ _ x₂ _ heq
      ext i
      have h1 : sh i ∈ x₁.map sh.toEmbedding ↔ sh i ∈ x₂.map sh.toEmbedding := by rw [heq]
      simpa only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, exists_eq_right] using h1
    · intro y hy
      have hy_c : y.card = 7 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
      have hy_m : (∑ i ∈ y, i.val) % 11 = (t.val + 7) % 11 := (Finset.mem_filter.mp hy).2
      let x := y.map sh.symm.toEmbedding
      have hx_map : x.map sh.toEmbedding = y := by
        ext z
        simp only [x, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
        · intro hz; exact ⟨sh.symm z, ⟨z, hz, rfl⟩, by simp⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, hy_c]⟩, ?_⟩, hx_map⟩
      have hx_c : x.card = 7 := by rw [Finset.card_map, hy_c]
      have hsum_y : (∑ i ∈ y, i.val) % 11 = ((∑ i ∈ x, i.val) + 7) % 11 := by
        conv_lhs => rw [← hx_map, Finset.sum_map]
        have hcong : ∀ S : Finset (Fin 11),
            (∑ i ∈ S, (i.val + 1) % 11) % 11 = (∑ i ∈ S, (i.val + 1)) % 11 := by
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a S ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]; omega
        change (∑ i ∈ x, (i.val + 1) % 11) % 11 = ((∑ i ∈ x, i.val) + 7) % 11
        rw [hcong x, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hx_c]
      omega
  have hall_eq : ∀ t : Fin 11, (cls t).card = (cls ⟨0, by omega⟩).card := by
    have h0 : (cls ⟨0, by omega⟩).card = (cls ⟨7, by omega⟩).card := by simpa using hshift_card ⟨0, by omega⟩
    have h7 : (cls ⟨7, by omega⟩).card = (cls ⟨3, by omega⟩).card := by simpa using hshift_card ⟨7, by omega⟩
    have h3 : (cls ⟨3, by omega⟩).card = (cls ⟨10, by omega⟩).card := by simpa using hshift_card ⟨3, by omega⟩
    have h10 : (cls ⟨10, by omega⟩).card = (cls ⟨6, by omega⟩).card := by simpa using hshift_card ⟨10, by omega⟩
    have h6 : (cls ⟨6, by omega⟩).card = (cls ⟨2, by omega⟩).card := by simpa using hshift_card ⟨6, by omega⟩
    have h2 : (cls ⟨2, by omega⟩).card = (cls ⟨9, by omega⟩).card := by simpa using hshift_card ⟨2, by omega⟩
    have h9 : (cls ⟨9, by omega⟩).card = (cls ⟨5, by omega⟩).card := by simpa using hshift_card ⟨9, by omega⟩
    have h5 : (cls ⟨5, by omega⟩).card = (cls ⟨1, by omega⟩).card := by simpa using hshift_card ⟨5, by omega⟩
    have h1 : (cls ⟨1, by omega⟩).card = (cls ⟨8, by omega⟩).card := by simpa using hshift_card ⟨1, by omega⟩
    have h8 : (cls ⟨8, by omega⟩).card = (cls ⟨4, by omega⟩).card := by simpa using hshift_card ⟨8, by omega⟩
    rintro ⟨v, hv⟩
    interval_cases v <;> omega
  have htot := modularColoring_sum_card 11 7 (by omega)
  have hsum : ((modularColoring 11 7).map Finset.card).sum = 11 * (cls 0).card := by
    simp only [modularColoring, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    have : ∑ t : Fin 11, (cls t).card = ∑ _t : Fin 11, (cls 0).card :=
      Finset.sum_congr rfl fun t _ ↦ hall_eq t
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hch : Nat.choose 11 7 = 330 := by decide
  have hc0 : (cls 0).card = 30 := by omega
  exact (hall_eq s).trans hc0

/-! ### Section 2.2: Pure-Kernel `BitTrie` & `BTree` Reflection Soundness -/

inductive BTree (α : Type) where
  | nil
  | one (x : α)
  | bin (l r : BTree α)

def BTree.size {α : Type} : BTree α → ℕ
  | BTree.nil => 0
  | BTree.one _ => 1
  | BTree.bin l r => l.size + r.size

inductive BitTrie where
  | empty
  | leaf
  | node (l r : BitTrie)

def BitTrie.mem : ℕ → ℕ → BitTrie → Bool
  | _, _, BitTrie.empty => false
  | 0, _, BitTrie.leaf => true
  | _ + 1, _, BitTrie.leaf => false
  | 0, _, BitTrie.node _ _ => false
  | d + 1, m, BitTrie.node l r =>
    if m % 2 == 0 then BitTrie.mem d (m / 2) l else BitTrie.mem d (m / 2) r

def BitTrie.insert : ℕ → ℕ → BitTrie → Option BitTrie
  | 0, _, BitTrie.empty => some BitTrie.leaf
  | 0, _, _ => none
  | d + 1, m, BitTrie.empty =>
    if m % 2 == 0 then
      match BitTrie.insert d (m / 2) BitTrie.empty with
      | some l => some (BitTrie.node l BitTrie.empty)
      | none => none
    else
      match BitTrie.insert d (m / 2) BitTrie.empty with
      | some r => some (BitTrie.node BitTrie.empty r)
      | none => none
  | d + 1, m, BitTrie.node l r =>
    if m % 2 == 0 then
      match BitTrie.insert d (m / 2) l with
      | some l' => some (BitTrie.node l' r)
      | none => none
    else
      match BitTrie.insert d (m / 2) r with
      | some r' => some (BitTrie.node l r')
      | none => none
  | _ + 1, _, BitTrie.leaf => none

private lemma bitTrie_insert_sound : ∀ (d m : ℕ) (t t' : BitTrie),
    BitTrie.insert d m t = some t' →
    BitTrie.mem d m t = false ∧
      ∀ x : ℕ, BitTrie.mem d x t' = true ↔ (BitTrie.mem d x t = true ∨ x % 2 ^ d = m % 2 ^ d) := by
  intro d
  induction d with
  | zero =>
    intro m t t' hins
    cases t with
    | empty =>
      simp only [BitTrie.insert, Option.some.injEq] at hins
      subst hins
      refine ⟨rfl, fun x ↦ by simp [BitTrie.mem, Nat.mod_one]⟩
    | leaf => simp [BitTrie.insert] at hins
    | node l r => simp [BitTrie.insert] at hins
  | succ d ih =>
    intro m t t' hins
    have hmod_split : ∀ y : ℕ, y % (2 * 2 ^ d) = y % 2 + 2 * ((y / 2) % 2 ^ d) := by
      intro y
      have h1 := (Nat.div_add_mod (y % (2 * 2 ^ d)) 2).symm
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
      omega
    have hmod_iff : ∀ x : ℕ,
        (x % 2 = m % 2 ∧ (x / 2) % 2 ^ d = (m / 2) % 2 ^ d) ↔ x % 2 ^ (d + 1) = m % 2 ^ (d + 1) := by
      intro x
      rw [Nat.pow_succ', hmod_split x, hmod_split m]
      omega
    cases t with
    | leaf => simp [BitTrie.insert] at hins
    | empty =>
      simp only [BitTrie.insert] at hins
      split_ifs at hins with hpar
      · cases hrec : BitTrie.insert d (m / 2) BitTrie.empty with
        | none => rw [hrec] at hins; simp at hins
        | some l' =>
          rw [hrec] at hins; simp only [Option.some.injEq] at hins; subst hins
          have hsub := ih (m / 2) BitTrie.empty l' hrec
          have hm0 : m % 2 = 0 := by simpa using hpar
          refine ⟨rfl, fun x ↦ ?_⟩
          simp only [BitTrie.mem, Bool.false_eq_true, false_or]
          by_cases hx0 : x % 2 = 0
          · have hxb : (x % 2 == 0) = true := by simp [hx0]
            simp only [hxb, ↓reduceIte, hsub.2 (x / 2), BitTrie.mem, Bool.false_eq_true, false_or]
            exact ⟨fun h ↦ (hmod_iff x).mp ⟨by omega, h⟩, fun h ↦ ((hmod_iff x).mpr h).2⟩
          · have hxb : (x % 2 == 0) = false := by simp [hx0]
            simp only [hxb, Bool.false_eq_true, ↓reduceIte, false_iff]
            intro heq; exact hx0 (((hmod_iff x).mpr heq).1.trans hm0)
      · cases hrec : BitTrie.insert d (m / 2) BitTrie.empty with
        | none => rw [hrec] at hins; simp at hins
        | some r' =>
          rw [hrec] at hins; simp only [Option.some.injEq] at hins; subst hins
          have hsub := ih (m / 2) BitTrie.empty r' hrec
          have hm1 : m % 2 = 1 := by
            have hne : m % 2 ≠ 0 := by simpa using hpar
            omega
          refine ⟨rfl, fun x ↦ ?_⟩
          simp only [BitTrie.mem, Bool.false_eq_true, false_or]
          by_cases hx0 : x % 2 = 0
          · have hxb : (x % 2 == 0) = true := by simp [hx0]
            simp only [hxb, ↓reduceIte, Bool.false_eq_true, false_iff]
            intro heq; have := ((hmod_iff x).mpr heq).1; omega
          · have hxb : (x % 2 == 0) = false := by simp [hx0]
            have hx1 : x % 2 = 1 := by omega
            simp only [hxb, Bool.false_eq_true, ↓reduceIte, hsub.2 (x / 2), BitTrie.mem, false_or]
            exact ⟨fun h ↦ (hmod_iff x).mp ⟨by omega, h⟩, fun h ↦ ((hmod_iff x).mpr h).2⟩
    | node l r =>
      simp only [BitTrie.insert] at hins
      split_ifs at hins with hpar
      · cases hrec : BitTrie.insert d (m / 2) l with
        | none => rw [hrec] at hins; simp at hins
        | some l' =>
          rw [hrec] at hins; simp only [Option.some.injEq] at hins; subst hins
          have hsub := ih (m / 2) l l' hrec
          have hm0 : m % 2 = 0 := by simpa using hpar
          refine ⟨by simp only [BitTrie.mem, hpar, ↓reduceIte, hsub.1], fun x ↦ ?_⟩
          simp only [BitTrie.mem]
          by_cases hx0 : x % 2 = 0
          · have hxb : (x % 2 == 0) = true := by simp [hx0]
            simp only [hxb, ↓reduceIte, hsub.2 (x / 2)]
            exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ((hmod_iff x).mp ⟨by omega, h2⟩)),
              fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ((hmod_iff x).mpr h2).2)⟩
          · have hxb : (x % 2 == 0) = false := by simp [hx0]
            simp only [hxb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Or.inl, fun h ↦ h.elim id fun heq ↦
              False.elim (hx0 (((hmod_iff x).mpr heq).1.trans hm0))⟩
      · cases hrec : BitTrie.insert d (m / 2) r with
        | none => rw [hrec] at hins; simp at hins
        | some r' =>
          rw [hrec] at hins; simp only [Option.some.injEq] at hins; subst hins
          have hsub := ih (m / 2) r r' hrec
          have hm1 : m % 2 = 1 := by
            have hne : m % 2 ≠ 0 := by simpa using hpar
            omega
          refine ⟨by simp only [BitTrie.mem, hpar, Bool.false_eq_true, ↓reduceIte, hsub.1], fun x ↦ ?_⟩
          simp only [BitTrie.mem]
          by_cases hx0 : x % 2 = 0
          · have hxb : (x % 2 == 0) = true := by simp [hx0]
            simp only [hxb, ↓reduceIte]
            exact ⟨Or.inl, fun h ↦ h.elim id fun heq ↦ by
              have := ((hmod_iff x).mpr heq).1; omega⟩
          · have hxb : (x % 2 == 0) = false := by simp [hx0]
            have hx1 : x % 2 = 1 := by omega
            simp only [hxb, Bool.false_eq_true, ↓reduceIte, hsub.2 (x / 2)]
            exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ((hmod_iff x).mp ⟨by omega, h2⟩)),
              fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr ((hmod_iff x).mpr h2).2)⟩

def popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, m => (m % 2) + popcount d (m / 2)

/-- Convert bitmask `m` into the corresponding subset of `Fin n`. -/
def maskToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (m / 2 ^ i.val) % 2 = 1

private lemma maskToFinset_card : ∀ (n m : ℕ), (maskToFinset n m).card = popcount n m := by
  intro n
  induction n with
  | zero => intro m; simp [maskToFinset, popcount]
  | succ n ih =>
    intro m
    let S := maskToFinset (n + 1) m
    let S0 := S.filter fun i : Fin (n + 1) ↦ i = 0
    let S1 := S.filter fun i : Fin (n + 1) ↦ i ≠ 0
    have hsplit : S.card = S0.card + S1.card := by
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : S0 ∪ S1 = S := by
        ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hS0 : S0.card = m % 2 := by
      by_cases hm0 : m % 2 = 1
      · have heq : S0 = {0} := by
          ext i
          simp only [S0, S, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · exact fun h ↦ h.2
          · rintro rfl; simp [hm0]
        rw [heq, Finset.card_singleton, hm0]
      · have hm0' : m % 2 = 0 := by omega
        have heq : S0 = ∅ := by
          ext i
          simp only [S0, S, maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩
          simp [hm0'] at h1
        rw [heq, Finset.card_empty, hm0']
    have hS1 : S1.card = (maskToFinset n (m / 2)).card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i.val - 1, by
        have hne : i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_
      · intro i hi
        have hne : i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
        have hbit : (m / 2 ^ i.val) % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((m / 2) / 2 ^ (i.val - 1)) % 2 = 1
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.succ_eq_add_one,
          show i.val - 1 + 1 = i.val by omega]
        exact hbit
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
        have h2 : i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
        have hp1 : 0 < i₁.val := Nat.pos_of_ne_zero fun h ↦ h1 (Fin.ext h)
        have hp2 : 0 < i₂.val := Nat.pos_of_ne_zero fun h ↦ h2 (Fin.ext h)
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j hj
        have hbit : ((m / 2) / 2 ^ j.val) % 2 = 1 := (Finset.mem_filter.mp hj).2
        let i : Fin (n + 1) := ⟨j.val + 1, by omega⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          fun h ↦ by have := congrArg Fin.val h; simp [i] at this⟩, Fin.ext (by simp [i])⟩
        change (m / 2 ^ (j.val + 1)) % 2 = 1
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact hbit
    change S.card = m % 2 + popcount n (m / 2)
    rw [← ih (m / 2)]
    omega

private lemma maskToFinset_inj : ∀ (n m₁ m₂ : ℕ),
    m₁ < 2 ^ n → m₂ < 2 ^ n → maskToFinset n m₁ = maskToFinset n m₂ → m₁ = m₂ := by
  intro n
  induction n with
  | zero => intro m₁ m₂ h1 h2 _; omega
  | succ n ih =>
    intro m₁ m₂ h1 h2 heq
    have h0 : (0 : Fin (n + 1)) ∈ maskToFinset (n + 1) m₁ ↔
        (0 : Fin (n + 1)) ∈ maskToFinset (n + 1) m₂ := by rw [heq]
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
      pow_zero, Nat.div_one] at h0
    have hmod : m₁ % 2 = m₂ % 2 := by omega
    have hdiv : maskToFinset n (m₁ / 2) = maskToFinset n (m₂ / 2) := by
      ext j
      have hj : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ maskToFinset (n + 1) m₁ ↔
          (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ∈ maskToFinset (n + 1) m₂ := by rw [heq]
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] using hj
    have hd_eq : m₁ / 2 = m₂ / 2 :=
      ih (m₁ / 2) (m₂ / 2) (by rw [Nat.pow_succ'] at h1; omega) (by rw [Nat.pow_succ'] at h2; omega) hdiv
    omega

private lemma maskToFinset_erase {n m : ℕ} {i : Fin n} (hbit : (m / 2 ^ i.val) % 2 = 1) :
    maskToFinset n (m - 2 ^ i.val) = (maskToFinset n m).erase i := by
  have hle : 2 ^ i.val ≤ m := by
    by_contra hlt
    have : m / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega)
    omega
  ext j
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hji : j = i
  · subst hji
    have hsub : (m - 2 ^ j.val) / 2 ^ j.val = m / 2 ^ j.val - 1 := by
      have hp : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
      have h2 := Nat.add_div_right (m - 2 ^ j.val) hp
      rw [Nat.sub_add_cancel hle] at h2
      rw [h2, Nat.add_sub_cancel]
    rw [hsub]
    let q := m / 2 ^ j.val
    have hq1 : 1 ≤ q := Nat.div_pos hle (Nat.pow_pos (by omega))
    have hqmod : q % 2 = 1 := hbit
    have hmod0 : (q - 1) % 2 = 0 := by omega
    change (q - 1) % 2 = 1 ↔ ¬ j = j ∧ q % 2 = 1
    simp [hmod0]
  · have hne_v : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    have hbit_eq : ((m - 2 ^ i.val) / 2 ^ j.val) % 2 = (m / 2 ^ j.val) % 2 := by
      by_cases hlt : j.val < i.val
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j.val + 1 ≤ i.val by omega)
        have hpow : 2 ^ i.val = 2 ^ j.val * (2 * 2 ^ k) := by
          rw [hk, pow_add, pow_add, pow_one]; ring
        have hq : m / 2 ^ j.val = (m - 2 ^ i.val) / 2 ^ j.val + 2 * 2 ^ k := by
          have hp : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
          have h1 : m = (m - 2 ^ i.val) + 2 ^ j.val * (2 * 2 ^ k) := by
            rw [← hpow, Nat.sub_add_cancel hle]
          have h2 := Nat.add_mul_div_left (m - 2 ^ i.val) (2 * 2 ^ k) hp
          rw [← h1] at h2
          exact h2
        omega
      · have hgt : i.val < j.val := by omega
        have hdiv_same : (m - 2 ^ i.val) / 2 ^ j.val = m / 2 ^ j.val := by
          have hp_i : 0 < 2 ^ i.val := Nat.pow_pos (by omega)
          have hp_j : 0 < 2 ^ j.val := Nat.pow_pos (by omega)
          obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show i.val + 1 ≤ j.val by omega)
          have hrem_ge : 2 ^ i.val ≤ m % 2 ^ j.val := by
            have hpow2 : 2 ^ j.val = 2 ^ i.val * (2 * c) := by rw [hc, pow_succ]; ring
            have hdiv_i : m / 2 ^ i.val = 2 * c * (m / 2 ^ j.val) + (m % 2 ^ j.val) / 2 ^ i.val := by
              have hsplit : m = 2 ^ i.val * (2 * c * (m / 2 ^ j.val)) + m % 2 ^ j.val := by
                calc m = 2 ^ j.val * (m / 2 ^ j.val) + m % 2 ^ j.val :=
                      (Nat.div_add_mod m (2 ^ j.val)).symm
                  _ = 2 ^ i.val * (2 * c * (m / 2 ^ j.val)) + m % 2 ^ j.val := by
                      rw [hpow2]; ring
              conv_lhs => rw [hsplit, Nat.mul_add_div hp_i]
            by_contra hlt_r
            have hzero : (m % 2 ^ j.val) / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega)
            rw [hzero, add_zero] at hdiv_i
            have heven : (2 * c * (m / 2 ^ j.val)) % 2 = 0 := by
              rw [mul_assoc]; exact Nat.mul_mod_right 2 _
            rw [hdiv_i, heven] at hbit
            omega
          have hsplit : m - 2 ^ i.val = 2 ^ j.val * (m / 2 ^ j.val) + (m % 2 ^ j.val - 2 ^ i.val) := by
            have h1 := Nat.div_add_mod m (2 ^ j.val)
            omega
          have hlt_rem : m % 2 ^ j.val - 2 ^ i.val < 2 ^ j.val := by
            have := Nat.mod_lt m hp_j
            omega
          rw [hsplit, Nat.mul_add_div hp_j, Nat.div_eq_of_lt hlt_rem, add_zero]
        rw [hdiv_same]
    rw [hbit_eq]
    exact ⟨fun h ↦ ⟨hji, h⟩, fun h ↦ h.2⟩

def insertFaces (n m : ℕ) : ℕ → ℕ → BitTrie → Option BitTrie
  | 0, _, t => some t
  | k + 1, p2, t =>
    if (m / p2) % 2 == 1 then
      match BitTrie.insert n (m - p2) t with
      | some t' => insertFaces n m k (p2 * 2) t'
      | none => none
    else
      insertFaces n m k (p2 * 2) t

private lemma insertFaces_sound (n m : ℕ) :
    ∀ (k j : ℕ) (t t' : BitTrie),
      insertFaces n m k (2 ^ j) t = some t' →
      (∀ i : ℕ, j ≤ i → i < j + k → (m / 2 ^ i) % 2 = 1 → BitTrie.mem n (m - 2 ^ i) t = false) ∧
      (∀ x : ℕ, BitTrie.mem n x t' = true ↔
        (BitTrie.mem n x t = true ∨
          ∃ i : ℕ, j ≤ i ∧ i < j + k ∧ (m / 2 ^ i) % 2 = 1 ∧ x % 2 ^ n = (m - 2 ^ i) % 2 ^ n)) := by
  intro k
  induction k with
  | zero =>
    intro j t t' h
    simp only [insertFaces, Option.some.injEq] at h
    subst h
    refine ⟨fun i h1 h2 _ ↦ by omega, fun x ↦ ?_⟩
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨i, h1, h2, _⟩); exact h1; omega
  | succ k ih =>
    intro j t t' h
    simp only [insertFaces] at h
    have hpow_step : 2 ^ j * 2 = 2 ^ (j + 1) := by rw [pow_succ]
    rw [hpow_step] at h
    by_cases hbit : (m / 2 ^ j) % 2 = 1
    · have hbb : ((m / 2 ^ j) % 2 == 1) = true := by simp [hbit]
      simp only [hbb, ↓reduceIte] at h
      cases hins : BitTrie.insert n (m - 2 ^ j) t with
      | none => rw [hins] at h; simp at h
      | some t1 =>
        rw [hins] at h
        have h1 := bitTrie_insert_sound n (m - 2 ^ j) t t1 hins
        have h2 := ih (j + 1) t1 t' h
        constructor
        · intro i hlo hhi hbi
          by_cases hij : i = j
          · subst hij; exact h1.1
          · have hm1 := h2.1 i (by omega) (by omega) hbi
            by_contra hne
            have ht : BitTrie.mem n (m - 2 ^ i) t = true := by
              cases htv : BitTrie.mem n (m - 2 ^ i) t <;> simp_all
            have ht1 : BitTrie.mem n (m - 2 ^ i) t1 = true := (h1.2 _).mpr (Or.inl ht)
            rw [ht1] at hm1
            exact Bool.noConfusion hm1
        · intro x
          rw [h2.2 x, h1.2 x]
          constructor
          · rintro ((ht | heq) | ⟨i, hlo, hhi, hbi, heq⟩)
            · exact Or.inl ht
            · exact Or.inr ⟨j, le_refl _, by omega, hbit, heq⟩
            · exact Or.inr ⟨i, by omega, by omega, hbi, heq⟩
          · rintro (ht | ⟨i, hlo, hhi, hbi, heq⟩)
            · exact Or.inl (Or.inl ht)
            · by_cases hij : i = j
              · exact Or.inl (Or.inr (hij ▸ heq))
              · exact Or.inr ⟨i, by omega, by omega, hbi, heq⟩
    · have hbb : ((m / 2 ^ j) % 2 == 1) = false := by simp [hbit]
      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
      have h2 := ih (j + 1) t t' h
      constructor
      · intro i hlo hhi hbi
        have hij : i ≠ j := fun heq ↦ hbit (heq ▸ hbi)
        exact h2.1 i (by omega) (by omega) hbi
      · intro x
        rw [h2.2 x]
        constructor
        · rintro (ht | ⟨i, hlo, hhi, hbi, heq⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨i, by omega, by omega, hbi, heq⟩
        · rintro (ht | ⟨i, hlo, hhi, hbi, heq⟩)
          · exact Or.inl ht
          · have hij : i ≠ j := fun heq' ↦ hbit (heq' ▸ hbi)
            exact Or.inr ⟨i, by omega, by omega, hbi, heq⟩

def BTree.toMasks : BTree ℕ → Finset ℕ
  | BTree.nil => ∅
  | BTree.one m => {m}
  | BTree.bin l r => l.toMasks ∪ r.toMasks

def checkClassTree (n bound w : ℕ) : BTree ℕ → BitTrie → BitTrie → Option (BitTrie × BitTrie)
  | BTree.nil, tw, tf => some (tw, tf)
  | BTree.one m, tw, tf =>
    if Nat.blt m bound && Nat.beq (popcount n m) w then
      match BitTrie.insert n m tw with
      | some tw' =>
        match insertFaces n m n 1 tf with
        | some tf' => some (tw', tf')
        | none => none
      | none => none
    else none
  | BTree.bin l r, tw, tf =>
    match checkClassTree n bound w l tw tf with
    | some (tw', tf') => checkClassTree n bound w r tw' tf'
    | none => none

private lemma checkClassTree_sound (n w : ℕ) :
    ∀ (tr : BTree ℕ) (tw tf tw' tf' : BitTrie),
      checkClassTree n (2 ^ n) w tr tw tf = some (tw', tf') →
      (∀ m ∈ tr.toMasks, m < 2 ^ n ∧ popcount n m = w ∧ BitTrie.mem n m tw = false) ∧
      tr.toMasks.card = tr.size ∧
      (∀ x : ℕ, BitTrie.mem n x tw' = true ↔
        (BitTrie.mem n x tw = true ∨ ∃ m ∈ tr.toMasks, x % 2 ^ n = m % 2 ^ n)) ∧
      (∀ m ∈ tr.toMasks, ∀ i : ℕ, i < n → (m / 2 ^ i) % 2 = 1 →
        BitTrie.mem n (m - 2 ^ i) tf = false) ∧
      (∀ x : ℕ, BitTrie.mem n x tf' = true ↔
        (BitTrie.mem n x tf = true ∨
          ∃ m ∈ tr.toMasks, ∃ i : ℕ, i < n ∧ (m / 2 ^ i) % 2 = 1 ∧
            x % 2 ^ n = (m - 2 ^ i) % 2 ^ n)) ∧
      (∀ m₁ ∈ tr.toMasks, ∀ m₂ ∈ tr.toMasks, m₁ ≠ m₂ →
        ∀ i₁ < n, ∀ i₂ < n, (m₁ / 2 ^ i₁) % 2 = 1 → (m₂ / 2 ^ i₂) % 2 = 1 →
          m₁ - 2 ^ i₁ ≠ m₂ - 2 ^ i₂) := by
  intro tr
  induction tr with
  | nil =>
    intro tw tf tw' tf' h
    simp only [checkClassTree, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp [BTree.toMasks], by simp [BTree.toMasks, BTree.size],
      fun x ↦ by simp [BTree.toMasks], by simp [BTree.toMasks],
      fun x ↦ by simp [BTree.toMasks], by simp [BTree.toMasks]⟩
  | one m =>
    intro tw tf tw' tf' h
    simp only [checkClassTree] at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcond
      rcases hcond with ⟨hm_lt, hm_pop⟩
      cases htw : BitTrie.insert n m tw with
      | none => rw [htw] at h; simp at h
      | some tw1 =>
        rw [htw] at h
        cases htf : insertFaces n m n 1 tf with
        | none => rw [htf] at h; simp at h
        | some tf1 =>
          rw [htf] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hw_s := bitTrie_insert_sound n m tw tw1 htw
          have hf_s := insertFaces_sound n m n 0 tf tf1 (by simpa using htf)
          refine ⟨?_, by simp [BTree.toMasks, BTree.size], ?_, ?_, ?_, ?_⟩
          · intro x hx; rw [BTree.toMasks, Finset.mem_singleton] at hx; subst hx
            exact ⟨hm_lt, hm_pop, hw_s.1⟩
          · intro x; rw [hw_s.2 x]; simp [BTree.toMasks]
          · intro x hx i hi hbi; rw [BTree.toMasks, Finset.mem_singleton] at hx; subst hx
            exact hf_s.1 i (Nat.zero_le _) (by omega) hbi
          · intro x; rw [hf_s.2 x]; simp only [BTree.toMasks, Finset.mem_singleton, exists_eq_left]
            exact ⟨fun h ↦ h.elim Or.inl (fun ⟨i, _, hi, hbi, heq⟩ ↦ Or.inr ⟨i, by omega, hbi, heq⟩),
              fun h ↦ h.elim Or.inl (fun ⟨i, hi, hbi, heq⟩ ↦ Or.inr ⟨i, Nat.zero_le _, by omega, hbi, heq⟩)⟩
          · intro m₁ hm₁ m₂ hm₂ hne
            rw [BTree.toMasks, Finset.mem_singleton] at hm₁ hm₂
            exact False.elim (hne (hm₁.trans hm₂.symm))
  | bin l r ihl ihr =>
    intro tw tf tw' tf' h
    simp only [checkClassTree] at h
    cases hl : checkClassTree n (2 ^ n) w l tw tf with
    | none => rw [hl] at h; simp at h
    | some p =>
      rcases p with ⟨tw1, tf1⟩
      rw [hl] at h
      have hL := ihl tw tf tw1 tf1 hl
      have hR := ihr tw1 tf1 tw' tf' h
      have hdisj_lr : Disjoint l.toMasks r.toMasks := by
        rw [Finset.disjoint_left]
        intro m hml hmr
        have hmem_false := (hR.1 m hmr).2.2
        have hmem_true : BitTrie.mem n m tw1 = true := (hL.2.2.1 m).mpr (Or.inr ⟨m, hml, rfl⟩)
        rw [hmem_true] at hmem_false
        exact Bool.noConfusion hmem_false
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m hm
        rcases Finset.mem_union.mp hm with hml | hmr
        · exact hL.1 m hml
        · have ⟨h1, h2, h3⟩ := hR.1 m hmr
          refine ⟨h1, h2, ?_⟩
          by_contra hne
          have htw_t : BitTrie.mem n m tw = true := by
            cases htv : BitTrie.mem n m tw <;> simp_all
          have htw1_t : BitTrie.mem n m tw1 = true := (hL.2.2.1 m).mpr (Or.inl htw_t)
          rw [htw1_t] at h3
          exact Bool.noConfusion h3
      · simp only [BTree.toMasks, BTree.size, Finset.card_union_of_disjoint hdisj_lr,
          hL.2.1, hR.2.1]
      · intro x
        rw [hR.2.2.1 x, hL.2.2.1 x]
        simp only [BTree.toMasks, Finset.mem_union]
        constructor
        · rintro ((ht | ⟨m, hm, heq⟩) | ⟨m, hm, heq⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨m, Or.inl hm, heq⟩
          · exact Or.inr ⟨m, Or.inr hm, heq⟩
        · rintro (ht | ⟨m, hm | hm, heq⟩)
          · exact Or.inl (Or.inl ht)
          · exact Or.inl (Or.inr ⟨m, hm, heq⟩)
          · exact Or.inr ⟨m, hm, heq⟩
      · intro m hm i hi hbi
        rcases Finset.mem_union.mp hm with hml | hmr
        · exact hL.2.2.2.1 m hml i hi hbi
        · have h3 := hR.2.2.2.1 m hmr i hi hbi
          by_contra hne
          have htf_t : BitTrie.mem n (m - 2 ^ i) tf = true := by
            cases htv : BitTrie.mem n (m - 2 ^ i) tf <;> simp_all
          have htf1_t : BitTrie.mem n (m - 2 ^ i) tf1 = true := (hL.2.2.2.2.1 _).mpr (Or.inl htf_t)
          rw [htf1_t] at h3
          exact Bool.noConfusion h3
      · intro x
        rw [hR.2.2.2.2.1 x, hL.2.2.2.2.1 x]
        simp only [BTree.toMasks, Finset.mem_union]
        constructor
        · rintro ((ht | ⟨m, hm, i, hi, hbi, heq⟩) | ⟨m, hm, i, hi, hbi, heq⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨m, Or.inl hm, i, hi, hbi, heq⟩
          · exact Or.inr ⟨m, Or.inr hm, i, hi, hbi, heq⟩
        · rintro (ht | ⟨m, hm | hm, i, hi, hbi, heq⟩)
          · exact Or.inl (Or.inl ht)
          · exact Or.inl (Or.inr ⟨m, hm, i, hi, hbi, heq⟩)
          · exact Or.inr ⟨m, hm, i, hi, hbi, heq⟩
      · intro m₁ hm₁ m₂ hm₂ hne i₁ hi₁ i₂ hi₂ hb₁ hb₂ heq
        rcases Finset.mem_union.mp hm₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hm₂ with h2 | h2
        · exact hL.2.2.2.2.2 m₁ h1 m₂ h2 hne i₁ hi₁ i₂ hi₂ hb₁ hb₂ heq
        · have hfalse := hR.2.2.2.1 m₂ h2 i₂ hi₂ hb₂
          have htrue : BitTrie.mem n (m₂ - 2 ^ i₂) tf1 = true :=
            (hL.2.2.2.2.1 _).mpr (Or.inr ⟨m₁, h1, i₁, hi₁, hb₁, by rw [heq]⟩)
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        · have hfalse := hR.2.2.2.1 m₁ h1 i₁ hi₁ hb₁
          have htrue : BitTrie.mem n (m₁ - 2 ^ i₁) tf1 = true :=
            (hL.2.2.2.2.1 _).mpr (Or.inr ⟨m₂, h2, i₂, hi₂, hb₂, by rw [heq]⟩)
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        · exact hR.2.2.2.2.2 m₁ h1 m₂ h2 hne i₁ hi₁ i₂ hi₂ hb₁ hb₂ heq

def checkColoringAux (n bound w : ℕ) : List (BTree ℕ) → BitTrie → Bool
  | [], _ => true
  | cls :: rest, tw =>
    match checkClassTree n bound w cls tw BitTrie.empty with
    | some (tw', _) => checkColoringAux n bound w rest tw'
    | none => false

def checkColoring (n w : ℕ) (classes : List (BTree ℕ)) : Bool :=
  checkColoringAux n (2 ^ n) w classes BitTrie.empty

def treeToClass (n : ℕ) (tr : BTree ℕ) : Finset (Finset (Fin n)) :=
  tr.toMasks.image (maskToFinset n)

private lemma coloring_of_checkColoringAux (n w : ℕ) (hw : 2 ≤ w) :
    ∀ (classes : List (BTree ℕ)) (tw : BitTrie),
      checkColoringAux n (2 ^ n) w classes tw = true →
      (∀ tr ∈ classes, ∀ m ∈ tr.toMasks, m < 2 ^ n ∧ BitTrie.mem n m tw = false) ∧
      IsValidColoring n w (classes.map (treeToClass n)) ∧
      (classes.map (treeToClass n)).map Finset.card = classes.map BTree.size := by
  intro classes
  induction classes with
  | nil => intro tw _; exact ⟨by simp, ⟨by simp, by simp, by simp⟩, rfl⟩
  | cons cls rest ih =>
    intro tw h
    simp only [checkColoringAux] at h
    cases hcls : checkClassTree n (2 ^ n) w cls tw BitTrie.empty with
    | none => rw [hcls] at h; simp at h
    | some p =>
      rcases p with ⟨tw', tf'⟩
      rw [hcls] at h
      have hC := checkClassTree_sound n w cls tw BitTrie.empty tw' tf' hcls
      have hR := ih tw' h
      have hcls_card : (treeToClass n cls).card = cls.size := by
        rw [treeToClass, Finset.card_image_of_injOn, hC.2.1]
        intro m₁ hm₁ m₂ hm₂ heq
        exact maskToFinset_inj n m₁ m₂ (hC.1 m₁ hm₁).1 (hC.1 m₂ hm₂).1 heq
      have hcls_w : ∀ x ∈ treeToClass n cls, x.card = w := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        rw [maskToFinset_card, (hC.1 m hm).2.1]
      have hcls_sep : ∀ x ∈ treeToClass n cls, ∀ y ∈ treeToClass n cls, x ≠ y →
          (x ∩ y).card + 2 ≤ w := by
        intro x hx y hy hne
        rcases Finset.mem_image.mp hx with ⟨m₁, hm₁, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, hm₂, rfl⟩
        have hm_ne : m₁ ≠ m₂ := fun heq ↦ hne (by rw [heq])
        rw [← disjoint_powersetCard_iff_inter_le hw (hcls_w _ hx) (hcls_w _ hy) hne]
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_powersetCard.mp he1 with ⟨he1_sub, he_card⟩
        rcases Finset.mem_powersetCard.mp he2 with ⟨he2_sub, _⟩
        have hs1 : (maskToFinset n m₁ \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset he1_sub, hcls_w _ hx, he_card]; omega
        have hs2 : (maskToFinset n m₂ \ e).card = 1 := by
          rw [Finset.card_sdiff_of_subset he2_sub, hcls_w _ hy, he_card]; omega
        rcases Finset.card_eq_one.mp hs1 with ⟨i₁, hi₁⟩
        rcases Finset.card_eq_one.mp hs2 with ⟨i₂, hi₂⟩
        have hi1_m : i₁ ∈ maskToFinset n m₁ := (Finset.mem_sdiff.mp (hi₁ ▸ Finset.mem_singleton_self i₁)).1
        have hi2_m : i₂ ∈ maskToFinset n m₂ := (Finset.mem_sdiff.mp (hi₂ ▸ Finset.mem_singleton_self i₂)).1
        have hb1 : (m₁ / 2 ^ i₁.val) % 2 = 1 := (Finset.mem_filter.mp hi1_m).2
        have hb2 : (m₂ / 2 ^ i₂.val) % 2 = 1 := (Finset.mem_filter.mp hi2_m).2
        have he_eq1 : e = (maskToFinset n m₁).erase i₁ := by
          ext z
          simp only [Finset.mem_erase]
          constructor
          · intro hz
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp (hi₁ ▸ Finset.mem_singleton_self i₁)).2 (h ▸ hz), he1_sub hz⟩
          · rintro ⟨hne', hz⟩
            by_contra hnot
            have : z ∈ maskToFinset n m₁ \ e := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
            rw [hi₁, Finset.mem_singleton] at this
            exact hne' this
        have he_eq2 : e = (maskToFinset n m₂).erase i₂ := by
          ext z
          simp only [Finset.mem_erase]
          constructor
          · intro hz
            exact ⟨fun h ↦ (Finset.mem_sdiff.mp (hi₂ ▸ Finset.mem_singleton_self i₂)).2 (h ▸ hz), he2_sub hz⟩
          · rintro ⟨hne', hz⟩
            by_contra hnot
            have : z ∈ maskToFinset n m₂ \ e := Finset.mem_sdiff.mpr ⟨hz, hnot⟩
            rw [hi₂, Finset.mem_singleton] at this
            exact hne' this
        have hfeq : maskToFinset n (m₁ - 2 ^ i₁.val) = maskToFinset n (m₂ - 2 ^ i₂.val) := by
          rw [maskToFinset_erase hb1, maskToFinset_erase hb2, ← he_eq1, ← he_eq2]
        have hlt1 : m₁ - 2 ^ i₁.val < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) (hC.1 m₁ hm₁).1
        have hlt2 : m₂ - 2 ^ i₂.val < 2 ^ n := lt_of_le_of_lt (Nat.sub_le _ _) (hC.1 m₂ hm₂).1
        exact hC.2.2.2.2.2 m₁ hm₁ m₂ hm₂ hm_ne i₁.val i₁.isLt i₂.val i₂.isLt hb1 hb2
          (maskToFinset_inj n _ _ hlt1 hlt2 hfeq)
      have hdisj_head : ∀ (j : ℕ) (hj : j < rest.length),
          Disjoint (treeToClass n cls) (treeToClass n rest[j]) := by
        intro j hj
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨m₁, hm₁, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨m₂, hm₂, heq⟩
        have htr_mem : rest[j] ∈ rest := List.getElem_mem hj
        have ⟨hlt2, hmem2⟩ := hR.1 rest[j] htr_mem m₂ hm₂
        have hm_eq : m₁ = m₂ := maskToFinset_inj n m₁ m₂ (hC.1 m₁ hm₁).1 hlt2 heq.symm
        subst hm_eq
        have htrue : BitTrie.mem n m₁ tw' = true := (hC.2.2.1 m₁).mpr (Or.inr ⟨m₁, hm₁, rfl⟩)
        rw [htrue] at hmem2
        exact Bool.noConfusion hmem2
      refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro tr htr m hm
        rcases List.mem_cons.mp htr with rfl | htr'
        · exact ⟨(hC.1 m hm).1, (hC.1 m hm).2.2⟩
        · have ⟨hlt, hmem⟩ := hR.1 tr htr' m hm
          refine ⟨hlt, ?_⟩
          by_contra hne
          have htw_t : BitTrie.mem n m tw = true := by
            cases htv : BitTrie.mem n m tw <;> simp_all
          have htw'_t : BitTrie.mem n m tw' = true := (hC.2.2.1 m).mpr (Or.inl htw_t)
          rw [htw'_t] at hmem
          exact Bool.noConfusion hmem
      · intro S hS
        rcases List.mem_cons.mp hS with rfl | hS'
        · exact hcls_w
        · exact hR.2.1.1 S hS'
      · intro S hS
        rcases List.mem_cons.mp hS with rfl | hS'
        · exact hcls_sep
        · exact hR.2.1.2.1 S hS'
      · intro i j hi hj hne
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (hne rfl)
          | succ j =>
            simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            exact hdisj_head j (by simpa using hj)
        | succ i =>
          cases j with
          | zero =>
            simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            exact (hdisj_head i (by simpa using hi)).symm
          | succ j =>
            exact hR.2.1.2.2 i j (by simpa using hi) (by simpa using hj) (by omega)
      · simp only [List.map_cons, hcls_card, hR.2.2]

private lemma coloring_of_checkColoring {n w : ℕ} (hw : 2 ≤ w) {classes : List (BTree ℕ)}
    (h : checkColoring n w classes = true) :
    IsValidColoring n w (classes.map (treeToClass n)) ∧
      (classes.map (treeToClass n)).map Finset.card = classes.map BTree.size :=
  ⟨(coloring_of_checkColoringAux n w hw classes BitTrie.empty h).2.1,
   (coloring_of_checkColoringAux n w hw classes BitTrie.empty h).2.2⟩

/-! ### Section 2.3: Explicit Verified Partition Codes for `(6, 18)` (`|C| = 2039`) & `(7, 21)` (`|C| = 10676`) -/

private def data_c8_3 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.one 7) (BTree.one 73)) (BTree.bin (BTree.one 161) (BTree.one 50))) (BTree.bin (BTree.bin (BTree.one 194) (BTree.one 44)) (BTree.bin (BTree.one 84) (BTree.one 152)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 11) (BTree.one 37)) (BTree.bin (BTree.one 145) (BTree.one 22))) (BTree.bin (BTree.bin (BTree.one 98) (BTree.one 196)) (BTree.bin (BTree.one 88) (BTree.one 168)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 19) (BTree.one 13)) (BTree.bin (BTree.one 193) (BTree.one 74))) (BTree.bin (BTree.bin (BTree.one 162) (BTree.one 148)) (BTree.bin (BTree.one 100) (BTree.one 56)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 35) (BTree.one 69)) (BTree.bin (BTree.one 25) (BTree.one 14))) (BTree.bin (BTree.bin (BTree.one 146) (BTree.one 164)) (BTree.bin (BTree.one 200) (BTree.one 112)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 67) (BTree.one 133)) (BTree.bin (BTree.one 49) (BTree.one 38))) (BTree.bin (BTree.bin (BTree.one 138) (BTree.one 28)) (BTree.bin (BTree.one 104) (BTree.one 208)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 131) (BTree.one 41)) (BTree.bin (BTree.one 81) (BTree.one 70))) (BTree.bin (BTree.bin (BTree.one 26) (BTree.one 140)) (BTree.bin (BTree.one 52) (BTree.one 224)))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 21) (BTree.one 137)) (BTree.bin (BTree.one 97) (BTree.one 134))) (BTree.bin (BTree.bin (BTree.one 42) (BTree.one 82)) (BTree.bin (BTree.one 76) (BTree.one 176))))]

private def data_c10_4 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 27) (BTree.bin (BTree.one 53) (BTree.one 77))) (BTree.bin (BTree.bin (BTree.one 86) (BTree.one 106)) (BTree.bin (BTree.one 142) (BTree.one 163)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 184) (BTree.one 209)) (BTree.bin (BTree.one 228) (BTree.one 284))) (BTree.bin (BTree.bin (BTree.one 294) (BTree.one 297)) (BTree.bin (BTree.one 323) (BTree.one 368))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 389) (BTree.bin (BTree.one 402) (BTree.one 456))) (BTree.bin (BTree.bin (BTree.one 519) (BTree.one 556)) (BTree.bin (BTree.one 562) (BTree.one 600)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 609) (BTree.one 649)) (BTree.bin (BTree.one 660) (BTree.one 706))) (BTree.bin (BTree.bin (BTree.one 778) (BTree.one 785)) (BTree.bin (BTree.one 836) (BTree.one 928)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 23) (BTree.bin (BTree.one 45) (BTree.one 90))) (BTree.bin (BTree.bin (BTree.one 102) (BTree.one 113)) (BTree.bin (BTree.one 139) (BTree.one 156)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 178) (BTree.one 197)) (BTree.bin (BTree.one 232) (BTree.one 270))) (BTree.bin (BTree.bin (BTree.one 291) (BTree.one 312)) (BTree.bin (BTree.one 329) (BTree.one 340))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 401) (BTree.bin (BTree.one 420) (BTree.one 450))) (BTree.bin (BTree.bin (BTree.one 537) (BTree.one 554)) (BTree.bin (BTree.one 564) (BTree.one 579)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 588) (BTree.one 646)) (BTree.bin (BTree.one 673) (BTree.one 720))) (BTree.bin (BTree.bin (BTree.one 773) (BTree.one 786)) (BTree.bin (BTree.one 864) (BTree.one 904)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 29) (BTree.bin (BTree.one 43) (BTree.one 54))) (BTree.bin (BTree.bin (BTree.one 71) (BTree.one 120)) (BTree.bin (BTree.one 147) (BTree.one 172)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 202) (BTree.one 212)) (BTree.bin (BTree.one 225) (BTree.one 282))) (BTree.bin (BTree.bin (BTree.one 293) (BTree.one 332)) (BTree.bin (BTree.one 337) (BTree.one 354))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 390) (BTree.bin (BTree.one 393) (BTree.one 432))) (BTree.bin (BTree.bin (BTree.one 526) (BTree.one 561)) (BTree.bin (BTree.one 585) (BTree.one 594)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 612) (BTree.one 645)) (BTree.bin (BTree.one 664) (BTree.one 674))) (BTree.bin (BTree.bin (BTree.one 771) (BTree.one 788)) (BTree.bin (BTree.one 808) (BTree.one 960)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 15) (BTree.bin (BTree.one 58) (BTree.one 89))) (BTree.bin (BTree.bin (BTree.one 99) (BTree.one 116)) (BTree.bin (BTree.one 149) (BTree.one 166)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 169) (BTree.one 204)) (BTree.bin (BTree.one 210) (BTree.one 278))) (BTree.bin (BTree.bin (BTree.one 300) (BTree.one 305)) (BTree.bin (BTree.one 325) (BTree.one 330))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 387) (BTree.bin (BTree.one 408) (BTree.one 480))) (BTree.bin (BTree.bin (BTree.one 531) (BTree.one 540)) (BTree.bin (BTree.one 549) (BTree.one 582)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 616) (BTree.one 650)) (BTree.bin (BTree.one 688) (BTree.one 705))) (BTree.bin (BTree.bin (BTree.one 777) (BTree.one 802)) (BTree.bin (BTree.one 848) (BTree.one 900)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 46) (BTree.bin (BTree.one 57) (BTree.one 83))) (BTree.bin (BTree.bin (BTree.one 92) (BTree.one 101)) (BTree.bin (BTree.one 135) (BTree.one 154)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 180) (BTree.one 201)) (BTree.bin (BTree.one 226) (BTree.one 267))) (BTree.bin (BTree.bin (BTree.one 277) (BTree.one 306)) (BTree.bin (BTree.one 326) (BTree.one 360))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 396) (BTree.bin (BTree.one 417) (BTree.one 464))) (BTree.bin (BTree.bin (BTree.one 525) (BTree.one 534)) (BTree.bin (BTree.one 547) (BTree.one 586)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 624) (BTree.one 657)) (BTree.bin (BTree.one 680) (BTree.one 708))) (BTree.bin (BTree.bin (BTree.one 792) (BTree.one 804)) (BTree.bin (BTree.one 833) (BTree.one 898)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 51) (BTree.one 60)) (BTree.bin (BTree.one 78) (BTree.bin (BTree.one 105) (BTree.one 153)))) (BTree.bin (BTree.bin (BTree.one 165) (BTree.bin (BTree.one 195) (BTree.one 240))) (BTree.bin (BTree.one 269) (BTree.bin (BTree.one 338) (BTree.one 356))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 404) (BTree.one 418)) (BTree.bin (BTree.one 523) (BTree.bin (BTree.one 593) (BTree.one 610)))) (BTree.bin (BTree.bin (BTree.one 652) (BTree.bin (BTree.one 658) (BTree.one 774))) (BTree.bin (BTree.one 816) (BTree.bin (BTree.one 840) (BTree.one 897)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 30) (BTree.one 39)) (BTree.bin (BTree.one 75) (BTree.bin (BTree.one 108) (BTree.one 114)))) (BTree.bin (BTree.bin (BTree.one 141) (BTree.bin (BTree.one 177) (BTree.one 198))) (BTree.bin (BTree.one 275) (BTree.bin (BTree.one 308) (BTree.one 344))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 394) (BTree.one 449)) (BTree.bin (BTree.one 568) (BTree.bin (BTree.one 596) (BTree.one 643)))) (BTree.bin (BTree.bin (BTree.one 676) (BTree.bin (BTree.one 712) (BTree.one 780))) (BTree.bin (BTree.one 801) (BTree.bin (BTree.one 834) (BTree.one 912)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 85) (BTree.bin (BTree.one 150) (BTree.one 216))) (BTree.bin (BTree.one 263) (BTree.bin (BTree.one 281) (BTree.one 353)))) (BTree.bin (BTree.bin (BTree.one 424) (BTree.bin (BTree.one 452) (BTree.one 538))) (BTree.bin (BTree.one 550) (BTree.bin (BTree.one 553) (BTree.one 736)))))]

private def data_c10_2 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.one 513) (BTree.one 258)) (BTree.bin (BTree.one 132) (BTree.bin (BTree.one 72) (BTree.one 48)))),
  (BTree.bin (BTree.bin (BTree.one 514) (BTree.one 5)) (BTree.bin (BTree.one 264) (BTree.bin (BTree.one 144) (BTree.one 96)))),
  (BTree.bin (BTree.bin (BTree.one 516) (BTree.one 10)) (BTree.bin (BTree.one 17) (BTree.bin (BTree.one 288) (BTree.one 192)))),
  (BTree.bin (BTree.bin (BTree.one 520) (BTree.one 20)) (BTree.bin (BTree.one 34) (BTree.bin (BTree.one 65) (BTree.one 384)))),
  (BTree.bin (BTree.bin (BTree.one 528) (BTree.one 40)) (BTree.bin (BTree.one 68) (BTree.bin (BTree.one 130) (BTree.one 257)))),
  (BTree.bin (BTree.bin (BTree.one 544) (BTree.one 80)) (BTree.bin (BTree.one 136) (BTree.bin (BTree.one 260) (BTree.one 3)))),
  (BTree.bin (BTree.bin (BTree.one 576) (BTree.one 160)) (BTree.bin (BTree.one 272) (BTree.bin (BTree.one 9) (BTree.one 6)))),
  (BTree.bin (BTree.bin (BTree.one 640) (BTree.one 320)) (BTree.bin (BTree.one 33) (BTree.bin (BTree.one 18) (BTree.one 12)))),
  (BTree.bin (BTree.bin (BTree.one 768) (BTree.one 129)) (BTree.bin (BTree.one 66) (BTree.bin (BTree.one 36) (BTree.one 24))))]

private def data_c10_3 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.one 22) (BTree.bin (BTree.one 49) (BTree.one 98))) (BTree.bin (BTree.one 131) (BTree.bin (BTree.one 164) (BTree.one 200)))) (BTree.bin (BTree.bin (BTree.one 261) (BTree.bin (BTree.one 266) (BTree.one 336))) (BTree.bin (BTree.bin (BTree.one 524) (BTree.one 577)) (BTree.bin (BTree.one 656) (BTree.one 800))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 21) (BTree.bin (BTree.one 26) (BTree.one 35))) (BTree.bin (BTree.one 104) (BTree.bin (BTree.one 140) (BTree.one 194)))) (BTree.bin (BTree.bin (BTree.one 304) (BTree.bin (BTree.one 324) (BTree.one 385))) (BTree.bin (BTree.bin (BTree.one 518) (BTree.one 592)) (BTree.bin (BTree.one 672) (BTree.one 776))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 14) (BTree.bin (BTree.one 56) (BTree.one 81))) (BTree.bin (BTree.one 100) (BTree.bin (BTree.one 133) (BTree.one 146)))) (BTree.bin (BTree.bin (BTree.one 265) (BTree.bin (BTree.one 276) (BTree.one 290))) (BTree.bin (BTree.bin (BTree.one 448) (BTree.one 545)) (BTree.bin (BTree.one 578) (BTree.one 648))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 7) (BTree.bin (BTree.one 50) (BTree.one 88))) (BTree.bin (BTree.one 97) (BTree.bin (BTree.one 137) (BTree.one 196)))) (BTree.bin (BTree.bin (BTree.one 268) (BTree.bin (BTree.one 322) (BTree.one 400))) (BTree.bin (BTree.bin (BTree.one 532) (BTree.one 552)) (BTree.bin (BTree.one 642) (BTree.one 769))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 38) (BTree.bin (BTree.one 69) (BTree.one 74))) (BTree.bin (BTree.one 112) (BTree.bin (BTree.one 145) (BTree.one 168)))) (BTree.bin (BTree.bin (BTree.one 280) (BTree.bin (BTree.one 289) (BTree.one 386))) (BTree.bin (BTree.bin (BTree.one 521) (BTree.one 530)) (BTree.bin (BTree.one 644) (BTree.one 832))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 28) (BTree.bin (BTree.one 41) (BTree.one 82))) (BTree.bin (BTree.one 134) (BTree.bin (BTree.one 176) (BTree.one 193)))) (BTree.bin (BTree.bin (BTree.one 259) (BTree.bin (BTree.one 292) (BTree.one 328))) (BTree.bin (BTree.bin (BTree.one 529) (BTree.one 546)) (BTree.bin (BTree.one 580) (BTree.one 896))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 25) (BTree.bin (BTree.one 37) (BTree.one 67))) (BTree.bin (BTree.one 76) (BTree.bin (BTree.one 148) (BTree.one 162)))) (BTree.bin (BTree.bin (BTree.one 274) (BTree.bin (BTree.one 352) (BTree.one 392))) (BTree.bin (BTree.bin (BTree.one 522) (BTree.one 560)) (BTree.bin (BTree.one 704) (BTree.one 772))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 52) (BTree.bin (BTree.one 70) (BTree.one 73))) (BTree.bin (BTree.one 138) (BTree.bin (BTree.one 161) (BTree.one 208)))) (BTree.bin (BTree.bin (BTree.one 273) (BTree.bin (BTree.one 296) (BTree.one 388))) (BTree.bin (BTree.bin (BTree.one 517) (BTree.one 536)) (BTree.bin (BTree.one 608) (BTree.one 770))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 13) (BTree.bin (BTree.one 19) (BTree.one 42))) (BTree.bin (BTree.one 84) (BTree.bin (BTree.one 152) (BTree.one 262)))) (BTree.bin (BTree.bin (BTree.one 321) (BTree.bin (BTree.one 416) (BTree.one 548))) (BTree.bin (BTree.one 584) (BTree.bin (BTree.one 641) (BTree.one 784)))))]

private def data_c11_5 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 87) (BTree.bin (BTree.one 110) (BTree.one 121))) (BTree.bin (BTree.bin (BTree.one 155) (BTree.one 167)) (BTree.bin (BTree.one 188) (BTree.one 242)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 299) (BTree.one 310)) (BTree.bin (BTree.one 348) (BTree.one 357))) (BTree.bin (BTree.bin (BTree.one 398) (BTree.one 433)) (BTree.bin (BTree.one 451) (BTree.one 488))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 527) (BTree.bin (BTree.one 565) (BTree.one 570))) (BTree.bin (BTree.bin (BTree.one 611) (BTree.one 662)) (BTree.bin (BTree.one 681) (BTree.one 714)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 721) (BTree.one 740)) (BTree.bin (BTree.one 787) (BTree.one 812))) (BTree.bin (BTree.bin (BTree.one 838) (BTree.one 841)) (BTree.bin (BTree.one 880) (BTree.one 901)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 920) (BTree.bin (BTree.one 930) (BTree.one 1054))) (BTree.bin (BTree.bin (BTree.one 1069) (BTree.one 1075)) (BTree.bin (BTree.one 1099) (BTree.one 1140)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1173) (BTree.one 1194)) (BTree.bin (BTree.one 1222) (BTree.one 1240))) (BTree.bin (BTree.bin (BTree.one 1249) (BTree.one 1287)) (BTree.bin (BTree.one 1336) (BTree.one 1361))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 1378) (BTree.one 1417)) (BTree.bin (BTree.one 1426) (BTree.one 1444))) (BTree.bin (BTree.bin (BTree.one 1561) (BTree.one 1574)) (BTree.bin (BTree.one 1605) (BTree.one 1618)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1640) (BTree.one 1667)) (BTree.bin (BTree.one 1676) (BTree.one 1712))) (BTree.bin (BTree.bin (BTree.one 1802) (BTree.one 1812)) (BTree.bin (BTree.one 1825) (BTree.one 1984))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 47) (BTree.bin (BTree.one 91) (BTree.one 157))) (BTree.bin (BTree.bin (BTree.one 186) (BTree.one 214)) (BTree.bin (BTree.one 227) (BTree.one 286)))) (BTree.bin (BTree.bin (BTree.one 307) (BTree.bin (BTree.one 333) (BTree.one 358))) (BTree.bin (BTree.bin (BTree.one 376) (BTree.one 391)) (BTree.bin (BTree.one 425) (BTree.one 436))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 535) (BTree.bin (BTree.one 572) (BTree.one 590))) (BTree.bin (BTree.bin (BTree.one 617) (BTree.one 626)) (BTree.bin (BTree.one 651) (BTree.one 689)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 709) (BTree.one 728)) (BTree.bin (BTree.one 793) (BTree.one 805))) (BTree.bin (BTree.bin (BTree.one 810) (BTree.one 835)) (BTree.bin (BTree.one 852) (BTree.one 908)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 1078) (BTree.bin (BTree.one 1081) (BTree.one 1095))) (BTree.bin (BTree.bin (BTree.one 1116) (BTree.one 1130)) (BTree.bin (BTree.one 1166) (BTree.one 1171)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1189) (BTree.one 1225)) (BTree.bin (BTree.one 1264) (BTree.one 1291))) (BTree.bin (BTree.bin (BTree.one 1301) (BTree.one 1324)) (BTree.bin (BTree.one 1362) (BTree.one 1377))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1432) (BTree.bin (BTree.one 1442) (BTree.one 1476))) (BTree.bin (BTree.bin (BTree.one 1549) (BTree.one 1562)) (BTree.bin (BTree.one 1571) (BTree.one 1617)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1636) (BTree.one 1684)) (BTree.bin (BTree.one 1704) (BTree.one 1730))) (BTree.bin (BTree.bin (BTree.one 1798) (BTree.one 1840)) (BTree.bin (BTree.one 1864) (BTree.one 1921))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 61) (BTree.bin (BTree.one 94) (BTree.one 107))) (BTree.bin (BTree.bin (BTree.one 179) (BTree.one 213)) (BTree.bin (BTree.one 230) (BTree.one 248)))) (BTree.bin (BTree.bin (BTree.one 295) (BTree.bin (BTree.one 314) (BTree.one 339))) (BTree.bin (BTree.bin (BTree.one 372) (BTree.one 406)) (BTree.bin (BTree.one 409) (BTree.one 428))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 458) (BTree.bin (BTree.one 481) (BTree.one 539))) (BTree.bin (BTree.bin (BTree.one 566) (BTree.one 583)) (BTree.bin (BTree.one 620) (BTree.one 625)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 668) (BTree.one 677)) (BTree.bin (BTree.one 682) (BTree.one 713))) (BTree.bin (BTree.bin (BTree.one 722) (BTree.one 789)) (BTree.bin (BTree.one 809) (BTree.one 866)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 899) (BTree.bin (BTree.one 944) (BTree.one 964))) (BTree.bin (BTree.bin (BTree.one 1047) (BTree.one 1070)) (BTree.bin (BTree.one 1113) (BTree.one 1125)))) (BTree.bin (BTree.bin (BTree.one 1138) (BTree.bin (BTree.one 1178) (BTree.one 1193))) (BTree.bin (BTree.bin (BTree.one 1204) (BTree.one 1219)) (BTree.bin (BTree.one 1228) (BTree.one 1308))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1329) (BTree.bin (BTree.one 1350) (BTree.one 1384))) (BTree.bin (BTree.bin (BTree.one 1413) (BTree.one 1488)) (BTree.bin (BTree.one 1592) (BTree.one 1610)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1620) (BTree.one 1670)) (BTree.bin (BTree.one 1681) (BTree.one 1760))) (BTree.bin (BTree.bin (BTree.one 1810) (BTree.one 1828)) (BTree.bin (BTree.one 1857) (BTree.one 1928))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 31) (BTree.bin (BTree.one 115) (BTree.one 124))) (BTree.bin (BTree.bin (BTree.one 171) (BTree.one 182)) (BTree.bin (BTree.one 206) (BTree.one 217)))) (BTree.bin (BTree.bin (BTree.one 229) (BTree.bin (BTree.one 302) (BTree.one 309))) (BTree.bin (BTree.bin (BTree.one 327) (BTree.one 346)) (BTree.bin (BTree.one 361) (BTree.one 397))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 403) (BTree.bin (BTree.one 440) (BTree.one 468))) (BTree.bin (BTree.bin (BTree.one 482) (BTree.one 551)) (BTree.bin (BTree.one 569) (BTree.one 589)))) (BTree.bin (BTree.bin (BTree.one 598) (BTree.bin (BTree.one 666) (BTree.one 707))) (BTree.bin (BTree.bin (BTree.one 752) (BTree.one 779)) (BTree.bin (BTree.one 796) (BTree.one 818)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 849) (BTree.bin (BTree.one 868) (BTree.one 902))) (BTree.bin (BTree.bin (BTree.one 929) (BTree.one 968)) (BTree.bin (BTree.one 1082) (BTree.one 1109)))) (BTree.bin (BTree.bin (BTree.one 1126) (BTree.bin (BTree.one 1159) (BTree.one 1180))) (BTree.bin (BTree.bin (BTree.one 1201) (BTree.one 1234)) (BTree.bin (BTree.one 1256) (BTree.one 1302))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1305) (BTree.bin (BTree.one 1315) (BTree.one 1356))) (BTree.bin (BTree.bin (BTree.one 1392) (BTree.one 1418)) (BTree.bin (BTree.one 1473) (BTree.one 1555)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1580) (BTree.one 1624)) (BTree.bin (BTree.one 1633) (BTree.one 1673))) (BTree.bin (BTree.bin (BTree.one 1698) (BTree.one 1732)) (BTree.bin (BTree.one 1797) (BTree.one 1936))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 62) (BTree.bin (BTree.one 93) (BTree.one 103))) (BTree.bin (BTree.one 143) (BTree.bin (BTree.one 233) (BTree.one 244)))) (BTree.bin (BTree.bin (BTree.one 279) (BTree.bin (BTree.one 313) (BTree.one 331))) (BTree.bin (BTree.bin (BTree.one 364) (BTree.one 370)) (BTree.bin (BTree.one 412) (BTree.one 421))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 426) (BTree.bin (BTree.one 454) (BTree.one 465))) (BTree.bin (BTree.bin (BTree.one 557) (BTree.one 563)) (BTree.bin (BTree.one 618) (BTree.one 661)))) (BTree.bin (BTree.bin (BTree.one 678) (BTree.bin (BTree.one 696) (BTree.one 716))) (BTree.bin (BTree.bin (BTree.one 782) (BTree.one 820)) (BTree.bin (BTree.one 837) (BTree.one 856)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 914) (BTree.bin (BTree.one 992) (BTree.one 1067))) (BTree.bin (BTree.bin (BTree.one 1077) (BTree.one 1102)) (BTree.bin (BTree.one 1107) (BTree.one 1144)))) (BTree.bin (BTree.bin (BTree.one 1174) (BTree.bin (BTree.one 1177) (BTree.one 1196))) (BTree.bin (BTree.bin (BTree.one 1221) (BTree.one 1293)) (BTree.bin (BTree.one 1306) (BTree.one 1318))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1364) (BTree.bin (BTree.one 1411) (BTree.one 1456))) (BTree.bin (BTree.bin (BTree.one 1480) (BTree.one 1543)) (BTree.bin (BTree.one 1564) (BTree.one 1609)))) (BTree.bin (BTree.bin (BTree.one 1674) (BTree.bin (BTree.one 1697) (BTree.one 1744))) (BTree.bin (BTree.bin (BTree.one 1809) (BTree.one 1832)) (BTree.bin (BTree.one 1858) (BTree.one 1924))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 55) (BTree.bin (BTree.one 158) (BTree.one 205))) (BTree.bin (BTree.one 211) (BTree.bin (BTree.one 234) (BTree.one 283)))) (BTree.bin (BTree.bin (BTree.one 316) (BTree.bin (BTree.one 334) (BTree.one 341))) (BTree.bin (BTree.bin (BTree.one 355) (BTree.one 434)) (BTree.bin (BTree.one 472) (BTree.one 484))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 587) (BTree.bin (BTree.one 604) (BTree.one 613))) (BTree.bin (BTree.one 665) (BTree.bin (BTree.one 675) (BTree.one 684)))) (BTree.bin (BTree.bin (BTree.one 710) (BTree.bin (BTree.one 781) (BTree.one 806))) (BTree.bin (BTree.bin (BTree.one 817) (BTree.one 850)) (BTree.bin (BTree.one 872) (BTree.one 906)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 916) (BTree.bin (BTree.one 961) (BTree.one 1053))) (BTree.bin (BTree.one 1114) (BTree.bin (BTree.one 1132) (BTree.one 1137)))) (BTree.bin (BTree.bin (BTree.one 1163) (BTree.bin (BTree.one 1190) (BTree.one 1208))) (BTree.bin (BTree.bin (BTree.one 1236) (BTree.one 1317)) (BTree.bin (BTree.one 1322) (BTree.one 1353))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1420) (BTree.bin (BTree.one 1425) (BTree.one 1474))) (BTree.bin (BTree.one 1550) (BTree.bin (BTree.one 1577) (BTree.one 1588)))) (BTree.bin (BTree.bin (BTree.one 1634) (BTree.bin (BTree.one 1669) (BTree.one 1682))) (BTree.bin (BTree.bin (BTree.one 1795) (BTree.one 1816)) (BTree.bin (BTree.one 1860) (BTree.one 1952))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 79) (BTree.bin (BTree.one 117) (BTree.one 151))) (BTree.bin (BTree.one 185) (BTree.bin (BTree.one 218) (BTree.one 236)))) (BTree.bin (BTree.bin (BTree.one 301) (BTree.bin (BTree.one 342) (BTree.one 345))) (BTree.bin (BTree.one 362) (BTree.bin (BTree.one 395) (BTree.one 422))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 453) (BTree.bin (BTree.one 496) (BTree.one 541))) (BTree.bin (BTree.one 595) (BTree.bin (BTree.one 614) (BTree.one 632)))) (BTree.bin (BTree.bin (BTree.one 654) (BTree.bin (BTree.one 690) (BTree.one 724))) (BTree.bin (BTree.one 737) (BTree.bin (BTree.one 794) (BTree.one 803)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 844) (BTree.bin (BTree.one 913) (BTree.one 936))) (BTree.bin (BTree.one 962) (BTree.bin (BTree.one 1051) (BTree.one 1063)))) (BTree.bin (BTree.bin (BTree.one 1084) (BTree.bin (BTree.one 1129) (BTree.one 1165))) (BTree.bin (BTree.one 1233) (BTree.bin (BTree.one 1250) (BTree.one 1294))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1330) (BTree.bin (BTree.one 1347) (BTree.one 1380))) (BTree.bin (BTree.one 1428) (BTree.bin (BTree.one 1441) (BTree.one 1558)))) (BTree.bin (BTree.bin (BTree.one 1578) (BTree.bin (BTree.one 1585) (BTree.one 1700))) (BTree.bin (BTree.one 1736) (BTree.bin (BTree.one 1801) (BTree.one 1872))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 59) (BTree.one 118)) (BTree.bin (BTree.one 173) (BTree.one 203))) (BTree.bin (BTree.bin (BTree.one 241) (BTree.one 271)) (BTree.bin (BTree.one 405) (BTree.bin (BTree.one 410) (BTree.one 419))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 460) (BTree.one 558)) (BTree.bin (BTree.one 597) (BTree.bin (BTree.one 602) (BTree.one 647)))) (BTree.bin (BTree.bin (BTree.one 692) (BTree.one 744)) (BTree.bin (BTree.one 790) (BTree.bin (BTree.one 824) (BTree.one 865)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 905) (BTree.one 976)) (BTree.bin (BTree.one 1101) (BTree.one 1123))) (BTree.bin (BTree.bin (BTree.one 1202) (BTree.one 1299)) (BTree.bin (BTree.one 1321) (BTree.bin (BTree.one 1332) (BTree.one 1354))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1414) (BTree.one 1504)) (BTree.bin (BTree.one 1547) (BTree.bin (BTree.one 1573) (BTree.one 1606)))) (BTree.bin (BTree.bin (BTree.one 1648) (BTree.one 1688)) (BTree.bin (BTree.one 1729) (BTree.bin (BTree.one 1804) (BTree.one 1826))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 109) (BTree.one 122)) (BTree.bin (BTree.one 174) (BTree.one 181))) (BTree.bin (BTree.bin (BTree.one 199) (BTree.one 220)) (BTree.bin (BTree.one 285) (BTree.one 369)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 457) (BTree.one 466)) (BTree.bin (BTree.one 542) (BTree.one 555))) (BTree.bin (BTree.bin (BTree.one 601) (BTree.one 628)) (BTree.bin (BTree.one 653) (BTree.bin (BTree.one 659) (BTree.one 738)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 775) (BTree.one 842)) (BTree.bin (BTree.one 932) (BTree.one 1039))) (BTree.bin (BTree.bin (BTree.one 1110) (BTree.one 1187)) (BTree.bin (BTree.one 1226) (BTree.one 1252)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 1349) (BTree.one 1368)) (BTree.bin (BTree.one 1448) (BTree.one 1557))) (BTree.bin (BTree.bin (BTree.one 1586) (BTree.one 1603)) (BTree.bin (BTree.one 1612) (BTree.bin (BTree.one 1888) (BTree.one 1922)))))))]

private def data_c10_5 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 55) (BTree.one 91)) (BTree.bin (BTree.one 109) (BTree.one 174))) (BTree.bin (BTree.bin (BTree.one 185) (BTree.one 199)) (BTree.bin (BTree.one 220) (BTree.bin (BTree.one 242) (BTree.one 285))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 314) (BTree.one 334)) (BTree.bin (BTree.one 355) (BTree.one 372))) (BTree.bin (BTree.bin (BTree.one 395) (BTree.one 406)) (BTree.bin (BTree.one 421) (BTree.bin (BTree.one 465) (BTree.one 488)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 527) (BTree.one 572)) (BTree.bin (BTree.one 598) (BTree.one 618))) (BTree.bin (BTree.bin (BTree.one 625) (BTree.one 661)) (BTree.bin (BTree.one 666) (BTree.bin (BTree.one 675) (BTree.one 713))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 740) (BTree.one 787)) (BTree.bin (BTree.one 806) (BTree.one 809))) (BTree.bin (BTree.bin (BTree.one 837) (BTree.one 856)) (BTree.bin (BTree.one 908) (BTree.bin (BTree.one 944) (BTree.one 962))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 79) (BTree.one 122)) (BTree.bin (BTree.one 158) (BTree.one 179))) (BTree.bin (BTree.bin (BTree.one 213) (BTree.one 230)) (BTree.bin (BTree.one 233) (BTree.one 283)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 295) (BTree.one 342)) (BTree.bin (BTree.one 364) (BTree.one 369))) (BTree.bin (BTree.bin (BTree.one 397) (BTree.one 426)) (BTree.bin (BTree.one 436) (BTree.bin (BTree.one 451) (BTree.one 472)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 555) (BTree.one 566)) (BTree.bin (BTree.one 595) (BTree.one 604))) (BTree.bin (BTree.bin (BTree.one 647) (BTree.one 665)) (BTree.bin (BTree.one 684) (BTree.one 714)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 752) (BTree.one 782)) (BTree.bin (BTree.one 789) (BTree.one 824))) (BTree.bin (BTree.bin (BTree.one 841) (BTree.one 866)) (BTree.bin (BTree.one 914) (BTree.bin (BTree.one 929) (BTree.one 964))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 61) (BTree.one 103)) (BTree.bin (BTree.one 151) (BTree.one 171))) (BTree.bin (BTree.bin (BTree.one 206) (BTree.one 217)) (BTree.bin (BTree.one 244) (BTree.one 271)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 310) (BTree.one 339)) (BTree.bin (BTree.one 361) (BTree.one 410))) (BTree.bin (BTree.bin (BTree.one 428) (BTree.one 433)) (BTree.bin (BTree.one 453) (BTree.bin (BTree.one 482) (BTree.one 542)))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 563) (BTree.one 587)) (BTree.bin (BTree.one 597) (BTree.one 620))) (BTree.bin (BTree.bin (BTree.one 653) (BTree.one 678)) (BTree.bin (BTree.one 696) (BTree.one 722)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 737) (BTree.one 793)) (BTree.bin (BTree.one 805) (BTree.one 810))) (BTree.bin (BTree.bin (BTree.one 838) (BTree.one 880)) (BTree.bin (BTree.one 899) (BTree.bin (BTree.one 916) (BTree.one 968))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 47) (BTree.one 115)) (BTree.bin (BTree.one 124) (BTree.one 157))) (BTree.bin (BTree.bin (BTree.one 186) (BTree.one 203)) (BTree.bin (BTree.one 214) (BTree.one 229)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 286) (BTree.one 309)) (BTree.bin (BTree.one 327) (BTree.one 345))) (BTree.bin (BTree.bin (BTree.one 362) (BTree.one 403)) (BTree.bin (BTree.one 422) (BTree.one 425))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 460) (BTree.one 496)) (BTree.bin (BTree.one 535) (BTree.one 569))) (BTree.bin (BTree.bin (BTree.one 589) (BTree.one 602)) (BTree.bin (BTree.one 614) (BTree.one 654)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 692) (BTree.one 721)) (BTree.bin (BTree.one 744) (BTree.one 812))) (BTree.bin (BTree.bin (BTree.one 818) (BTree.one 852)) (BTree.bin (BTree.one 865) (BTree.bin (BTree.one 901) (BTree.one 920))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 59) (BTree.one 87)) (BTree.bin (BTree.one 143) (BTree.one 182))) (BTree.bin (BTree.bin (BTree.one 218) (BTree.one 236)) (BTree.bin (BTree.one 241) (BTree.one 302)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 348) (BTree.one 357)) (BTree.bin (BTree.one 370) (BTree.one 405))) (BTree.bin (BTree.bin (BTree.one 419) (BTree.one 440)) (BTree.bin (BTree.one 454) (BTree.one 457))))) (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 551) (BTree.one 590)) (BTree.bin (BTree.one 601) (BTree.one 628))) (BTree.bin (BTree.bin (BTree.one 659) (BTree.one 668)) (BTree.bin (BTree.one 681) (BTree.one 709)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 738) (BTree.one 781)) (BTree.bin (BTree.one 790) (BTree.one 817))) (BTree.bin (BTree.bin (BTree.one 835) (BTree.one 872)) (BTree.bin (BTree.one 906) (BTree.bin (BTree.one 932) (BTree.one 976))))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 31) (BTree.bin (BTree.one 110) (BTree.one 121))) (BTree.bin (BTree.one 167) (BTree.bin (BTree.one 211) (BTree.one 299)))) (BTree.bin (BTree.bin (BTree.one 316) (BTree.bin (BTree.one 333) (BTree.one 346))) (BTree.bin (BTree.one 398) (BTree.bin (BTree.one 409) (BTree.one 434))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 468) (BTree.bin (BTree.one 481) (BTree.one 557))) (BTree.bin (BTree.one 570) (BTree.bin (BTree.one 611) (BTree.one 651)))) (BTree.bin (BTree.bin (BTree.one 662) (BTree.bin (BTree.one 689) (BTree.one 728))) (BTree.bin (BTree.bin (BTree.one 775) (BTree.one 849)) (BTree.bin (BTree.one 868) (BTree.one 936)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 107) (BTree.bin (BTree.one 118) (BTree.one 155))) (BTree.bin (BTree.one 181) (BTree.bin (BTree.one 205) (BTree.one 301)))) (BTree.bin (BTree.bin (BTree.one 307) (BTree.bin (BTree.one 341) (BTree.one 391))) (BTree.bin (BTree.one 412) (BTree.bin (BTree.one 458) (BTree.one 484))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 541) (BTree.bin (BTree.one 558) (BTree.one 613))) (BTree.bin (BTree.one 632) (BTree.bin (BTree.one 707) (BTree.one 724)))) (BTree.bin (BTree.bin (BTree.one 779) (BTree.bin (BTree.one 820) (BTree.one 844))) (BTree.bin (BTree.one 850) (BTree.bin (BTree.one 913) (BTree.one 930)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 62) (BTree.one 93)) (BTree.bin (BTree.one 173) (BTree.bin (BTree.one 227) (BTree.one 248)))) (BTree.bin (BTree.bin (BTree.one 279) (BTree.bin (BTree.one 313) (BTree.one 358))) (BTree.bin (BTree.one 466) (BTree.bin (BTree.one 539) (BTree.one 565))))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 583) (BTree.one 617)) (BTree.bin (BTree.one 626) (BTree.bin (BTree.one 682) (BTree.one 716)))) (BTree.bin (BTree.bin (BTree.one 796) (BTree.bin (BTree.one 803) (BTree.one 842))) (BTree.bin (BTree.one 902) (BTree.bin (BTree.one 905) (BTree.one 992)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 94) (BTree.one 117)) (BTree.bin (BTree.one 188) (BTree.bin (BTree.one 234) (BTree.one 331)))) (BTree.bin (BTree.bin (BTree.one 376) (BTree.bin (BTree.one 677) (BTree.one 690))) (BTree.bin (BTree.one 710) (BTree.bin (BTree.one 794) (BTree.one 961)))))]

private def data_c11_3 : List (BTree ℕ) :=
  [(BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 19) (BTree.one 52)) (BTree.bin (BTree.one 76) (BTree.one 137))) (BTree.bin (BTree.bin (BTree.one 224) (BTree.one 280)) (BTree.bin (BTree.one 322) (BTree.one 388)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 552) (BTree.one 592)) (BTree.bin (BTree.one 642) (BTree.one 769))) (BTree.bin (BTree.bin (BTree.one 1034) (BTree.one 1089)) (BTree.bin (BTree.one 1168) (BTree.bin (BTree.one 1312) (BTree.one 1540)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 26) (BTree.one 49)) (BTree.bin (BTree.one 100) (BTree.one 140))) (BTree.bin (BTree.bin (BTree.one 194) (BTree.one 261)) (BTree.bin (BTree.one 290) (BTree.one 328)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 518) (BTree.one 521)) (BTree.bin (BTree.one 672) (BTree.one 784))) (BTree.bin (BTree.bin (BTree.one 1027) (BTree.one 1044)) (BTree.bin (BTree.one 1064) (BTree.bin (BTree.one 1408) (BTree.one 1600)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 41) (BTree.one 74)) (BTree.bin (BTree.one 81) (BTree.one 146))) (BTree.bin (BTree.bin (BTree.one 164) (BTree.one 259)) (BTree.bin (BTree.one 268) (BTree.one 304)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 448) (BTree.one 517)) (BTree.bin (BTree.one 546) (BTree.one 648))) (BTree.bin (BTree.bin (BTree.one 1030) (BTree.one 1048)) (BTree.bin (BTree.one 1120) (BTree.bin (BTree.one 1153) (BTree.one 1792)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 28) (BTree.one 38)) (BTree.bin (BTree.one 67) (BTree.one 104))) (BTree.bin (BTree.bin (BTree.one 133) (BTree.one 138)) (BTree.bin (BTree.one 208) (BTree.one 273)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 416) (BTree.one 530)) (BTree.bin (BTree.one 545) (BTree.one 832))) (BTree.bin (BTree.bin (BTree.one 1033) (BTree.one 1072)) (BTree.bin (BTree.one 1092) (BTree.bin (BTree.one 1282) (BTree.one 1664)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 7) (BTree.one 25)) (BTree.bin (BTree.one 42) (BTree.one 82))) (BTree.bin (BTree.bin (BTree.one 176) (BTree.one 196)) (BTree.bin (BTree.one 276) (BTree.one 392)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 548) (BTree.one 584)) (BTree.bin (BTree.one 641) (BTree.one 770))) (BTree.bin (BTree.bin (BTree.one 1036) (BTree.one 1057)) (BTree.bin (BTree.one 1154) (BTree.bin (BTree.one 1344) (BTree.one 1552)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 11) (BTree.one 37)) (BTree.bin (BTree.one 84) (BTree.one 98))) (BTree.bin (BTree.bin (BTree.one 134) (BTree.one 152)) (BTree.bin (BTree.one 274) (BTree.one 296)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 385) (BTree.one 524)) (BTree.bin (BTree.one 560) (BTree.one 577))) (BTree.bin (BTree.bin (BTree.one 1041) (BTree.one 1096)) (BTree.bin (BTree.one 1184) (BTree.bin (BTree.one 1284) (BTree.one 1538)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 13) (BTree.one 22)) (BTree.bin (BTree.one 56) (BTree.one 97))) (BTree.bin (BTree.bin (BTree.one 145) (BTree.one 162)) (BTree.bin (BTree.one 200) (BTree.one 266)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 292) (BTree.one 336)) (BTree.bin (BTree.one 515) (BTree.one 580))) (BTree.bin (BTree.bin (BTree.one 896) (BTree.one 1090)) (BTree.bin (BTree.one 1156) (BTree.bin (BTree.one 1281) (BTree.one 1544)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 14) (BTree.one 21)) (BTree.bin (BTree.one 35) (BTree.one 73))) (BTree.bin (BTree.bin (BTree.one 112) (BTree.one 168)) (BTree.bin (BTree.one 324) (BTree.one 400)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 536) (BTree.one 578)) (BTree.bin (BTree.one 644) (BTree.one 800))) (BTree.bin (BTree.bin (BTree.one 1042) (BTree.one 1060)) (BTree.bin (BTree.one 1216) (BTree.bin (BTree.one 1288) (BTree.one 1537)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.bin (BTree.one 44) (BTree.one 50)) (BTree.bin (BTree.one 70) (BTree.one 88))) (BTree.bin (BTree.bin (BTree.one 148) (BTree.one 161)) (BTree.bin (BTree.one 265) (BTree.one 352)))) (BTree.bin (BTree.bin (BTree.bin (BTree.one 386) (BTree.one 522)) (BTree.bin (BTree.one 529) (BTree.one 704))) (BTree.bin (BTree.bin (BTree.one 772) (BTree.one 1029)) (BTree.bin (BTree.one 1160) (BTree.bin (BTree.one 1296) (BTree.one 1568)))))),
  (BTree.bin (BTree.bin (BTree.bin (BTree.one 69) (BTree.one 131)) (BTree.bin (BTree.one 262) (BTree.one 289))) (BTree.bin (BTree.bin (BTree.one 608) (BTree.one 656)) (BTree.bin (BTree.one 776) (BTree.bin (BTree.one 1058) (BTree.one 1104)))))]

private theorem ok_data_c8_3 : checkColoring 8 3 data_c8_3 = true := rfl
private theorem ok_data_c10_4 : checkColoring 10 4 data_c10_4 = true := rfl
private theorem ok_data_c10_2 : checkColoring 10 2 data_c10_2 = true := rfl
private theorem ok_data_c10_3 : checkColoring 10 3 data_c10_3 = true := rfl
private theorem ok_data_c11_5 : checkColoring 11 5 data_c11_5 = true := rfl
private theorem ok_data_c10_5 : checkColoring 10 5 data_c10_5 = true := rfl
private theorem ok_data_c11_3 : checkColoring 11 3 data_c11_3 = true := rfl

private lemma list_zip_card_sum_eq {α β : Type*} (A : List (Finset α)) (B : List (Finset β))
    (la lb : List ℕ) (hA : A.map Finset.card = la) (hB : B.map Finset.card = lb) :
    ((A.zip B).map fun p ↦ p.1.card * p.2.card).sum = ((la.zip lb).map fun p ↦ p.1 * p.2).sum := by
  induction A generalizing B la lb with
  | nil =>
    rw [List.map_nil] at hA; subst hA; simp
  | cons a A ih =>
    cases B with
    | nil =>
      rw [List.map_nil] at hB; subst hB; simp
    | cons b B =>
      cases la with
      | nil => simp at hA
      | cons x la =>
        cases lb with
        | nil => simp at hB
        | cons y lb =>
          simp only [List.map_cons, List.cons.injEq] at hA hB
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hA.1, hB.1]
          rw [ih B la lb hA.2 hB.2]

private lemma complementColoring_cards {n : ℕ} (cs : List (Finset (Finset (Fin n)))) :
    (complementColoring cs).map Finset.card = cs.map Finset.card := by
  have hcomp_inj : Function.Injective (fun x : Finset (Fin n) ↦ Finset.univ \ x) := by
    intro x y h
    dsimp only at h
    ext z
    have hz : z ∈ Finset.univ \ x ↔ z ∈ Finset.univ \ y := by rw [h]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
    tauto
  induction cs with
  | nil => rfl
  | cons S cs ih =>
    simp only [complementColoring, List.map_cons, Finset.card_image_of_injective _ hcomp_inj]
    congr 1

private lemma singletonColoring_cards (n : ℕ) :
    (singletonColoring n).map Finset.card = List.replicate n 1 := by
  simp only [singletonColoring, List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private lemma exists_partition_code_4 {n₁ n₂ w : ℕ} (hw : 2 ≤ w)
    {a₁ a₂ a₃ a₄ : ℕ}
    (ha : [a₁, a₂, a₃, a₄].Nodup)
    (hodd : Odd a₁ ∧ Odd a₂ ∧ Odd a₃ ∧ Odd a₄)
    (hle : a₁ ≤ w ∧ a₂ ≤ w ∧ a₃ ≤ w ∧ a₄ ≤ w)
    {A₁ A₂ A₃ A₄ : List (Finset (Finset (Fin n₁)))}
    {B₁ B₂ B₃ B₄ : List (Finset (Finset (Fin n₂)))}
    (hA : IsValidColoring n₁ a₁ A₁ ∧ IsValidColoring n₁ a₂ A₂ ∧
          IsValidColoring n₁ a₃ A₃ ∧ IsValidColoring n₁ a₄ A₄)
    (hB : IsValidColoring n₂ (w - a₁) B₁ ∧ IsValidColoring n₂ (w - a₂) B₂ ∧
          IsValidColoring n₂ (w - a₃) B₃ ∧ IsValidColoring n₂ (w - a₄) B₄)
    {la₁ la₂ la₃ la₄ lb₁ lb₂ lb₃ lb₄ : List ℕ}
    (hca : A₁.map Finset.card = la₁ ∧ A₂.map Finset.card = la₂ ∧
           A₃.map Finset.card = la₃ ∧ A₄.map Finset.card = la₄)
    (hcb : B₁.map Finset.card = lb₁ ∧ B₂.map Finset.card = lb₂ ∧
           B₃.map Finset.card = lb₃ ∧ B₄.map Finset.card = lb₄)
    {N : ℕ}
    (hN : ((la₁.zip lb₁).map fun p ↦ p.1 * p.2).sum +
          ((la₂.zip lb₂).map fun p ↦ p.1 * p.2).sum +
          ((la₃.zip lb₃).map fun p ↦ p.1 * p.2).sum +
          ((la₄.zip lb₄).map fun p ↦ p.1 * p.2).sum = N) :
    ∃ C : Finset (Finset (Fin (n₁ + n₂))),
      (∀ W ∈ C, W.card = w) ∧ IsFaceDisjoint (w - 1) C ∧ C.card = N := by
  let layers : List (ℕ × List (Finset (Finset (Fin n₁))) × List (Finset (Finset (Fin n₂)))) :=
    [(a₁, A₁, B₁), (a₂, A₂, B₂), (a₃, A₃, B₃), (a₄, A₄, B₄)]
  have hnd : (layers.map Prod.fst).Nodup := by simpa [layers] using ha
  have hv : ∀ L ∈ layers, Odd L.1 ∧ L.1 ≤ w ∧
      IsValidColoring n₁ L.1 L.2.1 ∧ IsValidColoring n₂ (w - L.1) L.2.2 := by
    intro L hL
    simp only [layers, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact ⟨hodd.1, hle.1, hA.1, hB.1⟩
    · exact ⟨hodd.2.1, hle.2.1, hA.2.1, hB.2.1⟩
    · exact ⟨hodd.2.2.1, hle.2.2.1, hA.2.2.1, hB.2.2.1⟩
    · exact ⟨hodd.2.2.2, hle.2.2.2, hA.2.2.2, hB.2.2.2⟩
  obtain ⟨C, hCw, hCdisj, hCcard⟩ := partition_code_valid hw layers hnd hv
  refine ⟨C, hCw, hCdisj, ?_⟩
  rw [hCcard]
  simp only [layers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [list_zip_card_sum_eq A₁ B₁ la₁ lb₁ hca.1 hcb.1,
      list_zip_card_sum_eq A₂ B₂ la₂ lb₂ hca.2.1 hcb.2.1,
      list_zip_card_sum_eq A₃ B₃ la₃ lb₃ hca.2.2.1 hcb.2.2.1,
      list_zip_card_sum_eq A₄ B₄ la₄ lb₄ hca.2.2.2 hcb.2.2.2]
  omega

private lemma list_zip_ones_sum_eq (ls : List ℕ) (k : ℕ) (hk : ls.length ≤ k) :
    ((ls.zip (List.replicate k 1)).map fun p ↦ p.1 * p.2).sum = ls.sum := by
  induction ls generalizing k with
  | nil => simp
  | cons a ls ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons, mul_one]
      rw [ih k (by simp at hk; omega)]

/-- **Explicit Verified `(r = 6, n = 18, w = 7)` Code:** `|C| = 2,039`, `0` collisions! -/
theorem exists_code_6_18 :
    ∃ C : Finset (Finset (Fin 18)),
      (∀ W ∈ C, W.card = 7) ∧ IsFaceDisjoint 6 C ∧ C.card = 2039 := by
  have hc8_3 := coloring_of_checkColoring (by omega : 2 ≤ 3) ok_data_c8_3
  have hc10_4 := coloring_of_checkColoring (by omega : 2 ≤ 4) ok_data_c10_4
  have hc10_2 := coloring_of_checkColoring (by omega : 2 ≤ 2) ok_data_c10_2
  let A7 : List (Finset (Finset (Fin 8))) := [{(Finset.univ : Finset (Fin 8)).erase 0}]
  let B0 : List (Finset (Finset (Fin 10))) := [{(∅ : Finset (Fin 10))}]
  have hA7_valid : IsValidColoring 8 7 A7 := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS x hx
      simp only [A7, List.mem_singleton] at hS; subst hS
      rw [Finset.mem_singleton.mp hx, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · intro S hS x hx y hy hne
      simp only [A7, List.mem_singleton] at hS; subst hS
      exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
    · intro i j hi hj hne
      simp only [A7, List.length_singleton] at hi hj; omega
  have hB0_valid : IsValidColoring 10 0 B0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro S hS x hx
      simp only [B0, List.mem_singleton] at hS; subst hS
      rw [Finset.mem_singleton.mp hx]; simp
    · intro S hS x hx y hy hne
      simp only [B0, List.mem_singleton] at hS; subst hS
      exact False.elim (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
    · intro i j hi hj hne
      simp only [B0, List.length_singleton] at hi hj; omega
  have hA7_c : A7.map Finset.card = [1] := by simp [A7]
  have hB0_c : B0.map Finset.card = [1] := by simp [B0]
  have hsum : (((List.replicate 8 1).zip (data_c10_4.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      (((data_c8_3.map BTree.size).zip (data_c10_4.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      (((data_c8_3.map BTree.size).zip (data_c10_2.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      ((([1]).zip ([1])).map fun p ↦ p.1 * p.2).sum = 2039 := by decide
  exact exists_partition_code_4 (n₁ := 8) (n₂ := 10) (w := 7) (by omega)
    (a₁ := 1) (a₂ := 3) (a₃ := 5) (a₄ := 7)
    (by decide)
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨singletonColoring_valid 8, hc8_3.1, complementColoring_valid (by omega) hc8_3.1, hA7_valid⟩
    ⟨complementColoring_valid (by omega) hc10_4.1, hc10_4.1, hc10_2.1, hB0_valid⟩
    ⟨singletonColoring_cards 8, hc8_3.2, by rw [complementColoring_cards, hc8_3.2], hA7_c⟩
    ⟨by rw [complementColoring_cards, hc10_4.2], hc10_4.2, hc10_2.2, hB0_c⟩
    hsum

/-- **Explicit Verified `(r = 7, n = 21, w = 8)` Code:** `|C| = 10,676`, `0` collisions! -/
theorem exists_code_7_21 :
    ∃ C : Finset (Finset (Fin 21)),
      (∀ W ∈ C, W.card = 8) ∧ IsFaceDisjoint 7 C ∧ C.card = 10676 := by
  have hc10_3 := coloring_of_checkColoring (by omega : 2 ≤ 3) ok_data_c10_3
  have hc11_5 := coloring_of_checkColoring (by omega : 2 ≤ 5) ok_data_c11_5
  have hc10_5 := coloring_of_checkColoring (by omega : 2 ≤ 5) ok_data_c10_5
  have hc11_3 := coloring_of_checkColoring (by omega : 2 ≤ 3) ok_data_c11_3
  have hB7_cards : (modularColoring 11 7).map Finset.card = List.replicate 11 30 := by
    simp only [modularColoring, List.map_ofFn]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_replicate]
    exact modularColoring_11_7_each_30 ⟨i, by simpa using hi⟩
  have h7_val : (((modularColoring 10 7).map Finset.card).zip (List.replicate 11 1) |>.map
      fun p ↦ p.1 * p.2).sum = 120 := by
    rw [list_zip_ones_sum_eq _ 11 (by simp [modularColoring]), modularColoring_sum_card 10 7 (by omega)]
    decide
  have h135 : (((List.replicate 10 1).zip (List.replicate 11 30)).map fun p ↦ p.1 * p.2).sum +
      (((data_c10_3.map BTree.size).zip (data_c11_5.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      (((data_c10_5.map BTree.size).zip (data_c11_3.map BTree.size)).map fun p ↦ p.1 * p.2).sum = 10556 := by
    decide
  have hsum : (((List.replicate 10 1).zip (List.replicate 11 30)).map fun p ↦ p.1 * p.2).sum +
      (((data_c10_3.map BTree.size).zip (data_c11_5.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      (((data_c10_5.map BTree.size).zip (data_c11_3.map BTree.size)).map fun p ↦ p.1 * p.2).sum +
      (((modularColoring 10 7).map Finset.card).zip (List.replicate 11 1) |>.map
        fun p ↦ p.1 * p.2).sum = 10676 := by omega
  exact exists_partition_code_4 (n₁ := 10) (n₂ := 11) (w := 8) (by omega)
    (a₁ := 1) (a₂ := 3) (a₃ := 5) (a₄ := 7)
    (by decide)
    ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨singletonColoring_valid 10, hc10_3.1, hc10_5.1, modularColoring_valid 10 7 (by omega)⟩
    ⟨modularColoring_valid 11 7 (by omega), hc11_5.1, hc11_3.1, singletonColoring_valid 11⟩
    ⟨singletonColoring_cards 10, hc10_3.2, hc10_5.2, rfl⟩
    ⟨hB7_cards, hc11_5.2, hc11_3.2, singletonColoring_cards 11⟩
    hsum

/-! ### Section 3: Pure-Kernel `QInt` & `D2Tree` Soundness for Theorem D2 -/

structure QInt where
  num : ℤ
  den : ℕ

def QInt.ofInt (k : ℤ) : QInt := ⟨k, 1⟩
def QInt.add (a b : QInt) : QInt := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def QInt.sub (a b : QInt) : QInt := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def QInt.mul (a b : QInt) : QInt := ⟨a.num * b.num, a.den * b.den⟩
def QInt.div2 (a : QInt) : QInt := ⟨a.num, a.den * 2⟩
def QInt.le (a b : QInt) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
def QInt.lt (a b : QInt) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))
def QInt.max (a b : QInt) : QInt := if QInt.le a b then b else a
def QInt.min (a b : QInt) : QInt := if QInt.le a b then a else b
def QInt.toQ (a : QInt) : ℚ := (a.num : ℚ) / (a.den : ℚ)

private lemma QInt.ofInt_pos (k : ℤ) : 0 < (QInt.ofInt k).den := Nat.zero_lt_one
private lemma QInt.ofInt_toQ (k : ℤ) : (QInt.ofInt k).toQ = (k : ℚ) := by simp [QInt.ofInt, QInt.toQ]
private lemma QInt.add_pos {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.add b).den :=
  Nat.mul_pos ha hb
private lemma QInt.sub_pos {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.sub b).den :=
  Nat.mul_pos ha hb
private lemma QInt.mul_pos {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.mul b).den :=
  Nat.mul_pos ha hb
private lemma QInt.div2_pos {a : QInt} (ha : 0 < a.den) : 0 < a.div2.den :=
  Nat.mul_pos ha (by omega)
private lemma QInt.max_pos {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.max b).den := by
  unfold QInt.max; split_ifs <;> assumption
private lemma QInt.min_pos {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.min b).den := by
  unfold QInt.min; split_ifs <;> assumption

private lemma QInt.add_toQ {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.add b).toQ = a.toQ + b.toQ := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp only [QInt.add, QInt.toQ]; push_cast; field_simp [ha', hb']

private lemma QInt.sub_toQ {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.sub b).toQ = a.toQ - b.toQ := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp only [QInt.sub, QInt.toQ]; push_cast; field_simp [ha', hb']

private lemma QInt.mul_toQ {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.mul b).toQ = a.toQ * b.toQ := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp only [QInt.mul, QInt.toQ]; push_cast; field_simp [ha', hb']

private lemma QInt.div2_toQ {a : QInt} (ha : 0 < a.den) :
    a.div2.toQ = a.toQ / 2 := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  simp only [QInt.div2, QInt.toQ]; push_cast; field_simp [ha']

private lemma QInt.le_iff {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.le b = true ↔ a.toQ ≤ b.toQ := by
  have ha' : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr hb
  simp only [QInt.le, QInt.toQ, decide_eq_true_eq, div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

private lemma QInt.lt_iff {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    a.lt b = true ↔ a.toQ < b.toQ := by
  have ha' : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr hb
  simp only [QInt.lt, QInt.toQ, decide_eq_true_eq, div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

private lemma QInt.max_toQ {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.max b).toQ = Max.max a.toQ b.toQ := by
  unfold QInt.max
  split_ifs with h
  · exact (max_eq_right ((QInt.le_iff ha hb).mp h)).symm
  · have hgt : b.toQ < a.toQ := not_le.mp fun hle ↦ h ((QInt.le_iff ha hb).mpr hle)
    exact (max_eq_left (le_of_lt hgt)).symm

private lemma QInt.min_toQ {a b : QInt} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.min b).toQ = Min.min a.toQ b.toQ := by
  unfold QInt.min
  split_ifs with h
  · exact (min_eq_left ((QInt.le_iff ha hb).mp h)).symm
  · have hgt : b.toQ < a.toQ := not_le.mp fun hle ↦ h ((QInt.le_iff ha hb).mpr hle)
    exact (min_eq_right (le_of_lt hgt)).symm

private lemma QInt.ofInt_zero_toQ : (QInt.ofInt 0).toQ = 0 := by simp [QInt.ofInt, QInt.toQ]
private lemma QInt.ofInt_one_toQ : (QInt.ofInt 1).toQ = 1 := by simp [QInt.ofInt, QInt.toQ]
private lemma QInt.ofInt_two_toQ : (QInt.ofInt 2).toQ = 2 := by simp [QInt.ofInt, QInt.toQ]

inductive D2Tree where
  | infeas
  | s3
  | s1
  | s2f2 (h0Mode qMode : ℕ)
  | splitX (xm : QInt) (l r : D2Tree)
  | splitY (ym : QInt) (l r : D2Tree)

structure D2Params where
  r : ℕ
  rho : QInt
  c_lb : QInt
  c_ub : QInt
  c_d1 : QInt
  c_dt : QInt
  c_h0 : QInt

def checkD2Tree (P : D2Params) (x0 x1 y0 y1 : QInt) : D2Tree → Bool
  | D2Tree.splitX xm l r =>
      decide (0 < xm.den) &&
      checkD2Tree P x0 (QInt.min x1 xm) y0 y1 l &&
      checkD2Tree P (QInt.max x0 xm) x1 y0 y1 r
  | D2Tree.splitY ym l r =>
      decide (0 < ym.den) &&
      checkD2Tree P x0 x1 y0 (QInt.min y1 ym) l &&
      checkD2Tree P x0 x1 (QInt.max y0 ym) y1 r
  | leaf =>
      let two := QInt.ofInt 2
      let one := QInt.ofInt 1
      let zero := QInt.ofInt 0
      let tx0 := QInt.max x0 (QInt.sub P.c_lb (QInt.mul two y1))
      let tx1 := QInt.min x1 (QInt.sub P.c_ub (QInt.mul two y0))
      let ty0 := QInt.max y0 (QInt.div2 (QInt.sub P.c_lb tx1))
      let ty1 := QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub tx0))) one
      match leaf with
      | D2Tree.infeas => QInt.lt tx1 tx0 || QInt.lt ty1 ty0
      | D2Tree.s3 =>
          let dtot := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_dt ty1)
          let ntot := QInt.add tx0 ty0
          let lhs := QInt.mul two (QInt.sub (QInt.sub P.rho one) dtot)
          let rhs := QInt.mul ntot (QInt.sub ntot one)
          QInt.le one ntot && QInt.le lhs rhs
      | D2Tree.s1 =>
          let d1x := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_d1 ty1)
          let beff := QInt.sub (QInt.sub P.rho one) d1x
          let elo := if QInt.le one tx0 then QInt.div2 (QInt.mul tx0 (QInt.sub tx0 one)) else zero
          QInt.le one tx0 && QInt.le beff elo
      | D2Tree.s2f2 h0Mode qMode =>
          let d1x := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_d1 ty1)
          let beff := QInt.sub (QInt.sub P.rho one) d1x
          let elo := if QInt.le one tx0 then QInt.div2 (QInt.mul tx0 (QInt.sub tx0 one)) else zero
          let h0 :=
            if h0Mode == 0 then zero
            else if h0Mode == 1 then QInt.sub (QInt.div2 (QInt.sub (QInt.ofInt P.r) tx1)) (QInt.mul P.c_h0 ty1)
            else QInt.mul ⟨3, 4⟩ ty0
          let g := QInt.sub one h0
          if qMode == 3 then QInt.le g zero
          else
            let a0 := QInt.sub tx0 (QInt.div2 beff)
            let p := QInt.sub (QInt.mul (QInt.ofInt 4) a0) (QInt.mul (QInt.ofInt 10) g)
            let q := QInt.sub (QInt.mul (QInt.ofInt 4) (QInt.mul a0 a0)) (QInt.mul (QInt.ofInt 4) (QInt.mul g a0))
            let w0ok := QInt.le g (QInt.add a0 (QInt.div2 elo))
            let qok :=
              if qMode == 0 then QInt.le (QInt.mul p p) (QInt.mul (QInt.ofInt 4) q)
              else if qMode == 1 then
                QInt.le zero (QInt.add (QInt.mul two elo) p) &&
                QInt.le zero (QInt.add (QInt.mul elo (QInt.add elo p)) q)
              else
                QInt.le (QInt.add (QInt.mul two beff) p) zero &&
                QInt.le zero (QInt.add (QInt.mul beff (QInt.add beff p)) q)
            QInt.le zero g && w0ok && qok
      | _ => false

/-- **Soundness of the Pure-Kernel `D2Tree` Certificate:**
For any feasible `(x, y, E1, B_eff, B_tot, H0) : ℚ` inside `[x0, x1] × [y0, y1]`, a verified
`D2Tree` proves that at least one of Strategy III (`S3`), Strategy I (`S1`), or Strategy II-F2
(`S2-F2`, with `c_s = 1/2`) succeeds! -/
theorem checkD2Tree_sound (P : D2Params)
    (hP_pos : 0 < P.rho.den ∧ 0 < P.c_lb.den ∧ 0 < P.c_ub.den ∧
      0 < P.c_d1.den ∧ 0 < P.c_dt.den ∧ 0 < P.c_h0.den)
    (hP_nonneg : 0 ≤ P.c_d1.toQ ∧ 0 ≤ P.c_dt.toQ ∧ 0 ≤ P.c_h0.toQ)
    (x y E1 B_eff B_tot H0 : ℚ)
    (h_strip : P.c_lb.toQ ≤ x + 2 * y ∧ x + 2 * y ≤ P.c_ub.toQ)
    (hy_le1 : y ≤ 1)
    (hBtot : B_tot ≤ P.rho.toQ - 1 - ((2 * (P.r : ℚ) + 1) - 2 * x - P.c_dt.toQ * y))
    (hBeff : B_eff ≤ P.rho.toQ - 1 - ((2 * (P.r : ℚ) + 1) - 2 * x - P.c_d1.toQ * y))
    (hE1 : 0 ≤ E1 ∧ E1 ≤ B_eff)
    (hH0 : 0 ≤ H0 ∧ ((P.r : ℚ) - x) / 2 - P.c_h0.toQ * y ≤ H0 ∧ (3 / 4 : ℚ) * y ≤ H0) :
    ∀ (tr : D2Tree) (x0 x1 y0 y1 : QInt),
      0 < x0.den → 0 < x1.den → 0 < y0.den → 0 < y1.den →
      x0.toQ ≤ x → x ≤ x1.toQ → y0.toQ ≤ y → y ≤ y1.toQ →
      checkD2Tree P x0 x1 y0 y1 tr = true →
      (1 ≤ x + y ∧ 2 * B_tot ≤ (x + y) * (x + y - 1)) ∨
      (1 ≤ x ∧ 2 * E1 ≤ x * (x - 1)) ∨
      (1 ≤ H0 ∨ (H0 < 1 ∧ 1 - H0 ≤ x - (B_eff - E1) / 2 ∧
        (1 - H0) * ((x - (B_eff - E1) / 2) + 2 * E1) ≤ (x - (B_eff - E1) / 2) ^ 2)) := by
  rcases hP_pos with ⟨hrho_p, hlb_p, hub_p, hd1_p, hdt_p, hh0_p⟩
  rcases hP_nonneg with ⟨hd1_nn, hdt_nn, hh0_nn⟩
  intro tr
  induction tr with
  | splitX xm l r ihl ihr =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hxm_p, hl⟩, hr⟩
    by_cases hle : x ≤ xm.toQ
    · exact ihl x0 (x1.min xm) y0 y1 hx0p (QInt.min_pos hx1p hxm_p) hy0p hy1p
        hx0 (by rw [QInt.min_toQ hx1p hxm_p]; exact le_min hx1 hle) hy0 hy1 hl
    · exact ihr (x0.max xm) x1 y0 y1 (QInt.max_pos hx0p hxm_p) hx1p hy0p hy1p
        (by rw [QInt.max_toQ hx0p hxm_p]; exact max_le hx0 (le_of_lt (not_le.mp hle))) hx1 hy0 hy1 hr
  | splitY ym l r ihl ihr =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hym_p, hl⟩, hr⟩
    by_cases hle : y ≤ ym.toQ
    · exact ihl x0 x1 y0 (y1.min ym) hx0p hx1p hy0p (QInt.min_pos hy1p hym_p)
        hx0 hx1 hy0 (by rw [QInt.min_toQ hy1p hym_p]; exact le_min hy1 hle) hl
    · exact ihr x0 x1 (y0.max ym) y1 hx0p hx1p (QInt.max_pos hy0p hym_p) hy1p
        hx0 hx1 (by rw [QInt.max_toQ hy0p hym_p]; exact max_le hy0 (le_of_lt (not_le.mp hle))) hy1 hr
  | infeas =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree] at hchk
    have htx0p : 0 < (QInt.max x0 (QInt.sub P.c_lb (QInt.mul (QInt.ofInt 2) y1))).den :=
      QInt.max_pos hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p))
    have htx1p : 0 < (QInt.min x1 (QInt.sub P.c_ub (QInt.mul (QInt.ofInt 2) y0))).den :=
      QInt.min_pos hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p))
    have hty0p : 0 < (QInt.max y0 (QInt.div2 (QInt.sub P.c_lb
        (QInt.min x1 (QInt.sub P.c_ub (QInt.mul (QInt.ofInt 2) y0)))))).den :=
      QInt.max_pos hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p))
    have hty1p : 0 < (QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub
        (QInt.max x0 (QInt.sub P.c_lb (QInt.mul (QInt.ofInt 2) y1)))))) (QInt.ofInt 1)).den :=
      QInt.min_pos (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1)
    have htx0_le : (QInt.max x0 (QInt.sub P.c_lb (QInt.mul (QInt.ofInt 2) y1))).toQ ≤ x := by
      rw [QInt.max_toQ hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p)),
        QInt.sub_toQ hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy1p, QInt.ofInt_two_toQ]
      exact max_le hx0 (by linarith)
    have htx1_ge : x ≤ (QInt.min x1 (QInt.sub P.c_ub (QInt.mul (QInt.ofInt 2) y0))).toQ := by
      rw [QInt.min_toQ hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p)),
        QInt.sub_toQ hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy0p, QInt.ofInt_two_toQ]
      exact le_min hx1 (by linarith)
    have hty0_le : (QInt.max y0 (QInt.div2 (QInt.sub P.c_lb
        (QInt.min x1 (QInt.sub P.c_ub (QInt.mul (QInt.ofInt 2) y0)))))).toQ ≤ y := by
      rw [QInt.max_toQ hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p)),
        QInt.div2_toQ (QInt.sub_pos hlb_p htx1p), QInt.sub_toQ hlb_p htx1p]
      exact max_le hy0 (by linarith)
    have hty1_ge : y ≤ (QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub
        (QInt.max x0 (QInt.sub P.c_lb (QInt.mul (QInt.ofInt 2) y1)))))) (QInt.ofInt 1)).toQ := by
      rw [QInt.min_toQ (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1),
        QInt.min_toQ hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p)),
        QInt.div2_toQ (QInt.sub_pos hub_p htx0p), QInt.sub_toQ hub_p htx0p, QInt.ofInt_one_toQ]
      exact le_min (le_min hy1 (by linarith)) hy_le1
    simp only [Bool.or_eq_true, QInt.lt_iff htx1p htx0p, QInt.lt_iff hty1p hty0p] at hchk
    exfalso; rcases hchk with h | h <;> linarith
  | s3 =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree, Bool.and_eq_true] at hchk
    let two := QInt.ofInt 2
    let one := QInt.ofInt 1
    let tx0 := QInt.max x0 (QInt.sub P.c_lb (QInt.mul two y1))
    let tx1 := QInt.min x1 (QInt.sub P.c_ub (QInt.mul two y0))
    let ty0 := QInt.max y0 (QInt.div2 (QInt.sub P.c_lb tx1))
    let ty1 := QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub tx0))) one
    have htx0p : 0 < tx0.den := QInt.max_pos hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p))
    have htx1p : 0 < tx1.den := QInt.min_pos hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p))
    have hty0p : 0 < ty0.den := QInt.max_pos hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p))
    have hty1p : 0 < ty1.den := QInt.min_pos (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1)
    have htx0_le : tx0.toQ ≤ x := by
      simp only [tx0, two]
      rw [QInt.max_toQ hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p)),
        QInt.sub_toQ hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy1p, QInt.ofInt_two_toQ]
      exact max_le hx0 (by linarith)
    have htx1_ge : x ≤ tx1.toQ := by
      simp only [tx1, two]
      rw [QInt.min_toQ hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p)),
        QInt.sub_toQ hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy0p, QInt.ofInt_two_toQ]
      exact le_min hx1 (by linarith)
    have hty0_le : ty0.toQ ≤ y := by
      simp only [ty0]
      rw [QInt.max_toQ hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p)),
        QInt.div2_toQ (QInt.sub_pos hlb_p htx1p), QInt.sub_toQ hlb_p htx1p]
      exact max_le hy0 (by linarith)
    have hty1_ge : y ≤ ty1.toQ := by
      simp only [ty1, one]
      rw [QInt.min_toQ (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1),
        QInt.min_toQ hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p)),
        QInt.div2_toQ (QInt.sub_pos hub_p htx0p), QInt.sub_toQ hub_p htx0p, QInt.ofInt_one_toQ]
      exact le_min (le_min hy1 (by linarith)) hy_le1
    let dtot := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_dt ty1)
    let ntot := QInt.add tx0 ty0
    have hdtot_p : 0 < dtot.den :=
      QInt.sub_pos (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hdt_p hty1p)
    have hntot_p : 0 < ntot.den := QInt.add_pos htx0p hty0p
    have hdtot_q : dtot.toQ = (2 * (P.r : ℚ) + 1) - 2 * tx1.toQ - P.c_dt.toQ * ty1.toQ := by
      simp only [dtot, two]
      rw [QInt.sub_toQ (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hdt_p hty1p),
        QInt.sub_toQ (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) htx1p, QInt.mul_toQ hdt_p hty1p,
        QInt.ofInt_toQ, QInt.ofInt_toQ]
      push_cast; ring
    have hntot_q : ntot.toQ = tx0.toQ + ty0.toQ := QInt.add_toQ htx0p hty0p
    have h1 : 1 ≤ ntot.toQ := by
      have := (QInt.le_iff (QInt.ofInt_pos 1) hntot_p).mp hchk.1
      rwa [QInt.ofInt_one_toQ] at this
    have h2 : 2 * (P.rho.toQ - 1 - dtot.toQ) ≤ ntot.toQ * (ntot.toQ - 1) := by
      have hl_p := QInt.mul_pos (QInt.ofInt_pos 2) (QInt.sub_pos (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hdtot_p)
      have hr_p := QInt.mul_pos hntot_p (QInt.sub_pos hntot_p (QInt.ofInt_pos 1))
      have hle := (QInt.le_iff hl_p hr_p).mp hchk.2
      rw [QInt.mul_toQ (QInt.ofInt_pos 2) (QInt.sub_pos (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hdtot_p),
        QInt.sub_toQ (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hdtot_p,
        QInt.sub_toQ hrho_p (QInt.ofInt_pos 1),
        QInt.mul_toQ hntot_p (QInt.sub_pos hntot_p (QInt.ofInt_pos 1)),
        QInt.sub_toQ hntot_p (QInt.ofInt_pos 1), QInt.ofInt_two_toQ, QInt.ofInt_one_toQ] at hle
      exact hle
    left
    refine ⟨by linarith, ?_⟩
    have hdt_mono : dtot.toQ ≤ (2 * (P.r : ℚ) + 1) - 2 * x - P.c_dt.toQ * y := by
      have hmul : P.c_dt.toQ * y ≤ P.c_dt.toQ * ty1.toQ :=
        mul_le_mul_of_nonneg_left hty1_ge hdt_nn
      linarith [hdtot_q, htx1_ge]
    have hnt_mono : ntot.toQ ≤ x + y := by linarith
    have hmul1 : ntot.toQ * (ntot.toQ - 1) ≤ (x + y) * (x + y - 1) :=
      mul_le_mul hnt_mono (by linarith) (by linarith) (by linarith)
    linarith
  | s1 =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree, Bool.and_eq_true] at hchk
    let two := QInt.ofInt 2
    let one := QInt.ofInt 1
    let tx0 := QInt.max x0 (QInt.sub P.c_lb (QInt.mul two y1))
    let tx1 := QInt.min x1 (QInt.sub P.c_ub (QInt.mul two y0))
    let ty1 := QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub tx0))) one
    have htx0p : 0 < tx0.den := QInt.max_pos hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p))
    have htx1p : 0 < tx1.den := QInt.min_pos hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p))
    have hty1p : 0 < ty1.den := QInt.min_pos (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1)
    have htx0_le : tx0.toQ ≤ x := by
      simp only [tx0, two]
      rw [QInt.max_toQ hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p)),
        QInt.sub_toQ hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy1p, QInt.ofInt_two_toQ]
      exact max_le hx0 (by linarith)
    have htx1_ge : x ≤ tx1.toQ := by
      simp only [tx1, two]
      rw [QInt.min_toQ hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p)),
        QInt.sub_toQ hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy0p, QInt.ofInt_two_toQ]
      exact le_min hx1 (by linarith)
    have hty1_ge : y ≤ ty1.toQ := by
      simp only [ty1, one]
      rw [QInt.min_toQ (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1),
        QInt.min_toQ hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p)),
        QInt.div2_toQ (QInt.sub_pos hub_p htx0p), QInt.sub_toQ hub_p htx0p, QInt.ofInt_one_toQ]
      exact le_min (le_min hy1 (by linarith)) hy_le1
    have htx0_ge1 : 1 ≤ tx0.toQ := by
      have := (QInt.le_iff (QInt.ofInt_pos 1) htx0p).mp hchk.1
      rwa [QInt.ofInt_one_toQ] at this
    let d1x := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_d1 ty1)
    let beff := QInt.sub (QInt.sub P.rho one) d1x
    have hd1x_p : 0 < d1x.den :=
      QInt.sub_pos (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hd1_p hty1p)
    have hbeff_p : 0 < beff.den := QInt.sub_pos (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hd1x_p
    have hbeff_q : beff.toQ = P.rho.toQ - 1 - ((2 * (P.r : ℚ) + 1) - 2 * tx1.toQ - P.c_d1.toQ * ty1.toQ) := by
      simp only [beff, d1x, two, one]
      rw [QInt.sub_toQ (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hd1x_p,
        QInt.sub_toQ hrho_p (QInt.ofInt_pos 1),
        QInt.sub_toQ (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hd1_p hty1p),
        QInt.sub_toQ (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) htx1p, QInt.mul_toQ hd1_p hty1p,
        QInt.ofInt_toQ, QInt.ofInt_toQ, QInt.ofInt_toQ]
      push_cast; ring
    have hchk2 := hchk.2
    simp only [hchk.1, ↓reduceIte] at hchk2
    have helo_p : 0 < (QInt.div2 (QInt.mul tx0 (QInt.sub tx0 one))).den :=
      QInt.div2_pos (QInt.mul_pos htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1)))
    have hle := (QInt.le_iff hbeff_p helo_p).mp hchk2
    rw [QInt.div2_toQ (QInt.mul_pos htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1))),
      QInt.mul_toQ htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1)),
      QInt.sub_toQ htx0p (QInt.ofInt_pos 1), QInt.ofInt_one_toQ] at hle
    right; left
    refine ⟨by linarith, ?_⟩
    have hBeff_le : B_eff ≤ beff.toQ := by
      have hmul : P.c_d1.toQ * y ≤ P.c_d1.toQ * ty1.toQ :=
        mul_le_mul_of_nonneg_left hty1_ge hd1_nn
      linarith [hbeff_q, htx1_ge, hBeff]
    have hmul2 : tx0.toQ * (tx0.toQ - 1) ≤ x * (x - 1) :=
      mul_le_mul htx0_le (by linarith) (by linarith) (by linarith)
    linarith
  | s2f2 h0Mode qMode =>
    intro x0 x1 y0 y1 hx0p hx1p hy0p hy1p hx0 hx1 hy0 hy1 hchk
    simp only [checkD2Tree] at hchk
    let two := QInt.ofInt 2
    let one := QInt.ofInt 1
    let zero := QInt.ofInt 0
    let tx0 := QInt.max x0 (QInt.sub P.c_lb (QInt.mul two y1))
    let tx1 := QInt.min x1 (QInt.sub P.c_ub (QInt.mul two y0))
    let ty0 := QInt.max y0 (QInt.div2 (QInt.sub P.c_lb tx1))
    let ty1 := QInt.min (QInt.min y1 (QInt.div2 (QInt.sub P.c_ub tx0))) one
    have htx0p : 0 < tx0.den := QInt.max_pos hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p))
    have htx1p : 0 < tx1.den := QInt.min_pos hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p))
    have hty0p : 0 < ty0.den := QInt.max_pos hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p))
    have hty1p : 0 < ty1.den := QInt.min_pos (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1)
    have htx0_le : tx0.toQ ≤ x := by
      simp only [tx0, two]
      rw [QInt.max_toQ hx0p (QInt.sub_pos hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p)),
        QInt.sub_toQ hlb_p (QInt.mul_pos (QInt.ofInt_pos 2) hy1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy1p, QInt.ofInt_two_toQ]
      exact max_le hx0 (by linarith)
    have htx1_ge : x ≤ tx1.toQ := by
      simp only [tx1, two]
      rw [QInt.min_toQ hx1p (QInt.sub_pos hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p)),
        QInt.sub_toQ hub_p (QInt.mul_pos (QInt.ofInt_pos 2) hy0p),
        QInt.mul_toQ (QInt.ofInt_pos 2) hy0p, QInt.ofInt_two_toQ]
      exact le_min hx1 (by linarith)
    have hty0_le : ty0.toQ ≤ y := by
      simp only [ty0]
      rw [QInt.max_toQ hy0p (QInt.div2_pos (QInt.sub_pos hlb_p htx1p)),
        QInt.div2_toQ (QInt.sub_pos hlb_p htx1p), QInt.sub_toQ hlb_p htx1p]
      exact max_le hy0 (by linarith)
    have hty1_ge : y ≤ ty1.toQ := by
      simp only [ty1, one]
      rw [QInt.min_toQ (QInt.min_pos hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p))) (QInt.ofInt_pos 1),
        QInt.min_toQ hy1p (QInt.div2_pos (QInt.sub_pos hub_p htx0p)),
        QInt.div2_toQ (QInt.sub_pos hub_p htx0p), QInt.sub_toQ hub_p htx0p, QInt.ofInt_one_toQ]
      exact le_min (le_min hy1 (by linarith)) hy_le1
    let d1x := QInt.sub (QInt.sub (QInt.ofInt (2 * P.r + 1)) (QInt.mul two tx1)) (QInt.mul P.c_d1 ty1)
    let beff := QInt.sub (QInt.sub P.rho one) d1x
    let elo := if QInt.le one tx0 then QInt.div2 (QInt.mul tx0 (QInt.sub tx0 one)) else zero
    let h0 :=
      if h0Mode == 0 then zero
      else if h0Mode == 1 then QInt.sub (QInt.div2 (QInt.sub (QInt.ofInt P.r) tx1)) (QInt.mul P.c_h0 ty1)
      else QInt.mul ⟨3, 4⟩ ty0
    let g := QInt.sub one h0
    have hd1x_p : 0 < d1x.den :=
      QInt.sub_pos (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hd1_p hty1p)
    have hbeff_p : 0 < beff.den := QInt.sub_pos (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hd1x_p
    have helo_p : 0 < elo.den := by
      dsimp only [elo]; split_ifs
      · exact QInt.div2_pos (QInt.mul_pos htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1)))
      · exact QInt.ofInt_pos 0
    have hh0_q_p : 0 < h0.den := by
      dsimp only [h0]; split_ifs
      · exact QInt.ofInt_pos 0
      · exact QInt.sub_pos (QInt.div2_pos (QInt.sub_pos (QInt.ofInt_pos _) htx1p)) (QInt.mul_pos hh0_p hty1p)
      · exact QInt.mul_pos (by decide) hty0p
    have hg_p : 0 < g.den := QInt.sub_pos (QInt.ofInt_pos 1) hh0_q_p
    have hbeff_q : beff.toQ = P.rho.toQ - 1 - ((2 * (P.r : ℚ) + 1) - 2 * tx1.toQ - P.c_d1.toQ * ty1.toQ) := by
      simp only [beff, d1x, two, one]
      rw [QInt.sub_toQ (QInt.sub_pos hrho_p (QInt.ofInt_pos 1)) hd1x_p,
        QInt.sub_toQ hrho_p (QInt.ofInt_pos 1),
        QInt.sub_toQ (QInt.sub_pos (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p)) (QInt.mul_pos hd1_p hty1p),
        QInt.sub_toQ (QInt.ofInt_pos _) (QInt.mul_pos (QInt.ofInt_pos 2) htx1p),
        QInt.mul_toQ (QInt.ofInt_pos 2) htx1p, QInt.mul_toQ hd1_p hty1p,
        QInt.ofInt_toQ, QInt.ofInt_toQ, QInt.ofInt_toQ]
      push_cast; ring
    have hBeff_le : B_eff ≤ beff.toQ := by
      have hmul : P.c_d1.toQ * y ≤ P.c_d1.toQ * ty1.toQ :=
        mul_le_mul_of_nonneg_left hty1_ge hd1_nn
      linarith [hbeff_q, htx1_ge, hBeff]
    have hh0_le : h0.toQ ≤ H0 := by
      dsimp only [h0]
      split_ifs
      · rw [QInt.ofInt_zero_toQ]; exact hH0.1
      · rw [QInt.sub_toQ (QInt.div2_pos (QInt.sub_pos (QInt.ofInt_pos _) htx1p)) (QInt.mul_pos hh0_p hty1p),
          QInt.div2_toQ (QInt.sub_pos (QInt.ofInt_pos _) htx1p),
          QInt.sub_toQ (QInt.ofInt_pos _) htx1p, QInt.mul_toQ hh0_p hty1p, QInt.ofInt_toQ]
        have hmul : P.c_h0.toQ * y ≤ P.c_h0.toQ * ty1.toQ :=
          mul_le_mul_of_nonneg_left hty1_ge hh0_nn
        have h1 := hH0.2.1
        push_cast; linarith
      · rw [QInt.mul_toQ (by decide) hty0p]
        change (3 : ℚ) / 4 * ty0.toQ ≤ H0
        linarith [hty0_le, hH0.2.2]
    have hg_q : g.toQ = 1 - h0.toQ := by
      rw [QInt.sub_toQ (QInt.ofInt_pos 1) hh0_q_p, QInt.ofInt_one_toQ]
    -- If Strategy I already wins (1 ≤ x ∧ 2 * E1 ≤ x * (x - 1)), return it immediately!
    by_cases hS1 : 1 ≤ x ∧ 2 * E1 ≤ x * (x - 1)
    · exact Or.inr (Or.inl hS1)
    -- Otherwise E1 ≥ elo.toQ!
    have hE1_ge_elo : elo.toQ ≤ E1 := by
      dsimp only [elo]
      split_ifs with h1
      · have htx0_ge1 : 1 ≤ tx0.toQ := by
          have := (QInt.le_iff (QInt.ofInt_pos 1) htx0p).mp h1; rwa [QInt.ofInt_one_toQ] at this
        have hx_ge1 : 1 ≤ x := by linarith
        have hE1_gt : x * (x - 1) < 2 * E1 := not_le.mp fun hle ↦ hS1 ⟨hx_ge1, hle⟩
        rw [QInt.div2_toQ (QInt.mul_pos htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1))),
          QInt.mul_toQ htx0p (QInt.sub_pos htx0p (QInt.ofInt_pos 1)),
          QInt.sub_toQ htx0p (QInt.ofInt_pos 1), QInt.ofInt_one_toQ]
        have hmul : tx0.toQ * (tx0.toQ - 1) ≤ x * (x - 1) :=
          mul_le_mul htx0_le (by linarith) (by linarith) (by linarith)
        linarith
      · dsimp only [zero]; rw [QInt.ofInt_zero_toQ]; exact hE1.1
    right; right
    by_cases hH0_ge1 : 1 ≤ H0
    · exact Or.inl hH0_ge1
    right
    have hg0_pos : 0 < 1 - H0 := by linarith
    by_cases hq3 : (qMode == 3) = true
    · simp only [hq3, ↓reduceIte] at hchk
      have hg_le0 : g.toQ ≤ 0 := by
        have := (QInt.le_iff hg_p (QInt.ofInt_pos 0)).mp hchk
        rwa [QInt.ofInt_zero_toQ] at this
      linarith
    · simp only [hq3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hg_nn_b, hw0_b⟩, hqok_b⟩
      let a0 := QInt.sub tx0 (QInt.div2 beff)
      let p := QInt.sub (QInt.mul (QInt.ofInt 4) a0) (QInt.mul (QInt.ofInt 10) g)
      let q := QInt.sub (QInt.mul (QInt.ofInt 4) (QInt.mul a0 a0)) (QInt.mul (QInt.ofInt 4) (QInt.mul g a0))
      have ha0_p : 0 < a0.den := QInt.sub_pos htx0p (QInt.div2_pos hbeff_p)
      have hp_p : 0 < p.den := QInt.sub_pos (QInt.mul_pos (QInt.ofInt_pos 4) ha0_p) (QInt.mul_pos (QInt.ofInt_pos 10) hg_p)
      have hq_p : 0 < q.den := QInt.sub_pos (QInt.mul_pos (QInt.ofInt_pos 4) (QInt.mul_pos ha0_p ha0_p))
        (QInt.mul_pos (QInt.ofInt_pos 4) (QInt.mul_pos hg_p ha0_p))
      have ha0_q : a0.toQ = tx0.toQ - beff.toQ / 2 := by
        rw [QInt.sub_toQ htx0p (QInt.div2_pos hbeff_p), QInt.div2_toQ hbeff_p]
      have hp_q : p.toQ = 4 * a0.toQ - 10 * g.toQ := by
        rw [QInt.sub_toQ (QInt.mul_pos (QInt.ofInt_pos 4) ha0_p) (QInt.mul_pos (QInt.ofInt_pos 10) hg_p),
          QInt.mul_toQ (QInt.ofInt_pos 4) ha0_p, QInt.mul_toQ (QInt.ofInt_pos 10) hg_p,
          QInt.ofInt_toQ, QInt.ofInt_toQ]; norm_num
      have hq_q : q.toQ = 4 * a0.toQ ^ 2 - 4 * g.toQ * a0.toQ := by
        rw [QInt.sub_toQ (QInt.mul_pos (QInt.ofInt_pos 4) (QInt.mul_pos ha0_p ha0_p))
            (QInt.mul_pos (QInt.ofInt_pos 4) (QInt.mul_pos hg_p ha0_p)),
          QInt.mul_toQ (QInt.ofInt_pos 4) (QInt.mul_pos ha0_p ha0_p), QInt.mul_toQ ha0_p ha0_p,
          QInt.mul_toQ (QInt.ofInt_pos 4) (QInt.mul_pos hg_p ha0_p), QInt.mul_toQ hg_p ha0_p,
          QInt.ofInt_toQ]; norm_num; ring
      have hg_nn : 0 ≤ g.toQ := by
        have := (QInt.le_iff (QInt.ofInt_pos 0) hg_p).mp hg_nn_b; rwa [QInt.ofInt_zero_toQ] at this
      have hw0 : g.toQ ≤ a0.toQ + elo.toQ / 2 := by
        have := (QInt.le_iff hg_p (QInt.add_pos ha0_p (QInt.div2_pos helo_p))).mp hw0_b
        rwa [QInt.add_toQ ha0_p (QInt.div2_pos helo_p), QInt.div2_toQ helo_p] at this
      -- Prove quadratic E1^2 + p * E1 + q ≥ 0 across all 3 qMode branches!
      have hquad : 0 ≤ E1 ^ 2 + p.toQ * E1 + q.toQ := by
        by_cases hq0 : (qMode == 0) = true
        · simp only [hq0, ↓reduceIte] at hqok_b
          have hdisc : p.toQ ^ 2 ≤ 4 * q.toQ := by
            have := (QInt.le_iff (QInt.mul_pos hp_p hp_p) (QInt.mul_pos (QInt.ofInt_pos 4) hq_p)).mp hqok_b
            rw [QInt.mul_toQ hp_p hp_p, QInt.mul_toQ (QInt.ofInt_pos 4) hq_p, QInt.ofInt_toQ] at this
            push_cast at this
            have hsq : p.toQ ^ 2 = p.toQ * p.toQ := sq p.toQ
            linarith
          have hnn := sq_nonneg (2 * E1 + p.toQ)
          linarith
        · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hqok_b
          by_cases hq1 : (qMode == 1) = true
          · simp only [hq1, ↓reduceIte, Bool.and_eq_true] at hqok_b
            have hslope : 0 ≤ 2 * elo.toQ + p.toQ := by
              have := (QInt.le_iff (QInt.ofInt_pos 0) (QInt.add_pos (QInt.mul_pos (QInt.ofInt_pos 2) helo_p) hp_p)).mp hqok_b.1
              rw [QInt.ofInt_toQ, QInt.add_toQ (QInt.mul_pos (QInt.ofInt_pos 2) helo_p) hp_p,
                QInt.mul_toQ (QInt.ofInt_pos 2) helo_p, QInt.ofInt_toQ] at this
              norm_num at this; exact this
            have hval : 0 ≤ elo.toQ ^ 2 + p.toQ * elo.toQ + q.toQ := by
              have := (QInt.le_iff (QInt.ofInt_pos 0) (QInt.add_pos (QInt.mul_pos helo_p (QInt.add_pos helo_p hp_p)) hq_p)).mp hqok_b.2
              rw [QInt.ofInt_toQ, QInt.add_toQ (QInt.mul_pos helo_p (QInt.add_pos helo_p hp_p)) hq_p,
                QInt.mul_toQ helo_p (QInt.add_pos helo_p hp_p), QInt.add_toQ helo_p hp_p] at this
              push_cast at this
              have hring : elo.toQ ^ 2 + p.toQ * elo.toQ + q.toQ = elo.toQ * (elo.toQ + p.toQ) + q.toQ := by ring
              linarith
            have hprod : 0 ≤ (E1 - elo.toQ) * (2 * elo.toQ + p.toQ) :=
              mul_nonneg (by linarith) hslope
            have hsq := sq_nonneg (E1 - elo.toQ)
            linarith
          · simp only [hq1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hqok_b
            have hslope : 2 * beff.toQ + p.toQ ≤ 0 := by
              have := (QInt.le_iff (QInt.add_pos (QInt.mul_pos (QInt.ofInt_pos 2) hbeff_p) hp_p) (QInt.ofInt_pos 0)).mp hqok_b.1
              rw [QInt.ofInt_toQ, QInt.add_toQ (QInt.mul_pos (QInt.ofInt_pos 2) hbeff_p) hp_p,
                QInt.mul_toQ (QInt.ofInt_pos 2) hbeff_p, QInt.ofInt_toQ] at this
              norm_num at this; exact this
            have hval : 0 ≤ beff.toQ ^ 2 + p.toQ * beff.toQ + q.toQ := by
              have := (QInt.le_iff (QInt.ofInt_pos 0) (QInt.add_pos (QInt.mul_pos hbeff_p (QInt.add_pos hbeff_p hp_p)) hq_p)).mp hqok_b.2
              rw [QInt.ofInt_toQ, QInt.add_toQ (QInt.mul_pos hbeff_p (QInt.add_pos hbeff_p hp_p)) hq_p,
                QInt.mul_toQ hbeff_p (QInt.add_pos hbeff_p hp_p), QInt.add_toQ hbeff_p hp_p] at this
              push_cast at this
              have hring : beff.toQ ^ 2 + p.toQ * beff.toQ + q.toQ = beff.toQ * (beff.toQ + p.toQ) + q.toQ := by ring
              linarith
            have hE1_le_beff : E1 ≤ beff.toQ := hE1.2.trans hBeff_le
            have hprod : 0 ≤ (beff.toQ - E1) * (-(2 * beff.toQ + p.toQ)) :=
              mul_nonneg (by linarith) (by linarith)
            have hsq := sq_nonneg (beff.toQ - E1)
            linarith
      -- Lift from (W_lo, g) to (W_actual, 1 - H0) using W_lo ≥ g ≥ 1 - H0 > 0!
      let W_lo : ℚ := a0.toQ + E1 / 2
      let W_act : ℚ := x - (B_eff - E1) / 2
      have hW_lo_ge_g : g.toQ ≤ W_lo := by dsimp only [W_lo]; linarith
      have hW_act_ge_lo : W_lo ≤ W_act := by dsimp only [W_lo, W_act]; rw [ha0_q]; linarith
      have hquad_W : g.toQ * (W_lo + 2 * E1) ≤ W_lo ^ 2 := by
        dsimp only [W_lo]
        rw [hp_q, hq_q] at hquad
        linarith
      have hg_ge : 1 - H0 ≤ g.toQ := by linarith
      refine ⟨by linarith, by linarith, ?_⟩
      change (1 - H0) * (W_act + 2 * E1) ≤ W_act ^ 2
      have ht1 : 0 ≤ (W_act - W_lo) * (W_act + W_lo - (1 - H0)) :=
        mul_nonneg (by linarith) (by linarith)
      have ht2 : 0 ≤ (g.toQ - (1 - H0)) * (W_lo + 2 * E1) :=
        mul_nonneg (by linarith) (by linarith [hE1.1])
      linarith

private def params6_18 : D2Params := ⟨6, ⟨31824, 2039⟩, ⟨6, 1⟩, ⟨7, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩⟩
private def params7_21 : D2Params := ⟨7, ⟨203490, 10676⟩, ⟨6, 1⟩, ⟨8, 1⟩, ⟨7, 3⟩, ⟨8, 3⟩, ⟨1, 6⟩⟩
private def params8_27 : D2Params := ⟨8, ⟨27, 1⟩, ⟨8, 1⟩, ⟨9, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨0, 1⟩⟩

private def d2tree6_18 : D2Tree := (D2Tree.splitX (QInt.mk (11) 2) (D2Tree.splitX (QInt.mk (19) 4) (D2Tree.splitX (QInt.mk (35) 8) (D2Tree.splitX (QInt.mk (67) 16) (D2Tree.splitX (QInt.mk (131) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (137) 32) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (277) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (137) 32) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (271) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (277) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (277) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.splitX (QInt.mk (73) 16) (D2Tree.splitX (QInt.mk (143) 32) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitY (QInt.mk (23) 32) (D2Tree.splitX (QInt.mk (149) 32) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (43) 64) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (149) 32) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (95) 128) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (205) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1213) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))))))) (D2Tree.splitX (QInt.mk (73) 16) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (143) 32) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (283) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (283) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (575) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))) (D2Tree.splitX (QInt.mk (143) 32) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (283) 64) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (569) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (569) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (283) 64) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.splitX (QInt.mk (563) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (563) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.splitX (QInt.mk (569) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (569) 128) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (253) 256) (D2Tree.splitX (QInt.mk (1141) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1141) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))))) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (575) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (575) 128) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1153) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (485) 512) (D2Tree.splitX (QInt.mk (2333) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2333) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))))) (D2Tree.splitX (QInt.mk (289) 64) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.splitX (QInt.mk (575) 128) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1147) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.splitX (QInt.mk (1153) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1153) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (575) 128) (D2Tree.splitY (QInt.mk (253) 256) (D2Tree.splitX (QInt.mk (1147) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1147) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (509) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2297) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (253) 256) (D2Tree.splitX (QInt.mk (1153) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (503) 512) (D2Tree.splitX (QInt.mk (2309) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2309) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (1153) 256) (D2Tree.splitY (QInt.mk (509) 512) (D2Tree.splitX (QInt.mk (2303) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2303) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (509) 512) (D2Tree.splitX (QInt.mk (2309) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2309) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))))))) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (491) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2321) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.splitY (QInt.mk (497) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2315) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (497) 512) (D2Tree.splitX (QInt.mk (2321) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2321) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.splitY (QInt.mk (491) 512) (D2Tree.splitX (QInt.mk (2327) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2327) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (491) 512) (D2Tree.splitX (QInt.mk (2333) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2333) 512) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (985) 1024) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))))) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.splitY (QInt.mk (497) 512) (D2Tree.splitX (QInt.mk (2327) 512) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (991) 1024) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (2327) 512) (D2Tree.splitY (QInt.mk (997) 1024) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (497) 512) (D2Tree.splitX (QInt.mk (2333) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))))) (D2Tree.splitX (QInt.mk (581) 128) (D2Tree.splitY (QInt.mk (253) 256) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.splitY (QInt.mk (503) 512) (D2Tree.splitX (QInt.mk (2315) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2315) 512) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (1009) 1024) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (503) 512) (D2Tree.splitX (QInt.mk (2321) 512) (D2Tree.splitY (QInt.mk (1003) 1024) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (1159) 256) (D2Tree.splitY (QInt.mk (509) 512) (D2Tree.splitX (QInt.mk (2315) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (253) 256) (D2Tree.splitX (QInt.mk (1165) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)))))))) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (149) 32) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.splitY (QInt.mk (223) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (223) 256) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (461) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2369) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (455) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2381) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.splitY (QInt.mk (461) 512) (D2Tree.splitX (QInt.mk (2375) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2375) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (461) 512) (D2Tree.splitX (QInt.mk (2381) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2381) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))))))))) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (211) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.splitY (QInt.mk (217) 256) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (217) 256) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.splitY (QInt.mk (211) 256) (D2Tree.splitX (QInt.mk (1207) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1207) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (211) 256) (D2Tree.splitX (QInt.mk (1213) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1213) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.splitY (QInt.mk (217) 256) (D2Tree.splitX (QInt.mk (1207) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1207) 256) (D2Tree.splitY (QInt.mk (437) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2411) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (437) 512) (D2Tree.splitX (QInt.mk (2417) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (217) 256) (D2Tree.splitX (QInt.mk (1213) 256) (D2Tree.splitY (QInt.mk (431) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.splitX (QInt.mk (1213) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)))))) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.splitY (QInt.mk (223) 256) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (449) 512) (D2Tree.splitX (QInt.mk (2393) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2393) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (223) 256) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.splitY (QInt.mk (443) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2399) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (443) 512) (D2Tree.splitX (QInt.mk (2405) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2405) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.splitY (QInt.mk (449) 512) (D2Tree.splitX (QInt.mk (2399) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)))) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.splitY (QInt.mk (455) 512) (D2Tree.splitX (QInt.mk (2387) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2387) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (455) 512) (D2Tree.splitX (QInt.mk (2393) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (1195) 256) (D2Tree.splitY (QInt.mk (461) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (229) 256) (D2Tree.splitX (QInt.mk (1201) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.splitY (QInt.mk (223) 256) (D2Tree.splitX (QInt.mk (1207) 256) (D2Tree.splitY (QInt.mk (443) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.splitX (QInt.mk (605) 128) (D2Tree.s2f2 2 1) D2Tree.s3))))) (D2Tree.splitX (QInt.mk (149) 32) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (467) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2357) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.splitY (QInt.mk (473) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2351) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (473) 512) (D2Tree.splitX (QInt.mk (2357) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2357) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.splitY (QInt.mk (479) 512) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (2339) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (479) 512) (D2Tree.splitX (QInt.mk (2345) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2345) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.splitY (QInt.mk (485) 512) (D2Tree.splitX (QInt.mk (2339) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2339) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (485) 512) (D2Tree.splitX (QInt.mk (2345) 512) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (967) 1024) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (2345) 512) (D2Tree.splitY (QInt.mk (973) 1024) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))))) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.splitY (QInt.mk (479) 512) (D2Tree.splitX (QInt.mk (2351) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2351) 512) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (961) 1024) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (479) 512) (D2Tree.splitX (QInt.mk (2357) 512) (D2Tree.splitY (QInt.mk (955) 1024) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (1177) 256) (D2Tree.splitY (QInt.mk (485) 512) (D2Tree.splitX (QInt.mk (2351) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))))) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.splitY (QInt.mk (467) 512) (D2Tree.splitX (QInt.mk (2363) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2363) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (467) 512) (D2Tree.splitX (QInt.mk (2369) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2369) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.splitY (QInt.mk (473) 512) (D2Tree.splitX (QInt.mk (2363) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (2363) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (473) 512) (D2Tree.splitX (QInt.mk (2369) 512) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.splitY (QInt.mk (467) 512) (D2Tree.splitX (QInt.mk (2375) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.splitX (QInt.mk (1189) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitX (QInt.mk (593) 128) (D2Tree.splitY (QInt.mk (241) 256) (D2Tree.splitX (QInt.mk (1183) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)))) (D2Tree.splitX (QInt.mk (295) 64) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.splitY (QInt.mk (491) 512) (D2Tree.splitX (QInt.mk (2339) 512) (D2Tree.splitY (QInt.mk (979) 1024) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.splitX (QInt.mk (1171) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (247) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (587) 128) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (125) 128) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)))) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (301) 64) (D2Tree.splitY (QInt.mk (119) 128) (D2Tree.splitX (QInt.mk (599) 128) (D2Tree.splitY (QInt.mk (235) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))))))) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.splitX (QInt.mk (41) 8) (D2Tree.splitX (QInt.mk (79) 16) (D2Tree.splitX (QInt.mk (155) 32) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (37) 64) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitY (QInt.mk (17) 32) (D2Tree.splitX (QInt.mk (161) 32) (D2Tree.splitX (QInt.mk (319) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (31) 64) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (325) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (161) 32) (D2Tree.splitY (QInt.mk (37) 64) (D2Tree.splitX (QInt.mk (319) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (319) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (37) 64) (D2Tree.splitX (QInt.mk (325) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (325) 64) (D2Tree.s2f2 1 1) D2Tree.s3))))) (D2Tree.splitY (QInt.mk (7) 16) (D2Tree.splitX (QInt.mk (85) 16) (D2Tree.splitX (QInt.mk (167) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (11) 32) (D2Tree.splitX (QInt.mk (173) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (173) 32) (D2Tree.s2f2 1 1) D2Tree.s3))) (D2Tree.splitX (QInt.mk (85) 16) (D2Tree.splitY (QInt.mk (17) 32) (D2Tree.splitX (QInt.mk (167) 32) (D2Tree.splitY (QInt.mk (31) 64) (D2Tree.splitX (QInt.mk (331) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (331) 64) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (31) 64) (D2Tree.splitX (QInt.mk (337) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (167) 32) (D2Tree.splitY (QInt.mk (37) 64) (D2Tree.splitX (QInt.mk (331) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)) (D2Tree.splitY (QInt.mk (17) 32) (D2Tree.splitX (QInt.mk (173) 32) D2Tree.s3 D2Tree.s3) D2Tree.s3)))) (D2Tree.splitX (QInt.mk (41) 8) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.splitX (QInt.mk (79) 16) (D2Tree.splitY (QInt.mk (23) 32) (D2Tree.splitX (QInt.mk (155) 32) (D2Tree.splitY (QInt.mk (43) 64) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (89) 128) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (617) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (43) 64) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.splitY (QInt.mk (89) 128) (D2Tree.splitX (QInt.mk (623) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (623) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (89) 128) (D2Tree.splitX (QInt.mk (629) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (629) 128) (D2Tree.s2f2 1 1) D2Tree.s3))))) (D2Tree.splitX (QInt.mk (155) 32) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.splitY (QInt.mk (95) 128) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (95) 128) (D2Tree.splitX (QInt.mk (617) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (617) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.splitY (QInt.mk (205) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1219) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (205) 256) (D2Tree.splitX (QInt.mk (1225) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1225) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.splitX (QInt.mk (617) 128) (D2Tree.splitY (QInt.mk (199) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1231) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (199) 256) (D2Tree.splitX (QInt.mk (1237) 256) (D2Tree.s2f2 1 1) D2Tree.s3) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (617) 128) (D2Tree.splitY (QInt.mk (205) 256) (D2Tree.splitX (QInt.mk (1231) 256) (D2Tree.s2f2 1 1) D2Tree.s3) (D2Tree.s2f2 2 1)) D2Tree.s3)))) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.splitY (QInt.mk (95) 128) (D2Tree.splitX (QInt.mk (623) 128) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (623) 128) (D2Tree.splitY (QInt.mk (193) 256) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (1243) 256) D2Tree.s3 D2Tree.s3)) D2Tree.s3)) (D2Tree.splitY (QInt.mk (95) 128) (D2Tree.splitX (QInt.mk (629) 128) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (313) 64) (D2Tree.splitY (QInt.mk (101) 128) (D2Tree.splitX (QInt.mk (623) 128) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)))) (D2Tree.splitY (QInt.mk (23) 32) (D2Tree.splitX (QInt.mk (161) 32) (D2Tree.splitY (QInt.mk (43) 64) (D2Tree.splitX (QInt.mk (319) 64) (D2Tree.splitY (QInt.mk (83) 128) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (635) 128) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (83) 128) (D2Tree.splitX (QInt.mk (641) 128) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (319) 64) (D2Tree.splitY (QInt.mk (89) 128) (D2Tree.splitX (QInt.mk (635) 128) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)) (D2Tree.splitY (QInt.mk (43) 64) (D2Tree.splitX (QInt.mk (325) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (161) 32) (D2Tree.splitY (QInt.mk (49) 64) (D2Tree.splitX (QInt.mk (319) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3))) (D2Tree.splitX (QInt.mk (79) 16) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (155) 32) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.splitY (QInt.mk (211) 256) (D2Tree.splitX (QInt.mk (1219) 256) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (1219) 256) (D2Tree.splitY (QInt.mk (425) 512) (D2Tree.s2f2 1 1) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))) (D2Tree.splitY (QInt.mk (211) 256) (D2Tree.splitX (QInt.mk (1225) 256) (D2Tree.s2f2 2 1) D2Tree.s3) (D2Tree.s2f2 2 1))) (D2Tree.splitX (QInt.mk (611) 128) (D2Tree.splitY (QInt.mk (217) 256) (D2Tree.s2f2 2 1) (D2Tree.s2f2 2 1)) D2Tree.s3)) (D2Tree.splitY (QInt.mk (107) 128) (D2Tree.splitX (QInt.mk (617) 128) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (307) 64) (D2Tree.splitY (QInt.mk (113) 128) (D2Tree.s2f2 2 1) D2Tree.s3) D2Tree.s3)) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.splitX (QInt.mk (313) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (155) 32) (D2Tree.s2f2 2 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.s2f2 2 1) D2Tree.s3))) (D2Tree.splitY (QInt.mk (25) 32) (D2Tree.splitX (QInt.mk (85) 16) (D2Tree.splitY (QInt.mk (45) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)))) (D2Tree.splitX (QInt.mk (25) 4) (D2Tree.splitY (QInt.mk (3) 8) (D2Tree.splitX (QInt.mk (47) 8) (D2Tree.splitY (QInt.mk (7) 32) (D2Tree.splitX (QInt.mk (183) 32) (D2Tree.s2f2 1 1) D2Tree.s3) (D2Tree.splitX (QInt.mk (91) 16) (D2Tree.splitY (QInt.mk (19) 64) (D2Tree.splitX (QInt.mk (179) 32) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)) (D2Tree.splitY (QInt.mk (3) 16) (D2Tree.splitX (QInt.mk (97) 16) D2Tree.s3 D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (47) 8) (D2Tree.splitY (QInt.mk (9) 16) (D2Tree.splitX (QInt.mk (91) 16) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)) D2Tree.s3))
private def d2tree7_21 : D2Tree := (D2Tree.splitX (QInt.mk (6) 1) (D2Tree.splitX (QInt.mk (5) 1) (D2Tree.splitX (QInt.mk (9) 2) (D2Tree.s2f2 1 3) (D2Tree.splitY (QInt.mk (3) 4) (D2Tree.splitX (QInt.mk (19) 4) (D2Tree.s2f2 1 3) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (19) 4) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (7) 8) (D2Tree.splitX (QInt.mk (39) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (39) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))))) (D2Tree.splitY (QInt.mk (1) 2) (D2Tree.splitX (QInt.mk (11) 2) (D2Tree.splitX (QInt.mk (21) 4) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (1) 4) (D2Tree.splitX (QInt.mk (23) 4) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (23) 4) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (11) 2) (D2Tree.splitY (QInt.mk (3) 4) (D2Tree.splitX (QInt.mk (21) 4) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (41) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (43) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (21) 4) (D2Tree.splitY (QInt.mk (7) 8) (D2Tree.splitX (QInt.mk (41) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (41) 8) (D2Tree.splitY (QInt.mk (15) 16) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (81) 16) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (15) 16) (D2Tree.splitX (QInt.mk (83) 16) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (83) 16) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))))) (D2Tree.splitY (QInt.mk (7) 8) (D2Tree.splitX (QInt.mk (43) 8) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (87) 16) (D2Tree.s2f2 1 1) D2Tree.s3))) (D2Tree.splitX (QInt.mk (43) 8) (D2Tree.splitY (QInt.mk (15) 16) (D2Tree.splitX (QInt.mk (85) 16) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.s2f2 2 1)) (D2Tree.s2f2 2 1))))) (D2Tree.splitY (QInt.mk (3) 4) (D2Tree.splitX (QInt.mk (23) 4) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.splitX (QInt.mk (45) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (45) 8) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1))) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.splitX (QInt.mk (47) 8) (D2Tree.s2f2 1 1) D2Tree.s3) D2Tree.s3)) (D2Tree.splitX (QInt.mk (23) 4) (D2Tree.splitY (QInt.mk (7) 8) (D2Tree.splitX (QInt.mk (45) 8) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.s2f2 2 1) D2Tree.s3) D2Tree.s3) (D2Tree.s2f2 2 1)) D2Tree.s3))))) (D2Tree.splitX (QInt.mk (7) 1) (D2Tree.splitY (QInt.mk (1) 2) (D2Tree.splitX (QInt.mk (13) 2) (D2Tree.splitY (QInt.mk (1) 4) (D2Tree.splitX (QInt.mk (25) 4) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (25) 4) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (1) 4) D2Tree.s3 D2Tree.s3)) (D2Tree.splitX (QInt.mk (13) 2) (D2Tree.splitY (QInt.mk (3) 4) (D2Tree.splitX (QInt.mk (25) 4) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3)) D2Tree.s3))
private def d2tree8_27 : D2Tree := (D2Tree.splitX (QInt.mk (15) 2) (D2Tree.splitX (QInt.mk (27) 4) (D2Tree.splitX (QInt.mk (51) 8) (D2Tree.splitX (QInt.mk (99) 16) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (201) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (201) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.splitX (QInt.mk (105) 16) (D2Tree.splitX (QInt.mk (207) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (23) 32) (D2Tree.splitX (QInt.mk (213) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (213) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)))) (D2Tree.splitX (QInt.mk (105) 16) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (207) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (207) 32) (D2Tree.s2f2 1 1) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (417) 64) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (417) 64) (D2Tree.s2f2 1 1) D2Tree.s3)))) (D2Tree.splitY (QInt.mk (29) 32) (D2Tree.splitX (QInt.mk (213) 32) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.s2f2 1 1) (D2Tree.splitX (QInt.mk (423) 64) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (55) 64) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitX (QInt.mk (213) 32) (D2Tree.splitY (QInt.mk (61) 64) (D2Tree.splitX (QInt.mk (423) 64) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3))))) (D2Tree.splitY (QInt.mk (5) 8) (D2Tree.splitX (QInt.mk (57) 8) (D2Tree.splitX (QInt.mk (111) 16) (D2Tree.splitX (QInt.mk (219) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitY (QInt.mk (17) 32) (D2Tree.splitX (QInt.mk (225) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (225) 32) (D2Tree.s2f2 1 1) D2Tree.s3))) (D2Tree.splitY (QInt.mk (7) 16) (D2Tree.splitX (QInt.mk (117) 16) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (117) 16) (D2Tree.splitY (QInt.mk (17) 32) D2Tree.s3 D2Tree.s3) D2Tree.s3))) (D2Tree.splitX (QInt.mk (57) 8) (D2Tree.splitY (QInt.mk (13) 16) (D2Tree.splitX (QInt.mk (111) 16) (D2Tree.splitY (QInt.mk (23) 32) (D2Tree.splitX (QInt.mk (219) 32) (D2Tree.s2f2 1 1) (D2Tree.s2f2 1 1)) (D2Tree.splitX (QInt.mk (219) 32) (D2Tree.s2f2 1 1) D2Tree.s3)) (D2Tree.splitY (QInt.mk (23) 32) D2Tree.s3 D2Tree.s3)) (D2Tree.splitX (QInt.mk (111) 16) (D2Tree.splitY (QInt.mk (29) 32) D2Tree.s3 D2Tree.s3) D2Tree.s3)) D2Tree.s3))) (D2Tree.splitX (QInt.mk (33) 4) (D2Tree.splitY (QInt.mk (3) 8) (D2Tree.splitX (QInt.mk (63) 8) (D2Tree.splitY (QInt.mk (7) 32) D2Tree.s3 D2Tree.s3) D2Tree.s3) D2Tree.s3) D2Tree.s3))

private theorem ok_d2tree6_18 : checkD2Tree params6_18 ⟨0, 1⟩ ⟨7, 1⟩ ⟨0, 1⟩ ⟨1, 1⟩ d2tree6_18 = true := rfl
private theorem ok_d2tree7_21 : checkD2Tree params7_21 ⟨0, 1⟩ ⟨8, 1⟩ ⟨0, 1⟩ ⟨1, 1⟩ d2tree7_21 = true := rfl
private theorem ok_d2tree8_27 : checkD2Tree params8_27 ⟨0, 1⟩ ⟨9, 1⟩ ⟨0, 1⟩ ⟨1, 1⟩ d2tree8_27 = true := rfl

/-! ### Section 4: Core Packing, Caro–Wei, Cycle-Peeling & Universal `d₀ = 3` Exclusion -/

/-- Two distinct `(r + 1)`-sets share an `r`-face iff each is obtained from the other by a
single-vertex swap. -/
private lemma share_face_iff_exists_swap {n r : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = r + 1) (hB : B.card = r + 1) (hne : A ≠ B) :
    ¬ Disjoint (A.powersetCard r) (B.powersetCard r) ↔
      ∃ u ∈ A, ∃ x ∉ A, B = insert x (A.erase u) := by
  constructor
  · intro hnd
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨e, heA, heB⟩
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
      ext y
      simp only [Finset.mem_erase]
      constructor
      · intro hy
        exact ⟨fun h ↦ hue (h ▸ hy), heA_sub hy⟩
      · rintro ⟨hyu, hyA⟩
        by_contra hye
        have hy_sdiff : y ∈ A \ e := Finset.mem_sdiff.mpr ⟨hyA, hye⟩
        rw [hu, Finset.mem_singleton] at hy_sdiff
        exact hyu hy_sdiff
    have hB_eq : B = insert x e := by
      ext y
      simp only [Finset.mem_insert]
      constructor
      · intro hyB
        by_cases hye : y ∈ e
        · exact Or.inr hye
        · have hy_sdiff : y ∈ B \ e := Finset.mem_sdiff.mpr ⟨hyB, hye⟩
          rw [hx, Finset.mem_singleton] at hy_sdiff
          exact Or.inl hy_sdiff
      · rintro (rfl | hye)
        · exact hxB
        · exact heB_sub hye
    have hxA : x ∉ A := by
      intro hxA
      have hx_eq_u : x = u := by
        have : x ∈ A \ e := Finset.mem_sdiff.mpr ⟨hxA, hxe⟩
        rw [hu, Finset.mem_singleton] at this
        exact this
      apply hne
      rw [hB_eq, he_eq, hx_eq_u, Finset.insert_erase huA]
    exact ⟨u, huA, x, hxA, by rw [hB_eq, he_eq]⟩
  · rintro ⟨u, huA, x, _, rfl⟩
    rw [Finset.not_disjoint_iff]
    refine ⟨A.erase u, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset u A, by rw [Finset.card_erase_of_mem huA, hA]; omega⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_insert x (A.erase u), by rw [Finset.card_erase_of_mem huA, hA]; omega⟩

/-- Uniqueness of the swap representation `B = insert x (A.erase u)` when `u ∈ A, x ∉ A`. -/
private lemma swap_unique {n : ℕ} {A : Finset (Fin n)} {u₁ u₂ x₁ x₂ : Fin n}
    (_hu₁ : u₁ ∈ A) (hx₁ : x₁ ∉ A) (hu₂ : u₂ ∈ A) (_hx₂ : x₂ ∉ A)
    (heq : insert x₁ (A.erase u₁) = insert x₂ (A.erase u₂)) :
    u₁ = u₂ ∧ x₁ = x₂ := by
  have hx1_mem : x₁ ∈ insert x₂ (A.erase u₂) := heq ▸ Finset.mem_insert_self x₁ _
  have hx1_eq : x₁ = x₂ := by
    rcases Finset.mem_insert.mp hx1_mem with h | h
    · exact h
    · exact False.elim (hx₁ (Finset.mem_of_mem_erase h))
  subst hx1_eq
  have hu2_not : u₂ ∉ insert x₁ (A.erase u₁) := by
    rw [heq]
    intro h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hx₁ hu₂
    · exact (Finset.mem_erase.mp h').1 rfl
  have hu1_eq : u₁ = u₂ := by
    by_contra hne
    exact hu2_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hu₂⟩))
  exact ⟨hu1_eq, rfl⟩

/-- Graham–Sloane modular coloring: any `(r + 1)`-family `Q` on `Fin n` with maximum
face-disjoint packing `P ⊆ Q` satisfies `Q.card ≤ n * P.card`. -/
theorem graham_sloane_card_le {n r : ℕ} (Q P : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    Q.card ≤ n * P.card := by
  by_cases hn : n = 0
  · subst hn
    have hQempty : Q = ∅ := by
      ext S
      simp only [Finset.notMem_empty, iff_false]
      intro hSQ
      have hcard := hQ S hSQ
      have hsub : S.card ≤ 0 := by
        simpa using Finset.card_le_univ S
      omega
    simp [hQempty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let cls : ℕ → Finset (Finset (Fin n)) := fun s ↦
      Q.filter fun S ↦ (∑ x ∈ S, x.val) % n = s
    have hcover : Q = (Finset.range n).biUnion cls := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, cls, Finset.mem_filter]
      constructor
      · intro hSQ
        exact ⟨(∑ x ∈ S, x.val) % n, Nat.mod_lt _ hn_pos, hSQ, rfl⟩
      · rintro ⟨_, _, hSQ, _⟩
        exact hSQ
    have hcls_disj : ∀ s ∈ Finset.range n, IsFaceDisjoint r (cls s) := by
      intro s _ S hS T hT hne
      have hSQ : S ∈ Q := (Finset.mem_filter.mp hS).1
      have hTQ : T ∈ Q := (Finset.mem_filter.mp hT).1
      have hSmod : (∑ x ∈ S, x.val) % n = s := (Finset.mem_filter.mp hS).2
      have hTmod : (∑ x ∈ T, x.val) % n = s := (Finset.mem_filter.mp hT).2
      by_contra hnd
      rcases (share_face_iff_exists_swap (hQ S hSQ) (hQ T hTQ) hne).mp hnd with
        ⟨u, huS, x, hxS, rfl⟩
      have hSsum : ∑ y ∈ S, y.val = u.val + ∑ y ∈ S.erase u, y.val :=
        (Finset.add_sum_erase S (fun y : Fin n ↦ y.val) huS).symm
      have hx_not_er : x ∉ S.erase u := fun h ↦ hxS (Finset.mem_of_mem_erase h)
      have hTsum : ∑ y ∈ insert x (S.erase u), y.val = x.val + ∑ y ∈ S.erase u, y.val :=
        Finset.sum_insert hx_not_er
      rw [hSsum] at hSmod
      rw [hTsum] at hTmod
      have hmod_eq : (u.val + ∑ y ∈ S.erase u, y.val) % n =
          (x.val + ∑ y ∈ S.erase u, y.val) % n := hSmod.trans hTmod.symm
      have hu_lt : u.val < n := u.isLt
      have hx_lt : x.val < n := x.isLt
      have hval_eq : u.val = x.val := by
        have h1 : u.val % n = x.val % n := by
          have hsub : ((u.val + ∑ y ∈ S.erase u, y.val) : ℤ) ≡
              ((x.val + ∑ y ∈ S.erase u, y.val) : ℤ) [ZMOD (n : ℤ)] := by
            rw [Int.ModEq]
            exact_mod_cast hmod_eq
          have hsub' : (u.val : ℤ) ≡ (x.val : ℤ) [ZMOD (n : ℤ)] :=
            Int.ModEq.add_right_cancel' ((∑ y ∈ S.erase u, y.val : ℕ) : ℤ) hsub
          rw [Int.ModEq] at hsub'
          exact_mod_cast hsub'
        rwa [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hx_lt] at h1
      exact hxS (Fin.ext hval_eq ▸ huS)
    calc Q.card = ((Finset.range n).biUnion cls).card := by rw [hcover]
      _ ≤ ∑ s ∈ Finset.range n, (cls s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range n, P.card := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          exact hP_max (cls s) (Finset.filter_subset _ Q) (hcls_disj s hs)
      _ = n * P.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 2: Pure-`ℕ` Caro–Wei / Turán Independent Set Theorem -/

/-- Pure-`ℕ` Caro–Wei / Turán bound via min-degree greedy strong induction:
for any symmetric irreflexive relation `adj` on a finite set `S`, there exists an independent
subset `I ⊆ S` with `S.card ^ 2 ≤ I.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card)`. -/
theorem caro_wei_nat {α : Type*} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ (m : ℕ) (S : Finset α), S.card ≤ m →
      ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        S.card ^ 2 ≤ I.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ m ih =>
    intro S hSm
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      let deg : Finset α → α → ℕ := fun T v ↦ (T.filter (adj v)).card
      obtain ⟨v₀, hv₀S, hv₀_min⟩ := Finset.exists_min_image S (deg S) hSne
      let d : ℕ := deg S v₀
      let R : Finset α := insert v₀ (S.filter (adj v₀))
      let S' : Finset α := S \ R
      have hR_sub : R ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv₀S
        · exact (Finset.mem_filter.mp hu').1
      have hv₀_not_nbr : v₀ ∉ S.filter (adj v₀) := fun h ↦ hirr v₀ (Finset.mem_filter.mp h).2
      have hR_card : R.card = d + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_nbr]
      have hS'_card : S'.card = S.card - (d + 1) := by
        rw [Finset.card_sdiff_of_subset hR_sub, hR_card]
      have hd1_le_S : d + 1 ≤ S.card := by
        rw [← hR_card]
        exact Finset.card_le_card hR_sub
      have hS'_le_m : S'.card ≤ m := by omega
      obtain ⟨I', hI'sub, hI'ind, hI'bound⟩ := ih S' hS'_le_m
      let I : Finset α := insert v₀ I'
      have hv₀_not_I' : v₀ ∉ I' := fun h ↦
        (Finset.mem_sdiff.mp (hI'sub h)).2 (Finset.mem_insert_self v₀ _)
      have hI_card : I.card = I'.card + 1 := Finset.card_insert_of_notMem hv₀_not_I'
      have hI_sub : I ⊆ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv₀S
        · exact (Finset.mem_sdiff.mp (hI'sub hu')).1
      have hI_ind : ∀ u ∈ I, ∀ w ∈ I, ¬ adj u w := by
        intro u hu w hw hadj
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hirr _ hadj
        · have hwS : w ∈ S := (Finset.mem_sdiff.mp (hI'sub hw')).1
          exact (Finset.mem_sdiff.mp (hI'sub hw')).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwS, hadj⟩))
        · have huS : u ∈ S := (Finset.mem_sdiff.mp (hI'sub hu')).1
          exact (Finset.mem_sdiff.mp (hI'sub hu')).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huS, hsym u w hadj⟩))
        · exact hI'ind u hu' w hw' hadj
      have hdeg_split : ∑ v ∈ S, deg S v = (∑ v ∈ R, deg S v) + (∑ v ∈ S', deg S v) := by
        have hdisj : Disjoint R S' := Finset.disjoint_sdiff
        have hunion : R ∪ S' = S := Finset.union_sdiff_of_subset hR_sub
        rw [← hunion, Finset.sum_union hdisj]
      have hsum_R_ge : (d + 1) * d ≤ ∑ v ∈ R, deg S v := by
        calc (d + 1) * d = R.card * d := by rw [hR_card]
          _ = ∑ _v ∈ R, d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ R, deg S v := Finset.sum_le_sum fun v hv ↦ hv₀_min v (hR_sub hv)
      have hsum_S'_mono : ∑ v ∈ S', deg S' v ≤ ∑ v ∈ S', deg S v := by
        refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card ?_
        intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩
      let D : ℕ := ∑ v ∈ S, deg S v
      let D' : ℕ := ∑ v ∈ S', deg S' v
      have hD_ge_all : S.card * d ≤ D := by
        calc S.card * d = ∑ _v ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ S, deg S v := Finset.sum_le_sum fun v hv ↦ hv₀_min v hv
      have hD'_le : D' + (d + 1) * d ≤ D := by
        change ∑ v ∈ S', deg S' v + (d + 1) * d ≤ ∑ v ∈ S, deg S v
        omega
      let M : ℕ := S.card + D
      let A : ℕ := d + 1
      let B : ℕ := S.card - A
      have hA_sq_le_M : A ^ 2 ≤ M := by
        have h1 : A * A ≤ S.card * A := Nat.mul_le_mul_right A hd1_le_S
        have h2 : S.card * A = S.card + S.card * d := by
          change S.card * (d + 1) = S.card + S.card * d
          ring
        change A ^ 2 ≤ S.card + D
        nlinarith
      let C : ℕ := M - A ^ 2
      have hM_eq : M = A ^ 2 + C := (Nat.add_sub_of_le hA_sq_le_M).symm
      have hN_eq : S.card = A + B := (Nat.add_sub_of_le hd1_le_S).symm
      have hB_sq_le : B ^ 2 ≤ I'.card * C := by
        have hsub_le : S'.card + D' ≤ C := by
          change S'.card + D' ≤ S.card + D - (d + 1) ^ 2
          have h_id : (d + 1) ^ 2 = (d + 1) + (d + 1) * d := by ring
          omega
        calc B ^ 2 = S'.card ^ 2 := by rw [hS'_card]
          _ ≤ I'.card * (S'.card + D') := hI'bound
          _ ≤ I'.card * C := Nat.mul_le_mul_left I'.card hsub_le
      have hmain : S.card ^ 2 ≤ I.card * M := by
        rw [hI_card, hN_eq, hM_eq]
        by_cases hk : I'.card = 0
        · rw [hk] at hB_sq_le ⊢
          have hB0 : B = 0 := by nlinarith
          rw [hB0]
          nlinarith
        · have hk_pos : 0 < I'.card := Nat.pos_of_ne_zero hk
          have hscaled : I'.card * (A + B) ^ 2 ≤ I'.card * ((I'.card + 1) * (A ^ 2 + C)) := by
            have hident :
                (I'.card : ℤ) * (((I'.card + 1) : ℤ) * ((A : ℤ) ^ 2 + (C : ℤ))) -
                (I'.card : ℤ) * ((A : ℤ) + (B : ℤ)) ^ 2 =
                ((I'.card : ℤ) * (A : ℤ) - (B : ℤ)) ^ 2 +
                ((I'.card : ℤ) + 1) * ((I'.card : ℤ) * (C : ℤ) - (B : ℤ) ^ 2) := by ring
            have hB_z : (B : ℤ) ^ 2 ≤ (I'.card : ℤ) * (C : ℤ) := by exact_mod_cast hB_sq_le
            have hnonneg : (0 : ℤ) ≤
                (I'.card : ℤ) * (((I'.card + 1) : ℤ) * ((A : ℤ) ^ 2 + (C : ℤ))) -
                (I'.card : ℤ) * ((A : ℤ) + (B : ℤ)) ^ 2 := by
              rw [hident]
              nlinarith [sq_nonneg ((I'.card : ℤ) * (A : ℤ) - (B : ℤ))]
            exact_mod_cast sub_nonneg.mp hnonneg
          exact Nat.le_of_mul_le_mul_left hscaled hk_pos
      exact ⟨I, hI_sub, hI_ind, hmain⟩

/-! ### Section 3: Non-Backtracking Cycle-Peeling Lemma (`exists_no_two_cycle_choice`) -/

/-- Helper for cycle-peeling: any closed digraph on `S` with out-degree `≥ 2` and no self-loops
contains a directed simple cycle of length `≥ 3`. -/
private lemma exists_directed_cycle_ge3 {α : Type*} [DecidableEq α]
    (S : Finset α) (C : α → Finset α)
    (hclosed : ∀ u ∈ S, u ∉ C u ∧ 2 ≤ (C u).card ∧ C u ⊆ S) :
    ∀ (k : ℕ) (L : List α),
      S.card - L.length ≤ k →
      L ≠ [] → L.Nodup → (∀ x ∈ L, x ∈ S) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1] ∈ C L[i]) →
      ∃ T : List α, 3 ≤ T.length ∧ T.Nodup ∧ (∀ x ∈ T, x ∈ S) ∧
        ∀ (i : ℕ) (hi : i < T.length),
          T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) ∈ C T[i] := by
  intro k
  induction k with
  | zero =>
    intro L hlen hne hnodup hL_sub hL_edge
    have hL_card : L.length = S.card := by
      have hsub : L.toFinset ⊆ S := fun x hx ↦ hL_sub x (List.mem_toFinset.mp hx)
      have hle : L.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hnodup]
        exact Finset.card_le_card hsub
      omega
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    let u : α := L[L.length - 1]'(by omega)
    have huS : u ∈ S := hL_sub u (List.getElem_mem _)
    obtain ⟨hu_not, hu_deg, hu_sub⟩ := hclosed u huS
    have hL_len_ge2 : 2 ≤ L.length := by
      have : 2 ≤ S.card := (hu_deg).trans (Finset.card_le_card hu_sub)
      omega
    let prev : α := L[L.length - 2]'(by omega)
    have hne_cands : ((C u).erase prev).Nonempty :=
      Finset.card_pos.mp (by
        have h1 := Finset.card_erase_le (s := C u) (a := prev)
        have h2 : (C u).card - 1 ≤ ((C u).erase prev).card := Finset.pred_card_le_card_erase
        omega)
    obtain ⟨w, hw_er⟩ := hne_cands
    have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw_er).1
    have hw_Cu : w ∈ C u := (Finset.mem_erase.mp hw_er).2
    have hwS : w ∈ S := hu_sub hw_Cu
    have hwL : w ∈ L := by
      have hto_eq : L.toFinset = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; exact hL_sub x (List.mem_toFinset.mp hx)
        · rw [List.toFinset_card_of_nodup hnodup, hL_card]
      exact List.mem_toFinset.mp (hto_eq.symm ▸ hwS)
    let j : ℕ := L.idxOf w
    have hj_lt : j < L.length := List.idxOf_lt_length_of_mem hwL
    have hLj : L[j] = w := List.getElem_idxOf hj_lt
    have hj_ne_last : j ≠ L.length - 1 := by
      intro h
      have hwu : w = u := by rw [← hLj]; simp only [u, h]
      exact hu_not (hwu ▸ hw_Cu)
    have hj_ne_prev : j ≠ L.length - 2 := by
      intro h
      have hwp : w = prev := by rw [← hLj]; simp only [prev, h]
      exact hw_ne_prev hwp
    have hj_gap : j + 2 < L.length := by omega
    let T : List α := L.drop j
    have hT_len : T.length = L.length - j := List.length_drop
    refine ⟨T, by omega, hnodup.drop, fun x hx ↦ hL_sub x (List.mem_of_mem_drop hx), ?_⟩
    intro i hi
    have hTi : T[i] = L[j + i]'(by omega) := List.getElem_drop
    rw [hTi]
    by_cases hlast : i + 1 < T.length
    · have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt hlast
      have hTnext : T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) = L[j + i + 1]'(by omega) := by
        simp only [T, hmod, List.getElem_drop, Nat.add_assoc]
      rw [hTnext]
      exact hL_edge (j + i) (by omega)
    · have hi_eq : i + 1 = T.length := by omega
      have hmod : (i + 1) % T.length = 0 := by rw [hi_eq, Nat.mod_self]
      have hji : j + i = L.length - 1 := by omega
      have hTnext : T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) = w := by
        simp only [T, hmod, List.getElem_drop, Nat.add_zero, hLj]
      rw [hTnext]
      simpa only [u, hji] using hw_Cu
  | succ k ih =>
    intro L hlen hne hnodup hL_sub hL_edge
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    let u : α := L[L.length - 1]'(by omega)
    have huS : u ∈ S := hL_sub u (List.getElem_mem _)
    obtain ⟨hu_not, hu_deg, hu_sub⟩ := hclosed u huS
    have hex_w : ∃ w ∈ C u, ∀ (h2 : 2 ≤ L.length), w ≠ L[L.length - 2]'(by omega) := by
      by_cases h2 : 2 ≤ L.length
      · let prev : α := L[L.length - 2]'(by omega)
        have hne_cands : ((C u).erase prev).Nonempty :=
          Finset.card_pos.mp (by
            have h2' : (C u).card - 1 ≤ ((C u).erase prev).card := Finset.pred_card_le_card_erase
            omega)
        obtain ⟨w, hw_er⟩ := hne_cands
        exact ⟨w, (Finset.mem_erase.mp hw_er).2, fun _ ↦ (Finset.mem_erase.mp hw_er).1⟩
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (C u).card)
        exact ⟨w, hw, fun h ↦ False.elim (h2 h)⟩
    obtain ⟨w, hw_Cu, hw_ne_prev⟩ := hex_w
    have hwS : w ∈ S := hu_sub hw_Cu
    by_cases hwL : w ∈ L
    · let j : ℕ := L.idxOf w
      have hj_lt : j < L.length := List.idxOf_lt_length_of_mem hwL
      have hLj : L[j] = w := List.getElem_idxOf hj_lt
      have hj_ne_last : j ≠ L.length - 1 := by
        intro h
        have hwu : w = u := by rw [← hLj]; simp only [u, h]
        exact hu_not (hwu ▸ hw_Cu)
      have hL_ge2 : 2 ≤ L.length := by omega
      have hj_ne_prev : j ≠ L.length - 2 := by
        intro h
        have hwp : w = L[L.length - 2]'(by omega) := hLj.symm.trans (by congr 1)
        exact hw_ne_prev hL_ge2 hwp
      have hj_gap : j + 2 < L.length := by omega
      let T : List α := L.drop j
      have hT_len : T.length = L.length - j := List.length_drop
      refine ⟨T, by omega, hnodup.drop, fun x hx ↦ hL_sub x (List.mem_of_mem_drop hx), ?_⟩
      intro i hi
      have hTi : T[i] = L[j + i]'(by omega) := List.getElem_drop
      rw [hTi]
      by_cases hlast : i + 1 < T.length
      · have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt hlast
        have hTnext : T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) = L[j + i + 1]'(by omega) := by
          simp only [T, hmod, List.getElem_drop, Nat.add_assoc]
        rw [hTnext]
        exact hL_edge (j + i) (by omega)
      · have hi_eq : i + 1 = T.length := by omega
        have hmod : (i + 1) % T.length = 0 := by rw [hi_eq, Nat.mod_self]
        have hji : j + i = L.length - 1 := by omega
        have hTnext : T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) = w := by
          simp only [T, hmod, List.getElem_drop, Nat.add_zero, hLj]
        rw [hTnext]
        simpa only [u, hji] using hw_Cu
    · -- Extend L by w!
      let L' : List α := L ++ [w]
      have hL'_nodup : L'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton w, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb; subst hab
        exact hwL ha
      have hL'_sub : ∀ x ∈ L', x ∈ S := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hL_sub x h
        · rw [List.mem_singleton] at h; exact h ▸ hwS
      have hL'_len_le : L'.length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hL'_nodup]
        exact Finset.card_le_card fun x hx ↦ hL'_sub x (List.mem_toFinset.mp hx)
      have hL'_len : L'.length = L.length + 1 := by simp [L']
      have hL'_edge : ∀ (i : ℕ) (hi : i + 1 < L'.length), L'[i + 1] ∈ C L'[i] := by
        intro i hi
        have hiL : i < L.length := by omega
        have h1 : L'[i] = L[i] := List.getElem_append_left hiL
        rw [h1]
        by_cases h2 : i + 1 < L.length
        · rw [List.getElem_append_left h2]
          exact hL_edge i h2
        · have hi_eq : i = L.length - 1 := by omega
          have h3 : L'[i + 1] = w := by
            have hge : L.length ≤ i + 1 := by omega
            have hsub : i + 1 - L.length = 0 := by omega
            rw [List.getElem_append_right hge]
            simp [hsub]
          rw [h3]
          simpa only [u, hi_eq] using hw_Cu
      exact ih L' (by omega) (by simp [L']) hL'_nodup hL'_sub hL'_edge

/-- **Non-Backtracking Cycle-Peeling Lemma:** if every `u ∈ S` has a choice set `C u` with
`u ∉ C u` and `2 ≤ (C u).card`, then there exists `f : α → α` with `f u ∈ C u` on `S` and
ZERO 2-cycles (`¬ (f u = v ∧ f v = u)`) on `S`. -/
theorem exists_no_two_cycle_choice {α : Type*} [DecidableEq α] (C : α → Finset α) :
    ∀ (m : ℕ) (S : Finset α), S.card ≤ m →
      (∀ u ∈ S, u ∉ C u ∧ 2 ≤ (C u).card) →
      ∃ f : α → α, (∀ u ∈ S, f u ∈ C u) ∧
        ∀ u ∈ S, ∀ v ∈ S, ¬ (f u = v ∧ f v = u) := by
  intro m
  induction m with
  | zero =>
    intro S hS _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    exact ⟨id, by simp, by simp⟩
  | succ m ih =>
    intro S hSm hC
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨id, by simp, by simp⟩
    · by_cases hexit : ∃ u ∈ S, ∃ c ∈ C u, c ∉ S
      · obtain ⟨u, huS, c, hcCu, hcNotS⟩ := hexit
        let S' : Finset α := S.erase u
        have hS'_card : S'.card ≤ m := by
          rw [Finset.card_erase_of_mem huS]
          omega
        obtain ⟨f', hf'_mem, hf'_no2⟩ := ih S' hS'_card
          (fun x hx ↦ hC x (Finset.mem_of_mem_erase hx))
        let f : α → α := fun x ↦ if x = u then c else f' x
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          dsimp only [f]
          split_ifs with hxu
          · exact hxu ▸ hcCu
          · exact hf'_mem x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        · intro x hx y hy h2
          dsimp only [f] at h2
          by_cases hxu : x = u
          · simp only [hxu, ↓reduceIte] at h2
            exact hcNotS (h2.1 ▸ hy)
          · by_cases hyu : y = u
            · simp only [hyu, ↓reduceIte] at h2
              exact hcNotS (h2.2 ▸ hx)
            · simp only [hxu, hyu, ↓reduceIte] at h2
              exact hf'_no2 x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩) h2
      · -- Closed digraph on S: every u ∈ S has C u ⊆ S!
        have hclosed : ∀ u ∈ S, u ∉ C u ∧ 2 ≤ (C u).card ∧ C u ⊆ S := by
          intro u hu
          refine ⟨(hC u hu).1, (hC u hu).2, fun c hc ↦ ?_⟩
          by_contra hcNot
          exact hexit ⟨u, hu, c, hc, hcNot⟩
        obtain ⟨u₀, hu₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        obtain ⟨T, hT_ge3, hT_nodup, hT_sub, hT_cyc⟩ :=
          exists_directed_cycle_ge3 S C hclosed S.card [u₀] (by simp) (by simp)
            (List.nodup_singleton u₀) (by simp [hu₀S]) (by intro i hi; simp at hi)
        let S' : Finset α := S \ T.toFinset
        have hT_to_sub : T.toFinset ⊆ S := fun x hx ↦ hT_sub x (List.mem_toFinset.mp hx)
        have hS'_card : S'.card ≤ m := by
          rw [Finset.card_sdiff_of_subset hT_to_sub, List.toFinset_card_of_nodup hT_nodup]
          omega
        obtain ⟨f', hf'_mem, hf'_no2⟩ := ih S' hS'_card
          (fun x hx ↦ hC x (Finset.mem_sdiff.mp hx).1)
        let f : α → α := fun x ↦
          if hx : x ∈ T then
            T[(T.idxOf x + 1) % T.length]'(Nat.mod_lt _ (by omega))
          else f' x
        refine ⟨f, ?_, ?_⟩
        · intro x hx
          dsimp only [f]
          split_ifs with hxT
          · have hi_lt : T.idxOf x < T.length := List.idxOf_lt_length_of_mem hxT
            have htx : T[T.idxOf x] = x := List.getElem_idxOf hi_lt
            simpa only [htx] using hT_cyc (T.idxOf x) hi_lt
          · exact hf'_mem x (Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxT (List.mem_toFinset.mp h)⟩)
        · intro x hx y hy h2
          dsimp only [f] at h2
          by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
          · simp only [hxT, hyT, ↓reduceDIte] at h2
            let ix := T.idxOf x
            let iy := T.idxOf y
            have hix : ix < T.length := List.idxOf_lt_length_of_mem hxT
            have hiy : iy < T.length := List.idxOf_lt_length_of_mem hyT
            have htx : T[ix] = x := List.getElem_idxOf hix
            have hty : T[iy] = y := List.getElem_idxOf hiy
            have h1 : (ix + 1) % T.length = iy := by
              have heq : T[(ix + 1) % T.length]'(Nat.mod_lt _ (by omega)) = T[iy] :=
                h2.1.trans hty.symm
              exact (List.Nodup.getElem_inj_iff hT_nodup).mp heq
            have h2' : (iy + 1) % T.length = ix := by
              have heq : T[(iy + 1) % T.length]'(Nat.mod_lt _ (by omega)) = T[ix] :=
                h2.2.trans htx.symm
              exact (List.Nodup.getElem_inj_iff hT_nodup).mp heq
            have hmod_step : ∀ {k : ℕ}, k < T.length →
                (k + 1) % T.length = if k + 1 = T.length then 0 else k + 1 := by
              intro k hk
              split_ifs with heq
              · rw [heq, Nat.mod_self]
              · exact Nat.mod_eq_of_lt (by omega)
            rw [hmod_step hix] at h1
            rw [hmod_step hiy] at h2'
            split_ifs at h1 h2' <;> omega
          · simp only [hxT, ↓reduceDIte] at h2
            exact hyT (h2.1 ▸ List.getElem_mem _)
          · simp only [hyT, ↓reduceDIte] at h2
            exact hxT (h2.2 ▸ List.getElem_mem _)
          · simp only [hxT, hyT, ↓reduceDIte] at h2
            exact hf'_no2 x (Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxT (List.mem_toFinset.mp h)⟩)
              y (Finset.mem_sdiff.mpr ⟨hy, fun h ↦ hyT (List.mem_toFinset.mp h)⟩) h2

/-! ### Section 4: Private Neighbors, Star Classification, & Universal `d₀ = 3` Exclusion -/

/-- The private neighbors of `C ∈ P` inside `Q`: cliques in `Q \ P` sharing an `r`-face with
`C` and with no other member of `P`. -/
noncomputable def privOf (r : ℕ) {n : ℕ} (P Q : Finset (Finset (Fin n)))
    (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  open scoped Classical in
  (Q \ P).filter fun S ↦
    (P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r)) = {C}

/-- Private-neighbor sets of distinct packing cliques are pairwise disjoint. -/
private lemma privOf_pairwise_disjoint {n r : ℕ} (P Q : Finset (Finset (Fin n))) :
    (P : Set (Finset (Fin n))).Pairwise fun C₁ C₂ ↦
      Disjoint (privOf r P Q C₁) (privOf r P Q C₂) := by
  classical
  intro C₁ _ C₂ _ hne
  rw [Finset.disjoint_left]
  intro S h1 h2
  have e1 := (Finset.mem_filter.mp h1).2
  have e2 := (Finset.mem_filter.mp h2).2
  exact hne (Finset.singleton_injective (e1.symm.trans e2))

/-- By 2-for-1 maximality of `P`, any two private neighbors of `C ∈ P` must share an `r`-face. -/
private lemma privOf_pairwise_share_face {n r : ℕ} (P Q : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {C : Finset (Fin n)} (hCP : C ∈ P)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ∈ privOf r P Q C) (hS₂ : S₂ ∈ privOf r P Q C) :
    ¬ Disjoint (S₁.powersetCard r) (S₂.powersetCard r) := by
  classical
  intro hdisj12
  have hS₁_QP : S₁ ∈ Q \ P := (Finset.mem_filter.mp hS₁).1
  have hS₂_QP : S₂ ∈ Q \ P := (Finset.mem_filter.mp hS₂).1
  have hS₁_nbr := (Finset.mem_filter.mp hS₁).2
  have hS₂_nbr := (Finset.mem_filter.mp hS₂).2
  have hne12 : S₁ ≠ S₂ := by
    rintro rfl
    have hC_in : C ∈ P.filter fun C' ↦ ¬ Disjoint (S₁.powersetCard r) (C'.powersetCard r) := by
      rw [hS₁_nbr]; exact Finset.mem_singleton_self C
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC_in).2 with ⟨e, heS₁, _⟩
    exact Finset.disjoint_left.mp hdisj12 heS₁ heS₁
  let P' : Finset (Finset (Fin n)) := insert S₁ (insert S₂ (P.erase C))
  have hP'_sub : P' ⊆ Q := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact (Finset.mem_sdiff.mp hS₁_QP).1
    · rcases Finset.mem_insert.mp hX' with rfl | hX''
      · exact (Finset.mem_sdiff.mp hS₂_QP).1
      · exact hP_sub (Finset.mem_of_mem_erase hX'')
  have hdisj_other : ∀ {S : Finset (Fin n)},
      (P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r)) = {C} →
      ∀ X ∈ P.erase C, Disjoint (S.powersetCard r) (X.powersetCard r) := by
    intro S hnbr X hX
    by_contra hnd
    have hXin : X ∈ P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hX, hnd⟩
    rw [hnbr, Finset.mem_singleton] at hXin
    exact (Finset.mem_erase.mp hX).1 hXin
  have hP'_disj : IsFaceDisjoint r P' := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact False.elim (hXY rfl)
    · rcases Finset.mem_insert.mp hY' with rfl | hY''
      · exact hdisj12
      · exact hdisj_other hS₁_nbr Y hY''
    · rcases Finset.mem_insert.mp hX' with rfl | hX''
      · exact hdisj12.symm
      · exact (hdisj_other hS₁_nbr X hX'').symm
    · rcases Finset.mem_insert.mp hX' with rfl | hX'' <;>
      rcases Finset.mem_insert.mp hY' with rfl | hY''
      · exact False.elim (hXY rfl)
      · exact hdisj_other hS₂_nbr Y hY''
      · exact (hdisj_other hS₂_nbr X hX'').symm
      · exact hP_disj (Finset.mem_of_mem_erase hX'') (Finset.mem_of_mem_erase hY'') hXY
  have hS₂_not_er : S₂ ∉ P.erase C := fun h ↦
    (Finset.mem_sdiff.mp hS₂_QP).2 (Finset.mem_of_mem_erase h)
  have hS₁_not_ins : S₁ ∉ insert S₂ (P.erase C) := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hne12 h1
    · exact (Finset.mem_sdiff.mp hS₁_QP).2 (Finset.mem_of_mem_erase h2)
  have hP'_card : P'.card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem hS₁_not_ins, Finset.card_insert_of_notMem hS₂_not_er,
      Finset.card_erase_of_mem hCP]
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨C, hCP⟩
    omega
  have hle := hP_max P' hP'_sub hP'_disj
  omega

/-- 2-for-1 star classification of `privOf r P Q C`: either all private neighbors share one
single face `C.erase u₀` (Type 0/1), or they share one outside apex `x_C ∉ C` on `D_C ⊆ C`
with `2 ≤ D_C.card` (Type 2). -/
private lemma privOf_classify {n r : ℕ} (hr : 1 ≤ r) (P Q : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {C : Finset (Fin n)} (hCP : C ∈ P) :
    (privOf r P Q C = ∅) ∨
    ((privOf r P Q C).Nonempty ∧ ∃ u₀ ∈ C, ∀ S ∈ privOf r P Q C, C.erase u₀ ∈ S.powersetCard r) ∨
    (∃ x_C ∉ C, ∃ D_C ⊆ C, 2 ≤ D_C.card ∧
      privOf r P Q C = D_C.image fun u ↦ insert x_C (C.erase u)) := by
  classical
  have hC_card : C.card = r + 1 := hQ C (hP_sub hCP)
  have hpriv_swap : ∀ S ∈ privOf r P Q C, ∃ u ∈ C, ∃ x ∉ C, S = insert x (C.erase u) := by
    intro S hS
    have hSQ : S ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).1
    have hne : C ≠ S := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hCP)
    have hCin : C ∈ P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r) := by
      rw [(Finset.mem_filter.mp hS).2]; exact Finset.mem_singleton_self C
    have hnd : ¬ Disjoint (C.powersetCard r) (S.powersetCard r) := by
      intro hd; exact (Finset.mem_filter.mp hCin).2 hd.symm
    exact (share_face_iff_exists_swap hC_card (hQ S hSQ) hne).mp hnd
  by_cases hempty : (privOf r P Q C).Nonempty
  · obtain ⟨S₁, hS₁⟩ := hempty
    obtain ⟨u₁, hu₁C, x₁, hx₁C, hS₁_eq⟩ := hpriv_swap S₁ hS₁
    by_cases hall_u1 : ∀ S ∈ privOf r P Q C, C.erase u₁ ∈ S.powersetCard r
    · exact Or.inr (Or.inl ⟨⟨S₁, hS₁⟩, u₁, hu₁C, hall_u1⟩)
    · push Not at hall_u1
      obtain ⟨S₂, hS₂, hS₂_not_u1⟩ := hall_u1
      obtain ⟨u₂, hu₂C, x₂, hx₂C, hS₂_eq⟩ := hpriv_swap S₂ hS₂
      have hu2_ne_u1 : u₂ ≠ u₁ := by
        rintro rfl
        apply hS₂_not_u1
        rw [hS₂_eq, Finset.mem_powersetCard]
        exact ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem hu₁C, hC_card]; omega⟩
      have hswap_conflict : ∀ {ua ub xa xb : Fin n},
          ua ∈ C → xa ∉ C → ub ∈ C → xb ∉ C →
          ¬ Disjoint ((insert xa (C.erase ua)).powersetCard r)
            ((insert xb (C.erase ub)).powersetCard r) →
          ua = ub ∨ xa = xb := by
        intro ua ub xa xb hua hxa hub hxb hnd
        by_contra hneither
        push Not at hneither
        rcases hneither with ⟨hu_ne, hx_ne⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
        rcases Finset.mem_powersetCard.mp he1 with ⟨he1_sub, he_card⟩
        rcases Finset.mem_powersetCard.mp he2 with ⟨he2_sub, _⟩
        have he_sub : e ⊆ (C.erase ua).erase ub := by
          intro y hy
          have h1 := he1_sub hy
          have h2 := he2_sub hy
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rcases Finset.mem_insert.mp h2 with h2' | h2'
            · exact False.elim (hx_ne h2')
            · exact False.elim (hxa (Finset.mem_of_mem_erase h2'))
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact False.elim (hxb (Finset.mem_of_mem_erase h1'))
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2').1, h1'⟩
        have hle := Finset.card_le_card he_sub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hu_ne, hub⟩),
          Finset.card_erase_of_mem hua, hC_card] at hle
        omega
      have hx2_eq_x1 : x₂ = x₁ := by
        have hnd12 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₁ hS₂
        rw [hS₁_eq, hS₂_eq] at hnd12
        rcases hswap_conflict hu₁C hx₁C hu₂C hx₂C hnd12 with h | h
        · exact False.elim (hu2_ne_u1 h.symm)
        · exact h.symm
      have hall_x1 : ∀ S ∈ privOf r P Q C, ∃ u ∈ C, S = insert x₁ (C.erase u) := by
        intro S hS
        obtain ⟨u, huC, x, hxC, hS_eq⟩ := hpriv_swap S hS
        have hx_eq : x = x₁ := by
          have hnd1 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₁ hS
          have hnd2 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₂ hS
          rw [hS₁_eq, hS_eq] at hnd1
          rw [hS₂_eq, hx2_eq_x1, hS_eq] at hnd2
          rcases hswap_conflict hu₁C hx₁C huC hxC hnd1 with h1 | h1
          · rcases hswap_conflict hu₂C hx₁C huC hxC hnd2 with h2 | h2
            · exact False.elim (hu2_ne_u1 (h2.trans h1.symm))
            · exact h2.symm
          · exact h1.symm
        exact ⟨u, huC, hx_eq ▸ hS_eq⟩
      let D_C : Finset (Fin n) := C.filter fun u ↦ insert x₁ (C.erase u) ∈ privOf r P Q C
      have hD_sub : D_C ⊆ C := Finset.filter_subset _ C
      have hu1_D : u₁ ∈ D_C := Finset.mem_filter.mpr ⟨hu₁C, hS₁_eq ▸ hS₁⟩
      have hu2_D : u₂ ∈ D_C := Finset.mem_filter.mpr ⟨hu₂C, (hx2_eq_x1 ▸ hS₂_eq) ▸ hS₂⟩
      have hD_card : 2 ≤ D_C.card := by
        have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ D_C := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu1_D
          · rw [Finset.mem_singleton] at hz'; subst hz'; exact hu2_D
        calc 2 = ({u₁, u₂} : Finset (Fin n)).card := (Finset.card_pair hu2_ne_u1.symm).symm
          _ ≤ D_C.card := Finset.card_le_card hsub
      have hpriv_eq : privOf r P Q C = D_C.image fun u ↦ insert x₁ (C.erase u) := by
        ext S
        simp only [Finset.mem_image, D_C, Finset.mem_filter]
        constructor
        · intro hS
          obtain ⟨u, huC, rfl⟩ := hall_x1 S hS
          exact ⟨u, ⟨huC, hS⟩, rfl⟩
        · rintro ⟨u, ⟨_, hS⟩, rfl⟩
          exact hS
      exact Or.inr (Or.inr ⟨x₁, hx₁C, D_C, hD_sub, hD_card, hpriv_eq⟩)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hempty)

/-- **Universal `d₀ = 3` Heavy-Private Bridge Exclusion Theorem:**
No bridge `B₀ ∈ Q \ P` hitting `S_B ⊆ P` (`|S_B| ≥ 2`) can have every `C ∈ S_B` be a heavy Type-2
packing clique (`|D_C| ≥ 3`, apex `x_C ∉ C`) whose shared face with `B₀` lies inside `D_C`!
(Proof: `x_C ≠ a_C` because `B₀` has degree `≥ 2`, `x_C ≠ v_{C'}` by degree-1 privacy,
reducing inter-witness collisions strictly to 2-cycles `y_C = a_{C'} ∧ y_{C'} = a_C`, which are
eliminated by `exists_no_two_cycle_choice` to construct a packing of size `|P| + 1`!) -/
theorem universal_d0_three_exclusion {n r : ℕ} (hr : 2 ≤ r)
    (P Q : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (B₀ : Finset (Fin n)) (hB₀_QP : B₀ ∈ Q \ P)
    (hB₀_deg : 2 ≤ (P.filter fun C ↦ ¬ Disjoint (B₀.powersetCard r) (C.powersetCard r)).card)
    (hAllHeavy : ∀ C ∈ P.filter (fun C ↦ ¬ Disjoint (B₀.powersetCard r) (C.powersetCard r)),
      ∃ x_C ∉ C, ∃ D_C ⊆ C, 3 ≤ D_C.card ∧
        privOf r P Q C = D_C.image (fun u ↦ insert x_C (C.erase u)) ∧
        ∃ u_C ∈ D_C, C.erase u_C ∈ B₀.powersetCard r) :
    False := by
  classical
  let S_B : Finset (Finset (Fin n)) :=
    P.filter fun C ↦ ¬ Disjoint (B₀.powersetCard r) (C.powersetCard r)
  have hB₀_Q : B₀ ∈ Q := (Finset.mem_sdiff.mp hB₀_QP).1
  have hB₀_notP : B₀ ∉ P := (Finset.mem_sdiff.mp hB₀_QP).2
  have hB₀_card : B₀.card = r + 1 := hQ B₀ hB₀_Q
  -- Helper: for each C ∈ S_B, extract canonical swap B₀ = insert a_C (C.erase v_C) and star data
  have hC_data : ∀ C ∈ S_B,
      ∃ (a_C v_C z_C : Fin n) (D_C : Finset (Fin n)),
        a_C ∈ B₀ ∧ a_C ∉ C ∧ v_C ∈ C ∧ v_C ∉ B₀ ∧
        C = insert v_C (B₀.erase a_C) ∧
        B₀ = insert a_C (C.erase v_C) ∧
        z_C ∉ C ∧ D_C ⊆ C ∧ 3 ≤ D_C.card ∧ v_C ∈ D_C ∧
        privOf r P Q C = D_C.image (fun u ↦ insert z_C (C.erase u)) := by
    intro C hC
    have hCP : C ∈ P := (Finset.mem_filter.mp hC).1
    have hC_card : C.card = r + 1 := hQ C (hP_sub hCP)
    have hne : B₀ ≠ C := fun h ↦ hB₀_notP (h ▸ hCP)
    obtain ⟨z_C, hzC, D_C, hDC_sub, hDC_ge3, hpriv_eq, v_C, hvD, hv_face⟩ := hAllHeavy C hC
    have hvC : v_C ∈ C := hDC_sub hvD
    have hface_sub : C.erase v_C ⊆ B₀ := (Finset.mem_powersetCard.mp hv_face).1
    have hface_card : (C.erase v_C).card = r := (Finset.mem_powersetCard.mp hv_face).2
    have hsdiff : (B₀ \ C.erase v_C).card = 1 := by
      rw [Finset.card_sdiff_of_subset hface_sub, hB₀_card, hface_card]; omega
    rcases Finset.card_eq_one.mp hsdiff with ⟨a_C, ha_eq⟩
    have haB : a_C ∈ B₀ := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a_C)).1
    have haNotEr : a_C ∉ C.erase v_C := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a_C)).2
    have hB_eq : B₀ = insert a_C (C.erase v_C) := by
      ext y
      simp only [Finset.mem_insert]
      constructor
      · intro hyB
        by_cases hy : y ∈ C.erase v_C
        · exact Or.inr hy
        · have : y ∈ B₀ \ C.erase v_C := Finset.mem_sdiff.mpr ⟨hyB, hy⟩
          rw [ha_eq, Finset.mem_singleton] at this
          exact Or.inl this
      · rintro (rfl | hy)
        · exact haB
        · exact hface_sub hy
    have haNotC : a_C ∉ C := by
      intro haC
      have ha_v : a_C = v_C := by
        by_contra hne'
        exact haNotEr (Finset.mem_erase.mpr ⟨hne', haC⟩)
      apply hne
      rw [hB_eq, ha_v, Finset.insert_erase hvC]
    have hvNotB : v_C ∉ B₀ := by
      rw [hB_eq]
      intro h
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact haNotC (h1 ▸ hvC)
      · exact (Finset.mem_erase.mp h2).1 rfl
    have hC_eq : C = insert v_C (B₀.erase a_C) := by
      have h1 : B₀.erase a_C = C.erase v_C := by
        rw [hB_eq, Finset.erase_insert haNotEr]
      rw [h1, Finset.insert_erase hvC]
    exact ⟨a_C, v_C, z_C, D_C, haB, haNotC, hvC, hvNotB, hC_eq, hB_eq, hzC, hDC_sub, hDC_ge3, hvD, hpriv_eq⟩
  have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
  let dummy : Fin n := Classical.choose hB₀_ne
  let aF (C : Finset (Fin n)) : Fin n :=
    if h : C ∈ S_B then (Classical.choose (hC_data C h)) else dummy
  let vF (C : Finset (Fin n)) : Fin n :=
    if h : C ∈ S_B then (Classical.choose (Classical.choose_spec (hC_data C h))) else dummy
  let zF (C : Finset (Fin n)) : Fin n :=
    if h : C ∈ S_B then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hC_data C h)))
    else dummy
  let DF (C : Finset (Fin n)) : Finset (Fin n) :=
    if h : C ∈ S_B then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hC_data C h))))
    else ∅
  have hspec : ∀ C ∈ S_B,
      aF C ∈ B₀ ∧ aF C ∉ C ∧ vF C ∈ C ∧ vF C ∉ B₀ ∧
      C = insert (vF C) (B₀.erase (aF C)) ∧
      B₀ = insert (aF C) (C.erase (vF C)) ∧
      zF C ∉ C ∧ DF C ⊆ C ∧ 3 ≤ (DF C).card ∧ vF C ∈ DF C ∧
      privOf r P Q C = (DF C).image (fun u ↦ insert (zF C) (C.erase u)) := by
    intro C hC
    simp only [aF, vF, zF, DF, hC, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hC_data C hC))))
  -- (1) aF is injective on S_B (distinct C₁, C₂ ∈ S_B have aF C₁ ≠ aF C₂)
  have ha_inj : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, aF C₁ = aF C₂ → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq
    by_contra hne
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, _, hC1_eq, _⟩
    rcases hspec C₂ hC₂ with ⟨_, _, _, _, hC2_eq, _⟩
    have hC₁P : C₁ ∈ P := (Finset.mem_filter.mp hC₁).1
    have hC₂P : C₂ ∈ P := (Finset.mem_filter.mp hC₂).1
    have hcard_er : (B₀.erase (aF C₁)).card = r := by
      rw [Finset.card_erase_of_mem ha1B, hB₀_card]; omega
    have hshare : ¬ Disjoint (C₁.powersetCard r) (C₂.powersetCard r) := by
      rw [Finset.not_disjoint_iff]
      refine ⟨B₀.erase (aF C₁), Finset.mem_powersetCard.mpr ⟨?_, hcard_er⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hcard_er⟩⟩
      · intro x hx; rw [hC1_eq]; exact Finset.mem_insert_of_mem hx
      · intro x hx; rw [hC2_eq, ← heq]; exact Finset.mem_insert_of_mem hx
    exact hshare (hP_disj hC₁P hC₂P hne)
  -- (2) vF is injective on S_B (vF C₁ ≠ vF C₂ for C₁ ≠ C₂)
  have hv_inj : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ → vF C₁ ≠ vF C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne hv_eq
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, hv1NotB, hC1_eq, _⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, _, _, _, hC2_eq, _⟩
    have hC₁P : C₁ ∈ P := (Finset.mem_filter.mp hC₁).1
    have hC₂P : C₂ ∈ P := (Finset.mem_filter.mp hC₂).1
    have ha_ne : aF C₁ ≠ aF C₂ := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    let e : Finset (Fin n) := insert (vF C₁) ((B₀.erase (aF C₁)).erase (aF C₂))
    have he_card : e.card = r := by
      have hv_not : vF C₁ ∉ (B₀.erase (aF C₁)).erase (aF C₂) := fun h ↦
        hv1NotB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha_ne, ha2B⟩),
        Finset.card_erase_of_mem ha1B, hB₀_card]
      omega
    have heC₁ : e ∈ C₁.powersetCard r := Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
      rw [hC1_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx'), he_card⟩
    have heC₂ : e ∈ C₂.powersetCard r := Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
      rw [hC2_eq, ← hv_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1, Finset.mem_of_mem_erase (Finset.mem_erase.mp hx').2⟩), he_card⟩
    exact Finset.disjoint_left.mp (hP_disj hC₁P hC₂P hne) heC₁ heC₂
  -- (3) zF C ∉ B₀ (because zF C ∉ C ⊇ B₀.erase (aF C) and zF C ≠ aF C by degree-1 privacy!)
  have hz_not_B₀ : ∀ C ∈ S_B, zF C ∉ B₀ := by
    intro C hC hzB
    rcases hspec C hC with ⟨_, _, _, _, hC_eq, hB_eq, hzNotC, _, _, hvDF, hpriv_eq⟩
    have hz_eq_a : zF C = aF C := by
      by_contra hne
      have hz_er : zF C ∈ B₀.erase (aF C) := Finset.mem_erase.mpr ⟨hne, hzB⟩
      have hzC : zF C ∈ C := by
        have hsub : B₀.erase (aF C) ⊆ C := by intro x hx; rw [hC_eq]; exact Finset.mem_insert_of_mem hx
        exact hsub hz_er
      exact hzNotC hzC
    have hP0_priv : insert (zF C) (C.erase (vF C)) ∈ privOf r P Q C := by
      rw [hpriv_eq]
      exact Finset.mem_image_of_mem _ hvDF
    have hP0_eq : insert (zF C) (C.erase (vF C)) = B₀ := by
      rw [hz_eq_a, ← hB_eq]
    have hnbr_eq : S_B = {C} := by
      have h := (Finset.mem_filter.mp hP0_priv).2
      rw [hP0_eq] at h
      exact h
    have hdeg_SB : 2 ≤ S_B.card := hB₀_deg
    rw [hnbr_eq, Finset.card_singleton] at hdeg_SB
    omega
  -- (4) zF C₁ ≠ vF C₂ for distinct C₁ ≠ C₂ ∈ S_B (by degree-1 privacy of P₀(C₁)!)
  have hz_ne_v : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ → zF C₁ ≠ vF C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne hzv
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, hv1NotB, hC1_eq, _, _, _, _, hv1DF, hpriv1⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, _, _, hv2NotB, hC2_eq, _⟩
    have hC₂P : C₂ ∈ P := (Finset.mem_filter.mp hC₂).1
    have ha_ne : aF C₁ ≠ aF C₂ := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    let P₀ : Finset (Fin n) := insert (zF C₁) (C₁.erase (vF C₁))
    have hP₀_priv : P₀ ∈ privOf r P Q C₁ := by
      rw [hpriv1]; exact Finset.mem_image_of_mem _ hv1DF
    have hEr_eq : C₁.erase (vF C₁) = B₀.erase (aF C₁) := by
      have hv_not : vF C₁ ∉ B₀.erase (aF C₁) := fun h ↦ hv1NotB (Finset.mem_of_mem_erase h)
      calc C₁.erase (vF C₁) = (insert (vF C₁) (B₀.erase (aF C₁))).erase (vF C₁) := congrArg (·.erase (vF C₁)) hC1_eq
        _ = B₀.erase (aF C₁) := Finset.erase_insert hv_not
    let e : Finset (Fin n) := insert (vF C₂) ((B₀.erase (aF C₁)).erase (aF C₂))
    have he_card : e.card = r := by
      have hv2_not : vF C₂ ∉ (B₀.erase (aF C₁)).erase (aF C₂) := fun h ↦
        hv2NotB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hv2_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha_ne, ha2B⟩),
        Finset.card_erase_of_mem ha1B, hB₀_card]
      omega
    have heP₀ : e ∈ P₀.powersetCard r := Finset.mem_powersetCard.mpr ⟨by
      dsimp only [P₀]; rw [hzv, hEr_eq]
      exact Finset.insert_subset_insert _ (Finset.erase_subset _ _), he_card⟩
    have heC₂ : e ∈ C₂.powersetCard r := Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
      rw [hC2_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1, Finset.mem_of_mem_erase (Finset.mem_erase.mp hx').2⟩), he_card⟩
    have hnd : ¬ Disjoint (P₀.powersetCard r) (C₂.powersetCard r) :=
      Finset.not_disjoint_iff.mpr ⟨e, heP₀, heC₂⟩
    have hC₂_in : C₂ ∈ P.filter fun C' ↦ ¬ Disjoint (P₀.powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨hC₂P, hnd⟩
    rw [(Finset.mem_filter.mp hP₀_priv).2, Finset.mem_singleton] at hC₂_in
    exact hne hC₂_in.symm
  -- Apply exists_no_two_cycle_choice on A := S_B.image aF with choice sets D_C.erase (vF C)!
  let A : Finset (Fin n) := S_B.image aF
  let invA (a : Fin n) : Finset (Fin n) :=
    if h : ∃ C ∈ S_B, aF C = a then Classical.choose h else ∅
  have hinvA : ∀ C ∈ S_B, invA (aF C) = C := by
    intro C hC
    have hex : ∃ C' ∈ S_B, aF C' = aF C := ⟨C, hC, rfl⟩
    simp only [invA, hex, ↓reduceDIte]
    exact ha_inj _ (Classical.choose_spec hex).1 C hC (Classical.choose_spec hex).2
  let Ch (a : Fin n) : Finset (Fin n) := (DF (invA a)).erase (vF (invA a))
  have hCh_cond : ∀ a ∈ A, a ∉ Ch a ∧ 2 ≤ (Ch a).card := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨C, hC, rfl⟩
    rcases hspec C hC with ⟨_, haNotC, _, _, _, _, _, hDF_sub, hDF_ge3, hvDF, _⟩
    rw [show Ch (aF C) = (DF C).erase (vF C) by simp only [Ch, hinvA C hC]]
    refine ⟨fun h ↦ haNotC (hDF_sub (Finset.mem_of_mem_erase h)), ?_⟩
    rw [Finset.card_erase_of_mem hvDF]
    omega
  obtain ⟨yMap, hy_mem, hy_no2⟩ := exists_no_two_cycle_choice Ch A.card A (le_refl _) hCh_cond
  -- Define witness W C := insert (zF C) (C.erase (yMap (aF C))) for each C ∈ S_B
  let W (C : Finset (Fin n)) : Finset (Fin n) := insert (zF C) (C.erase (yMap (aF C)))
  have hW_priv : ∀ C ∈ S_B, W C ∈ privOf r P Q C := by
    intro C hC
    rcases hspec C hC with ⟨_, _, _, _, _, _, _, _, _, _, hpriv_eq⟩
    have hy_in : yMap (aF C) ∈ (DF C).erase (vF C) := by
      have := hy_mem (aF C) (Finset.mem_image_of_mem aF hC)
      simpa only [Ch, hinvA C hC] using this
    rw [hpriv_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hy_in)
  have hW_sub_Q : ∀ C ∈ S_B, W C ∈ Q := fun C hC ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_priv C hC)).1).1
  have hW_not_P : ∀ C ∈ S_B, W C ∉ P := fun C hC ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_priv C hC)).1).2
  -- (a) W C is face-disjoint from B₀!
  have hW_disj_B₀ : ∀ C ∈ S_B, Disjoint ((W C).powersetCard r) (B₀.powersetCard r) := by
    intro C hC
    rcases hspec C hC with ⟨haB, haNotC, _, _, hC_eq, _, _, hDF_sub, _, _, _⟩
    have hy_in : yMap (aF C) ∈ (DF C).erase (vF C) := by
      have := hy_mem (aF C) (Finset.mem_image_of_mem aF hC)
      simpa only [Ch, hinvA C hC] using this
    have hy_ne_v : yMap (aF C) ≠ vF C := (Finset.mem_erase.mp hy_in).1
    have hyC : yMap (aF C) ∈ C := hDF_sub (Finset.mem_of_mem_erase hy_in)
    have hyB : yMap (aF C) ∈ B₀.erase (aF C) := by
      have hyIns : yMap (aF C) ∈ insert (vF C) (B₀.erase (aF C)) := hC_eq ▸ hyC
      exact (Finset.mem_insert.mp hyIns).resolve_left hy_ne_v
    rw [Finset.disjoint_left]
    intro e heW heB
    rcases Finset.mem_powersetCard.mp heW with ⟨heW_sub, he_card⟩
    rcases Finset.mem_powersetCard.mp heB with ⟨heB_sub, _⟩
    have he_sub : e ⊆ (B₀.erase (aF C)).erase (yMap (aF C)) := by
      intro x hx
      have hxW := heW_sub hx
      have hxB := heB_sub hx
      rcases Finset.mem_insert.mp hxW with rfl | hx_er
      · exact False.elim (hz_not_B₀ C hC hxB)
      · have hx_ne_y := (Finset.mem_erase.mp hx_er).1
        have hxC := (Finset.mem_erase.mp hx_er).2
        have hx_ne_a : x ≠ aF C := fun h ↦ haNotC (h ▸ hxC)
        exact Finset.mem_erase.mpr ⟨hx_ne_y, Finset.mem_erase.mpr ⟨hx_ne_a, hxB⟩⟩
    have hle := Finset.card_le_card he_sub
    rw [Finset.card_erase_of_mem hyB, Finset.card_erase_of_mem haB, hB₀_card] at hle
    omega
  -- (b) W C₁ and W C₂ are face-disjoint for distinct C₁ ≠ C₂ ∈ S_B!
  have hW_disj_W : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ →
      Disjoint ((W C₁).powersetCard r) ((W C₂).powersetCard r) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, hv1NotB, hC1_eq, _, _, hDF1_sub, _, _, _⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, _, _, hv2NotB, hC2_eq, _, _, hDF2_sub, _, _, _⟩
    let a1 := aF C₁
    let a2 := aF C₂
    let y1 := yMap a1
    let y2 := yMap a2
    have hy1_in : y1 ∈ (DF C₁).erase (vF C₁) := by
      have := hy_mem a1 (Finset.mem_image_of_mem aF hC₁)
      simpa only [Ch, a1, hinvA C₁ hC₁] using this
    have hy2_in : y2 ∈ (DF C₂).erase (vF C₂) := by
      have := hy_mem a2 (Finset.mem_image_of_mem aF hC₂)
      simpa only [Ch, a2, hinvA C₂ hC₂] using this
    have hy1_B : y1 ∈ B₀.erase a1 := by
      have hy1Ins : y1 ∈ insert (vF C₁) (B₀.erase a1) := hC1_eq ▸ hDF1_sub (Finset.mem_of_mem_erase hy1_in)
      exact (Finset.mem_insert.mp hy1Ins).resolve_left (Finset.mem_erase.mp hy1_in).1
    have hy2_B : y2 ∈ B₀.erase a2 := by
      have hy2Ins : y2 ∈ insert (vF C₂) (B₀.erase a2) := hC2_eq ▸ hDF2_sub (Finset.mem_of_mem_erase hy2_in)
      exact (Finset.mem_insert.mp hy2Ins).resolve_left (Finset.mem_erase.mp hy2_in).1
    have ha_ne : a1 ≠ a2 := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    have hno2 : ¬ (y1 = a2 ∧ y2 = a1) :=
      hy_no2 a1 (Finset.mem_image_of_mem aF hC₁) a2 (Finset.mem_image_of_mem aF hC₂)
    let bad : Finset (Fin n) := {a1, a2, y1, y2}
    have hbad_sub : bad ⊆ B₀ := by
      intro x hx
      simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha1B
      · exact ha2B
      · exact Finset.mem_of_mem_erase hy1_B
      · exact Finset.mem_of_mem_erase hy2_B
    have hbad_ge3 : 3 ≤ bad.card := by
      have hy1_ne_a1 : y1 ≠ a1 := (Finset.mem_erase.mp hy1_B).1
      have hy2_ne_a2 : y2 ≠ a2 := (Finset.mem_erase.mp hy2_B).1
      by_cases hy1_a2 : y1 = a2
      · have hy2_ne_a1 : y2 ≠ a1 := fun h ↦ hno2 ⟨hy1_a2, h⟩
        have hsub : ({a1, a2, y2} : Finset (Fin n)) ⊆ bad := by
          intro x hx
          simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        have hcard3 : ({a1, a2, y2} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hy2_ne_a2)]
          simp [ha_ne, Ne.symm hy2_ne_a1]
        exact hcard3 ▸ Finset.card_le_card hsub
      · have hsub : ({a1, a2, y1} : Finset (Fin n)) ⊆ bad := by
          intro x hx
          simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        have hcard3 : ({a1, a2, y1} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hy1_a2)]
          simp [ha_ne, Ne.symm hy1_ne_a1]
        exact hcard3 ▸ Finset.card_le_card hsub
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_powersetCard.mp he1 with ⟨he1_sub, he_card⟩
    rcases Finset.mem_powersetCard.mp he2 with ⟨he2_sub, _⟩
    have he_sub : e ⊆ insert (zF C₁) (B₀ \ bad) := by
      intro x hx
      have hx1 := he1_sub hx
      have hx2 := he2_sub hx
      by_cases hxz1 : x = zF C₁
      · exact hxz1 ▸ Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        have hx1_er : x ∈ C₁.erase y1 := (Finset.mem_insert.mp hx1).resolve_left hxz1
        have hx1_ne_y1 : x ≠ y1 := (Finset.mem_erase.mp hx1_er).1
        have hx1_Ins : x ∈ insert (vF C₁) (B₀.erase a1) := hC1_eq ▸ (Finset.mem_erase.mp hx1_er).2
        have hx2_ne_z2 : x ≠ zF C₂ := by
          intro hxz2
          subst hxz2
          rcases Finset.mem_insert.mp hx1_Ins with h | h
          · exact hz_ne_v C₂ hC₂ C₁ hC₁ hne.symm h
          · exact hz_not_B₀ C₂ hC₂ (Finset.mem_of_mem_erase h)
        have hx2_er : x ∈ C₂.erase y2 := (Finset.mem_insert.mp hx2).resolve_left hx2_ne_z2
        have hx2_ne_y2 : x ≠ y2 := (Finset.mem_erase.mp hx2_er).1
        have hx2_Ins : x ∈ insert (vF C₂) (B₀.erase a2) := hC2_eq ▸ (Finset.mem_erase.mp hx2_er).2
        have hx_ne_v1 : x ≠ vF C₁ := by
          intro hxv1
          subst hxv1
          rcases Finset.mem_insert.mp hx2_Ins with h | h
          · exact hv_inj C₁ hC₁ C₂ hC₂ hne h
          · exact hv1NotB (Finset.mem_of_mem_erase h)
        have hx_B1 : x ∈ B₀.erase a1 := (Finset.mem_insert.mp hx1_Ins).resolve_left hx_ne_v1
        have hx_ne_v2 : x ≠ vF C₂ := fun h ↦ hv2NotB (h ▸ Finset.mem_of_mem_erase hx_B1)
        have hx_B2 : x ∈ B₀.erase a2 := (Finset.mem_insert.mp hx2_Ins).resolve_left hx_ne_v2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx_B1, ?_⟩
        simp only [bad, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact (Finset.mem_erase.mp hx_B1).1 rfl
        · exact (Finset.mem_erase.mp hx_B2).1 rfl
        · exact hx1_ne_y1 rfl
        · exact hx2_ne_y2 rfl
    have hle := Finset.card_le_card he_sub
    have hcard_rhs : (insert (zF C₁) (B₀ \ bad)).card ≤ (B₀ \ bad).card + 1 :=
      Finset.card_insert_le _ _
    rw [Finset.card_sdiff_of_subset hbad_sub, hB₀_card] at hcard_rhs
    omega
  -- (c) Construct P' := (P \ S_B) ∪ {B₀} ∪ (S_B.image W) of size P.card + 1!
  let Wset : Finset (Finset (Fin n)) := S_B.image W
  have hW_inj : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, W C₁ = W C₂ → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq
    by_contra hne
    have hdisj := hW_disj_W C₁ hC₁ C₂ hC₂ hne
    rw [heq] at hdisj
    have hcard : (W C₂).card = r + 1 := hQ (W C₂) (hW_sub_Q C₂ hC₂)
    have hne_f : ((W C₂).powersetCard r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := congrArg Finset.card hempty
      rw [Finset.card_powersetCard, hcard] at this
      simp [Nat.choose_succ_self_right] at this
    obtain ⟨e, he⟩ := hne_f
    exact Finset.disjoint_left.mp hdisj he he
  have hWset_card : Wset.card = S_B.card := Finset.card_image_of_injOn hW_inj
  let P' : Finset (Finset (Fin n)) := insert B₀ ((P \ S_B) ∪ Wset)
  have hP'_sub : P' ⊆ Q := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB₀_Q
    · rcases Finset.mem_union.mp hX' with h1 | h2
      · exact hP_sub (Finset.mem_sdiff.mp h1).1
      · rcases Finset.mem_image.mp h2 with ⟨C, hC, rfl⟩
        exact hW_sub_Q C hC
  have hB₀_disj_rest : ∀ X ∈ P \ S_B, Disjoint (B₀.powersetCard r) (X.powersetCard r) := by
    intro X hX
    by_contra hnd
    have : X ∈ S_B := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hX).1, hnd⟩
    exact (Finset.mem_sdiff.mp hX).2 this
  have hW_disj_rest : ∀ C ∈ S_B, ∀ X ∈ P \ S_B, Disjoint ((W C).powersetCard r) (X.powersetCard r) := by
    intro C hC X hX
    by_contra hnd
    have hXP : X ∈ P := (Finset.mem_sdiff.mp hX).1
    have hX_in : X ∈ P.filter fun C' ↦ ¬ Disjoint ((W C).powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨hXP, hnd⟩
    rw [(Finset.mem_filter.mp (hW_priv C hC)).2, Finset.mem_singleton] at hX_in
    exact (Finset.mem_sdiff.mp hX).2 (hX_in ▸ hC)
  have hP'_disj : IsFaceDisjoint r P' := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact False.elim (hXY rfl)
    · rcases Finset.mem_union.mp hY' with hY1 | hY2
      · exact hB₀_disj_rest Y hY1
      · rcases Finset.mem_image.mp hY2 with ⟨C, hC, rfl⟩
        exact (hW_disj_B₀ C hC).symm
    · rcases Finset.mem_union.mp hX' with hX1 | hX2
      · exact (hB₀_disj_rest X hX1).symm
      · rcases Finset.mem_image.mp hX2 with ⟨C, hC, rfl⟩
        exact hW_disj_B₀ C hC
    · rcases Finset.mem_union.mp hX' with hX1 | hX2 <;>
      rcases Finset.mem_union.mp hY' with hY1 | hY2
      · exact hP_disj (Finset.mem_sdiff.mp hX1).1 (Finset.mem_sdiff.mp hY1).1 hXY
      · rcases Finset.mem_image.mp hY2 with ⟨C, hC, rfl⟩
        exact (hW_disj_rest C hC X hX1).symm
      · rcases Finset.mem_image.mp hX2 with ⟨C, hC, rfl⟩
        exact hW_disj_rest C hC Y hY1
      · rcases Finset.mem_image.mp hX2 with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hY2 with ⟨C₂, hC₂, rfl⟩
        exact hW_disj_W C₁ hC₁ C₂ hC₂ (fun h ↦ hXY (h ▸ rfl))
  have hB₀_not_W : B₀ ∉ Wset := by
    intro h
    rcases Finset.mem_image.mp h with ⟨C, hC, heq⟩
    have hdisj := hW_disj_B₀ C hC
    rw [heq] at hdisj
    have hne_f : (B₀.powersetCard r).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have := congrArg Finset.card hempty
      rw [Finset.card_powersetCard, hB₀_card] at this
      simp [Nat.choose_succ_self_right] at this
    obtain ⟨e, he⟩ := hne_f
    exact Finset.disjoint_left.mp hdisj he he
  have hdisj_PW : Disjoint (P \ S_B) Wset := by
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    rcases Finset.mem_image.mp hX2 with ⟨C, hC, rfl⟩
    exact hW_not_P C hC (Finset.mem_sdiff.mp hX1).1
  have hB₀_not_u : B₀ ∉ (P \ S_B) ∪ Wset := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hB₀_notP (Finset.mem_sdiff.mp h1).1
    · exact hB₀_not_W h2
  have hSB_sub : S_B ⊆ P := Finset.filter_subset _ P
  have hP'_card : P'.card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem hB₀_not_u,
      Finset.card_union_of_disjoint hdisj_PW,
      Finset.card_sdiff_of_subset hSB_sub, hWset_card]
    have hle := Finset.card_le_card hSB_sub
    omega
  have hmax := hP_max P' hP'_sub hP'_disj
  omega

/-- Any finite set `S` with `2 * k ≤ S.card` contains `k` pairwise disjoint 2-element subsets. -/
private lemma exists_disjoint_pairs {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α), 2 * k ≤ S.card →
      ∃ pairs : Finset (Finset α),
        pairs.card = k ∧
        (∀ p ∈ pairs, p.card = 2 ∧ p ⊆ S) ∧
        (pairs : Set (Finset α)).Pairwise Disjoint := by
  intro k
  induction k with
  | zero =>
    intro S _
    exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let p₀ : Finset α := {a, b}
    have hp₀_card : p₀.card = 2 := Finset.card_pair hab
    have hp₀_sub : p₀ ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact haS
      · rw [Finset.mem_singleton] at hz'; subst hz'; exact hbS
    let S' : Finset α := S \ p₀
    have hS'_card : 2 * k ≤ S'.card := by
      rw [Finset.card_sdiff_of_subset hp₀_sub, hp₀_card]
      omega
    obtain ⟨pairs', hcard', hmem', hdisj'⟩ := ih S' hS'_card
    have hp₀_not : p₀ ∉ pairs' := by
      intro hp₀_in
      have hsub := (hmem' p₀ hp₀_in).2
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self a _))).2 (Finset.mem_insert_self a _)
    refine ⟨insert p₀ pairs', by rw [Finset.card_insert_of_notMem hp₀_not, hcard'], ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨hp₀_card, hp₀_sub⟩
      · exact ⟨(hmem' p hp').1, (hmem' p hp').2.trans Finset.sdiff_subset⟩
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hp' <;>
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact False.elim (hpq rfl)
      · exact Finset.disjoint_sdiff.mono_right (hmem' q hq').2
      · exact (Finset.disjoint_sdiff.mono_right (hmem' p hp').2).symm
      · exact hdisj' hp' hq' hpq

/-! ### Section 5: Unified Local Action Bundles (`1`-Dummy-Edge Trick + Heavy Pairs) -/

/-- A single face-saving action attached to a packing clique `owner ∈ P`:
removing the faces `rem` from `owner.powersetCard r` and inserting the faces `add ⊆ H`. -/
structure Action (n : ℕ) where
  owner : Finset (Fin n)
  rem : Finset (Finset (Fin n))
  add : Finset (Finset (Fin n))
deriving DecidableEq


/-- Existence of a maximum face-disjoint packing `P ⊆ cliquesOf n r H`. -/
private lemma exists_max_packing (n r : ℕ) (H : Finset (Finset (Fin n))) :
    ∃ P ⊆ cliquesOf n r H, IsFaceDisjoint r P ∧
      ∀ P' ⊆ cliquesOf n r H, IsFaceDisjoint r P' → P'.card ≤ P.card := by
  classical
  let packs : Finset (Finset (Finset (Fin n))) :=
    (cliquesOf n r H).powerset.filter (IsFaceDisjoint r)
  have hne : packs.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [IsFaceDisjoint]⟩⟩
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image packs Finset.card hne
  refine ⟨P, Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1,
    (Finset.mem_filter.mp hP_mem).2, fun P' hsub hdisj ↦ ?_⟩
  exact hP_max P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdisj⟩)


/-! ### Section 5: Unified Local Bundle for Theorem D2 & Theorem E1 -/

/-- Existence of a maximum face-disjoint packing `P ⊆ Q` inside any family `Q`. -/
private lemma exists_max_packing_family {n r : ℕ} (Q : Finset (Finset (Fin n))) :
    ∃ P ⊆ Q, IsFaceDisjoint r P ∧
      ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card := by
  classical
  let packs : Finset (Finset (Finset (Fin n))) := Q.powerset.filter (IsFaceDisjoint r)
  have hne : packs.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [IsFaceDisjoint]⟩⟩
  obtain ⟨P, hP_mem, hP_max⟩ := Finset.exists_max_image packs Finset.card hne
  exact ⟨P, Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1,
    (Finset.mem_filter.mp hP_mem).2, fun P' hsub hdisj ↦
      hP_max P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdisj⟩)⟩

/-- Unified per-clique action bundle supplying Strategy H (`Hact`), Strategy I (`V1`),
Strategy II-F2 (`V1` + `adaptive` pairing on `heavyF`), Strategy III (`V1 ∪ V2`),
and Theorem E1 (`V1 ∪ V2` + `Hact`) with exact pure-`ℕ` counts. -/
private structure D2LocalBundle {n r : ℕ} (Q P : Finset (Finset (Fin n))) (C : Finset (Fin n)) where
  V1 : Finset (Action n)
  V2 : Finset (Action n)
  Hact : Finset (Action n)
  dum1 : Option (Action n × Action n)
  dumTot : Option (Action n × Action n)
  xpAct : Option (Action n)
  d : ℕ
  heavyF : Finset (Finset (Fin n))
  h0_2 : ℕ
  disj_V1_V2 : Disjoint V1 V2
  Hact_sub_V2 : Hact ⊆ V2
  valid : ∀ a ∈ V1 ∪ V2, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧
    a.add ⊆ Q.biUnion (fun S ↦ S.powersetCard r) ∧ a.rem.card = a.add.card + 1
  rem_disj : ((V1 ∪ V2 : Finset (Action n)) : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem
  heavyF_sub : heavyF ⊆ C.powersetCard r
  disj_V1_heavyF : Disjoint (V1.biUnion Action.rem) heavyF
  V2_rem_sub_heavyF : V2.biUnion Action.rem ⊆ heavyF
  heavyF_char : ∀ e ∈ heavyF,
    ∃ x_C ∉ C, ∃ D_C ⊆ C, 3 ≤ D_C.card ∧
      privOf r P Q C = D_C.image (fun u ↦ insert x_C (C.erase u)) ∧
      ∃ u ∈ D_C, e = C.erase u
  dum1_spec : match dum1 with
    | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ V1, e₀ ∉ a.rem
    | some p => p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2
  dumTot_spec : match dumTot with
    | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ V1 ∪ V2, e₀ ∉ a.rem
    | some p => p.1 ∈ V1 ∪ V2 ∧ p.2 ∈ V1 ∪ V2 ∧ p.1 ≠ p.2
  Hact_keep : ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ Hact, e₀ ∉ a.rem
  xpAct_mem : match xpAct with | none => True | some a => a ∈ V1
  priv_hit : ∀ S ∈ privOf r P Q C, ∀ I ⊆ V1 ∪ V2,
    ∃ e ∈ (C.powersetCard r \ I.biUnion Action.rem) ∪ I.biUnion Action.add, e ∈ S.powersetCard r
  adaptive : ∀ I₁ ⊆ V1, ∀ blk ⊆ heavyF,
    ∃ A : Finset (Action n),
      (∀ a ∈ A, a.owner = C ∧ a.rem ⊆ heavyF ∧
        a.add ⊆ Q.biUnion (fun S ↦ S.powersetCard r) ∧ a.rem.card = a.add.card + 1) ∧
      (A : Set (Action n)).Pairwise (fun a b ↦ Disjoint a.rem b.rem) ∧
      Disjoint (A.biUnion Action.rem) blk ∧
      (dum1.elim True (fun p ↦ ¬ (p.1 ∈ I₁ ∧ p.2 ∈ I₁)) →
        ∃ e₀ ∈ C.powersetCard r, e₀ ∉ I₁.biUnion Action.rem ∧ e₀ ∉ A.biUnion Action.rem) ∧
      (∀ S ∈ privOf r P Q C,
        ∃ e ∈ (C.powersetCard r \ (I₁.biUnion Action.rem ∪ A.biUnion Action.rem)) ∪
              (I₁.biUnion Action.add ∪ A.biUnion Action.add), e ∈ S.powersetCard r) ∧
      h0_2 ≤ 2 * A.card + blk.card + xpAct.elim 0 (fun a ↦ if a ∈ I₁ then 1 else 0)
  d_le_priv : d ≤ (privOf r P Q C).card
  d_le_r1 : d ≤ r + 1
  card_V1 : V1.card = if d = 0 then r + 1 else if d ≤ 2 then r else r + 1 - d
  card_V2 : V2.card = if d ≤ 2 then 0 else d / 2
  card_Hact : Hact.card = if d ≤ 2 then 0 else min (d / 2) (r / 2)
  isSome_dum1 : (if dum1.isSome then (1 : ℕ) else 0) = if d = 0 ∨ d = 2 then 1 else 0
  isSome_dumTot : (if dumTot.isSome then (1 : ℕ) else 0) = if d % 2 = 0 then 1 else 0
  isSome_xpAct : (if xpAct.isSome then (1 : ℕ) else 0) = if 4 ≤ d ∧ d ≤ r ∧ d % 2 = 0 then 1 else 0
  eq_h0_2 : h0_2 = if d ≤ 2 then 0 else min (d - 1) (2 * (r / 2))

private lemma exists_d2_local_bundle {n r : ℕ} (hr : 6 ≤ r)
    (Q P : Finset (Finset (Fin n))) (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {C : Finset (Fin n)} (hCP : C ∈ P) :
    Nonempty (D2LocalBundle (r := r) Q P C) := by
  classical
  let H := Q.biUnion fun S ↦ S.powersetCard r
  have hC_card : C.card = r + 1 := hQ_card C (hP_sub hCP)
  have h_erase_mem : ∀ u ∈ C, C.erase u ∈ C.powersetCard r := fun u hu ↦
    Finset.mem_powersetCard.mpr ⟨Finset.erase_subset u C, by rw [Finset.card_erase_of_mem hu, hC_card]; omega⟩
  have h_erase_inj : ∀ u₁ ∈ C, ∀ u₂ ∈ C, C.erase u₁ = C.erase u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have : u₁ ∈ C.erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
    rw [← heq] at this
    exact (Finset.mem_erase.mp this).1 rfl
  let mkSing : Fin n → Action n := fun u ↦ { owner := C, rem := {C.erase u}, add := ∅ }
  rcases privOf_classify (by omega) P Q hQ_card hP_sub hP_disj hP_max hCP with
    hempty | ⟨hpriv_ne, u₀, hu₀C, htype1⟩ | ⟨x_C, hxC, D_C, hD_sub, hD_ge2, hpriv_eq⟩
  · -- Type 0 (`d = 0`): all `r + 1` singletons in `V1`, 1 dummy edge
    let V1 : Finset (Action n) := C.image mkSing
    have hV1_card : V1.card = r + 1 := by
      rw [Finset.card_image_of_injOn, hC_card]
      intro u₁ hu₁ u₂ hu₂ heq
      exact h_erase_inj u₁ hu₁ u₂ hu₂ (Finset.singleton_injective (congrArg Action.rem heq))
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < V1.card)
    have hV1_valid : ∀ a ∈ V1, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u hu), Finset.empty_subset H, by simp [mkSing]⟩
    have hV1_disj : (V1 : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq; apply hab
      have := h_erase_inj u₁ hu₁ u₂ hu₂ heq; subst this; rfl
    refine ⟨{
      V1 := V1, V2 := ∅, Hact := ∅,
      dum1 := some (a₁, a₂), dumTot := some (a₁, a₂), xpAct := none,
      d := 0, heavyF := ∅, h0_2 := 0,
      disj_V1_V2 := Finset.disjoint_empty_right V1,
      Hact_sub_V2 := Finset.Subset.refl _,
      valid := by simpa using hV1_valid,
      rem_disj := by simpa using hV1_disj,
      heavyF_sub := Finset.empty_subset _,
      disj_V1_heavyF := Finset.disjoint_empty_right _,
      V2_rem_sub_heavyF := by simp,
      heavyF_char := by simp,
      dum1_spec := ⟨ha₁, ha₂, ha12⟩,
      dumTot_spec := ⟨by simp [ha₁], by simp [ha₂], ha12⟩,
      Hact_keep := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        exact ⟨C.erase u, h_erase_mem u hu, by simp⟩,
      xpAct_mem := trivial,
      priv_hit := fun S hS ↦ by rw [hempty] at hS; exact False.elim (Finset.notMem_empty S hS),
      adaptive := fun I₁ hI₁ blk _ ↦ by
        refine ⟨∅, by simp, by simp, by simp, ?_, fun S hS ↦ by rw [hempty] at hS; exact False.elim (Finset.notMem_empty S hS), by simp⟩
        intro hnotboth
        have hor : a₁ ∉ I₁ ∨ a₂ ∉ I₁ := by tauto
        rcases hor with hnot | hnot
        · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [(hV1_valid a₁ ha₁).2.2.2]; omega)
          refine ⟨e₀, (hV1_valid a₁ ha₁).2.1 he₀, ?_, by simp⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨b, hbI, heb⟩
          exact Finset.disjoint_left.mp (hV1_disj ha₁ (hI₁ hbI) (fun h ↦ hnot (h ▸ hbI))) he₀ heb
        · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [(hV1_valid a₂ ha₂).2.2.2]; omega)
          refine ⟨e₀, (hV1_valid a₂ ha₂).2.1 he₀, ?_, by simp⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨b, hbI, heb⟩
          exact Finset.disjoint_left.mp (hV1_disj ha₂ (hI₁ hbI) (fun h ↦ hnot (h ▸ hbI))) he₀ heb,
      d_le_priv := Nat.zero_le _,
      d_le_r1 := Nat.zero_le _,
      card_V1 := by simpa using hV1_card,
      card_V2 := by simp,
      card_Hact := by simp,
      isSome_dum1 := by simp,
      isSome_dumTot := by simp,
      isSome_xpAct := by simp,
      eq_h0_2 := by simp
    }⟩
  · -- Type 1 (`d = 1`): keep `C.erase u₀`, `r` singletons on `C.erase u₀`
    let V1 : Finset (Action n) := (C.erase u₀).image mkSing
    have hV1_card : V1.card = r := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem hu₀C, hC_card]; omega
      · intro u₁ hu₁ u₂ hu₂ heq
        exact h_erase_inj u₁ (Finset.mem_of_mem_erase hu₁) u₂ (Finset.mem_of_mem_erase hu₂)
          (Finset.singleton_injective (congrArg Action.rem heq))
    have hV1_valid : ∀ a ∈ V1, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u (Finset.mem_of_mem_erase hu)),
        Finset.empty_subset H, by simp [mkSing]⟩
    have hV1_disj : (V1 : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq; apply hab
      have := h_erase_inj u₁ (Finset.mem_of_mem_erase hu₁) u₂ (Finset.mem_of_mem_erase hu₂) heq
      subst this; rfl
    have hkeep : ∀ a ∈ V1, C.erase u₀ ∉ a.rem := by
      intro a ha hea
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rw [Finset.mem_singleton] at hea
      exact (Finset.mem_erase.mp hu).1 (h_erase_inj u₀ hu₀C u (Finset.mem_of_mem_erase hu) hea).symm
    refine ⟨{
      V1 := V1, V2 := ∅, Hact := ∅,
      dum1 := none, dumTot := none, xpAct := none,
      d := 1, heavyF := ∅, h0_2 := 0,
      disj_V1_V2 := Finset.disjoint_empty_right V1,
      Hact_sub_V2 := Finset.Subset.refl _,
      valid := by simpa using hV1_valid,
      rem_disj := by simpa using hV1_disj,
      heavyF_sub := Finset.empty_subset _,
      disj_V1_heavyF := Finset.disjoint_empty_right _,
      V2_rem_sub_heavyF := by simp,
      heavyF_char := by simp,
      dum1_spec := ⟨C.erase u₀, h_erase_mem u₀ hu₀C, hkeep⟩,
      dumTot_spec := ⟨C.erase u₀, h_erase_mem u₀ hu₀C, by simpa using hkeep⟩,
      Hact_keep := ⟨C.erase u₀, h_erase_mem u₀ hu₀C, by simp⟩,
      xpAct_mem := trivial,
      priv_hit := fun S hS I hI ↦ by
        refine ⟨C.erase u₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u₀ hu₀C, ?_⟩), htype1 S hS⟩
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
        exact hkeep a (by simpa using hI haI) hea,
      adaptive := fun I₁ hI₁ blk _ ↦ by
        have hnotI : C.erase u₀ ∉ I₁.biUnion Action.rem := by
          intro hrem; rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩; exact hkeep a (hI₁ haI) hea
        refine ⟨∅, by simp, by simp, by simp, fun _ ↦ ⟨C.erase u₀, h_erase_mem u₀ hu₀C, hnotI, by simp⟩,
          fun S hS ↦ ⟨C.erase u₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u₀ hu₀C, by simp [hnotI]⟩),
            htype1 S hS⟩, by simp⟩,
      d_le_priv := Finset.card_pos.mpr hpriv_ne,
      d_le_r1 := by omega,
      card_V1 := by simpa using hV1_card,
      card_V2 := by simp,
      card_Hact := by simp,
      isSome_dum1 := by simp,
      isSome_dumTot := by simp,
      isSome_xpAct := by simp,
      eq_h0_2 := by simp
    }⟩
  · -- Type 2 (`d_C = D_C.card ≥ 2`): split into `d_C = 2` (light) vs `d_C ≥ 3` (heavy)!
    let d_C : ℕ := D_C.card
    have hd_le : d_C ≤ r + 1 := (Finset.card_le_card hD_sub).trans (le_of_eq hC_card)
    have hpriv_card : (privOf r P Q C).card = d_C := by
      rw [hpriv_eq, Finset.card_image_of_injOn]
      intro u₁ hu₁ u₂ hu₂ heq
      exact (swap_unique (hD_sub hu₁) hxC (hD_sub hu₂) hxC heq).1
    let mkPair : Finset (Fin n) → Action n := fun p ↦
      { owner := C, rem := p.image (fun u ↦ C.erase u), add := {insert x_C (C \ p)} }
    have htop_hits : ∀ {p : Finset (Fin n)}, p.card = 2 → p ⊆ D_C → ∀ u ∈ p,
        insert x_C (C \ p) ∈ (insert x_C (C.erase u)).powersetCard r := by
      intro p hp_card hp_sub u hup
      rw [Finset.mem_powersetCard]
      have hp_sub_C : p ⊆ C := hp_sub.trans hD_sub
      constructor
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_insert_self z _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_sdiff.mp hz').2 (h ▸ hup), (Finset.mem_sdiff.mp hz').1⟩)
      · have hx_not : x_C ∉ C \ p := fun h ↦ hxC (Finset.mem_sdiff.mp h).1
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_sdiff_of_subset hp_sub_C, hC_card, hp_card]
        omega
    have htop_in_H : ∀ {p : Finset (Fin n)}, p.card = 2 → p ⊆ D_C → insert x_C (C \ p) ∈ H := by
      intro p hp_card hp_sub
      obtain ⟨u, hup⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      have hS_priv : insert x_C (C.erase u) ∈ privOf r P Q C := by
        rw [hpriv_eq]; exact Finset.mem_image_of_mem _ (hp_sub hup)
      have hS_Q : insert x_C (C.erase u) ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS_priv).1).1
      exact Finset.mem_biUnion.mpr ⟨insert x_C (C.erase u), hS_Q, htop_hits hp_card hp_sub u hup⟩
    have hmkPair_inj : ∀ {ps : Finset (Finset (Fin n))}, (∀ p ∈ ps, p ⊆ D_C) → Set.InjOn mkPair ps := by
      intro ps hps p₁ hp₁ p₂ hp₂ heq
      have hrem : p₁.image (fun u ↦ C.erase u) = p₂.image (fun u ↦ C.erase u) := congrArg Action.rem heq
      ext u
      constructor
      · intro hu
        have hmem : C.erase u ∈ p₂.image (fun v ↦ C.erase v) := hrem ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hv_eq⟩
        exact (h_erase_inj v (hD_sub (hps p₂ hp₂ hv)) u (hD_sub (hps p₁ hp₁ hu)) hv_eq) ▸ hv
      · intro hu
        have hmem : C.erase u ∈ p₁.image (fun v ↦ C.erase v) := hrem.symm ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hv_eq⟩
        exact (h_erase_inj v (hD_sub (hps p₁ hp₁ hv)) u (hD_sub (hps p₂ hp₂ hu)) hv_eq) ▸ hv
    have hmkSing_inj : Set.InjOn mkSing ((C \ D_C : Finset (Fin n)) : Set (Fin n)) := fun u₁ hu₁ u₂ hu₂ heq ↦
      h_erase_inj u₁ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₁)).1
        u₂ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₂)).1
        (Finset.singleton_injective (congrArg Action.rem heq))
    let p_C : ℕ := d_C / 2
    obtain ⟨pairs, hpairs_card, hpairs_mem, hpairs_disj⟩ := exists_disjoint_pairs p_C D_C (by omega : 2 * p_C ≤ D_C.card)
    let usedD : Finset (Fin n) := pairs.biUnion id
    have husedD_sub : usedD ⊆ D_C := fun u hu ↦ by
      rcases Finset.mem_biUnion.mp hu with ⟨p, hp, hup⟩; exact (hpairs_mem p hp).2 hup
    have husedD_card : usedD.card = 2 * p_C := by
      change (pairs.biUnion fun p ↦ p).card = 2 * p_C
      rw [Finset.card_biUnion hpairs_disj]
      rw [Finset.sum_congr rfl fun p hp ↦ (hpairs_mem p hp).1, Finset.sum_const, smul_eq_mul, hpairs_card, mul_comm]
    let V_pair : Finset (Action n) := pairs.image mkPair
    let V_sing : Finset (Action n) := (C \ D_C).image mkSing
    have hV_pair_card : V_pair.card = p_C := by
      rw [Finset.card_image_of_injOn (hmkPair_inj fun p hp ↦ (hpairs_mem p hp).2), hpairs_card]
    have hV_sing_card : V_sing.card = r + 1 - d_C := by
      rw [Finset.card_image_of_injOn hmkSing_inj, Finset.card_sdiff_of_subset hD_sub, hC_card]
    have hV_disj : Disjoint V_pair V_sing := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨u, _, heq⟩
      exact Finset.singleton_ne_empty _ (congrArg Action.add heq).symm
    have hVtot_valid : ∀ a ∈ V_sing ∪ V_pair,
        a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
      intro a ha
      rcases Finset.mem_union.mp ha with haS | haP
      · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
        exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u (Finset.mem_sdiff.mp hu).1),
          Finset.empty_subset H, by simp [mkSing]⟩
      · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
        refine ⟨rfl, ?_, Finset.singleton_subset_iff.mpr (htop_in_H (hpairs_mem p hp).1 (hpairs_mem p hp).2), ?_⟩
        · intro e he; rcases Finset.mem_image.mp he with ⟨u, hup, rfl⟩
          exact h_erase_mem u (hD_sub ((hpairs_mem p hp).2 hup))
        · rw [Finset.card_image_of_injOn, (hpairs_mem p hp).1, Finset.card_singleton]
          intro u₁ hu₁ u₂ hu₂ heq
          exact h_erase_inj u₁ (hD_sub ((hpairs_mem p hp).2 hu₁)) u₂ (hD_sub ((hpairs_mem p hp).2 hu₂)) heq
    have hVtot_rem_disj : ((V_sing ∪ V_pair : Finset (Action n)) : Set (Action n)).Pairwise
        fun a b ↦ Disjoint a.rem b.rem := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with haS | haP <;>
      rcases Finset.mem_union.mp hb with hbS | hbP
      · rcases Finset.mem_image.mp haS with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hbS with ⟨u₂, hu₂, rfl⟩
        rw [Finset.disjoint_singleton]
        intro heq; exact hab (by rw [h_erase_inj u₁ (Finset.mem_sdiff.mp hu₁).1 u₂ (Finset.mem_sdiff.mp hu₂).1 heq])
      · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hbP with ⟨p, hp, rfl⟩
        rw [Finset.disjoint_left]; intro e heS heP
        rw [Finset.mem_singleton] at heS; subst heS
        rcases Finset.mem_image.mp heP with ⟨v, hv, heq⟩
        exact (Finset.mem_sdiff.mp hu).2 (h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) u (Finset.mem_sdiff.mp hu).1 heq ▸ (hpairs_mem p hp).2 hv)
      · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hbS with ⟨u, hu, rfl⟩
        rw [Finset.disjoint_right]; intro e heS heP
        rw [Finset.mem_singleton] at heS; subst heS
        rcases Finset.mem_image.mp heP with ⟨v, hv, heq⟩
        exact (Finset.mem_sdiff.mp hu).2 (h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) u (Finset.mem_sdiff.mp hu).1 heq ▸ (hpairs_mem p hp).2 hv)
      · rcases Finset.mem_image.mp haP with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hbP with ⟨p₂, hp₂, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h ↦ hab (by subst h; rfl)
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨u₂, hu₂, heq⟩
        exact Finset.disjoint_left.mp (hpairs_disj hp₁ hp₂ hpne) hu₁
          (h_erase_inj u₂ (hD_sub ((hpairs_mem p₂ hp₂).2 hu₂)) u₁ (hD_sub ((hpairs_mem p₁ hp₁).2 hu₁)) heq ▸ hu₂)
    have hVtot_priv_hit : ∀ S ∈ privOf r P Q C, ∀ I ⊆ V_sing ∪ V_pair,
        ∃ e ∈ (C.powersetCard r \ I.biUnion Action.rem) ∪ I.biUnion Action.add, e ∈ S.powersetCard r := by
      intro S hS I hI
      rw [hpriv_eq] at hS
      rcases Finset.mem_image.mp hS with ⟨u, huD, rfl⟩
      have huC : u ∈ C := hD_sub huD
      have hface_hits : C.erase u ∈ (insert x_C (C.erase u)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩
      by_cases hu_used : u ∈ usedD
      · rcases Finset.mem_biUnion.mp hu_used with ⟨p, hp, hup⟩
        by_cases hpinI : mkPair p ∈ I
        · exact ⟨insert x_C (C \ p), Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨mkPair p, hpinI, Finset.mem_singleton_self _⟩),
            htop_hits (hpairs_mem p hp).1 (hpairs_mem p hp).2 u hup⟩
        · refine ⟨C.erase u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u huC, ?_⟩), hface_hits⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
          rcases Finset.mem_union.mp (hI haI) with haS | haP
          · rcases Finset.mem_image.mp haS with ⟨v, hv, rfl⟩
            rw [Finset.mem_singleton] at hea
            exact (Finset.mem_sdiff.mp hv).2 (h_erase_inj u huC v (Finset.mem_sdiff.mp hv).1 hea ▸ huD)
          · rcases Finset.mem_image.mp haP with ⟨p', hp', rfl⟩
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            have hvu := h_erase_inj v (hD_sub ((hpairs_mem p' hp').2 hv)) u huC heq
            have hp_eq : p' = p := by
              by_contra hpne; exact Finset.disjoint_left.mp (hpairs_disj hp' hp hpne) (hvu ▸ hv) hup
            exact hpinI (hp_eq ▸ haI)
      · refine ⟨C.erase u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u huC, ?_⟩), hface_hits⟩
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
        rcases Finset.mem_union.mp (hI haI) with haS | haP
        · rcases Finset.mem_image.mp haS with ⟨v, hv, rfl⟩
          rw [Finset.mem_singleton] at hea
          exact (Finset.mem_sdiff.mp hv).2 (h_erase_inj u huC v (Finset.mem_sdiff.mp hv).1 hea ▸ huD)
        · rcases Finset.mem_image.mp haP with ⟨p', hp', rfl⟩
          rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
          exact hu_used (Finset.mem_biUnion.mpr ⟨p', hp',
            h_erase_inj v (hD_sub ((hpairs_mem p' hp').2 hv)) u huC heq ▸ hv⟩)
    by_cases hd2 : d_C = 2
    · -- Light Type 2 (`d_C = 2`): put ALL of `V_sing ∪ V_pair` into `V1`, `V2 = ∅`, `heavyF = ∅`!
      let V1 := V_sing ∪ V_pair
      have hV1_card : V1.card = r := by
        rw [Finset.card_union_of_disjoint hV_disj.symm, hV_sing_card, hV_pair_card]; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < V1.card)
      refine ⟨{
        V1 := V1, V2 := ∅, Hact := ∅,
        dum1 := some (a₁, a₂), dumTot := some (a₁, a₂), xpAct := none,
        d := 2, heavyF := ∅, h0_2 := 0,
        disj_V1_V2 := Finset.disjoint_empty_right V1,
        Hact_sub_V2 := Finset.Subset.refl _,
        valid := by simpa [V1] using hVtot_valid,
        rem_disj := by simpa [V1] using hVtot_rem_disj,
        heavyF_sub := Finset.empty_subset _,
        disj_V1_heavyF := Finset.disjoint_empty_right _,
        V2_rem_sub_heavyF := by simp,
        heavyF_char := by simp,
        dum1_spec := ⟨ha₁, ha₂, ha12⟩,
        dumTot_spec := ⟨by simp [ha₁], by simp [ha₂], ha12⟩,
        Hact_keep := by
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
          exact ⟨C.erase u, h_erase_mem u hu, by simp⟩,
        xpAct_mem := trivial,
        priv_hit := fun S hS I hI ↦ hVtot_priv_hit S hS I (by simpa [V1] using hI),
        adaptive := fun I₁ hI₁ blk _ ↦ by
          refine ⟨∅, by simp, by simp, by simp, ?_, ?_, by simp⟩
          · intro hnotboth
            have hor : a₁ ∉ I₁ ∨ a₂ ∉ I₁ := by tauto
            rcases hor with hnot | hnot
            · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [(hVtot_valid a₁ ha₁).2.2.2]; omega)
              refine ⟨e₀, (hVtot_valid a₁ ha₁).2.1 he₀, ?_, by simp⟩
              intro hrem
              rcases Finset.mem_biUnion.mp hrem with ⟨b, hbI, heb⟩
              exact Finset.disjoint_left.mp (hVtot_rem_disj ha₁ (hI₁ hbI) (fun h ↦ hnot (h ▸ hbI))) he₀ heb
            · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [(hVtot_valid a₂ ha₂).2.2.2]; omega)
              refine ⟨e₀, (hVtot_valid a₂ ha₂).2.1 he₀, ?_, by simp⟩
              intro hrem
              rcases Finset.mem_biUnion.mp hrem with ⟨b, hbI, heb⟩
              exact Finset.disjoint_left.mp (hVtot_rem_disj ha₂ (hI₁ hbI) (fun h ↦ hnot (h ▸ hbI))) he₀ heb
          · intro S hS
            simpa using hVtot_priv_hit S hS I₁ hI₁,
        d_le_priv := by omega,
        d_le_r1 := by omega,
        card_V1 := by simpa using hV1_card,
        card_V2 := by simp,
        card_Hact := by simp,
        isSome_dum1 := by simp,
        isSome_dumTot := by simp,
        isSome_xpAct := by simp,
        eq_h0_2 := by simp
      }⟩
    · -- Heavy Type 2 (`3 ≤ d_C ≤ r + 1`): `V1 = V_sing`, `V2 = V_pair`, `heavyF = D_C.image (C.erase ·)`!
      have hd3 : 3 ≤ d_C := by omega
      let heavyF : Finset (Finset (Fin n)) := D_C.image fun u ↦ C.erase u
      have hheavyF_sub : heavyF ⊆ C.powersetCard r := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩; exact h_erase_mem u (hD_sub hu)
      have hheavyF_card : heavyF.card = d_C := by
        rw [Finset.card_image_of_injOn]
        intro u₁ hu₁ u₂ hu₂ heq; exact h_erase_inj u₁ (hD_sub hu₁) u₂ (hD_sub hu₂) heq
      have hdisj_V1_heavyF : Disjoint (V_sing.biUnion Action.rem) heavyF := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_biUnion.mp he1 with ⟨a, ha, hea⟩
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rw [Finset.mem_singleton] at hea; subst hea
        rcases Finset.mem_image.mp he2 with ⟨v, hv, heq⟩
        exact (Finset.mem_sdiff.mp hu).2 (h_erase_inj v (hD_sub hv) u (Finset.mem_sdiff.mp hu).1 heq ▸ hv)
      have hV2_sub_heavyF : V_pair.biUnion Action.rem ⊆ heavyF := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨a, ha, hea⟩
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hea with ⟨u, hup, rfl⟩
        exact Finset.mem_image_of_mem _ ((hpairs_mem p hp).2 hup)
      have hheavyF_char : ∀ e ∈ heavyF,
          ∃ x_C' ∉ C, ∃ D_C' ⊆ C, 3 ≤ D_C'.card ∧
            privOf r P Q C = D_C'.image (fun u ↦ insert x_C' (C.erase u)) ∧
            ∃ u ∈ D_C', e = C.erase u := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        exact ⟨x_C, hxC, D_C, hD_sub, hd3, hpriv_eq, u, hu, rfl⟩
      -- Strategy H subset `Hact ⊆ V_pair` of size `min p_C (r / 2)` keeping at least one face of `C`
      have hex_Hact : ∃ Hact ⊆ V_pair, Hact.card = min p_C (r / 2) ∧
          ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ Hact, e₀ ∉ a.rem := by
        by_cases hple : p_C ≤ r / 2
        · refine ⟨V_pair, Finset.Subset.refl _, by rw [hV_pair_card, min_eq_left hple], ?_⟩
          obtain ⟨uk, huk⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset (husedD_sub.trans hD_sub), hC_card, husedD_card]; omega : 0 < (C \ usedD).card)
          refine ⟨C.erase uk, h_erase_mem uk (Finset.mem_sdiff.mp huk).1, ?_⟩
          intro a ha hea
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
          exact (Finset.mem_sdiff.mp huk).2 (Finset.mem_biUnion.mpr ⟨p, hp,
            h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk (Finset.mem_sdiff.mp huk).1 heq ▸ hv⟩)
        · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [hV_pair_card]; omega : 0 < V_pair.card)
          refine ⟨V_pair.erase a₀, Finset.erase_subset _ _, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem ha₀, hV_pair_card, min_eq_right (by omega)]; omega
          · rcases Finset.mem_image.mp ha₀ with ⟨p₀, hp₀, rfl⟩
            obtain ⟨uk, huk⟩ := Finset.card_pos.mp (by rw [(hpairs_mem p₀ hp₀).1]; omega : 0 < p₀.card)
            refine ⟨C.erase uk, h_erase_mem uk (hD_sub ((hpairs_mem p₀ hp₀).2 huk)), ?_⟩
            intro a ha hea
            have hne := (Finset.mem_erase.mp ha).1
            rcases Finset.mem_image.mp (Finset.mem_erase.mp ha).2 with ⟨p, hp, rfl⟩
            have hpne : p ≠ p₀ := fun h ↦ hne (h ▸ rfl)
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            exact Finset.disjoint_left.mp (hpairs_disj hp hp₀ hpne)
              (h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk (hD_sub ((hpairs_mem p₀ hp₀).2 huk)) heq ▸ hv) huk
      obtain ⟨Hact, hHact_sub, hHact_card, hHact_keep⟩ := hex_Hact
      -- Dummy edge for Strategy III (`none` if `d_C` odd, `some (a₁, a₂)` if `d_C` even)
      have hex_dumTot : ∃ dumTot : Option (Action n × Action n),
          (if dumTot.isSome then (1 : ℕ) else 0) = (if d_C % 2 = 0 then 1 else 0) ∧
          (match dumTot with
            | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ V_sing ∪ V_pair, e₀ ∉ a.rem
            | some p => p.1 ∈ V_sing ∪ V_pair ∧ p.2 ∈ V_sing ∪ V_pair ∧ p.1 ≠ p.2) := by
        by_cases heven : d_C % 2 = 0
        · have hcard : (V_sing ∪ V_pair).card = (r + 1 - d_C) + p_C := by
            rw [Finset.card_union_of_disjoint hV_disj.symm, hV_sing_card, hV_pair_card]
          obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (V_sing ∪ V_pair).card)
          exact ⟨some (a₁, a₂), by simp [heven], ⟨ha₁, ha₂, ha12⟩⟩
        · refine ⟨none, by simp [heven], ?_⟩
          obtain ⟨uk, huk⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset husedD_sub, husedD_card]; omega : 0 < (D_C \ usedD).card)
          have hukD := (Finset.mem_sdiff.mp huk).1
          refine ⟨C.erase uk, h_erase_mem uk (hD_sub hukD), ?_⟩
          intro a ha hea
          rcases Finset.mem_union.mp ha with haS | haP
          · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
            rw [Finset.mem_singleton] at hea
            exact (Finset.mem_sdiff.mp hu).2 (h_erase_inj uk (hD_sub hukD) u (Finset.mem_sdiff.mp hu).1 hea ▸ hukD)
          · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            exact (Finset.mem_sdiff.mp huk).2 (Finset.mem_biUnion.mpr ⟨p, hp,
              h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk (hD_sub hukD) heq ▸ hv⟩)
      obtain ⟨dumTot, hdumTot_isSome, hdumTot_spec⟩ := hex_dumTot
      -- Designated singleton `xpAct` when `4 ≤ d_C ≤ r` even
      have hex_xp : ∃ xpAct : Option (Action n),
          (if xpAct.isSome then (1 : ℕ) else 0) = (if 4 ≤ d_C ∧ d_C ≤ r ∧ d_C % 2 = 0 then 1 else 0) ∧
          (match xpAct with
            | none => True
            | some a => a ∈ V_sing ∧ ∃ u_star ∈ C \ D_C, a = mkSing u_star) := by
        by_cases hcond : 4 ≤ d_C ∧ d_C ≤ r ∧ d_C % 2 = 0
        · obtain ⟨u_star, hu_star⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset hD_sub, hC_card]; omega : 0 < (C \ D_C).card)
          exact ⟨some (mkSing u_star), by simp [hcond], ⟨Finset.mem_image_of_mem mkSing hu_star, u_star, hu_star, rfl⟩⟩
        · exact ⟨none, by simp [hcond], trivial⟩
      obtain ⟨xpAct, hxp_isSome, hxp_spec⟩ := hex_xp
      -- Helper: building adaptive pair set from `k` disjoint pairs inside `availU ⊆ D_C \ blkU`
      have build_adapt : ∀ (I₁ : Finset (Action n)) (hI₁ : I₁ ⊆ V_sing)
          (blk : Finset (Finset (Fin n))) (hblk : blk ⊆ heavyF),
          ∃ A : Finset (Action n),
            (∀ a ∈ A, a.owner = C ∧ a.rem ⊆ heavyF ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1) ∧
            (A : Set (Action n)).Pairwise (fun a b ↦ Disjoint a.rem b.rem) ∧
            Disjoint (A.biUnion Action.rem) blk ∧
            (∃ e₀ ∈ C.powersetCard r, e₀ ∉ I₁.biUnion Action.rem ∧ e₀ ∉ A.biUnion Action.rem) ∧
            (∀ S ∈ privOf r P Q C,
              ∃ e ∈ (C.powersetCard r \ (I₁.biUnion Action.rem ∪ A.biUnion Action.rem)) ∪
                    (I₁.biUnion Action.add ∪ A.biUnion Action.add), e ∈ S.powersetCard r) ∧
            min (d_C - 1) (2 * (r / 2)) ≤
              2 * A.card + blk.card + xpAct.elim 0 (fun a ↦ if a ∈ I₁ then 1 else 0) := by
        intro I₁ hI₁ blk hblk
        let blkU : Finset (Fin n) := D_C.filter fun u ↦ C.erase u ∈ blk
        have hblkU_sub : blkU ⊆ D_C := Finset.filter_subset _ D_C
        have hblkU_img : blkU.image (fun u ↦ C.erase u) = blk := by
          ext e
          simp only [Finset.mem_image, blkU, Finset.mem_filter]
          constructor
          · rintro ⟨u, ⟨_, he⟩, rfl⟩; exact he
          · intro he
            rcases Finset.mem_image.mp (hblk he) with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨hu, he⟩, rfl⟩
        have hblkU_card : blkU.card = blk.card := by
          rw [← hblkU_img, Finset.card_image_of_injOn]
          intro u₁ hu₁ u₂ hu₂ heq; exact h_erase_inj u₁ (hD_sub (hblkU_sub hu₁)) u₂ (hD_sub (hblkU_sub hu₂)) heq
        let availU : Finset (Fin n) := D_C \ blkU
        have havail_sub : availU ⊆ D_C := Finset.sdiff_subset
        have havail_card : availU.card = d_C - blk.card := by
          rw [Finset.card_sdiff_of_subset hblkU_sub, hblkU_card]
        have hblk_le_d : blk.card ≤ d_C := by
          rw [← hheavyF_card]; exact Finset.card_le_card hblk
        -- Decide exact pair count `k` so `C` ALWAYS keeps a face AND `h0_2 ≤ 2k + blk.card + x_del`!
        let xDel : ℕ := xpAct.elim 0 (fun a ↦ if a ∈ I₁ then 1 else 0)
        have hchoose_k : ∃ k : ℕ, 2 * k ≤ availU.card ∧
            (2 * k < availU.card ∨ blkU.Nonempty ∨
              ∃ u_star ∈ C \ D_C, mkSing u_star ∉ I₁) ∧
            min (d_C - 1) (2 * (r / 2)) ≤ 2 * k + blk.card + xDel := by
          by_cases hblk_ne : blkU.Nonempty
          · refine ⟨availU.card / 2, by omega, Or.inr (Or.inl hblk_ne), ?_⟩
            have : 1 ≤ blk.card := by rw [← hblkU_card]; exact Finset.card_pos.mpr hblk_ne
            omega
          · have hblk0 : blk.card = 0 := by
              rw [← hblkU_card, Finset.card_eq_zero]; exact Finset.not_nonempty_iff_eq_empty.mp hblk_ne
            by_cases hodd : d_C % 2 = 1
            · exact ⟨d_C / 2, by omega, Or.inl (by omega), by omega⟩
            · by_cases hle_r : d_C ≤ r
              · -- `4 ≤ d_C ≤ r` even: `xpAct = some (mkSing u_star)`!
                have hcond : 4 ≤ d_C ∧ d_C ≤ r ∧ d_C % 2 = 0 := by omega
                have hxp_some : xpAct.isSome = true := by
                  have := hxp_isSome; simp only [hcond, and_self, ↓reduceIte] at this
                  cases hxp : xpAct <;> simp [hxp] at this ⊢
                cases hxp : xpAct with
                | none => simp [hxp] at hxp_some
                | some a =>
                  rw [hxp] at hxp_spec
                  rcases hxp_spec with ⟨_, u_star, hu_star, rfl⟩
                  by_cases hin : mkSing u_star ∈ I₁
                  · refine ⟨d_C / 2 - 1, by omega, Or.inl (by omega), ?_⟩
                    have hx1 : xDel = 1 := by simp [xDel, hxp, hin]
                    omega
                  · refine ⟨d_C / 2, by omega, Or.inr (Or.inr ⟨u_star, hu_star, hin⟩), ?_⟩
                    omega
              · -- `d_C = r + 1` even (`r` odd): take `r / 2 = d_C / 2 - 1` pairs!
                exact ⟨r / 2, by omega, Or.inl (by omega), by omega⟩
        obtain ⟨k, hk_le, hk_keep, hk_bound⟩ := hchoose_k
        obtain ⟨ps, hps_card, hps_mem, hps_disj⟩ := exists_disjoint_pairs k availU hk_le
        let A : Finset (Action n) := ps.image mkPair
        have hA_card : A.card = k := by
          rw [Finset.card_image_of_injOn (hmkPair_inj fun p hp ↦ (hps_mem p hp).2.trans havail_sub), hps_card]
        let usedA : Finset (Fin n) := ps.biUnion id
        have husedA_sub : usedA ⊆ availU := fun u hu ↦ by
          rcases Finset.mem_biUnion.mp hu with ⟨p, hp, hup⟩; exact (hps_mem p hp).2 hup
        have husedA_card : usedA.card = 2 * k := by
          change (ps.biUnion fun p ↦ p).card = 2 * k
          rw [Finset.card_biUnion hps_disj, Finset.sum_congr rfl fun p hp ↦ (hps_mem p hp).1,
            Finset.sum_const, smul_eq_mul, hps_card, mul_comm]
        have hA_valid : ∀ a ∈ A, a.owner = C ∧ a.rem ⊆ heavyF ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          have hpD : p ⊆ D_C := (hps_mem p hp).2.trans havail_sub
          refine ⟨rfl, ?_, Finset.singleton_subset_iff.mpr (htop_in_H (hps_mem p hp).1 hpD), ?_⟩
          · intro e he; rcases Finset.mem_image.mp he with ⟨u, hup, rfl⟩; exact Finset.mem_image_of_mem _ (hpD hup)
          · rw [Finset.card_image_of_injOn, (hps_mem p hp).1, Finset.card_singleton]
            intro u₁ hu₁ u₂ hu₂ heq; exact h_erase_inj u₁ (hD_sub (hpD hu₁)) u₂ (hD_sub (hpD hu₂)) heq
        have hA_disj : (A : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨p₂, hp₂, rfl⟩
          have hpne : p₁ ≠ p₂ := fun h ↦ hab (by subst h; rfl)
          rw [Finset.disjoint_left]; intro e he1 he2
          rcases Finset.mem_image.mp he1 with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp he2 with ⟨u₂, hu₂, heq⟩
          exact Finset.disjoint_left.mp (hps_disj hp₁ hp₂ hpne) hu₁
            (h_erase_inj u₂ (hD_sub (havail_sub ((hps_mem p₂ hp₂).2 hu₂)))
              u₁ (hD_sub (havail_sub ((hps_mem p₁ hp₁).2 hu₁))) heq ▸ hu₂)
        have hA_disj_blk : Disjoint (A.biUnion Action.rem) blk := by
          rw [Finset.disjoint_left]
          intro e heA heBlk
          rcases Finset.mem_biUnion.mp heA with ⟨a, ha, hea⟩
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hea with ⟨u, hup, rfl⟩
          have huAvail : u ∈ availU := (hps_mem p hp).2 hup
          exact (Finset.mem_sdiff.mp huAvail).2 (Finset.mem_filter.mpr ⟨havail_sub huAvail, heBlk⟩)
        have hnot_rem_I1_of_D : ∀ u ∈ D_C, C.erase u ∉ I₁.biUnion Action.rem := fun u hu hrem ↦
          Finset.disjoint_left.mp hdisj_V1_heavyF
            (Finset.biUnion_subset_biUnion_of_subset_left _ hI₁ hrem) (Finset.mem_image_of_mem _ hu)
        have hnot_rem_A_of_not_used : ∀ u ∈ C, u ∉ usedA → C.erase u ∉ A.biUnion Action.rem := by
          intro u huC huNot hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
          exact huNot (Finset.mem_biUnion.mpr ⟨p, hp,
            h_erase_inj v (hD_sub (havail_sub ((hps_mem p hp).2 hv))) u huC heq ▸ hv⟩)
        have hkeep_C : ∃ e₀ ∈ C.powersetCard r, e₀ ∉ I₁.biUnion Action.rem ∧ e₀ ∉ A.biUnion Action.rem := by
          rcases hk_keep with hlt | ⟨u, huBlk⟩ | ⟨u_star, hu_star, hnotIn⟩
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
              rw [Finset.card_sdiff_of_subset husedA_sub, husedA_card]; omega : 0 < (availU \ usedA).card)
            have huD : u ∈ D_C := havail_sub (Finset.mem_sdiff.mp hu).1
            exact ⟨C.erase u, h_erase_mem u (hD_sub huD), hnot_rem_I1_of_D u huD,
              hnot_rem_A_of_not_used u (hD_sub huD) (Finset.mem_sdiff.mp hu).2⟩
          · have huD : u ∈ D_C := hblkU_sub huBlk
            have huNot : u ∉ usedA := fun h ↦ (Finset.mem_sdiff.mp (husedA_sub h)).2 huBlk
            exact ⟨C.erase u, h_erase_mem u (hD_sub huD), hnot_rem_I1_of_D u huD,
              hnot_rem_A_of_not_used u (hD_sub huD) huNot⟩
          · have huC : u_star ∈ C := (Finset.mem_sdiff.mp hu_star).1
            have huNotD : u_star ∉ D_C := (Finset.mem_sdiff.mp hu_star).2
            refine ⟨C.erase u_star, h_erase_mem u_star huC, ?_,
              hnot_rem_A_of_not_used u_star huC fun h ↦ huNotD (havail_sub (husedA_sub h))⟩
            intro hrem
            rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
            rcases Finset.mem_image.mp (hI₁ haI) with ⟨v, hv, rfl⟩
            rw [Finset.mem_singleton] at hea
            have hvu := h_erase_inj u_star huC v (Finset.mem_sdiff.mp hv).1 hea
            exact hnotIn (hvu ▸ haI)
        have hpriv_adapt : ∀ S ∈ privOf r P Q C,
            ∃ e ∈ (C.powersetCard r \ (I₁.biUnion Action.rem ∪ A.biUnion Action.rem)) ∪
                  (I₁.biUnion Action.add ∪ A.biUnion Action.add), e ∈ S.powersetCard r := by
          intro S hS
          rw [hpriv_eq] at hS
          rcases Finset.mem_image.mp hS with ⟨u, huD, rfl⟩
          by_cases huU : u ∈ usedA
          · rcases Finset.mem_biUnion.mp huU with ⟨p, hp, hup⟩
            exact ⟨insert x_C (C \ p), Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨mkPair p, Finset.mem_image_of_mem mkPair hp, Finset.mem_singleton_self _⟩)),
              htop_hits (hps_mem p hp).1 ((hps_mem p hp).2.trans havail_sub) u hup⟩
          · refine ⟨C.erase u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u (hD_sub huD), ?_⟩),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem (hD_sub huD), hC_card]; omega⟩⟩
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact hnot_rem_I1_of_D u huD h1
            · exact hnot_rem_A_of_not_used u (hD_sub huD) huU h2
        exact ⟨A, hA_valid, hA_disj, hA_disj_blk, hkeep_C, hpriv_adapt, by rw [hA_card]; exact hk_bound⟩
      have hd1_keep : ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ V_sing, e₀ ∉ a.rem := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < D_C.card)
        refine ⟨C.erase u, h_erase_mem u (hD_sub hu), fun a ha hea ↦ ?_⟩
        exact Finset.disjoint_left.mp hdisj_V1_heavyF
          (Finset.mem_biUnion.mpr ⟨a, ha, hea⟩) (Finset.mem_image_of_mem _ hu)
      refine ⟨{
        V1 := V_sing, V2 := V_pair, Hact := Hact,
        dum1 := none, dumTot := dumTot, xpAct := xpAct,
        d := d_C, heavyF := heavyF, h0_2 := min (d_C - 1) (2 * (r / 2)),
        disj_V1_V2 := hV_disj.symm,
        Hact_sub_V2 := hHact_sub,
        valid := hVtot_valid,
        rem_disj := hVtot_rem_disj,
        heavyF_sub := hheavyF_sub,
        disj_V1_heavyF := hdisj_V1_heavyF,
        V2_rem_sub_heavyF := hV2_sub_heavyF,
        heavyF_char := hheavyF_char,
        dum1_spec := hd1_keep,
        dumTot_spec := hdumTot_spec,
        Hact_keep := hHact_keep,
        xpAct_mem := by
          cases hxp : xpAct with
          | none => trivial
          | some a => rw [hxp] at hxp_spec; exact hxp_spec.1,
        priv_hit := hVtot_priv_hit,
        adaptive := fun I₁ hI₁ blk hblk ↦ by
          obtain ⟨A, h1, h2, h3, h4, h5, h6⟩ := build_adapt I₁ hI₁ blk hblk
          exact ⟨A, h1, h2, h3, fun _ ↦ h4, h5, h6⟩,
        d_le_priv := hpriv_card.ge,
        d_le_r1 := hd_le,
        card_V1 := by rw [hV_sing_card]; split_ifs <;> omega,
        card_V2 := by rw [hV_pair_card]; split_ifs <;> omega,
        card_Hact := by rw [hHact_card]; split_ifs <;> omega,
        isSome_dum1 := by simp; omega,
        isSome_dumTot := hdumTot_isSome,
        isSome_xpAct := hxp_isSome,
        eq_h0_2 := by split_ifs <;> omega
      }⟩

/-- Reusable cardinality helper: applying any pairwise-rem-disjoint family `I` of valid actions
on `T_base = P.biUnion (·.powersetCard r)` with `P.card ≤ I.card` produces a hitting set
`F ⊆ H` of cardinality `≤ r * P.card`. -/
private lemma hitting_set_card_le_of_actions {n r : ℕ}
    (Q P : Finset (Finset (Fin n))) (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (I : Finset (Action n))
    (hI_sub : ∀ a ∈ I, a.rem ⊆ P.biUnion (fun C ↦ C.powersetCard r) ∧
      a.add ⊆ Q.biUnion (fun S ↦ S.powersetCard r) ∧ a.rem.card = a.add.card + 1)
    (hI_disj : (I : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem)
    (hI_ge : P.card ≤ I.card) :
    let T_base := P.biUnion fun C ↦ C.powersetCard r
    let F := (T_base \ I.biUnion Action.rem) ∪ I.biUnion Action.add
    F ⊆ Q.biUnion (fun S ↦ S.powersetCard r) ∧ F.card ≤ r * P.card := by
  classical
  dsimp only
  let H := Q.biUnion fun S ↦ S.powersetCard r
  let T_base := P.biUnion fun C ↦ C.powersetCard r
  let remI := I.biUnion Action.rem
  let addI := I.biUnion Action.add
  have hTbase_sub : T_base ⊆ H := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    exact Finset.mem_biUnion.mpr ⟨C, hP_sub hC, heC⟩
  have hTbase_card : T_base.card = (r + 1) * P.card := by
    rw [Finset.card_biUnion hP_disj]
    have hterm : ∀ C ∈ P, (C.powersetCard r).card = r + 1 := fun C hC ↦ by
      rw [Finset.card_powersetCard, hQ_card C (hP_sub hC)]; simp [Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hremI_sub : remI ⊆ T_base := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨a, haI, hea⟩; exact (hI_sub a haI).1 hea
  have haddI_sub : addI ⊆ H := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨a, haI, hea⟩; exact (hI_sub a haI).2.1 hea
  have hremI_card : remI.card = ∑ a ∈ I, a.rem.card := Finset.card_biUnion hI_disj
  have haddI_card : addI.card ≤ ∑ a ∈ I, a.add.card := Finset.card_biUnion_le
  have hsum_rem : ∑ a ∈ I, a.rem.card = (∑ a ∈ I, a.add.card) + I.card := by
    rw [Finset.sum_congr rfl fun a ha ↦ (hI_sub a ha).2.2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hTbase_sub) haddI_sub, ?_⟩
  change ((T_base \ remI) ∪ addI).card ≤ r * P.card
  have h1 : ((T_base \ remI) ∪ addI).card ≤ (T_base \ remI).card + addI.card := Finset.card_union_le _ _
  have h2 : (T_base \ remI).card = T_base.card - remI.card := Finset.card_sdiff_of_subset hremI_sub
  have h3 : remI.card ≤ T_base.card := Finset.card_le_card hremI_sub
  have hmul : (r + 1) * P.card = r * P.card + P.card := by ring
  omega

/-! ### Section 6: Master Theorem D2 (`exists_d2_pure_cover`) & Theorem E1 (`exists_e1_pure_cover`) -/

/-- Two distinct `(r + 1)`-sets share at most one `r`-face. -/
private lemma share_at_most_one_face {n r : ℕ} {S C e₁ e₂ : Finset (Fin n)}
    (hne : S ≠ C) (hS : S.card = r + 1) (hC : C.card = r + 1)
    (he1S : e₁ ∈ S.powersetCard r) (he1C : e₁ ∈ C.powersetCard r)
    (he2S : e₂ ∈ S.powersetCard r) (he2C : e₂ ∈ C.powersetCard r) : e₁ = e₂ := by
  by_contra hene
  rcases Finset.mem_powersetCard.mp he1S with ⟨h1S, h1c⟩
  rcases Finset.mem_powersetCard.mp he1C with ⟨h1C, _⟩
  rcases Finset.mem_powersetCard.mp he2S with ⟨h2S, h2c⟩
  rcases Finset.mem_powersetCard.mp he2C with ⟨h2C, _⟩
  have hsubS : e₁ ∪ e₂ ⊆ S := Finset.union_subset h1S h2S
  have hsubC : e₁ ∪ e₂ ⊆ C := Finset.union_subset h1C h2C
  have hgt : r < (e₁ ∪ e₂).card := by
    by_contra hle
    have hle' : (e₁ ∪ e₂).card ≤ r := Nat.le_of_not_lt hle
    have h1eq : e₁ = e₁ ∪ e₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have h2eq : e₂ = e₁ ∪ e₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
    exact hene (h1eq.trans h2eq.symm)
  have hS_eq : e₁ ∪ e₂ = S := Finset.eq_of_subset_of_card_le hsubS (by omega)
  have hC_eq : e₁ ∪ e₂ = C := Finset.eq_of_subset_of_card_le hsubC (by omega)
  exact hne (hS_eq.symm.trans hC_eq)

/-- Every bridge `S ∈ (Q \ P) \ privAll` shares an `r`-face with at least 2 packing cliques. -/
private lemma bridge_deg_ge_two {n r : ℕ} (P Q : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {S : Finset (Fin n)} (hS : S ∈ (Q \ P) \ P.biUnion (privOf r P Q)) :
    2 ≤ (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card := by
  classical
  have hS_QP : S ∈ Q \ P := (Finset.mem_sdiff.mp hS).1
  have hS_not_priv : S ∉ P.biUnion (privOf r P Q) := (Finset.mem_sdiff.mp hS).2
  let nbrs := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
  have hnbrs_ne : nbrs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hP'_disj : IsFaceDisjoint r (insert S P) := by
      intro X hX Y hY hne
      rcases Finset.mem_insert.mp hX with rfl | hXP <;>
      rcases Finset.mem_insert.mp hY with rfl | hYP
      · exact False.elim (hne rfl)
      · by_contra hnd; have : Y ∈ nbrs := Finset.mem_filter.mpr ⟨hYP, hnd⟩
        rw [hempty] at this; exact Finset.notMem_empty Y this
      · by_contra hnd; have : X ∈ nbrs := Finset.mem_filter.mpr ⟨hXP, fun h ↦ hnd h.symm⟩
        rw [hempty] at this; exact Finset.notMem_empty X this
      · exact hP_disj hXP hYP hne
    have hle := hP_max (insert S P) (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hS_QP).1, hP_sub⟩) hP'_disj
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hS_QP).2] at hle
    omega
  change 2 ≤ nbrs.card
  by_contra hlt2
  have hcard1 : nbrs.card = 1 := by have := Finset.card_pos.mpr hnbrs_ne; omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨C, hCeq⟩
  have hCP : C ∈ P := (Finset.mem_filter.mp (hCeq ▸ Finset.mem_singleton_self C)).1
  exact hS_not_priv (Finset.mem_biUnion.mpr ⟨C, hCP, Finset.mem_filter.mpr ⟨hS_QP, hCeq⟩⟩)

/-- Reusable Strategy H executor: whenever `P.card ≤ ∑ C ∈ P, (b C).Hact.card`,
applying all heavy-private pair actions `Hact` yields a hitting set `F ⊆ H` of size `≤ r * P.card`. -/
private lemma strategy_H_wins {n r : ℕ} (hr : 6 ≤ r)
    (Q P : Finset (Finset (Fin n))) (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (b : ∀ C ∈ P, D2LocalBundle (r := r) Q P C)
    (hH_ge : P.card ≤ ∑ C ∈ P.attach, (b C.1 C.2).Hact.card) :
    ∃ F ⊆ Q.biUnion (fun S ↦ S.powersetCard r), HitsCliques r F Q ∧ F.card ≤ r * P.card := by
  classical
  let H := Q.biUnion fun S ↦ S.powersetCard r
  let Hall : Finset (Action n) := P.attach.biUnion fun C ↦ (b C.1 C.2).Hact
  have hHall_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦
      Disjoint (b C₁.1 C₁.2).Hact (b C₂.1 C₂.2).Hact := by
    intro C₁ _ C₂ _ hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := ((b C₁.1 C₁.2).valid a (Finset.mem_union_right _ ((b C₁.1 C₁.2).Hact_sub_V2 ha1))).1
    have h2 := ((b C₂.1 C₂.2).valid a (Finset.mem_union_right _ ((b C₂.1 C₂.2).Hact_sub_V2 ha2))).1
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hHall_card : Hall.card = ∑ C ∈ P.attach, (b C.1 C.2).Hact.card :=
    Finset.card_biUnion hHall_disj_P
  have hHall_sub : ∀ a ∈ Hall,
      a.rem ⊆ P.biUnion (fun C ↦ C.powersetCard r) ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨C, _, haC⟩
    have hv := (b C.1 C.2).valid a (Finset.mem_union_right _ ((b C.1 C.2).Hact_sub_V2 haC))
    exact ⟨fun e he ↦ Finset.mem_biUnion.mpr ⟨C.1, C.2, hv.2.1 he⟩, hv.2.2.1, hv.2.2.2⟩
  have hHall_rem_disj : (Hall : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
    intro a ha b' hb hab
    rcases Finset.mem_biUnion.mp ha with ⟨C₁, _, ha1⟩
    rcases Finset.mem_biUnion.mp hb with ⟨C₂, _, hb2⟩
    have ha1' := Finset.mem_union_right (b C₁.1 C₁.2).V1 ((b C₁.1 C₁.2).Hact_sub_V2 ha1)
    have hb2' := Finset.mem_union_right (b C₂.1 C₂.2).V1 ((b C₂.1 C₂.2).Hact_sub_V2 hb2)
    by_cases hCeq : C₁.1 = C₂.1
    · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub
      exact (b C₁.1 C₁.2).rem_disj ha1' hb2' hab
    · exact (hP_disj C₁.2 C₂.2 hCeq).mono ((b C₁.1 C₁.2).valid a ha1').2.1 ((b C₂.1 C₂.2).valid b' hb2').2.1
  have hcard := hitting_set_card_le_of_actions Q P hQ_card hP_sub hP_disj Hall hHall_sub hHall_rem_disj (by omega)
  let T_base := P.biUnion fun C ↦ C.powersetCard r
  let F := (T_base \ Hall.biUnion Action.rem) ∪ Hall.biUnion Action.add
  refine ⟨F, hcard.1, ?_, hcard.2⟩
  intro S hSQ
  by_cases hSP : S ∈ P
  · obtain ⟨e₀, he₀S, he₀_not⟩ := (b S hSP).Hact_keep
    refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
    intro hrem
    rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
    rcases Finset.mem_biUnion.mp ha with ⟨C, _, haC⟩
    by_cases hCS : C.1 = S
    · have hsub : C = ⟨S, hSP⟩ := Subtype.ext hCS; subst hsub; exact he₀_not a haC hea
    · exact Finset.disjoint_left.mp (hP_disj hSP C.2 (Ne.symm hCS)) he₀S
        (((b C.1 C.2).valid a (Finset.mem_union_right _ ((b C.1 C.2).Hact_sub_V2 haC))).2.1 hea)
  · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
    by_cases hS_priv : S ∈ P.biUnion (privOf r P Q)
    · rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
      obtain ⟨e, he_loc, heS⟩ := (b C hCP).priv_hit S hSC (b C hCP).Hact
        ((b C hCP).Hact_sub_V2.trans Finset.subset_union_right)
      refine ⟨e, ?_, heS⟩
      rcases Finset.mem_union.mp he_loc with he_keep | he_add
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
        rcases Finset.mem_biUnion.mp ha with ⟨C', _, haC'⟩
        by_cases hCC' : C'.1 = C
        · have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
          exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩)
        · exact Finset.disjoint_left.mp (hP_disj hCP C'.2 (Ne.symm hCC'))
            (Finset.mem_sdiff.mp he_keep).1
            (((b C'.1 C'.2).valid a (Finset.mem_union_right _ ((b C'.1 C'.2).Hact_sub_V2 haC'))).2.1 hea)
      · rcases Finset.mem_biUnion.mp he_add with ⟨a, haC, hea⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,
          Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, haC⟩, hea⟩)
    · have hSB : S ∈ (Q \ P) \ P.biUnion (privOf r P Q) := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
      by_contra hnot_hit
      apply universal_d0_three_exclusion (by omega) P Q hQ_card hP_sub hP_disj hP_max S hS_QP
        (bridge_deg_ge_two P Q hP_sub hP_disj hP_max hSB)
      intro C hCS
      have hCP : C ∈ P := (Finset.mem_filter.mp hCS).1
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCS).2 with ⟨e, heS, heC⟩
      have he_rem : e ∈ Hall.biUnion Action.rem := by
        by_contra hnr
        exact hnot_hit ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, hnr⟩), heS⟩
      rcases Finset.mem_biUnion.mp he_rem with ⟨a, ha, hea⟩
      rcases Finset.mem_biUnion.mp ha with ⟨C', _, haC'⟩
      have hCC' : C'.1 = C := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj C'.2 hCP hne)
          (((b C'.1 C'.2).valid a (Finset.mem_union_right _ ((b C'.1 C'.2).Hact_sub_V2 haC'))).2.1 hea) heC
      have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
      have he_hf : e ∈ (b C hCP).heavyF := (b C hCP).V2_rem_sub_heavyF
        (Finset.mem_biUnion.mpr ⟨a, (b C hCP).Hact_sub_V2 haC', hea⟩)
      obtain ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq⟩ := (b C hCP).heavyF_char e he_hf
      exact ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq ▸ heS⟩

/-- Reusable unweighted Caro–Wei executor covering Strategy I, Strategy III, and Theorem E1:
given per-clique action pools `U(C) ⊆ V1(C) ∪ V2(C)` with dummy edges `dum(C)`, if the chosen
bridge-conflict set `B_act ⊆ B` satisfies `P.card * (U_all.card + 2 * (B_act.card + Dum)) ≤ U_all.card ^ 2`
and every bridge `S ∈ B \ B_act` has `< 2` faces in `U_all.biUnion Action.rem`, we get a hitting set
`F ⊆ H` of size `≤ r * P.card`! -/
private lemma strategy_carowei_wins {n r : ℕ}
    (Q P : Finset (Finset (Fin n))) (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (b : ∀ C ∈ P, D2LocalBundle (r := r) Q P C)
    (U : ∀ C ∈ P, Finset (Action n))
    (dum : ∀ C ∈ P, Option (Action n × Action n))
    (hU_sub : ∀ C (hC : C ∈ P), U C hC ⊆ (b C hC).V1 ∪ (b C hC).V2)
    (hdum_spec : ∀ C (hC : C ∈ P), match dum C hC with
      | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ U C hC, e₀ ∉ a.rem
      | some p => p.1 ∈ U C hC ∧ p.2 ∈ U C hC ∧ p.1 ≠ p.2)
    (B_act : Finset (Finset (Fin n)))
    (_hBact_sub : B_act ⊆ (Q \ P) \ P.biUnion (privOf r P Q))
    (hBact_cov : ∀ S ∈ ((Q \ P) \ P.biUnion (privOf r P Q)) \ B_act,
      ∀ a₁ ∈ P.attach.biUnion (fun C ↦ U C.1 C.2), ∀ a₂ ∈ P.attach.biUnion (fun C ↦ U C.1 C.2),
      a₁ ≠ a₂ → (∃ e₁ ∈ a₁.rem, e₁ ∈ S.powersetCard r) → ¬ (∃ e₂ ∈ a₂.rem, e₂ ∈ S.powersetCard r))
    (hU_pos : 0 < (P.attach.biUnion fun C ↦ U C.1 C.2).card)
    (hQuad : P.card * ((P.attach.biUnion fun C ↦ U C.1 C.2).card +
        2 * (B_act.card + ∑ C ∈ P.attach, (if (dum C.1 C.2).isSome then 1 else 0))) ≤
      (P.attach.biUnion fun C ↦ U C.1 C.2).card ^ 2) :
    ∃ F ⊆ Q.biUnion (fun S ↦ S.powersetCard r), HitsCliques r F Q ∧ F.card ≤ r * P.card := by
  classical
  let H := Q.biUnion fun S ↦ S.powersetCard r
  let B := (Q \ P) \ P.biUnion (privOf r P Q)
  let V : Finset (Action n) := P.attach.biUnion fun C ↦ U C.1 C.2
  have hV_rem_disj : (V : Set (Action n)).Pairwise fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem := by
    intro a₁ ha1 a₂ ha2 hne
    rcases Finset.mem_biUnion.mp ha1 with ⟨C₁, _, ha1'⟩
    rcases Finset.mem_biUnion.mp ha2 with ⟨C₂, _, ha2'⟩
    by_cases hCeq : C₁.1 = C₂.1
    · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub
      exact (b C₁.1 C₁.2).rem_disj (hU_sub C₁.1 C₁.2 ha1') (hU_sub C₁.1 C₁.2 ha2') hne
    · exact (hP_disj C₁.2 C₂.2 hCeq).mono
        ((b C₁.1 C₁.2).valid a₁ (hU_sub C₁.1 C₁.2 ha1')).2.1
        ((b C₂.1 C₂.2).valid a₂ (hU_sub C₂.1 C₂.2 ha2')).2.1
  let hasPair (S : Finset (Fin n)) : Prop :=
    ∃ p : Action n × Action n, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧
      (∃ e₁ ∈ p.1.rem, e₁ ∈ S.powersetCard r) ∧ (∃ e₂ ∈ p.2.rem, e₂ ∈ S.powersetCard r)
  let edgeOf (S : Finset (Fin n)) : Option (Action n × Action n) :=
    if h : hasPair S then some (Classical.choose h) else none
  let adj (a₁ a₂ : Action n) : Prop :=
    a₁ ≠ a₂ ∧ (
      (∃ S ∈ B_act, edgeOf S = some (a₁, a₂) ∨ edgeOf S = some (a₂, a₁)) ∨
      (∃ C : {C // C ∈ P}, dum C.1 C.2 = some (a₁, a₂) ∨ dum C.1 C.2 = some (a₂, a₁)))
  have hadj_sym : ∀ a₁ a₂, adj a₁ a₂ → adj a₂ a₁ := by
    rintro a₁ a₂ ⟨hne, (⟨S, hS, h1 | h2⟩ | ⟨C, h1 | h2⟩)⟩
    · exact ⟨hne.symm, Or.inl ⟨S, hS, Or.inr h1⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨S, hS, Or.inl h2⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨C, Or.inr h1⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨C, Or.inl h2⟩⟩
  have hadj_irr : ∀ a, ¬ adj a a := fun a h ↦ h.1 rfl
  let Dum : ℕ := ∑ C ∈ P.attach, (if (dum C.1 C.2).isSome then 1 else 0)
  have hdeg_le : ∑ a ∈ V, (V.filter (adj a)).card ≤ 2 * (B_act.card + Dum) := by
    let dirB : Finset (Action n × Action n) :=
      B_act.biUnion fun S ↦ match edgeOf S with | none => ∅ | some p => {p, (p.2, p.1)}
    let dirD : Finset (Action n × Action n) :=
      P.attach.biUnion fun C ↦ match dum C.1 C.2 with | none => ∅ | some p => {p, (p.2, p.1)}
    have hdirB : dirB.card ≤ 2 * B_act.card := calc
      dirB.card ≤ ∑ S ∈ B_act, (match edgeOf S with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ B_act, 2 := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        cases edgeOf S with
        | none => simp
        | some p => exact Finset.card_le_two
      _ = 2 * B_act.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdirD : dirD.card ≤ 2 * Dum := calc
      dirD.card ≤ ∑ C ∈ P.attach, (match dum C.1 C.2 with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ C ∈ P.attach, 2 * (if (dum C.1 C.2).isSome then 1 else 0) := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        cases dum C.1 C.2 with
        | none => simp
        | some p => simp; exact Finset.card_le_two
      _ = 2 * Dum := by rw [← Finset.mul_sum]
    let allAdj : Finset (Action n × Action n) := V.biUnion fun a ↦ (V.filter (adj a)).image (Prod.mk a)
    have hall_card : allAdj.card = ∑ a ∈ V, (V.filter (adj a)).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ (Prod.mk_right_injective a)
      · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2; rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩; exact hne (congrArg Prod.fst heq).symm
    have hall_sub : allAdj ⊆ dirB ∪ dirD := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨a, _, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨a', ha', rfl⟩
      rcases (Finset.mem_filter.mp ha').2 with ⟨_, (⟨S, hSB, h1 | h2⟩ | ⟨C, h1 | h2⟩)⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    calc ∑ a ∈ V, (V.filter (adj a)).card = allAdj.card := hall_card.symm
      _ ≤ (dirB ∪ dirD).card := Finset.card_le_card hall_sub
      _ ≤ dirB.card + dirD.card := Finset.card_union_le _ _
      _ ≤ 2 * (B_act.card + Dum) := by omega
  obtain ⟨I, hI_sub, hI_ind, hI_cw⟩ := caro_wei_nat adj hadj_sym hadj_irr V.card V (le_refl _)
  have hV_pos : 0 < V.card := hU_pos
  have hQuad' : P.card * (V.card + 2 * (B_act.card + Dum)) ≤ V.card ^ 2 := hQuad
  have hI_ge_t : P.card ≤ I.card := by
    have h1 : P.card * (V.card + ∑ a ∈ V, (V.filter (adj a)).card) ≤ P.card * (V.card + 2 * (B_act.card + Dum)) :=
      Nat.mul_le_mul_left P.card (by omega)
    exact Nat.le_of_mul_le_mul_right ((h1.trans hQuad').trans hI_cw) (by omega)
  have hI_valid : ∀ a ∈ I, a.rem ⊆ P.biUnion (fun C ↦ C.powersetCard r) ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
    intro a haI
    rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C, _, haC⟩
    have hv := (b C.1 C.2).valid a (hU_sub C.1 C.2 haC)
    exact ⟨fun e he ↦ Finset.mem_biUnion.mpr ⟨C.1, C.2, hv.2.1 he⟩, hv.2.2.1, hv.2.2.2⟩
  have hcard := hitting_set_card_le_of_actions Q P hQ_card hP_sub hP_disj I hI_valid
    (hV_rem_disj.mono (Finset.coe_subset.mpr hI_sub)) hI_ge_t
  let T_base := P.biUnion fun C ↦ C.powersetCard r
  let F := (T_base \ I.biUnion Action.rem) ∪ I.biUnion Action.add
  have hit_not_I : ∀ {a : Action n} {e S : Finset (Fin n)},
      a ∈ V → a ∉ I → e ∈ a.rem → e ∈ S.powersetCard r → ∃ f ∈ F, f ∈ S.powersetCard r := by
    intro a e S haV haNotI hea heS
    rcases Finset.mem_biUnion.mp haV with ⟨C, _, haC⟩
    refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨C.1, C.2, ((b C.1 C.2).valid a (hU_sub C.1 C.2 haC)).2.1 hea⟩, ?_⟩), heS⟩
    intro hrem
    rcases Finset.mem_biUnion.mp hrem with ⟨a', ha'I, hea'⟩
    exact Finset.disjoint_left.mp (hV_rem_disj haV (hI_sub ha'I) (fun h ↦ haNotI (h ▸ ha'I))) hea hea'
  refine ⟨F, hcard.1, ?_, hcard.2⟩
  intro S hSQ
  by_cases hSP : S ∈ P
  · have hd := hdum_spec S hSP
    cases hdeq : dum S hSP with
    | none =>
      rw [hdeq] at hd
      obtain ⟨e₀, he₀S, he₀_not⟩ := hd
      refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
      intro hrem
      rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
      rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C, _, haC⟩
      by_cases hCS : C.1 = S
      · have hsub : C = ⟨S, hSP⟩ := Subtype.ext hCS; subst hsub; exact he₀_not a haC hea
      · exact Finset.disjoint_left.mp (hP_disj hSP C.2 (Ne.symm hCS)) he₀S
          (((b C.1 C.2).valid a (hU_sub C.1 C.2 haC)).2.1 hea)
    | some p =>
      rw [hdeq] at hd
      rcases hd with ⟨hp1, hp2, hpne⟩
      have hadj_p : adj p.1 p.2 := ⟨hpne, Or.inr ⟨⟨S, hSP⟩, Or.inl hdeq⟩⟩
      have hnb : p.1 ∉ I ∨ p.2 ∉ I := by by_contra hb; push Not at hb; exact hI_ind p.1 hb.1 p.2 hb.2 hadj_p
      rcases hnb with h1 | h2
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [((b S hSP).valid p.1 (hU_sub S hSP hp1)).2.2.2]; omega)
        exact hit_not_I (Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, Finset.mem_attach _ _, hp1⟩) h1 he
          (((b S hSP).valid p.1 (hU_sub S hSP hp1)).2.1 he)
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [((b S hSP).valid p.2 (hU_sub S hSP hp2)).2.2.2]; omega)
        exact hit_not_I (Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, Finset.mem_attach _ _, hp2⟩) h2 he
          (((b S hSP).valid p.2 (hU_sub S hSP hp2)).2.1 he)
  · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
    by_cases hS_priv : S ∈ P.biUnion (privOf r P Q)
    · rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
      let I_C := I ∩ U C hCP
      obtain ⟨e, he_loc, heS⟩ := (b C hCP).priv_hit S hSC I_C (Finset.inter_subset_right.trans (hU_sub C hCP))
      refine ⟨e, ?_, heS⟩
      rcases Finset.mem_union.mp he_loc with he_keep | he_add
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
        rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C', _, haC'⟩
        by_cases hCC' : C'.1 = C
        · have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
          exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_inter.mpr ⟨haI, haC'⟩, hea⟩)
        · exact Finset.disjoint_left.mp (hP_disj hCP C'.2 (Ne.symm hCC'))
            (Finset.mem_sdiff.mp he_keep).1 (((b C'.1 C'.2).valid a (hU_sub C'.1 C'.2 haC')).2.1 hea)
      · rcases Finset.mem_biUnion.mp he_add with ⟨a, haIC, hea⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp haIC).1, hea⟩)
    · have hSB : S ∈ B := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
      have hdeg := bridge_deg_ge_two P Q hP_sub hP_disj hP_max hSB
      obtain ⟨C₁, hC1n, C₂, hC2n, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card)
      have hC1P : C₁ ∈ P := (Finset.mem_filter.mp hC1n).1
      have hC2P : C₂ ∈ P := (Finset.mem_filter.mp hC2n).1
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC1n).2 with ⟨e₁, he1S, he1C⟩
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC2n).2 with ⟨e₂, he2S, he2C⟩
      by_cases h1rem : e₁ ∈ V.biUnion Action.rem
      · by_cases h2rem : e₂ ∈ V.biUnion Action.rem
        · rcases Finset.mem_biUnion.mp h1rem with ⟨a₁, ha1V, he1a⟩
          rcases Finset.mem_biUnion.mp h2rem with ⟨a₂, ha2V, he2a⟩
          have ha12_ne : a₁ ≠ a₂ := by
            rintro rfl
            rcases Finset.mem_biUnion.mp ha1V with ⟨C', _, haC'⟩
            have h1in := ((b C'.1 C'.2).valid a₁ (hU_sub C'.1 C'.2 haC')).2.1 he1a
            have h2in := ((b C'.1 C'.2).valid a₁ (hU_sub C'.1 C'.2 haC')).2.1 he2a
            have h1eq : C'.1 = C₁ := by by_contra h; exact Finset.disjoint_left.mp (hP_disj C'.2 hC1P h) h1in he1C
            have h2eq : C'.1 = C₂ := by by_contra h; exact Finset.disjoint_left.mp (hP_disj C'.2 hC2P h) h2in he2C
            exact hne12 (h1eq.symm.trans h2eq)
          have hSB_act : S ∈ B_act := by
            by_contra hnot
            exact hBact_cov S (Finset.mem_sdiff.mpr ⟨hSB, hnot⟩) a₁ ha1V a₂ ha2V ha12_ne ⟨e₁, he1a, he1S⟩ ⟨e₂, he2a, he2S⟩
          have hhp : hasPair S := ⟨(a₁, a₂), ha1V, ha2V, ha12_ne, ⟨e₁, he1a, he1S⟩, ⟨e₂, he2a, he2S⟩⟩
          let p := Classical.choose hhp
          have hp_spec := Classical.choose_spec hhp
          have hedge : edgeOf S = some p := by simp [edgeOf, hhp, p]
          have hadj_p : adj p.1 p.2 := ⟨hp_spec.2.2.1, Or.inl ⟨S, hSB_act, Or.inl hedge⟩⟩
          have hnb : p.1 ∉ I ∨ p.2 ∉ I := by by_contra hb; push Not at hb; exact hI_ind p.1 hb.1 p.2 hb.2 hadj_p
          rcases hnb with h1 | h2
          · rcases hp_spec.2.2.2.1 with ⟨f₁, hf1a, hf1S⟩; exact hit_not_I hp_spec.1 h1 hf1a hf1S
          · rcases hp_spec.2.2.2.2 with ⟨f₂, hf2a, hf2S⟩; exact hit_not_I hp_spec.2.1 h2 hf2a hf2S
        · exact ⟨e₂, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨C₂, hC2P, he2C⟩,
              fun h ↦ h2rem (Finset.biUnion_subset_biUnion_of_subset_left _ hI_sub h)⟩), he2S⟩
      · exact ⟨e₁, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C₁, hC1P, he1C⟩,
            fun h ↦ h1rem (Finset.biUnion_subset_biUnion_of_subset_left _ hI_sub h)⟩), he1S⟩

/-- **Strategy II-F2b (Vertex-Filtered Weighted Caro–Wei + Adaptive Heavy Pairing):**
Factored out of `exists_d2_pure_cover` so each declaration stays well within default Lean 4 heartbeats. -/
private lemma strategy_f2b_wins {n r : ℕ} (hr6 : 6 ≤ r)
    (Q P : Finset (Finset (Fin n))) (hQ_card : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (ht_pos_nat : 0 < P.card)
    (b : ∀ C ∈ P, D2LocalBundle (r := r) Q P C)
    (V1 : Finset (Action n))
    (hV1 : V1 = P.attach.biUnion fun C ↦ (b C.1 C.2).V1)
    (hV1_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦ Disjoint (b C₁.1 C₁.2).V1 (b C₂.1 C₂.2).V1)
    (hV1_rem_disj : (V1 : Set (Action n)).Pairwise fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem)
    (hdisj_remV1_heavy : Disjoint (V1.biUnion Action.rem) (P.attach.biUnion fun C ↦ (b C.1 C.2).heavyF))
    (B11 B12 : Finset (Finset (Fin n)))
    (hB11 : ∀ S, S ∈ B11 ↔ S ∈ (Q \ P) \ P.biUnion (privOf r P Q) ∧
        ∃ p : Action n × Action n, p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2 ∧
          (∃ e₁ ∈ p.1.rem, e₁ ∈ S.powersetCard r) ∧ (∃ e₂ ∈ p.2.rem, e₂ ∈ S.powersetCard r))
    (hB12 : ∀ S, S ∈ B12 ↔ S ∈ ((Q \ P) \ P.biUnion (privOf r P Q)) \ B11 ∧
        S.powersetCard r ∩ (P.biUnion fun C ↦ C.powersetCard r) ⊆
          V1.biUnion Action.rem ∪ P.attach.biUnion fun C ↦ (b C.1 C.2).heavyF)
    (x E1 B_eff H0 : ℚ)
    (hx_eq : x = (V1.card : ℚ) / (P.card : ℚ))
    (hE1_eq : E1 = ((B11.card + ∑ C ∈ P.attach, (if (b C.1 C.2).dum1.isSome then 1 else 0) : ℕ) : ℚ) / (P.card : ℚ))
    (hBeff_eq : B_eff = ((B11.card + B12.card +
        (∑ C ∈ P.attach, (if (b C.1 C.2).dum1.isSome then 1 else 0)) +
        (∑ C ∈ P.attach, (if (b C.1 C.2).xpAct.isSome then 1 else 0)) : ℕ) : ℚ) / (P.card : ℚ))
    (hH0_eq : H0 = ((∑ C ∈ P.attach, (b C.1 C.2).h0_2 : ℕ) : ℚ) / (2 * (P.card : ℚ)))
    (hH0_lt1 : H0 < 1)
    (hS2_1 : 1 - H0 ≤ x - (B_eff - E1) / 2)
    (hS2_2 : (1 - H0) * ((x - (B_eff - E1) / 2) + 2 * E1) ≤ (x - (B_eff - E1) / 2) ^ 2) :
    ∃ F ⊆ Q.biUnion (fun S ↦ S.powersetCard r), HitsCliques r F Q ∧ F.card ≤ r * P.card := by
  classical
  let H := Q.biUnion fun S ↦ S.powersetCard r
  let T_base := P.biUnion fun C ↦ C.powersetCard r
  let remV1 := V1.biUnion Action.rem
  let heavyAll := P.attach.biUnion fun C ↦ (b C.1 C.2).heavyF
  let privAll := P.biUnion (privOf r P Q)
  let B := (Q \ P) \ privAll
  let hasPairV1 (S : Finset (Fin n)) : Prop :=
    ∃ p : Action n × Action n, p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2 ∧
      (∃ e₁ ∈ p.1.rem, e₁ ∈ S.powersetCard r) ∧ (∃ e₂ ∈ p.2.rem, e₂ ∈ S.powersetCard r)
  let Dum1 : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).dum1.isSome then 1 else 0)
  let XpTot : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).xpAct.isSome then 1 else 0)
  let H0_2 : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).h0_2
  have ht_pos : (0 : ℚ) < (P.card : ℚ) := by exact_mod_cast ht_pos_nat
  -- Step 1: Assign every mixed bridge `S ∈ B12` to `(vOf S ∈ V1, eOf S ∈ heavyAll)`!
  have hB12_assign : ∀ S ∈ B12,
      ∃ (v : Action n) (e₁ e₂ : Finset (Fin n)),
        v ∈ V1 ∧ e₁ ∈ v.rem ∧ e₁ ∈ S.powersetCard r ∧
        e₂ ∈ heavyAll ∧ e₂ ∈ S.powersetCard r := by
    intro S hS12
    have hS12_iff := (hB12 S).mp hS12
    have hS_B_not11 := hS12_iff.1
    have hS_sub_uh : S.powersetCard r ∩ T_base ⊆ remV1 ∪ heavyAll := hS12_iff.2
    have hSB : S ∈ B := (Finset.mem_sdiff.mp hS_B_not11).1
    have hS_not11 : S ∉ B11 := (Finset.mem_sdiff.mp hS_B_not11).2
    have hS_QP : S ∈ Q \ P := (Finset.mem_sdiff.mp hSB).1
    have hdeg := bridge_deg_ge_two P Q hP_sub hP_disj hP_max hSB
    have hex_e1 : ∃ e₁ ∈ S.powersetCard r, e₁ ∈ remV1 := by
      by_contra hno1
      push Not at hno1
      apply universal_d0_three_exclusion (by omega) P Q hQ_card hP_sub hP_disj hP_max S hS_QP hdeg
      intro C hCS
      have hCP : C ∈ P := (Finset.mem_filter.mp hCS).1
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCS).2 with ⟨e, heS, heC⟩
      have he_in : e ∈ remV1 ∪ heavyAll :=
        hS_sub_uh (Finset.mem_inter.mpr ⟨heS, Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩⟩)
      have he_hv : e ∈ heavyAll := (Finset.mem_union.mp he_in).resolve_left (hno1 e heS)
      rcases Finset.mem_biUnion.mp he_hv with ⟨C', _, heC'⟩
      have hCC' : C'.1 = C := by
        by_contra hne; exact Finset.disjoint_left.mp (hP_disj C'.2 hCP hne) ((b C'.1 C'.2).heavyF_sub heC') heC
      have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
      obtain ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq⟩ := (b C hCP).heavyF_char e heC'
      exact ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq ▸ heS⟩
    obtain ⟨e₁, he1S, he1_rem⟩ := hex_e1
    rcases Finset.mem_biUnion.mp he1_rem with ⟨v, hvV1, he1v⟩
    have hvV1' := hvV1; rw [hV1] at hvV1'
    rcases Finset.mem_biUnion.mp hvV1' with ⟨C₁, _, hvC1⟩
    obtain ⟨C₂, hC2n, hC2ne⟩ : ∃ C₂ ∈ P.filter (fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)), C₂ ≠ C₁.1 := by
      obtain ⟨X, hXn, Y, hYn, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card)
      by_cases hX : X = C₁.1
      · exact ⟨Y, hYn, fun h ↦ hXY (hX.trans h.symm)⟩
      · exact ⟨X, hXn, hX⟩
    have hC2P : C₂ ∈ P := (Finset.mem_filter.mp hC2n).1
    rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC2n).2 with ⟨e₂, he2S, he2C2⟩
    have he2_not_remV1 : e₂ ∉ remV1 := by
      intro h2rem
      rcases Finset.mem_biUnion.mp h2rem with ⟨v₂, hv2V1, he2v2⟩
      have hvne : v ≠ v₂ := by
        rintro rfl
        have h2in := ((b C₁.1 C₁.2).valid v (Finset.mem_union_left _ hvC1)).2.1 he2v2
        exact Finset.disjoint_left.mp (hP_disj C₁.2 hC2P (Ne.symm hC2ne)) h2in he2C2
      exact hS_not11 ((hB11 S).mpr ⟨hSB, ⟨(v, v₂), hvV1, hv2V1, hvne, ⟨e₁, he1v, he1S⟩, ⟨e₂, he2v2, he2S⟩⟩⟩)
    have he2_hv : e₂ ∈ heavyAll :=
      (Finset.mem_union.mp (hS_sub_uh (Finset.mem_inter.mpr ⟨he2S, Finset.mem_biUnion.mpr ⟨C₂, hC2P, he2C2⟩⟩))).resolve_left he2_not_remV1
    exact ⟨v, e₁, e₂, hvV1, he1v, he1S, he2_hv, he2S⟩
  let dummyAct : Action n := { owner := ∅, rem := ∅, add := ∅ }
  let vOf (S : Finset (Fin n)) : Action n :=
    if h : S ∈ B12 then Classical.choose (hB12_assign S h) else dummyAct
  let eOf (S : Finset (Fin n)) : Finset (Fin n) :=
    if h : S ∈ B12 then Classical.choose (Classical.choose_spec (Classical.choose_spec (hB12_assign S h))) else ∅
  have hB12_spec : ∀ S (hS : S ∈ B12),
      vOf S ∈ V1 ∧ (∃ e₁ ∈ (vOf S).rem, e₁ ∈ S.powersetCard r) ∧
      eOf S ∈ heavyAll ∧ eOf S ∈ S.powersetCard r := by
    intro S hS
    simp only [vOf, eOf, hS, ↓reduceDIte]
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hB12_assign S hS)))
    exact ⟨hs.1, ⟨Classical.choose (Classical.choose_spec (hB12_assign S hS)), hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩
  -- Step 2: Light conflict graph `(V1, adj1)` on `B11 + Dum1`!
  let edge1Of (S : Finset (Fin n)) : Option (Action n × Action n) :=
    if h : hasPairV1 S then some (Classical.choose h) else none
  let adj1 (a₁ a₂ : Action n) : Prop :=
    a₁ ≠ a₂ ∧ (
      (∃ S ∈ B11, edge1Of S = some (a₁, a₂) ∨ edge1Of S = some (a₂, a₁)) ∨
      (∃ C : {C // C ∈ P}, (b C.1 C.2).dum1 = some (a₁, a₂) ∨ (b C.1 C.2).dum1 = some (a₂, a₁)))
  have hadj1_sym : ∀ a₁ a₂, adj1 a₁ a₂ → adj1 a₂ a₁ := by
    rintro a₁ a₂ ⟨hne, (⟨S, hS, h1 | h2⟩ | ⟨C, h1 | h2⟩)⟩
    · exact ⟨hne.symm, Or.inl ⟨S, hS, Or.inr h1⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨S, hS, Or.inl h2⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨C, Or.inr h1⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨C, Or.inl h2⟩⟩
  have hadj1_irr : ∀ a, ¬ adj1 a a := fun a h ↦ h.1 rfl
  have hdeg1_le : ∑ a ∈ V1, (V1.filter (adj1 a)).card ≤ 2 * (B11.card + Dum1) := by
    let dirB : Finset (Action n × Action n) :=
      B11.biUnion fun S ↦ match edge1Of S with | none => ∅ | some p => {p, (p.2, p.1)}
    let dirD : Finset (Action n × Action n) :=
      P.attach.biUnion fun C ↦ match (b C.1 C.2).dum1 with | none => ∅ | some p => {p, (p.2, p.1)}
    have hdirB : dirB.card ≤ 2 * B11.card := calc
      dirB.card ≤ ∑ S ∈ B11, (match edge1Of S with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ B11, 2 := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        cases edge1Of S with
        | none => simp
        | some p => exact Finset.card_le_two
      _ = 2 * B11.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hdirD : dirD.card ≤ 2 * Dum1 := calc
      dirD.card ≤ ∑ C ∈ P.attach, (match (b C.1 C.2).dum1 with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ C ∈ P.attach, 2 * (if (b C.1 C.2).dum1.isSome then 1 else 0) := by
        refine Finset.sum_le_sum fun C _ ↦ ?_
        cases (b C.1 C.2).dum1 with
        | none => simp
        | some p => simp; exact Finset.card_le_two
      _ = 2 * Dum1 := by rw [← Finset.mul_sum]
    let allAdj : Finset (Action n × Action n) := V1.biUnion fun a ↦ (V1.filter (adj1 a)).image (Prod.mk a)
    have hall_card : allAdj.card = ∑ a ∈ V1, (V1.filter (adj1 a)).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ (Prod.mk_right_injective a)
      · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2; rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩; exact hne (congrArg Prod.fst heq).symm
    have hall_sub : allAdj ⊆ dirB ∪ dirD := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨a, _, hp'⟩
      rcases Finset.mem_image.mp hp' with ⟨a', ha', rfl⟩
      rcases (Finset.mem_filter.mp ha').2 with ⟨_, (⟨S, hSB, h1 | h2⟩ | ⟨C, h1 | h2⟩)⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
    calc ∑ a ∈ V1, (V1.filter (adj1 a)).card = allAdj.card := hall_card.symm
      _ ≤ (dirB ∪ dirD).card := Finset.card_le_card hall_sub
      _ ≤ dirB.card + dirD.card := Finset.card_union_le _ _
      _ ≤ 2 * (B11.card + Dum1) := by omega
  -- Step 3: Vertex weights `w(v) = 1 - (xOf v + d12Of v) / 2` on filtered `V1' = {v ∈ V1 : xOf v + d12Of v < 2}`!
  let xOf (v : Action n) : ℕ :=
    if h : v.owner ∈ P then (if (b v.owner h).xpAct = some v then 1 else 0) else 0
  let d12Of (v : Action n) : ℕ := (B12.filter fun S ↦ vOf S = v).card
  have hsum_xOf : ∑ v ∈ V1, xOf v = XpTot := by
    rw [hV1, Finset.sum_biUnion hV1_disj_P]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hloc_aux : ∀ (u : Finset (Fin n)), u = C.1 → ∀ v : Action n,
        (if h : u ∈ P then if (b u h).xpAct = some v then 1 else 0 else 0) =
          if (b C.1 C.2).xpAct = some v then 1 else 0 := by
      rintro _ rfl v; simp [C.2]
    have hloc : ∀ v ∈ (b C.1 C.2).V1, xOf v = if (b C.1 C.2).xpAct = some v then 1 else 0 := fun v hv ↦
      hloc_aux v.owner ((b C.1 C.2).valid v (Finset.mem_union_left _ hv)).1 v
    rw [Finset.sum_congr rfl hloc]
    have hxm := (b C.1 C.2).xpAct_mem
    cases hxp : (b C.1 C.2).xpAct with
    | none => simp
    | some a =>
      rw [hxp] at hxm; dsimp only at hxm
      have h1 : ∀ v ∈ (b C.1 C.2).V1, (if some a = some v then (1 : ℕ) else 0) = if v = a then 1 else 0 := by
        intro v _; by_cases hva : a = v <;> simp [hva, eq_comm]
      rw [Finset.sum_congr rfl h1]
      simp [hxm]
  have hsum_d12Of : ∑ v ∈ V1, d12Of v = B12.card := by
    dsimp only [d12Of]
    rw [← Finset.card_biUnion]
    · congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hS, _⟩; exact hS
      · intro hS; exact ⟨vOf S, (hB12_spec S hS).1, hS, rfl⟩
    · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro S h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  let V1' : Finset (Action n) := V1.filter fun v ↦ xOf v + d12Of v < 2
  let w (v : Action n) : ℚ := 1 - ((xOf v + d12Of v : ℕ) : ℚ) / 2
  have hw_pos : ∀ v ∈ V1', 0 < w v := by
    intro v hv
    have hlt : xOf v + d12Of v < 2 := (Finset.mem_filter.mp hv).2
    have hle1 : ((xOf v + d12Of v : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (by omega : xOf v + d12Of v ≤ 1)
    dsimp only [w]; linarith
  have hw_le1 : ∀ v ∈ V1', w v ≤ 1 := fun v _ ↦ by
    dsimp only [w]; have : (0 : ℚ) ≤ ((xOf v + d12Of v : ℕ) : ℚ) := Nat.cast_nonneg _; linarith
  have hW'_ge : (P.card : ℚ) * (x - (B_eff - E1) / 2) ≤ ∑ v ∈ V1', w v := by
    have hsplit : ∑ v ∈ V1, w v = (∑ v ∈ V1', w v) + ∑ v ∈ V1 \ V1', w v := by
      rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ V1)]
    have hrem_le0 : ∑ v ∈ V1 \ V1', w v ≤ 0 := by
      refine Finset.sum_nonpos fun v hv ↦ ?_
      have hge2 : 2 ≤ xOf v + d12Of v := by
        have h1 := (Finset.mem_sdiff.mp hv).1
        have h2 := (Finset.mem_sdiff.mp hv).2
        by_contra hlt; exact h2 (Finset.mem_filter.mpr ⟨h1, by omega⟩)
      have h2q : (2 : ℚ) ≤ ((xOf v + d12Of v : ℕ) : ℚ) := by exact_mod_cast hge2
      dsimp only [w]; linarith
    have hsum_V1 : ∑ v ∈ V1, w v = (P.card : ℚ) * (x - (B_eff - E1) / 2) := by
      have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
      have h1 : ∑ v ∈ V1, w v = (V1.card : ℚ) - ((∑ v ∈ V1, xOf v : ℕ) + (∑ v ∈ V1, d12Of v : ℕ) : ℚ) / 2 := by
        change ∑ v ∈ V1, ((1 : ℚ) - ((xOf v + d12Of v : ℕ) : ℚ) / 2) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        congr 1; congr 1
        simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum]
      rw [h1, hsum_xOf, hsum_d12Of, hx_eq, hBeff_eq, hE1_eq]
      change (V1.card : ℚ) - ((XpTot : ℚ) + (B12.card : ℚ)) / 2 =
        (P.card : ℚ) * ((V1.card : ℚ) / (P.card : ℚ) -
          (((B11.card + B12.card + Dum1 + XpTot : ℕ) : ℚ) / (P.card : ℚ) -
           ((B11.card + Dum1 : ℕ) : ℚ) / (P.card : ℚ)) / 2)
      have hcancel : ∀ a : ℚ, (P.card : ℚ) * (a / (P.card : ℚ)) = a := fun a ↦ mul_div_cancel₀ a hne
      have hhalf : ∀ a b : ℚ, a * (b / 2) = (a * b) / 2 := fun a b ↦ (mul_div_assoc a b 2).symm
      rw [mul_sub, hhalf, mul_sub, hcancel, hcancel, hcancel]
      push_cast; ring
    linarith
  -- Run `weighted_caro_wei_q` on `(V1', adj1, w)`!
  obtain ⟨I1, hI1_sub', hI1_ind, hI1_cw⟩ := weighted_caro_wei_q adj1 hadj1_sym hadj1_irr V1' w (fun v hv ↦ le_of_lt (hw_pos v hv))
  have hI1_sub : I1 ⊆ V1 := hI1_sub'.trans (Finset.filter_subset _ V1)
  have hdeg_w : ∑ v ∈ V1', w v * (1 + ((V1'.filter (adj1 v)).card : ℚ)) ≤
      (∑ v ∈ V1', w v) + 2 * ((B11.card + Dum1 : ℕ) : ℚ) := by
    have h1 : ∑ v ∈ V1', w v * (1 + ((V1'.filter (adj1 v)).card : ℚ)) ≤
        ∑ v ∈ V1', (w v + ((V1.filter (adj1 v)).card : ℚ)) := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hwv1 := hw_le1 v hv
      have hnbr : ((V1'.filter (adj1 v)).card : ℚ) ≤ ((V1.filter (adj1 v)).card : ℚ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ V1))
      have hm2 : w v * ((V1'.filter (adj1 v)).card : ℚ) ≤ 1 * ((V1.filter (adj1 v)).card : ℚ) :=
        mul_le_mul hwv1 hnbr (Nat.cast_nonneg _) (by norm_num)
      have hexp : w v * (1 + ((V1'.filter (adj1 v)).card : ℚ)) = w v + w v * ((V1'.filter (adj1 v)).card : ℚ) := by ring
      linarith
    have h2 : ∑ v ∈ V1', ((V1.filter (adj1 v)).card : ℚ) ≤ ∑ v ∈ V1, ((V1.filter (adj1 v)).card : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ V1) (fun _ _ _ ↦ Nat.cast_nonneg _)
    have h3 : ∑ v ∈ V1, ((V1.filter (adj1 v)).card : ℚ) ≤ 2 * ((B11.card + Dum1 : ℕ) : ℚ) := by
      exact_mod_cast hdeg1_le
    rw [Finset.sum_add_distrib] at h1
    linarith
  have hI1_w_ge : (1 - H0) * (P.card : ℚ) ≤ ∑ v ∈ I1, w v := by
    let W_act : ℚ := x - (B_eff - E1) / 2
    let W' : ℚ := ∑ v ∈ V1', w v
    let E2 : ℚ := 2 * ((B11.card + Dum1 : ℕ) : ℚ)
    have hS2_1' : 1 - H0 ≤ W_act := hS2_1
    have hS2_2' : (1 - H0) * (W_act + 2 * E1) ≤ W_act ^ 2 := hS2_2
    have hW'_ge' : (P.card : ℚ) * W_act ≤ W' := hW'_ge
    have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
    have hE2_eq : E2 = 2 * E1 * (P.card : ℚ) := by
      dsimp only [E2]; rw [hE1_eq]
      change 2 * ((B11.card + Dum1 : ℕ) : ℚ) = 2 * (((B11.card + Dum1 : ℕ) : ℚ) / (P.card : ℚ)) * (P.card : ℚ)
      rw [mul_assoc, div_mul_cancel₀ _ hne]
    have hWact_pos : 0 < W_act := by linarith [hS2_1', hH0_lt1]
    have hW'_pos : 0 < W' := lt_of_lt_of_le (mul_pos ht_pos hWact_pos) hW'_ge'
    have hE2_nn : 0 ≤ E2 := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hdenom_pos : 0 < W' + E2 := by linarith
    have h1 : (1 - H0) * (P.card : ℚ) * (W' + E2) ≤ W' ^ 2 := by
      have hscale : (1 - H0) * (P.card : ℚ) * ((P.card : ℚ) * W_act + E2) ≤ ((P.card : ℚ) * W_act) ^ 2 := by
        have hsq : 0 < (P.card : ℚ) ^ 2 := sq_pos_of_pos ht_pos
        have hmul := mul_le_mul_of_nonneg_left hS2_2' (le_of_lt hsq)
        have hrL : (P.card : ℚ) ^ 2 * ((1 - H0) * (W_act + 2 * E1)) =
            (1 - H0) * (P.card : ℚ) * ((P.card : ℚ) * W_act + 2 * E1 * (P.card : ℚ)) := by ring
        have hrR : (P.card : ℚ) ^ 2 * W_act ^ 2 = ((P.card : ℚ) * W_act) ^ 2 := by ring
        rw [hE2_eq]; linarith
      have hdiff : 0 ≤ (W' - (P.card : ℚ) * W_act) * (W' + (P.card : ℚ) * W_act - (1 - H0) * (P.card : ℚ)) := by
        have ha : 0 ≤ W' - (P.card : ℚ) * W_act := sub_nonneg.mpr hW'_ge'
        have hb : 0 ≤ W' + (P.card : ℚ) * W_act - (1 - H0) * (P.card : ℚ) := by
          have hle := mul_le_mul_of_nonneg_left hS2_1' (le_of_lt ht_pos)
          have hr1 : (P.card : ℚ) * (1 - H0) = (1 - H0) * (P.card : ℚ) := by ring
          linarith
        exact mul_nonneg ha hb
      have hrD : (W' - (P.card : ℚ) * W_act) * (W' + (P.card : ℚ) * W_act - (1 - H0) * (P.card : ℚ)) =
          (W' ^ 2 - (1 - H0) * (P.card : ℚ) * W') -
          (((P.card : ℚ) * W_act) ^ 2 - (1 - H0) * (P.card : ℚ) * ((P.card : ℚ) * W_act)) := by ring
      have hrE1 : (1 - H0) * (P.card : ℚ) * (W' + E2) =
          (1 - H0) * (P.card : ℚ) * W' + (1 - H0) * (P.card : ℚ) * E2 := by ring
      have hrE2 : (1 - H0) * (P.card : ℚ) * ((P.card : ℚ) * W_act + E2) =
          (1 - H0) * (P.card : ℚ) * ((P.card : ℚ) * W_act) + (1 - H0) * (P.card : ℚ) * E2 := by ring
      linarith
    have hsum_I1_nn : 0 ≤ ∑ v ∈ I1, w v := Finset.sum_nonneg fun v hv ↦ le_of_lt (hw_pos v (hI1_sub' hv))
    have h2 : W' ^ 2 ≤ (∑ v ∈ I1, w v) * (W' + E2) :=
      hI1_cw.trans (mul_le_mul_of_nonneg_left hdeg_w hsum_I1_nn)
    exact le_of_mul_le_mul_right (h1.trans h2) hdenom_pos
  -- Step 4: Adaptive heavy pairing on each `C ∈ P` with blocked faces from `B12 ∩ {vOf ∈ I1}`!
  let B12_hit : Finset (Finset (Fin n)) := B12.filter fun S ↦ vOf S ∈ I1
  let blk (C : {C // C ∈ P}) : Finset (Finset (Fin n)) := (B12_hit.image eOf) ∩ (b C.1 C.2).heavyF
  have hblk_disj : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦ Disjoint (blk C₁) (blk C₂) := by
    intro C₁ _ C₂ _ hne
    exact (hP_disj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))).mono
      (Finset.inter_subset_right.trans (b C₁.1 C₁.2).heavyF_sub)
      (Finset.inter_subset_right.trans (b C₂.1 C₂.2).heavyF_sub)
  have hsum_blk_le : ∑ C ∈ P.attach, (blk C).card ≤ ∑ v ∈ I1, d12Of v := by
    have h1 : ∑ C ∈ P.attach, (blk C).card = (P.attach.biUnion blk).card := (Finset.card_biUnion hblk_disj).symm
    have h2 : P.attach.biUnion blk ⊆ B12_hit.image eOf := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨C, _, heC⟩; exact (Finset.mem_inter.mp heC).1
    have h3 : B12_hit.card = ∑ v ∈ I1, d12Of v := by
      dsimp only [d12Of]
      rw [← Finset.card_biUnion]
      · congr 1; ext S; simp only [B12_hit, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hS, hv⟩; exact ⟨vOf S, hv, hS, rfl⟩
        · rintro ⟨v, hv, hS, rfl⟩; exact ⟨hS, hv⟩
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro S h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc ∑ C ∈ P.attach, (blk C).card = (P.attach.biUnion blk).card := h1
      _ ≤ (B12_hit.image eOf).card := Finset.card_le_card h2
      _ ≤ B12_hit.card := Finset.card_image_le
      _ = ∑ v ∈ I1, d12Of v := h3
  let A_H (C : {C // C ∈ P}) : Finset (Action n) :=
    Classical.choose ((b C.1 C.2).adaptive (I1 ∩ (b C.1 C.2).V1) Finset.inter_subset_right (blk C) Finset.inter_subset_right)
  have hA_spec : ∀ C : {C // C ∈ P},
      (∀ a ∈ A_H C, a.owner = C.1 ∧ a.rem ⊆ (b C.1 C.2).heavyF ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1) ∧
      (A_H C : Set (Action n)).Pairwise (fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem) ∧
      Disjoint ((A_H C).biUnion Action.rem) (blk C) ∧
      ((b C.1 C.2).dum1.elim True (fun p ↦ ¬ (p.1 ∈ I1 ∩ (b C.1 C.2).V1 ∧ p.2 ∈ I1 ∩ (b C.1 C.2).V1)) →
        ∃ e₀ ∈ C.1.powersetCard r, e₀ ∉ (I1 ∩ (b C.1 C.2).V1).biUnion Action.rem ∧ e₀ ∉ (A_H C).biUnion Action.rem) ∧
      (∀ S ∈ privOf r P Q C.1,
        ∃ e ∈ (C.1.powersetCard r \ ((I1 ∩ (b C.1 C.2).V1).biUnion Action.rem ∪ (A_H C).biUnion Action.rem)) ∪
              ((I1 ∩ (b C.1 C.2).V1).biUnion Action.add ∪ (A_H C).biUnion Action.add), e ∈ S.powersetCard r) ∧
      (b C.1 C.2).h0_2 ≤ 2 * (A_H C).card + (blk C).card +
        (b C.1 C.2).xpAct.elim 0 (fun a ↦ if a ∈ I1 ∩ (b C.1 C.2).V1 then 1 else 0) :=
    fun C ↦ Classical.choose_spec ((b C.1 C.2).adaptive (I1 ∩ (b C.1 C.2).V1) Finset.inter_subset_right (blk C) Finset.inter_subset_right)
  let I_H : Finset (Action n) := P.attach.biUnion A_H
  have hAH_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦ Disjoint (A_H C₁) (A_H C₂) := by
    intro C₁ _ C₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
    exact hne (Subtype.ext (((hA_spec C₁).1 a ha1).1.symm.trans ((hA_spec C₂).1 a ha2).1))
  have hIH_card : I_H.card = ∑ C ∈ P.attach, (A_H C).card := Finset.card_biUnion hAH_disj_P
  have hI1_IH_rem_disj : ∀ a₁ ∈ I1, ∀ a₂ ∈ I_H, Disjoint a₁.rem a₂.rem := by
    intro a₁ ha1 a₂ ha2
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_biUnion.mp ha2 with ⟨C, _, ha2C⟩
    exact Finset.disjoint_left.mp hdisj_remV1_heavy
      (Finset.mem_biUnion.mpr ⟨a₁, hI1_sub ha1, he1⟩)
      (Finset.mem_biUnion.mpr ⟨C, Finset.mem_attach _ _, ((hA_spec C).1 a₂ ha2C).2.1 he2⟩)
  have hI1_IH_disj : Disjoint I1 I_H := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    rcases Finset.mem_biUnion.mp ha2 with ⟨C, _, ha2C⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [((hA_spec C).1 a ha2C).2.2.2]; omega)
    exact Finset.disjoint_left.mp (hI1_IH_rem_disj a ha1 a ha2) he he
  let I_all : Finset (Action n) := I1 ∪ I_H
  have hIall_card : I_all.card = I1.card + I_H.card := Finset.card_union_of_disjoint hI1_IH_disj
  have hsum_xDel : ∑ C ∈ P.attach, (b C.1 C.2).xpAct.elim 0 (fun a ↦ if a ∈ I1 ∩ (b C.1 C.2).V1 then 1 else 0) =
      ∑ v ∈ I1, xOf v := by
    have hI1_split : I1 = P.attach.biUnion fun C ↦ I1 ∩ (b C.1 C.2).V1 := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter]
      constructor
      · intro hv
        have hv' := hI1_sub hv; rw [hV1] at hv'
        rcases Finset.mem_biUnion.mp hv' with ⟨C, _, hvC⟩; exact ⟨C, hv, hvC⟩
      · rintro ⟨_, hv, _⟩; exact hv
    have hdisj_I1C : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦
        Disjoint (I1 ∩ (b C₁.1 C₁.2).V1) (I1 ∩ (b C₂.1 C₂.2).V1) :=
      fun C₁ h1 C₂ h2 hne ↦ (hV1_disj_P h1 h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    conv_rhs => rw [hI1_split, Finset.sum_biUnion hdisj_I1C]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hloc_aux : ∀ (u : Finset (Fin n)), u = C.1 → ∀ v : Action n,
        (if h : u ∈ P then if (b u h).xpAct = some v then 1 else 0 else 0) =
          if (b C.1 C.2).xpAct = some v then 1 else 0 := by
      rintro _ rfl v; simp [C.2]
    have hloc : ∀ v ∈ I1 ∩ (b C.1 C.2).V1, xOf v = if (b C.1 C.2).xpAct = some v then 1 else 0 := fun v hv ↦
      hloc_aux v.owner ((b C.1 C.2).valid v (Finset.mem_union_left _ (Finset.mem_inter.mp hv).2)).1 v
    rw [Finset.sum_congr rfl hloc]
    cases hxp : (b C.1 C.2).xpAct with
    | none => simp
    | some a =>
      have h1 : ∀ v ∈ I1 ∩ (b C.1 C.2).V1, (if some a = some v then (1 : ℕ) else 0) = if v = a then 1 else 0 := by
        intro v _; by_cases hva : a = v <;> simp [hva, eq_comm]
      rw [Finset.sum_congr rfl h1]
      simp
  have hIall_ge_t : P.card ≤ I_all.card := by
    have hsum_adapt : H0_2 ≤ 2 * I_H.card + ∑ v ∈ I1, d12Of v + ∑ v ∈ I1, xOf v := by
      have h0 : H0_2 ≤ ∑ C ∈ P.attach, (2 * (A_H C).card + (blk C).card +
          (b C.1 C.2).xpAct.elim 0 (fun a ↦ if a ∈ I1 ∩ (b C.1 C.2).V1 then 1 else 0)) :=
        Finset.sum_le_sum fun C _ ↦ (hA_spec C).2.2.2.2.2
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h0
      rw [← hIH_card, hsum_xDel] at h0
      omega
    have hsum_adapt_q : (H0_2 : ℚ) ≤ 2 * (I_H.card : ℚ) + (∑ v ∈ I1, (d12Of v : ℚ)) + (∑ v ∈ I1, (xOf v : ℚ)) := by
      exact_mod_cast hsum_adapt
    have hI1_w_eq : ∑ v ∈ I1, w v = (I1.card : ℚ) - ((∑ v ∈ I1, (xOf v : ℚ)) + (∑ v ∈ I1, (d12Of v : ℚ))) / 2 := by
      change ∑ v ∈ I1, ((1 : ℚ) - ((xOf v + d12Of v : ℕ) : ℚ) / 2) = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
      congr 1; congr 1
      simp only [Nat.cast_add, Finset.sum_add_distrib]
    have hH0_mul : H0 * (P.card : ℚ) = (H0_2 : ℚ) / 2 := by
      rw [hH0_eq]; change ((H0_2 : ℚ) / (2 * (P.card : ℚ))) * (P.card : ℚ) = (H0_2 : ℚ) / 2
      rw [← div_div, div_mul_cancel₀ _ (ne_of_gt ht_pos)]
    have hr : (1 - H0) * (P.card : ℚ) = (P.card : ℚ) - H0 * (P.card : ℚ) := by ring
    have htot_q : (P.card : ℚ) ≤ (I1.card : ℚ) + (I_H.card : ℚ) := by linarith
    rw [hIall_card]
    exact_mod_cast htot_q
  have hIall_sub : ∀ a ∈ I_all, a.rem ⊆ T_base ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · have ha1' := hI1_sub ha1; rw [hV1] at ha1'
      rcases Finset.mem_biUnion.mp ha1' with ⟨C, _, haC⟩
      have hv := (b C.1 C.2).valid a (Finset.mem_union_left _ haC)
      exact ⟨fun e he ↦ Finset.mem_biUnion.mpr ⟨C.1, C.2, hv.2.1 he⟩, hv.2.2.1, hv.2.2.2⟩
    · rcases Finset.mem_biUnion.mp ha2 with ⟨C, _, haC⟩
      have hv := (hA_spec C).1 a haC
      exact ⟨fun e he ↦ Finset.mem_biUnion.mpr ⟨C.1, C.2, (b C.1 C.2).heavyF_sub (hv.2.1 he)⟩, hv.2.2.1, hv.2.2.2⟩
  have hIall_rem_disj : (I_all : Set (Action n)).Pairwise fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem := by
    intro a₁ ha1 a₂ ha2 hne
    rcases Finset.mem_union.mp ha1 with h1 | h1 <;> rcases Finset.mem_union.mp ha2 with h2 | h2
    · exact hV1_rem_disj (hI1_sub h1) (hI1_sub h2) hne
    · exact hI1_IH_rem_disj a₁ h1 a₂ h2
    · exact (hI1_IH_rem_disj a₂ h2 a₁ h1).symm
    · rcases Finset.mem_biUnion.mp h1 with ⟨C₁, _, ha1'⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨C₂, _, ha2'⟩
      by_cases hCeq : C₁.1 = C₂.1
      · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub; exact (hA_spec C₁).2.1 ha1' ha2' hne
      · exact (hP_disj C₁.2 C₂.2 hCeq).mono
          (((hA_spec C₁).1 a₁ ha1').2.1.trans (b C₁.1 C₁.2).heavyF_sub)
          (((hA_spec C₂).1 a₂ ha2').2.1.trans (b C₂.1 C₂.2).heavyF_sub)
  have hcard := hitting_set_card_le_of_actions Q P hQ_card hP_sub hP_disj I_all hIall_sub hIall_rem_disj hIall_ge_t
  let F := (T_base \ I_all.biUnion Action.rem) ∪ I_all.biUnion Action.add
  have hit_not_I1 : ∀ {a : Action n} {e S : Finset (Fin n)},
      a ∈ V1 → a ∉ I1 → e ∈ a.rem → e ∈ S.powersetCard r → ∃ f ∈ F, f ∈ S.powersetCard r := by
    intro a e S haV haNotI hea heS
    have haV' := haV; rw [hV1] at haV'
    rcases Finset.mem_biUnion.mp haV' with ⟨C, _, haC⟩
    refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨C.1, C.2, ((b C.1 C.2).valid a (Finset.mem_union_left _ haC)).2.1 hea⟩, ?_⟩), heS⟩
    intro hrem
    rcases Finset.mem_biUnion.mp hrem with ⟨a', ha', hea'⟩
    rcases Finset.mem_union.mp ha' with ha'1 | ha'2
    · exact Finset.disjoint_left.mp (hV1_rem_disj haV (hI1_sub ha'1) (fun h ↦ haNotI (h ▸ ha'1))) hea hea'
    · rcases Finset.mem_biUnion.mp ha'2 with ⟨C', _, ha'C'⟩
      exact Finset.disjoint_left.mp hdisj_remV1_heavy
        (Finset.mem_biUnion.mpr ⟨a, haV, hea⟩)
        (Finset.mem_biUnion.mpr ⟨C', Finset.mem_attach _ _, ((hA_spec C').1 a' ha'C').2.1 hea'⟩)
  refine ⟨F, hcard.1, ?_, hcard.2⟩
  intro S hSQ
  by_cases hSP : S ∈ P
  · have hcond : (b S hSP).dum1.elim True
        (fun p ↦ ¬ (p.1 ∈ I1 ∩ (b S hSP).V1 ∧ p.2 ∈ I1 ∩ (b S hSP).V1)) := by
      cases hd : (b S hSP).dum1 with
      | none => trivial
      | some p =>
        rintro ⟨hp1, hp2⟩
        have hspec := (b S hSP).dum1_spec; rw [hd] at hspec
        exact hI1_ind p.1 (Finset.mem_inter.mp hp1).1 p.2 (Finset.mem_inter.mp hp2).1
          ⟨hspec.2.2, Or.inr ⟨⟨S, hSP⟩, Or.inl hd⟩⟩
    obtain ⟨e₀, he₀S, he₀_not1, he₀_notH⟩ := (hA_spec ⟨S, hSP⟩).2.2.2.1 hcond
    refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
    intro hrem
    rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · have ha1' := hI1_sub ha1; rw [hV1] at ha1'
      rcases Finset.mem_biUnion.mp ha1' with ⟨C, _, haC⟩
      by_cases hCS : C.1 = S
      · have hsub : C = ⟨S, hSP⟩ := Subtype.ext hCS; subst hsub
        exact he₀_not1 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_inter.mpr ⟨ha1, haC⟩, hea⟩)
      · exact Finset.disjoint_left.mp (hP_disj hSP C.2 (Ne.symm hCS)) he₀S
          (((b C.1 C.2).valid a (Finset.mem_union_left _ haC)).2.1 hea)
    · rcases Finset.mem_biUnion.mp ha2 with ⟨C, _, haC⟩
      by_cases hCS : C.1 = S
      · have hsub : C = ⟨S, hSP⟩ := Subtype.ext hCS; subst hsub
        exact he₀_notH (Finset.mem_biUnion.mpr ⟨a, haC, hea⟩)
      · exact Finset.disjoint_left.mp (hP_disj hSP C.2 (Ne.symm hCS)) he₀S
          ((b C.1 C.2).heavyF_sub (((hA_spec C).1 a haC).2.1 hea))
  · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
    by_cases hS_priv : S ∈ privAll
    · rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
      obtain ⟨e, he_loc, heS⟩ := (hA_spec ⟨C, hCP⟩).2.2.2.2.1 S hSC
      refine ⟨e, ?_, heS⟩
      rcases Finset.mem_union.mp he_loc with he_keep | he_add
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · have ha1' := hI1_sub ha1; rw [hV1] at ha1'
          rcases Finset.mem_biUnion.mp ha1' with ⟨C', _, haC'⟩
          by_cases hCC' : C'.1 = C
          · have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
            exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨a, Finset.mem_inter.mpr ⟨ha1, haC'⟩, hea⟩))
          · exact Finset.disjoint_left.mp (hP_disj hCP C'.2 (Ne.symm hCC'))
              (Finset.mem_sdiff.mp he_keep).1 (((b C'.1 C'.2).valid a (Finset.mem_union_left _ haC')).2.1 hea)
        · rcases Finset.mem_biUnion.mp ha2 with ⟨C', _, haC'⟩
          by_cases hCC' : C'.1 = C
          · have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
            exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩))
          · exact Finset.disjoint_left.mp (hP_disj hCP C'.2 (Ne.symm hCC'))
              (Finset.mem_sdiff.mp he_keep).1 ((b C'.1 C'.2).heavyF_sub (((hA_spec C').1 a haC').2.1 hea))
      · rcases Finset.mem_union.mp he_add with hadd1 | hadd2
        · rcases Finset.mem_biUnion.mp hadd1 with ⟨a, haIC, hea⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_union_left _ (Finset.mem_inter.mp haIC).1, hea⟩)
        · rcases Finset.mem_biUnion.mp hadd2 with ⟨a, haAC, hea⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, haAC⟩), hea⟩)
    · have hSB : S ∈ B := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
      by_cases hS11 : S ∈ B11
      · have hhp : hasPairV1 S := ((hB11 S).mp hS11).2
        let p := Classical.choose hhp
        have hp_spec := Classical.choose_spec hhp
        have hedge : edge1Of S = some p := by simp [edge1Of, hhp, p]
        have hadj_p : adj1 p.1 p.2 := ⟨hp_spec.2.2.1, Or.inl ⟨S, hS11, Or.inl hedge⟩⟩
        have hnb : p.1 ∉ I1 ∨ p.2 ∉ I1 := by by_contra hb; push Not at hb; exact hI1_ind p.1 hb.1 p.2 hb.2 hadj_p
        rcases hnb with h1 | h2
        · rcases hp_spec.2.2.2.1 with ⟨f₁, hf1a, hf1S⟩; exact hit_not_I1 hp_spec.1 h1 hf1a hf1S
        · rcases hp_spec.2.2.2.2 with ⟨f₂, hf2a, hf2S⟩; exact hit_not_I1 hp_spec.2.1 h2 hf2a hf2S
      · by_cases hS12 : S ∈ B12
        · obtain ⟨hvV1, ⟨e₁, he1v, he1S⟩, he2hv, he2S⟩ := hB12_spec S hS12
          by_cases hvIn : vOf S ∈ I1
          · rcases Finset.mem_biUnion.mp he2hv with ⟨C, _, he2C⟩
            have he2_blk : eOf S ∈ blk C := Finset.mem_inter.mpr
              ⟨Finset.mem_image_of_mem eOf (Finset.mem_filter.mpr ⟨hS12, hvIn⟩), he2C⟩
            refine ⟨eOf S, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨C.1, C.2, (b C.1 C.2).heavyF_sub he2C⟩, ?_⟩), he2S⟩
            intro hrem
            rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
            rcases Finset.mem_union.mp ha with ha1 | ha2
            · exact Finset.disjoint_left.mp hdisj_remV1_heavy
                (Finset.mem_biUnion.mpr ⟨a, hI1_sub ha1, hea⟩) he2hv
            · rcases Finset.mem_biUnion.mp ha2 with ⟨C', _, haC'⟩
              by_cases hCC' : C'.1 = C.1
              · have hsub : C' = C := Subtype.ext hCC'; subst hsub
                exact Finset.disjoint_left.mp (hA_spec C').2.2.1 (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩) he2_blk
              · exact Finset.disjoint_left.mp (hP_disj C'.2 C.2 hCC')
                  ((b C'.1 C'.2).heavyF_sub (((hA_spec C').1 a haC').2.1 hea)) ((b C.1 C.2).heavyF_sub he2C)
          · exact hit_not_I1 hvV1 hvIn he1v he1S
        · have hnot_sub : ¬ (S.powersetCard r ∩ T_base ⊆ remV1 ∪ heavyAll) := fun hsub ↦
            hS12 ((hB12 S).mpr ⟨Finset.mem_sdiff.mpr ⟨hSB, hS11⟩, hsub⟩)
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨e, he_inter, he_not_uh⟩ := hnot_sub
          refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp he_inter).2, ?_⟩),
            (Finset.mem_inter.mp he_inter).1⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
          rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact he_not_uh (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, hI1_sub ha1, hea⟩))
          · rcases Finset.mem_biUnion.mp ha2 with ⟨C', _, haC'⟩
            exact he_not_uh (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨C', Finset.mem_attach _ _, ((hA_spec C').1 a haC').2.1 hea⟩))

/-- Exact facet validity predicate for `D2Params` across every `d ∈ {0..r+1}`. -/
private def ParamsValid (P : D2Params) : Prop :=
  6 ≤ P.r ∧
  0 < P.rho.den ∧ 0 < P.c_lb.den ∧ 0 < P.c_ub.den ∧
  0 < P.c_d1.den ∧ 0 < P.c_dt.den ∧ 0 < P.c_h0.den ∧
  0 ≤ P.c_d1.toQ ∧ 0 ≤ P.c_dt.toQ ∧ 0 ≤ P.c_h0.toQ ∧
  ∀ d : ℕ, d ≤ P.r + 1 →
    let x : ℕ := if d = 0 then P.r + 1 else if d ≤ 2 then P.r else P.r + 1 - d
    let y : ℕ := if d ≤ 2 then 0 else min (d / 2) (P.r / 2)
    let dum1 : ℕ := if d = 0 ∨ d = 2 then 1 else 0
    let dumt : ℕ := if d % 2 = 0 then 1 else 0
    let xp : ℕ := if 4 ≤ d ∧ d ≤ P.r ∧ d % 2 = 0 then 1 else 0
    let h0_2 : ℕ := if d ≤ 2 then 0 else min (d - 1) (2 * (P.r / 2))
    P.c_lb.toQ ≤ (x : ℚ) + 2 * (y : ℚ) ∧
    (x : ℚ) + 2 * (y : ℚ) ≤ P.c_ub.toQ ∧
    (2 * (P.r : ℚ) + 1) - 2 * (x : ℚ) - P.c_d1.toQ * (y : ℚ) ≤ (d : ℚ) - (dum1 : ℚ) - (xp : ℚ) ∧
    (2 * (P.r : ℚ) + 1) - 2 * (x : ℚ) - P.c_dt.toQ * (y : ℚ) ≤ (d : ℚ) - (dumt : ℚ) ∧
    ((P.r : ℚ) - (x : ℚ)) / 2 - P.c_h0.toQ * (y : ℚ) ≤ (h0_2 : ℚ) / 2 ∧
    (3 : ℚ) / 4 * (y : ℚ) ≤ (h0_2 : ℚ) / 2

/-- **Master Theorem D2 (`exists_d2_pure_cover`):**
Given valid `D2Params` (`r ≥ 6`), a verified `D2Tree`, and an upper ratio bound
`Q.card * P.rho.den ≤ P.rho.num.toNat * P.card` on any maximum packing `P`,
proves `PureCover n P.r` (`∀ H, ∃ P, ∃ F ⊆ H, HitsCliques P.r F Q ∧ F.card ≤ P.r * P.card`)! -/
private theorem exists_d2_pure_cover {n : ℕ} (Ppar : D2Params) (tr : D2Tree)
    (hPv : ParamsValid Ppar)
    (hTree : checkD2Tree Ppar (QInt.ofInt 0) (QInt.ofInt (Ppar.r + 1)) (QInt.ofInt 0) (QInt.ofInt 1) tr = true)
    (hratio : ∀ (Q P : Finset (Finset (Fin n))),
      (∀ S ∈ Q, S.card = Ppar.r + 1) →
      P ⊆ Q → IsFaceDisjoint Ppar.r P →
      (∀ P' ⊆ Q, IsFaceDisjoint Ppar.r P' → P'.card ≤ P.card) →
      (Q.card : ℚ) ≤ Ppar.rho.toQ * (P.card : ℚ)) :
    PureCover n Ppar.r := by
  classical
  rcases hPv with ⟨hr6, hrho_p, hlb_p, hub_p, hd1_p, hdt_p, hh0_p, hd1_nn, hdt_nn, hh0_nn, hfacets⟩
  intro Q hQ_card
  let H := Q.biUnion fun S ↦ S.powersetCard Ppar.r
  obtain ⟨P, hP_sub, hP_disj, hP_max⟩ := exists_max_packing_family (r := Ppar.r) Q
  refine ⟨P, hP_sub, hP_disj, ?_⟩
  by_cases hPempty : P = ∅
  · subst hPempty
    have hQempty : Q = ∅ := by
      ext S; simp only [Finset.notMem_empty, iff_false]; intro hSQ
      have := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ) (by simp [IsFaceDisjoint]); simp at this
    exact ⟨∅, Finset.empty_subset _, by simp [HitsCliques, hQempty], by simp⟩
  · have ht_pos_nat : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPempty)
    have ht_pos : (0 : ℚ) < (P.card : ℚ) := Nat.cast_pos.mpr ht_pos_nat
    let b : ∀ C ∈ P, D2LocalBundle (r := Ppar.r) Q P C :=
      fun C hC ↦ Classical.choice (exists_d2_local_bundle hr6 Q P hQ_card hP_sub hP_disj hP_max hC)
    -- Strategy H check first (`P.card ≤ ∑ Hact.card`)!
    by_cases hH_wins : P.card ≤ ∑ C ∈ P.attach, (b C.1 C.2).Hact.card
    · exact strategy_H_wins hr6 Q P hQ_card hP_sub hP_disj hP_max b hH_wins
    -- Otherwise `y = (∑ Hact.card) / t < 1`: normalize all parameters and invoke `checkD2Tree_sound`!
    let V1 : Finset (Action n) := P.attach.biUnion fun C ↦ (b C.1 C.2).V1
    let Vtot : Finset (Action n) := P.attach.biUnion fun C ↦ (b C.1 C.2).V1 ∪ (b C.1 C.2).V2
    have hV1_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦
        Disjoint (b C₁.1 C₁.2).V1 (b C₂.1 C₂.2).V1 := by
      intro C₁ _ C₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
      have h1 := ((b C₁.1 C₁.2).valid a (Finset.mem_union_left _ ha1)).1
      have h2 := ((b C₂.1 C₂.2).valid a (Finset.mem_union_left _ ha2)).1
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hVtot_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦
        Disjoint ((b C₁.1 C₁.2).V1 ∪ (b C₁.1 C₁.2).V2) ((b C₂.1 C₂.2).V1 ∪ (b C₂.1 C₂.2).V2) := by
      intro C₁ _ C₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
      exact hne (Subtype.ext (((b C₁.1 C₁.2).valid a ha1).1.symm.trans ((b C₂.1 C₂.2).valid a ha2).1))
    have hV1_card : V1.card = ∑ C ∈ P.attach, (b C.1 C.2).V1.card := Finset.card_biUnion hV1_disj_P
    have hVtot_card : Vtot.card = ∑ C ∈ P.attach, ((b C.1 C.2).V1.card + (b C.1 C.2).V2.card) := by
      rw [Finset.card_biUnion hVtot_disj_P]
      exact Finset.sum_congr rfl fun C _ ↦ Finset.card_union_of_disjoint (b C.1 C.2).disj_V1_V2
    have hV1_rem_disj : (V1 : Set (Action n)).Pairwise fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem := by
      intro a₁ ha1 a₂ ha2 hne
      rcases Finset.mem_biUnion.mp ha1 with ⟨C₁, _, ha1'⟩
      rcases Finset.mem_biUnion.mp ha2 with ⟨C₂, _, ha2'⟩
      by_cases hCeq : C₁.1 = C₂.1
      · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub
        exact (b C₁.1 C₁.2).rem_disj (Finset.mem_union_left _ ha1') (Finset.mem_union_left _ ha2') hne
      · exact (hP_disj C₁.2 C₂.2 hCeq).mono
          ((b C₁.1 C₁.2).valid a₁ (Finset.mem_union_left _ ha1')).2.1
          ((b C₂.1 C₂.2).valid a₂ (Finset.mem_union_left _ ha2')).2.1
    let T_base := P.biUnion fun C ↦ C.powersetCard Ppar.r
    let remV1 := V1.biUnion Action.rem
    let heavyAll := P.attach.biUnion fun C ↦ (b C.1 C.2).heavyF
    have hdisj_remV1_heavy : Disjoint remV1 heavyAll := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_biUnion.mp he1 with ⟨a, haV1, hea⟩
      rcases Finset.mem_biUnion.mp haV1 with ⟨C₁, _, ha1⟩
      rcases Finset.mem_biUnion.mp he2 with ⟨C₂, _, he2'⟩
      by_cases hCeq : C₁.1 = C₂.1
      · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub
        exact Finset.disjoint_left.mp (b C₁.1 C₁.2).disj_V1_heavyF (Finset.mem_biUnion.mpr ⟨a, ha1, hea⟩) he2'
      · exact Finset.disjoint_left.mp (hP_disj C₁.2 C₂.2 hCeq)
          (((b C₁.1 C₁.2).valid a (Finset.mem_union_left _ ha1)).2.1 hea) ((b C₂.1 C₂.2).heavyF_sub he2')
    let privAll := P.biUnion (privOf Ppar.r P Q)
    let B := (Q \ P) \ privAll
    let hasPairV1 (S : Finset (Fin n)) : Prop :=
      ∃ p : Action n × Action n, p.1 ∈ V1 ∧ p.2 ∈ V1 ∧ p.1 ≠ p.2 ∧
        (∃ e₁ ∈ p.1.rem, e₁ ∈ S.powersetCard Ppar.r) ∧ (∃ e₂ ∈ p.2.rem, e₂ ∈ S.powersetCard Ppar.r)
    let B11 : Finset (Finset (Fin n)) := B.filter hasPairV1
    let B12 : Finset (Finset (Fin n)) := (B \ B11).filter fun S ↦ S.powersetCard Ppar.r ∩ T_base ⊆ remV1 ∪ heavyAll
    have hB11_B12_disj : Disjoint B11 B12 := Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
    have hB11_B12_le : B11.card + B12.card ≤ B.card := by
      rw [← Finset.card_union_of_disjoint hB11_B12_disj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
    -- Pure-ℕ sums & rational normalizations
    let Dum1 : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).dum1.isSome then 1 else 0)
    let DumTot : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).dumTot.isSome then 1 else 0)
    let XpTot : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).xpAct.isSome then 1 else 0)
    let Htot : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).Hact.card
    let H0_2 : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).h0_2
    let D_f : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).d
    let D_priv : ℕ := ∑ C ∈ P, (privOf Ppar.r P Q C).card
    have hprivAll_card : privAll.card = D_priv := Finset.card_biUnion (privOf_pairwise_disjoint P Q)
    have hprivAll_sub : privAll ⊆ Q \ P := fun S hS ↦ by
      rcases Finset.mem_biUnion.mp hS with ⟨C, _, hSC⟩; exact (Finset.mem_filter.mp hSC).1
    have hQ_split : P.card + D_priv + B.card = Q.card := by
      have h1 : B.card = (Q \ P).card - privAll.card := Finset.card_sdiff_of_subset hprivAll_sub
      have h2 : (Q \ P).card = Q.card - P.card := Finset.card_sdiff_of_subset hP_sub
      have h3 : privAll.card ≤ (Q \ P).card := Finset.card_le_card hprivAll_sub
      have h4 : P.card ≤ Q.card := Finset.card_le_card hP_sub
      omega
    have hDf_le_Dpriv : D_f ≤ D_priv := by
      have hsum_eq : D_priv = ∑ C ∈ P.attach, (privOf Ppar.r P Q C.1).card :=
        (Finset.sum_attach P (fun C ↦ (privOf Ppar.r P Q C).card)).symm
      rw [hsum_eq]
      exact Finset.sum_le_sum fun C _ ↦ (b C.1 C.2).d_le_priv
    have hQ_le_rho : (Q.card : ℚ) ≤ Ppar.rho.toQ * (P.card : ℚ) := hratio Q P hQ_card hP_sub hP_disj hP_max
    -- Normalized variables (x, y, E1, B_eff, B_tot, H0)
    let x : ℚ := (V1.card : ℚ) / (P.card : ℚ)
    let y : ℚ := (Htot : ℚ) / (P.card : ℚ)
    let E1 : ℚ := ((B11.card + Dum1 : ℕ) : ℚ) / (P.card : ℚ)
    let B_eff : ℚ := ((B11.card + B12.card + Dum1 + XpTot : ℕ) : ℚ) / (P.card : ℚ)
    let B_tot : ℚ := ((B.card + DumTot : ℕ) : ℚ) / (P.card : ℚ)
    let H0 : ℚ := (H0_2 : ℚ) / (2 * (P.card : ℚ))
    -- Verify ALL hypotheses of `checkD2Tree_sound` by summing `hfacets` over `C ∈ P.attach`!
    have hsum_facets :
        Ppar.c_lb.toQ * (P.card : ℚ) ≤ (V1.card : ℚ) + 2 * (Htot : ℚ) ∧
        (V1.card : ℚ) + 2 * (Htot : ℚ) ≤ Ppar.c_ub.toQ * (P.card : ℚ) ∧
        (2 * (Ppar.r : ℚ) + 1) * (P.card : ℚ) - 2 * (V1.card : ℚ) - Ppar.c_d1.toQ * (Htot : ℚ) ≤
          (D_f : ℚ) - (Dum1 : ℚ) - (XpTot : ℚ) ∧
        (2 * (Ppar.r : ℚ) + 1) * (P.card : ℚ) - 2 * (V1.card : ℚ) - Ppar.c_dt.toQ * (Htot : ℚ) ≤
          (D_f : ℚ) - (DumTot : ℚ) ∧
        ((Ppar.r : ℚ) * (P.card : ℚ) - (V1.card : ℚ)) / 2 - Ppar.c_h0.toQ * (Htot : ℚ) ≤ (H0_2 : ℚ) / 2 ∧
        (3 : ℚ) / 4 * (Htot : ℚ) ≤ (H0_2 : ℚ) / 2 := by
      have hloc : ∀ C ∈ P.attach,
          Ppar.c_lb.toQ ≤ ((b C.1 C.2).V1.card : ℚ) + 2 * ((b C.1 C.2).Hact.card : ℚ) ∧
          ((b C.1 C.2).V1.card : ℚ) + 2 * ((b C.1 C.2).Hact.card : ℚ) ≤ Ppar.c_ub.toQ ∧
          (2 * (Ppar.r : ℚ) + 1) - 2 * ((b C.1 C.2).V1.card : ℚ) - Ppar.c_d1.toQ * ((b C.1 C.2).Hact.card : ℚ) ≤
            ((b C.1 C.2).d : ℚ) - ((if (b C.1 C.2).dum1.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) -
              ((if (b C.1 C.2).xpAct.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) ∧
          (2 * (Ppar.r : ℚ) + 1) - 2 * ((b C.1 C.2).V1.card : ℚ) - Ppar.c_dt.toQ * ((b C.1 C.2).Hact.card : ℚ) ≤
            ((b C.1 C.2).d : ℚ) - ((if (b C.1 C.2).dumTot.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) ∧
          ((Ppar.r : ℚ) - ((b C.1 C.2).V1.card : ℚ)) / 2 - Ppar.c_h0.toQ * ((b C.1 C.2).Hact.card : ℚ) ≤
            ((b C.1 C.2).h0_2 : ℚ) / 2 ∧
          (3 : ℚ) / 4 * ((b C.1 C.2).Hact.card : ℚ) ≤ ((b C.1 C.2).h0_2 : ℚ) / 2 := by
        intro C _
        have hf := hfacets (b C.1 C.2).d (b C.1 C.2).d_le_r1
        dsimp only at hf
        rw [(b C.1 C.2).card_V1, (b C.1 C.2).card_Hact, (b C.1 C.2).isSome_dum1,
          (b C.1 C.2).isSome_dumTot, (b C.1 C.2).isSome_xpAct, (b C.1 C.2).eq_h0_2]
        exact hf
      have hcard_att : (P.attach.card : ℚ) = (P.card : ℚ) := by rw [Finset.card_attach]
      have hV1_q : (V1.card : ℚ) = ∑ C ∈ P.attach, ((b C.1 C.2).V1.card : ℚ) := by rw [hV1_card]; push_cast; rfl
      have hHtot_q : (Htot : ℚ) = ∑ C ∈ P.attach, ((b C.1 C.2).Hact.card : ℚ) := by dsimp only [Htot]; push_cast; rfl
      have hDf_q : (D_f : ℚ) = ∑ C ∈ P.attach, ((b C.1 C.2).d : ℚ) := by dsimp only [D_f]; push_cast; rfl
      have hDum1_q : (Dum1 : ℚ) = ∑ C ∈ P.attach, ((if (b C.1 C.2).dum1.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) := by
        dsimp only [Dum1]; rw [Nat.cast_sum]
      have hDumTot_q : (DumTot : ℚ) = ∑ C ∈ P.attach, ((if (b C.1 C.2).dumTot.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) := by
        dsimp only [DumTot]; rw [Nat.cast_sum]
      have hXp_q : (XpTot : ℚ) = ∑ C ∈ P.attach, ((if (b C.1 C.2).xpAct.isSome then (1 : ℕ) else 0 : ℕ) : ℚ) := by
        dsimp only [XpTot]; rw [Nat.cast_sum]
      have hH0_q : (H0_2 : ℚ) = ∑ C ∈ P.attach, ((b C.1 C.2).h0_2 : ℚ) := by dsimp only [H0_2]; push_cast; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).1
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hcard_att] at h
        rw [hV1_q, hHtot_q]; linarith
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).2.1
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hcard_att] at h
        rw [hV1_q, hHtot_q]; linarith
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).2.2.1
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard_att] at h
        rw [hV1_q, hHtot_q, hDf_q, hDum1_q, hXp_q]; linarith
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).2.2.2.1
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard_att] at h
        rw [hV1_q, hHtot_q, hDf_q, hDumTot_q]; linarith
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).2.2.2.2.1
        simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard_att] at h
        rw [hV1_q, hHtot_q, hH0_q]; linarith
      · have h := Finset.sum_le_sum fun C hC ↦ (hloc C hC).2.2.2.2.2
        simp only [← Finset.mul_sum, ← Finset.sum_div] at h
        rw [hHtot_q, hH0_q]; linarith
    have hx_bounds : (QInt.ofInt 0).toQ ≤ x ∧ x ≤ (QInt.ofInt (Ppar.r + 1)).toQ := by
      rw [QInt.ofInt_zero_toQ, QInt.ofInt_toQ]
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt ht_pos), (div_le_iff₀ ht_pos).mpr ?_⟩
      have hle : V1.card ≤ (Ppar.r + 1) * P.card := by
        rw [hV1_card]
        calc ∑ C ∈ P.attach, (b C.1 C.2).V1.card ≤ ∑ _C ∈ P.attach, (Ppar.r + 1) :=
              Finset.sum_le_sum fun C _ ↦ by rw [(b C.1 C.2).card_V1]; split_ifs <;> omega
          _ = (Ppar.r + 1) * P.card := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
      push_cast; exact_mod_cast hle
    have hy_bounds : (QInt.ofInt 0).toQ ≤ y ∧ y ≤ (QInt.ofInt 1).toQ := by
      rw [QInt.ofInt_zero_toQ, QInt.ofInt_one_toQ]
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt ht_pos), (div_le_iff₀ ht_pos).mpr ?_⟩
      have : Htot ≤ P.card := by omega
      have : (Htot : ℚ) ≤ (P.card : ℚ) := by exact_mod_cast this
      linarith
    have h_strip : Ppar.c_lb.toQ ≤ x + 2 * y ∧ x + 2 * y ≤ Ppar.c_ub.toQ := by
      have h1 : x + 2 * y = ((V1.card : ℚ) + 2 * (Htot : ℚ)) / (P.card : ℚ) := by
        dsimp only [x, y]; ring
      rw [h1, le_div_iff₀ ht_pos, div_le_iff₀ ht_pos]
      exact ⟨hsum_facets.1, hsum_facets.2.1⟩
    have hB_q_bound : (B.card : ℚ) + (D_f : ℚ) ≤ (Ppar.rho.toQ - 1) * (P.card : ℚ) := by
      have h1 : (P.card : ℚ) + (D_priv : ℚ) + (B.card : ℚ) = (Q.card : ℚ) := by exact_mod_cast hQ_split
      have h2 : (D_f : ℚ) ≤ (D_priv : ℚ) := by exact_mod_cast hDf_le_Dpriv
      linarith
    have hBtot_bound : B_tot ≤ Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_dt.toQ * y) := by
      have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
      have hmul : B_tot * (P.card : ℚ) ≤
          (Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_dt.toQ * y)) * (P.card : ℚ) := by
        have hL : B_tot * (P.card : ℚ) = (B.card : ℚ) + (DumTot : ℚ) := by
          dsimp only [B_tot]; rw [div_mul_cancel₀ _ hne]; push_cast; rfl
        have hR : (Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_dt.toQ * y)) * (P.card : ℚ) =
            (Ppar.rho.toQ - 1) * (P.card : ℚ) -
              ((2 * (Ppar.r : ℚ) + 1) * (P.card : ℚ) - 2 * (V1.card : ℚ) - Ppar.c_dt.toQ * (Htot : ℚ)) := by
          dsimp only [x, y]; field_simp [hne]
        rw [hL, hR]; linarith [hB_q_bound, hsum_facets.2.2.2.1]
      exact le_of_mul_le_mul_right hmul ht_pos
    have hBeff_bound : B_eff ≤ Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_d1.toQ * y) := by
      have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
      have hmul : B_eff * (P.card : ℚ) ≤
          (Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_d1.toQ * y)) * (P.card : ℚ) := by
        have hL : B_eff * (P.card : ℚ) = (B11.card : ℚ) + (B12.card : ℚ) + (Dum1 : ℚ) + (XpTot : ℚ) := by
          dsimp only [B_eff]; rw [div_mul_cancel₀ _ hne]; push_cast; ring
        have hR : (Ppar.rho.toQ - 1 - ((2 * (Ppar.r : ℚ) + 1) - 2 * x - Ppar.c_d1.toQ * y)) * (P.card : ℚ) =
            (Ppar.rho.toQ - 1) * (P.card : ℚ) -
              ((2 * (Ppar.r : ℚ) + 1) * (P.card : ℚ) - 2 * (V1.card : ℚ) - Ppar.c_d1.toQ * (Htot : ℚ)) := by
          dsimp only [x, y]; field_simp [hne]
        have hB12_q : (B11.card : ℚ) + (B12.card : ℚ) ≤ (B.card : ℚ) := by exact_mod_cast hB11_B12_le
        rw [hL, hR]; linarith [hB_q_bound, hsum_facets.2.2.1, hB12_q]
      exact le_of_mul_le_mul_right hmul ht_pos
    have hE1_bounds : 0 ≤ E1 ∧ E1 ≤ B_eff := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt ht_pos), div_le_div_of_nonneg_right ?_ (le_of_lt ht_pos)⟩
      exact_mod_cast (by omega : B11.card + Dum1 ≤ B11.card + B12.card + Dum1 + XpTot)
    have hH0_bounds : 0 ≤ H0 ∧ ((Ppar.r : ℚ) - x) / 2 - Ppar.c_h0.toQ * y ≤ H0 ∧ (3 : ℚ) / 4 * y ≤ H0 := by
      have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
      refine ⟨div_nonneg (Nat.cast_nonneg _) (by linarith), ?_, ?_⟩
      · apply le_of_mul_le_mul_right _ ht_pos
        have hL : (((Ppar.r : ℚ) - x) / 2 - Ppar.c_h0.toQ * y) * (P.card : ℚ) =
            ((Ppar.r : ℚ) * (P.card : ℚ) - (V1.card : ℚ)) / 2 - Ppar.c_h0.toQ * (Htot : ℚ) := by
          dsimp only [x, y]; field_simp [hne]
        have hR : H0 * (P.card : ℚ) = (H0_2 : ℚ) / 2 := by dsimp only [H0]; field_simp [hne]
        rw [hL, hR]; exact hsum_facets.2.2.2.2.1
      · apply le_of_mul_le_mul_right _ ht_pos
        have hL : (3 : ℚ) / 4 * y * (P.card : ℚ) = (3 : ℚ) / 4 * (Htot : ℚ) := by
          dsimp only [y]; field_simp [hne]
        have hR : H0 * (P.card : ℚ) = (H0_2 : ℚ) / 2 := by dsimp only [H0]; field_simp [hne]
        rw [hL, hR]; exact hsum_facets.2.2.2.2.2
    -- Invoke `checkD2Tree_sound`!
    have hdec := checkD2Tree_sound Ppar
      ⟨hrho_p, hlb_p, hub_p, hd1_p, hdt_p, hh0_p⟩ ⟨hd1_nn, hdt_nn, hh0_nn⟩
      x y E1 B_eff B_tot H0
      h_strip (QInt.ofInt_one_toQ ▸ hy_bounds.2) hBtot_bound hBeff_bound hE1_bounds hH0_bounds
      tr (QInt.ofInt 0) (QInt.ofInt (Ppar.r + 1)) (QInt.ofInt 0) (QInt.ofInt 1)
      (QInt.ofInt_pos 0) (QInt.ofInt_pos _) (QInt.ofInt_pos 0) (QInt.ofInt_pos 1)
      hx_bounds.1 hx_bounds.2 hy_bounds.1 hy_bounds.2 hTree
    rcases hdec with ⟨hS3_1, hS3_2⟩ | ⟨hS1_1, hS1_2⟩ | (hH0_ge1 | ⟨hH0_lt1, hS2_1, hS2_2⟩)
    · -- **STRATEGY III (`Vtot = V1 ∪ V2`):**
      have hVtot_ge_xy : (P.card : ℚ) * (x + y) ≤ (Vtot.card : ℚ) := by
        have hle : V1.card + Htot ≤ Vtot.card := by
          rw [hV1_card, hVtot_card, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun C _ ↦ Nat.add_le_add_left (Finset.card_le_card (b C.1 C.2).Hact_sub_V2) _
        have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
        have heq : (P.card : ℚ) * (x + y) = (V1.card : ℚ) + (Htot : ℚ) := by
          dsimp only [x, y]; field_simp [hne]
        rw [heq]; exact_mod_cast hle
      have hxy_ge1 : (P.card : ℚ) ≤ (P.card : ℚ) * (x + y) := by
        have := mul_le_mul_of_nonneg_left hS3_1 (le_of_lt ht_pos)
        linarith
      have hQuad_q : (P.card : ℚ) * ((Vtot.card : ℚ) + 2 * ((B.card : ℚ) + (DumTot : ℚ))) ≤ (Vtot.card : ℚ) ^ 2 := by
        have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
        have h2B : 2 * ((B.card : ℚ) + (DumTot : ℚ)) = 2 * B_tot * (P.card : ℚ) := by
          dsimp only [B_tot]; field_simp [hne]; push_cast; ring
        have hbase : 2 * B_tot * (P.card : ℚ) ^ 2 ≤ ((P.card : ℚ) * (x + y)) * ((P.card : ℚ) * (x + y) - (P.card : ℚ)) := by
          have hsq : 0 < (P.card : ℚ) ^ 2 := sq_pos_of_pos ht_pos
          have hmul := mul_le_mul_of_nonneg_left hS3_2 (le_of_lt hsq)
          have hr1 : (P.card : ℚ) ^ 2 * (2 * B_tot) = 2 * B_tot * (P.card : ℚ) ^ 2 := by ring
          have hr2 : (P.card : ℚ) ^ 2 * ((x + y) * (x + y - 1)) = ((P.card : ℚ) * (x + y)) * ((P.card : ℚ) * (x + y) - (P.card : ℚ)) := by ring
          linarith
        have hmono : ((P.card : ℚ) * (x + y)) * ((P.card : ℚ) * (x + y) - (P.card : ℚ)) ≤
            (Vtot.card : ℚ) * ((Vtot.card : ℚ) - (P.card : ℚ)) :=
          mul_le_mul hVtot_ge_xy (by linarith) (by linarith) (by linarith)
        have hexp : (Vtot.card : ℚ) * ((Vtot.card : ℚ) - (P.card : ℚ)) = (Vtot.card : ℚ) ^ 2 - (P.card : ℚ) * (Vtot.card : ℚ) := by ring
        have hlhs : (P.card : ℚ) * ((Vtot.card : ℚ) + 2 * ((B.card : ℚ) + (DumTot : ℚ))) =
            (P.card : ℚ) * (Vtot.card : ℚ) + 2 * B_tot * (P.card : ℚ) ^ 2 := by rw [h2B]; ring
        linarith
      have hQuad : P.card * (Vtot.card + 2 * (B.card + DumTot)) ≤ Vtot.card ^ 2 := by exact_mod_cast hQuad_q
      have hVtot_pos : 0 < Vtot.card := by
        have : (P.card : ℚ) ≤ (Vtot.card : ℚ) := hxy_ge1.trans hVtot_ge_xy
        have : P.card ≤ Vtot.card := by exact_mod_cast this
        omega
      exact strategy_carowei_wins Q P hQ_card hP_sub hP_disj hP_max b
        (fun C hC ↦ (b C hC).V1 ∪ (b C hC).V2) (fun C hC ↦ (b C hC).dumTot)
        (fun _ _ ↦ Finset.Subset.refl _) (fun C hC ↦ (b C hC).dumTot_spec)
        B (Finset.Subset.refl _)
        (fun S hS ↦ False.elim ((Finset.mem_sdiff.mp hS).2 (Finset.mem_sdiff.mp hS).1))
        hVtot_pos hQuad
    · -- **STRATEGY I (`V1` only, conflicts `B11 + Dum1`):**
      have hQuad_q : (P.card : ℚ) * ((V1.card : ℚ) + 2 * ((B11.card : ℚ) + (Dum1 : ℚ))) ≤ (V1.card : ℚ) ^ 2 := by
        have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
        have h2E : 2 * ((B11.card : ℚ) + (Dum1 : ℚ)) = 2 * E1 * (P.card : ℚ) := by
          dsimp only [E1]; field_simp [hne]; push_cast; ring
        have hV1x : (V1.card : ℚ) = (P.card : ℚ) * x := by dsimp only [x]; field_simp [hne]
        have hsq : 0 < (P.card : ℚ) ^ 2 := sq_pos_of_pos ht_pos
        have hmul := mul_le_mul_of_nonneg_left hS1_2 (le_of_lt hsq)
        have hr1 : (P.card : ℚ) ^ 2 * (2 * E1) = (P.card : ℚ) * (2 * E1 * (P.card : ℚ)) := by ring
        have hr2 : (P.card : ℚ) ^ 2 * (x * (x - 1)) = ((P.card : ℚ) * x) ^ 2 - (P.card : ℚ) * ((P.card : ℚ) * x) := by ring
        have hr3 : (P.card : ℚ) * ((P.card : ℚ) * x + 2 * E1 * (P.card : ℚ)) =
            (P.card : ℚ) * ((P.card : ℚ) * x) + (P.card : ℚ) * (2 * E1 * (P.card : ℚ)) := by ring
        rw [h2E, hV1x]; linarith
      have hQuad : P.card * (V1.card + 2 * (B11.card + Dum1)) ≤ V1.card ^ 2 := by exact_mod_cast hQuad_q
      have hV1_pos : 0 < V1.card := by
        have hne : (P.card : ℚ) ≠ 0 := ne_of_gt ht_pos
        have hV1x : (V1.card : ℚ) = (P.card : ℚ) * x := by dsimp only [x]; field_simp [hne]
        have : (P.card : ℚ) ≤ (V1.card : ℚ) := by
          have := mul_le_mul_of_nonneg_left hS1_1 (le_of_lt ht_pos)
          linarith
        have : P.card ≤ V1.card := by exact_mod_cast this
        omega
      exact strategy_carowei_wins Q P hQ_card hP_sub hP_disj hP_max b
        (fun C hC ↦ (b C hC).V1) (fun C hC ↦ (b C hC).dum1)
        (fun _ _ ↦ Finset.subset_union_left) (fun C hC ↦ (b C hC).dum1_spec)
        B11 (Finset.filter_subset _ _)
        (fun S hS a₁ ha1 a₂ ha2 hne h1 h2 ↦
          (Finset.mem_sdiff.mp hS).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hS).1, ⟨(a₁, a₂), ha1, ha2, hne, h1, h2⟩⟩))
        hV1_pos hQuad
    · -- **STRATEGY II-F2a (`1 ≤ H0`): pure adaptive pairing with `I1 = ∅`, `blk = ∅`!**
      let A_H (C : {C // C ∈ P}) : Finset (Action n) :=
        Classical.choose ((b C.1 C.2).adaptive ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _))
      have hA_spec : ∀ C : {C // C ∈ P},
          (∀ a ∈ A_H C, a.owner = C.1 ∧ a.rem ⊆ (b C.1 C.2).heavyF ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1) ∧
          (A_H C : Set (Action n)).Pairwise (fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem) ∧
          Disjoint ((A_H C).biUnion Action.rem) ∅ ∧
          ((b C.1 C.2).dum1.elim True (fun p ↦ ¬ (p.1 ∈ (∅ : Finset (Action n)) ∧ p.2 ∈ (∅ : Finset (Action n)))) →
            ∃ e₀ ∈ C.1.powersetCard Ppar.r, e₀ ∉ (∅ : Finset (Action n)).biUnion Action.rem ∧ e₀ ∉ (A_H C).biUnion Action.rem) ∧
          (∀ S ∈ privOf Ppar.r P Q C.1,
            ∃ e ∈ (C.1.powersetCard Ppar.r \ ((∅ : Finset (Action n)).biUnion Action.rem ∪ (A_H C).biUnion Action.rem)) ∪
                  ((∅ : Finset (Action n)).biUnion Action.add ∪ (A_H C).biUnion Action.add), e ∈ S.powersetCard Ppar.r) ∧
          (b C.1 C.2).h0_2 ≤ 2 * (A_H C).card + (∅ : Finset (Finset (Fin n))).card +
            (b C.1 C.2).xpAct.elim 0 (fun a ↦ if a ∈ (∅ : Finset (Action n)) then 1 else 0) :=
        fun C ↦ Classical.choose_spec ((b C.1 C.2).adaptive ∅ (Finset.empty_subset _) ∅ (Finset.empty_subset _))
      let I_H : Finset (Action n) := P.attach.biUnion A_H
      have hAH_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦ Disjoint (A_H C₁) (A_H C₂) := by
        intro C₁ _ C₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
        exact hne (Subtype.ext (((hA_spec C₁).1 a ha1).1.symm.trans ((hA_spec C₂).1 a ha2).1))
      have hIH_card : I_H.card = ∑ C ∈ P.attach, (A_H C).card := Finset.card_biUnion hAH_disj_P
      have hIH_ge_t : P.card ≤ I_H.card := by
        have hsum : H0_2 ≤ 2 * I_H.card := by
          rw [hIH_card, Finset.mul_sum]
          refine Finset.sum_le_sum fun C _ ↦ ?_
          have h := (hA_spec C).2.2.2.2.2
          cases hxp : (b C.1 C.2).xpAct <;> simp [hxp] at h <;> omega
        have hH0_nat : 2 * P.card ≤ H0_2 := by
          have : 2 * (P.card : ℚ) ≤ (H0_2 : ℚ) := by
            have := (le_div_iff₀ (by linarith : (0 : ℚ) < 2 * (P.card : ℚ))).mp hH0_ge1
            linarith
          exact_mod_cast this
        omega
      have hIH_sub : ∀ a ∈ I_H, a.rem ⊆ T_base ∧ a.add ⊆ H ∧ a.rem.card = a.add.card + 1 := by
        intro a ha; rcases Finset.mem_biUnion.mp ha with ⟨C, _, haC⟩
        have hv := (hA_spec C).1 a haC
        exact ⟨fun e he ↦ Finset.mem_biUnion.mpr ⟨C.1, C.2, (b C.1 C.2).heavyF_sub (hv.2.1 he)⟩, hv.2.2.1, hv.2.2.2⟩
      have hIH_rem_disj : (I_H : Set (Action n)).Pairwise fun a₁ a₂ ↦ Disjoint a₁.rem a₂.rem := by
        intro a₁ ha1 a₂ ha2 hne
        rcases Finset.mem_biUnion.mp ha1 with ⟨C₁, _, ha1'⟩
        rcases Finset.mem_biUnion.mp ha2 with ⟨C₂, _, ha2'⟩
        by_cases hCeq : C₁.1 = C₂.1
        · have hsub : C₁ = C₂ := Subtype.ext hCeq; subst hsub; exact (hA_spec C₁).2.1 ha1' ha2' hne
        · exact (hP_disj C₁.2 C₂.2 hCeq).mono
            (((hA_spec C₁).1 a₁ ha1').2.1.trans (b C₁.1 C₁.2).heavyF_sub)
            (((hA_spec C₂).1 a₂ ha2').2.1.trans (b C₂.1 C₂.2).heavyF_sub)
      have hcard := hitting_set_card_le_of_actions Q P hQ_card hP_sub hP_disj I_H hIH_sub hIH_rem_disj hIH_ge_t
      let F := (T_base \ I_H.biUnion Action.rem) ∪ I_H.biUnion Action.add
      refine ⟨F, hcard.1, ?_, hcard.2⟩
      intro S hSQ
      by_cases hSP : S ∈ P
      · have hcond : (b S hSP).dum1.elim True (fun p ↦ ¬ (p.1 ∈ (∅ : Finset (Action n)) ∧ p.2 ∈ (∅ : Finset (Action n)))) := by
          cases (b S hSP).dum1 <;> simp
        obtain ⟨e₀, he₀S, _, he₀_not⟩ := (hA_spec ⟨S, hSP⟩).2.2.2.1 hcond
        refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
        intro hrem; rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
        rcases Finset.mem_biUnion.mp ha with ⟨C, _, haC⟩
        by_cases hCS : C.1 = S
        · have hsub : C = ⟨S, hSP⟩ := Subtype.ext hCS; subst hsub
          exact he₀_not (Finset.mem_biUnion.mpr ⟨a, haC, hea⟩)
        · exact Finset.disjoint_left.mp (hP_disj hSP C.2 (Ne.symm hCS)) he₀S
            ((b C.1 C.2).heavyF_sub (((hA_spec C).1 a haC).2.1 hea))
      · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
        by_cases hS_priv : S ∈ privAll
        · rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
          obtain ⟨e, he_loc, heS⟩ := (hA_spec ⟨C, hCP⟩).2.2.2.2.1 S hSC
          simp only [Finset.biUnion_empty, Finset.empty_union] at he_loc
          refine ⟨e, ?_, heS⟩
          rcases Finset.mem_union.mp he_loc with he_keep | he_add
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
            intro hrem; rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
            rcases Finset.mem_biUnion.mp ha with ⟨C', _, haC'⟩
            by_cases hCC' : C'.1 = C
            · have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
              exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩)
            · exact Finset.disjoint_left.mp (hP_disj hCP C'.2 (Ne.symm hCC'))
                (Finset.mem_sdiff.mp he_keep).1 ((b C'.1 C'.2).heavyF_sub (((hA_spec C').1 a haC').2.1 hea))
          · rcases Finset.mem_biUnion.mp he_add with ⟨a, haC, hea⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,
              Finset.mem_biUnion.mpr ⟨⟨C, hCP⟩, Finset.mem_attach _ _, haC⟩, hea⟩)
        · have hSB : S ∈ B := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
          by_contra hnot_hit
          apply universal_d0_three_exclusion (by omega) P Q hQ_card hP_sub hP_disj hP_max S hS_QP
            (bridge_deg_ge_two P Q hP_sub hP_disj hP_max hSB)
          intro C hCS
          have hCP : C ∈ P := (Finset.mem_filter.mp hCS).1
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCS).2 with ⟨e, heS, heC⟩
          have he_rem : e ∈ I_H.biUnion Action.rem := by
            by_contra hnr
            exact hnot_hit ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, hnr⟩), heS⟩
          rcases Finset.mem_biUnion.mp he_rem with ⟨a, ha, hea⟩
          rcases Finset.mem_biUnion.mp ha with ⟨C', _, haC'⟩
          have hCC' : C'.1 = C := by
            by_contra hne
            exact Finset.disjoint_left.mp (hP_disj C'.2 hCP hne)
              ((b C'.1 C'.2).heavyF_sub (((hA_spec C').1 a haC').2.1 hea)) heC
          have hsub : C' = ⟨C, hCP⟩ := Subtype.ext hCC'; subst hsub
          obtain ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq⟩ :=
            (b C hCP).heavyF_char e (((hA_spec ⟨C, hCP⟩).1 a haC').2.1 hea)
          exact ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq ▸ heS⟩
    · -- **STRATEGY II-F2b: Vertex-Filtered Weighted Caro–Wei (`weighted_caro_wei_q`) + Adaptive Heavy Pairing!**
      exact strategy_f2b_wins hr6 Q P hQ_card hP_sub hP_disj hP_max ht_pos_nat b
        V1 rfl hV1_disj_P hV1_rem_disj hdisj_remV1_heavy B11 B12
        (fun _ ↦ Finset.mem_filter) (fun _ ↦ Finset.mem_filter)
        x E1 B_eff H0 rfl rfl rfl rfl hH0_lt1 hS2_1 hS2_2

/-- **Concise Theorem E1 (`r ≥ 6, 2 * n + 3 * r ≤ r ^ 2 + 10`):**
Corollary of `exists_d2_local_bundle`, `strategy_H_wins`, and `strategy_carowei_wins`. -/
theorem erdos_719_e1_cone_ge_six :
    ∀ r : ℕ, 6 ≤ r → ∀ n : ℕ, 2 * n + 3 * r ≤ r ^ 2 + 10 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  classical
  intro r hr n hn H hH
  let Q := cliquesOf n r H
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hQ_faces_sub : Q.biUnion (fun S ↦ S.powersetCard r) ⊆ H := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨S, hS, heS⟩
    exact (Finset.mem_filter.mp hS).2 heS
  obtain ⟨P, hP_sub, hP_disj, hP_max⟩ := exists_max_packing_family (r := r) Q
  suffices hhit : ∃ F ⊆ Q.biUnion (fun S ↦ S.powersetCard r), HitsCliques r F Q ∧ F.card ≤ r * P.card by
    rcases hhit with ⟨F, hF_sub, hF_hit, hF_card⟩
    exact exists_decomp_of_primal_packing_and_hit H hH P hP_sub hP_disj F (hF_sub.trans hQ_faces_sub) hF_hit hF_card
  by_cases hPempty : P = ∅
  · subst hPempty
    have hQempty : Q = ∅ := by
      ext S; simp only [Finset.notMem_empty, iff_false]; intro hSQ
      have := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ) (by simp [IsFaceDisjoint]); simp at this
    exact ⟨∅, Finset.empty_subset _, by simp [HitsCliques, hQempty], by simp⟩
  · have ht_pos : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPempty)
    let b : ∀ C ∈ P, D2LocalBundle (r := r) Q P C :=
      fun C hC ↦ Classical.choice (exists_d2_local_bundle hr Q P hQ_card hP_sub hP_disj hP_max hC)
    by_cases hH_wins : P.card ≤ ∑ C ∈ P.attach, (b C.1 C.2).Hact.card
    · exact strategy_H_wins hr Q P hQ_card hP_sub hP_disj hP_max b hH_wins
    · let Vtot : Finset (Action n) := P.attach.biUnion fun C ↦ (b C.1 C.2).V1 ∪ (b C.1 C.2).V2
      have hVtot_disj_P : (P.attach : Set {C // C ∈ P}).Pairwise fun C₁ C₂ ↦
          Disjoint ((b C₁.1 C₁.2).V1 ∪ (b C₁.1 C₁.2).V2) ((b C₂.1 C₂.2).V1 ∪ (b C₂.1 C₂.2).V2) := by
        intro C₁ _ C₂ _ hne; rw [Finset.disjoint_left]; intro a ha1 ha2
        exact hne (Subtype.ext (((b C₁.1 C₁.2).valid a ha1).1.symm.trans ((b C₂.1 C₂.2).valid a ha2).1))
      have hVtot_card : Vtot.card = ∑ C ∈ P.attach, ((b C.1 C.2).V1.card + (b C.1 C.2).V2.card) := by
        rw [Finset.card_biUnion hVtot_disj_P]
        exact Finset.sum_congr rfl fun C _ ↦ Finset.card_union_of_disjoint (b C.1 C.2).disj_V1_V2
      let DumTot : ℕ := ∑ C ∈ P.attach, (if (b C.1 C.2).dumTot.isSome then 1 else 0)
      let D_f : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).d
      let Htot : ℕ := ∑ C ∈ P.attach, (b C.1 C.2).Hact.card
      let privAll := P.biUnion (privOf r P Q)
      let B := (Q \ P) \ privAll
      have hCons : 2 * Vtot.card + D_f = (2 * r + 1) * P.card + DumTot := by
        rw [hVtot_card]
        have hloc : ∀ C ∈ P.attach,
            2 * ((b C.1 C.2).V1.card + (b C.1 C.2).V2.card) + (b C.1 C.2).d =
              (2 * r + 1) + (if (b C.1 C.2).dumTot.isSome then 1 else 0) := by
          intro C _
          have hd := (b C.1 C.2).d_le_r1
          rw [(b C.1 C.2).card_V1, (b C.1 C.2).card_V2, (b C.1 C.2).isSome_dumTot]
          split_ifs <;> omega
        have hsum := Finset.sum_congr rfl hloc
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_attach, smul_eq_mul] at hsum
        dsimp only [D_f, DumTot]
        rw [Finset.sum_add_distrib]
        have hmul : (2 * r + 1) * P.card = 2 * (P.card * r) + P.card * 1 := by ring
        omega
      have hV_H_ge : r * P.card ≤ Vtot.card + Htot := by
        rw [hVtot_card]
        calc r * P.card = ∑ _C ∈ P.attach, r := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ P.attach, (((b C.1 C.2).V1.card + (b C.1 C.2).V2.card) + (b C.1 C.2).Hact.card) :=
              Finset.sum_le_sum fun C _ ↦ by
                have hd := (b C.1 C.2).d_le_r1
                rw [(b C.1 C.2).card_V1, (b C.1 C.2).card_V2, (b C.1 C.2).card_Hact]
                split_ifs <;> omega
          _ = _ := Finset.sum_add_distrib
      have hV_ge_rm1 : (r - 1) * P.card ≤ Vtot.card := by
        have hmul : (r - 1) * P.card + P.card = r * P.card := by
          calc (r - 1) * P.card + P.card = (r - 1 + 1) * P.card := by ring
            _ = r * P.card := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hVtot_pos : 0 < Vtot.card := by
        have : 5 * 1 ≤ (r - 1) * P.card := Nat.mul_le_mul (by omega) ht_pos
        omega
      have hprivAll_sub : privAll ⊆ Q \ P := fun S hS ↦ by
        rcases Finset.mem_biUnion.mp hS with ⟨C, _, hSC⟩; exact (Finset.mem_filter.mp hSC).1
      have hQ_split : P.card + (∑ C ∈ P, (privOf r P Q C).card) + B.card = Q.card := by
        have h0 : privAll.card = ∑ C ∈ P, (privOf r P Q C).card := Finset.card_biUnion (privOf_pairwise_disjoint P Q)
        have h1 : B.card = (Q \ P).card - privAll.card := Finset.card_sdiff_of_subset hprivAll_sub
        have h2 : (Q \ P).card = Q.card - P.card := Finset.card_sdiff_of_subset hP_sub
        have h3 : privAll.card ≤ (Q \ P).card := Finset.card_le_card hprivAll_sub
        have h4 : P.card ≤ Q.card := Finset.card_le_card hP_sub
        omega
      have hDf_le : D_f ≤ ∑ C ∈ P, (privOf r P Q C).card := by
        rw [← Finset.sum_attach P (fun C ↦ (privOf r P Q C).card)]
        exact Finset.sum_le_sum fun C _ ↦ (b C.1 C.2).d_le_priv
      have hQ_le_nt : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
      have hQuad : P.card * (Vtot.card + 2 * (B.card + DumTot)) ≤ Vtot.card ^ 2 := by
        have hB_z : (B.card : ℤ) + (DumTot : ℤ) ≤
            (n : ℤ) * (P.card : ℤ) - (P.card : ℤ) + 2 * (Vtot.card : ℤ) - (2 * (r : ℤ) + 1) * (P.card : ℤ) := by
          have h1 : (P.card : ℤ) + ((∑ C ∈ P, (privOf r P Q C).card : ℕ) : ℤ) + (B.card : ℤ) ≤ (n : ℤ) * (P.card : ℤ) := by
            exact_mod_cast (hQ_split.symm ▸ hQ_le_nt)
          have h2 : (D_f : ℤ) ≤ ((∑ C ∈ P, (privOf r P Q C).card : ℕ) : ℤ) := by exact_mod_cast hDf_le
          have h3 : 2 * (Vtot.card : ℤ) + (D_f : ℤ) = (2 * (r : ℤ) + 1) * (P.card : ℤ) + (DumTot : ℤ) := by
            exact_mod_cast hCons
          linarith
        have hV_z : ((r : ℤ) - 1) * (P.card : ℤ) ≤ (Vtot.card : ℤ) := by
          have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          have h2 : ((r - 1 : ℕ) : ℤ) * (P.card : ℤ) ≤ (Vtot.card : ℤ) := by exact_mod_cast hV_ge_rm1
          rwa [h1] at h2
        have hn_z : 2 * (n : ℤ) + 3 * (r : ℤ) ≤ (r : ℤ) ^ 2 + 10 := by exact_mod_cast hn
        have hr_z : (6 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hshift : 0 ≤ ((Vtot.card : ℤ) - ((r : ℤ) - 1) * (P.card : ℤ)) *
            ((Vtot.card : ℤ) + ((r : ℤ) - 6) * (P.card : ℤ)) :=
          mul_nonneg (by linarith) (by nlinarith)
        have hgoal_z : (P.card : ℤ) * ((Vtot.card : ℤ) + 2 * ((B.card : ℤ) + (DumTot : ℤ))) ≤ (Vtot.card : ℤ) ^ 2 := by
          nlinarith [sq_nonneg (P.card : ℤ)]
        exact_mod_cast hgoal_z
      exact strategy_carowei_wins Q P hQ_card hP_sub hP_disj hP_max b
        (fun C hC ↦ (b C hC).V1 ∪ (b C hC).V2) (fun C hC ↦ (b C hC).dumTot)
        (fun _ _ ↦ Finset.Subset.refl _) (fun C hC ↦ (b C hC).dumTot_spec)
        B (Finset.Subset.refl _)
        (fun S hS ↦ False.elim ((Finset.mem_sdiff.mp hS).2 (Finset.mem_sdiff.mp hS).1))
        hVtot_pos hQuad

/-! ### Section 7: Main Theorems — `(6, 18)`, `(7, 21)`, `(8, 27)`, and `∀ r ≥ 6, ∀ n ≤ 3 * r` -/

private lemma params6_18_valid : ParamsValid params6_18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num [params6_18, QInt.toQ], by norm_num [params6_18, QInt.toQ], by norm_num [params6_18, QInt.toQ], ?_⟩
  intro d hd
  change d ≤ 7 at hd
  interval_cases d <;> norm_num [params6_18, QInt.toQ]

private lemma params7_21_valid : ParamsValid params7_21 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num [params7_21, QInt.toQ], by norm_num [params7_21, QInt.toQ], by norm_num [params7_21, QInt.toQ], ?_⟩
  intro d hd
  change d ≤ 8 at hd
  interval_cases d <;> norm_num [params7_21, QInt.toQ]

private lemma params8_27_valid : ParamsValid params8_27 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num [params8_27, QInt.toQ], by norm_num [params8_27, QInt.toQ], by norm_num [params8_27, QInt.toQ], ?_⟩
  intro d hd
  change d ≤ 9 at hd
  interval_cases d <;> norm_num [params8_27, QInt.toQ]

/-- **Covering inequality at `(r = 6, N = 18)`** (not itself an Erdős #719 statement):
for every family `Q` of 7-subsets of `Fin 18`, `τ(Q) ≤ 6 * ν(Q)` (using the verified
`|C| = 2,039` partition code + 522-leaf pure-kernel Theorem D2 tree). -/
theorem erdos_719_pure_r6_n18 : PureCover 18 6 := by
  apply exists_d2_pure_cover params6_18 d2tree6_18 params6_18_valid ok_d2tree6_18
  intro Q P hQ_card _ _ hP_max
  obtain ⟨C, hCw, hCdisj, hCcard⟩ := exists_code_6_18
  have havg := code_averaging_card_le C Q P hCw hCdisj hQ_card hP_max
  have hch : Nat.choose 18 7 = 31824 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 7 ≤ 18 by omega)
    have h1 : Nat.factorial 18 = 6402373705728000 := rfl
    have h2 : Nat.factorial 7 = 5040 := rfl
    have h3 : Nat.factorial 11 = 39916800 := rfl
    rw [show 18 - 7 = 11 by omega, h1, h2, h3, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 5040 * 39916800 by decide) (h.trans rfl)
  rw [hCcard, hch] at havg
  have hq : (2039 : ℚ) * (Q.card : ℚ) ≤ (31824 : ℚ) * (P.card : ℚ) := by exact_mod_cast havg
  have hrho : params6_18.rho.toQ = (31824 : ℚ) / 2039 := by norm_num [params6_18, QInt.toQ]
  rw [hrho]; linarith

/-- **Erdős Problem #719 for `r = 6` and ALL `n ≤ 18`** (including `(6, 16)`, `(6, 17)`, `(6, 18)`). -/
theorem erdos_719_r6_le_18 :
    ∀ n : ℕ, n ≤ 18 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform 6 →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition 6 D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n 6 7 :=
  fun _ hn H hH ↦ exists_decomp_of_pure_cover_le erdos_719_pure_r6_n18 hn H hH

/-- **Covering inequality at `(r = 7, N = 21)`** (not itself an Erdős #719 statement):
for every family `Q` of 8-subsets of `Fin 21`, `τ(Q) ≤ 7 * ν(Q)` (using the verified
`|C| = 10,676` hybrid modular+partition code + 60-leaf pure-kernel Theorem D2 tree). -/
theorem erdos_719_pure_r7_n21 : PureCover 21 7 := by
  apply exists_d2_pure_cover params7_21 d2tree7_21 params7_21_valid ok_d2tree7_21
  intro Q P hQ_card _ _ hP_max
  obtain ⟨C, hCw, hCdisj, hCcard⟩ := exists_code_7_21
  have havg := code_averaging_card_le C Q P hCw hCdisj hQ_card hP_max
  have hch : Nat.choose 21 8 = 203490 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 8 ≤ 21 by omega)
    have h1 : Nat.factorial 21 = 51090942171709440000 := rfl
    have h2 : Nat.factorial 8 = 40320 := rfl
    have h3 : Nat.factorial 13 = 6227020800 := rfl
    rw [show 21 - 8 = 13 by omega, h1, h2, h3, mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 40320 * 6227020800 by decide) (h.trans rfl)
  rw [hCcard, hch] at havg
  have hq : (10676 : ℚ) * (Q.card : ℚ) ≤ (203490 : ℚ) * (P.card : ℚ) := by exact_mod_cast havg
  have hrho : params7_21.rho.toQ = (203490 : ℚ) / 10676 := by norm_num [params7_21, QInt.toQ]
  rw [hrho]; linarith

/-- **Erdős Problem #719 for `r = 7` and ALL `n ≤ 21`** (including `(7, 15)`..`(7, 21)`). -/
theorem erdos_719_r7_le_21 :
    ∀ n : ℕ, n ≤ 21 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform 7 →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition 7 D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n 7 8 :=
  fun _ hn H hH ↦ exists_decomp_of_pure_cover_le erdos_719_pure_r7_n21 hn H hH

/-- **Covering inequality at `(r = 8, N = 27)`** (not itself an Erdős #719 statement):
for every family `Q` of 9-subsets of `Fin 27`, `τ(Q) ≤ 8 * ν(Q)` (via plain Graham–Sloane
`ρ = 27` + 53-leaf pure-kernel Theorem D2 tree). -/
theorem erdos_719_pure_r8_n27 : PureCover 27 8 := by
  apply exists_d2_pure_cover params8_27 d2tree8_27 params8_27_valid ok_d2tree8_27
  intro Q P hQ_card _ _ hP_max
  have hgs := graham_sloane_card_le Q P hQ_card hP_max
  have hrho : params8_27.rho.toQ = (27 : ℚ) := by norm_num [params8_27, QInt.toQ]
  rw [hrho]; exact_mod_cast hgs

/-- **Erdős Problem #719 for `r = 8` and ALL `n ≤ 27`** (strictly exceeding `3 * 8 = 24`). -/
theorem erdos_719_r8_le_27 :
    ∀ n : ℕ, n ≤ 27 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform 8 →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition 8 D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n 8 9 :=
  fun _ hn H hH ↦ exists_decomp_of_pure_cover_le erdos_719_pure_r8_n27 hn H hH

/-- **Exact Proof of `Erdos719.erdos_719_three_r_ge_eight_stmt` (`∀ r ≥ 8, ∀ n ≤ 3 * r`).** -/
theorem erdos_719_three_r_ge_eight :
    ∀ r : ℕ, 8 ≤ r → ∀ n : ℕ, n ≤ 3 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  fun r hr n hn H hH ↦ erdos_719_e1_cone_ge_six r (by omega) n (by nlinarith) H hH

/-- **MAIN LINEAR CLOSURE (`∀ r ≥ 6, ∀ n ≤ 3 * r`):**
Pure-kernel Lean 4 proof of Erdős Problem #719 for EVERY rank `r ≥ 6` and EVERY `n ≤ 3 * r`,
closing `(6, 0..18)`, `(7, 0..21)`, and all `r ≥ 8, n ≤ 3 * r` unconditionally! -/
theorem erdos_719_three_r_ge_six :
    ∀ r : ℕ, 6 ≤ r → ∀ n : ℕ, n ≤ 3 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  by_cases hr6 : r = 6
  · subst hr6; exact erdos_719_r6_le_18 n (by omega) H hH
  · by_cases hr7 : r = 7
    · subst hr7; exact erdos_719_r7_le_21 n (by omega) H hH
    · exact erdos_719_three_r_ge_eight r (by omega) n hn H hH

end Erdos719.SmallThreeR
