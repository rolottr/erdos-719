import Erdos719.Definitions

/-!
# Erdős Problem #719 — cubic range (`n ≤ 0.0081 r³` for `r ≥ 70` through `n ≤ 0.0235 r³` for `r ≥ 10⁶`)

Standalone pure-kernel Lean 4 (`v4.34.1` / Mathlib `v4.34.1`) formalization importing only
`Erdos719.Definitions`, compiling under
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`
with zero `sorry`, zero `admit`, zero `native_decide`, zero `maxHeartbeats` overrides, and
standard axioms `[propext, Classical.choice, Quot.sound]` only.

Formalizes the cubic range without measure theory:
1. **Primal Bridge, Swap Geometry, Graham–Sloane (`g ≤ n * t`), & Pure-`ℕ` Caro–Wei.**
2. **Subgraph Bridge Lemma (`e / t ≤ 2 √(2 r n) + 2 D + 2 r`):**
   Pure finite `Fintype` product-weight expectation over center retentions `(Fin t → Bool)` and
   `2 × 2` center-pair matchings `(Sym2 (Fin t) → Bool)` + local replacement (`|I| ≤ |R|`) +
   pure-`ℕ` Caro–Wei + finite Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`).
3. **Universal `d ≥ 3` Private-Face Pairing & Free-Face Reserve (`|U₀| ≥ (r - 3) t`):**
   Non-backtracking cycle-peeling (`exists_no_two_cycle_choice`), 2-for-1 star classification,
   and `universal_d0_three_exclusion` yielding either an immediate hitting set of size `≤ r * t`
   or at least `(r - 3) * t` free base faces hitting all private neighbors.
4. **Exponential Degree-Peeling:** Greedy maximum-degree removal shrinks `(e - a * t)_+` by
   factor `≤ 1 - 1 / (2 * t)` per step, leaving `≥ v * r * t` vertices and `≤ b * r² * t`
   two-base bridges after `j * t` steps (`exp (-1/2) ≤ 607/1000`).
5. **Finite Discrete Harris/FKG Inequality & Pure-`ℕ` Binned Priority Certificate:**
   Discrete priorities `π : U_final → Fin (32 * K * r)` with 1-D Chebyshev + finite product
   Harris/FKG + binned `convexOn_exp` Jensen + tail-recursive `Nat` squaring certificate
   (256 bins, `:= rfl`).
6. **Main cubic theorems and two corollaries of `erdos_719_cubic_0081_ge_70`:**
   - `erdos_719_cubic_0081_ge_70` (`∀ r ≥ 70, 10000 * n ≤ 81 * r ^ 3`)
   - `erdos_719_cubic_0092_ge_80` (`∀ r ≥ 80, 10000 * n ≤ 92 * r ^ 3`)
   - `erdos_719_cubic_0107_ge_100` (`∀ r ≥ 100, 10000 * n ≤ 107 * r ^ 3`)
   - `erdos_719_cubic_0154_ge_200` (`∀ r ≥ 200, 10000 * n ≤ 154 * r ^ 3`)
   - `erdos_719_cubic_0212_ge_1000` (`∀ r ≥ 1000, 10000 * n ≤ 212 * r ^ 3`)
   - `erdos_719_cubic_0226_ge_10000` (`∀ r ≥ 10000, 10000 * n ≤ 226 * r ^ 3`)
   - `erdos_719_cubic_0235_ge_1000000` (`∀ r ≥ 1000000, 10000 * n ≤ 235 * r ^ 3`)
   - `erdos_719_quadratic_055_ge_70` (`∀ r ≥ 70, 100 * n ≤ 55 * (r + 1) ^ 2`)
   - `erdos_719_r2_log_r_ge_70` (`∀ r ≥ 70, (n : ℝ) ≤ (81 / 10000) * r ^ 2 * Real.log r`)
-/

namespace Erdos719.Cubic

open Finset

/-! ## Section 1: Primal Bridge, Swap Geometry, Graham–Sloane, and Pure-`ℕ` Caro–Wei -/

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
  classical
  let covered : Finset (Finset (Fin n)) := P.biUnion fun S ↦ S.powersetCard r
  let rem : Finset (Finset (Fin n)) := H \ covered
  let D : Finset (Finset (Fin n)) := P ∪ rem
  have hP_card : ∀ S ∈ P, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hP_sub hS)).1).2
  have hcov_sub : covered ⊆ H := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨S, hS, heS⟩
    exact (Finset.mem_filter.mp (hP_sub hS)).2 heS
  have hcov_card : covered.card = (r + 1) * P.card := by
    rw [Finset.card_biUnion hP_disj]
    have hterm : ∀ S ∈ P, (S.powersetCard r).card = r + 1 := fun S hS ↦ by
      rw [Finset.card_powersetCard, hP_card S hS]; simp [Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hP_disj_rem : Disjoint P rem := by
    rw [Finset.disjoint_left]; intro S hSP hSrem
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
          subst heq; exact (Finset.mem_sdiff.mp hSrem).1
    · intro S hSD T hTD hne
      rcases Finset.mem_union.mp hSD with hSP | hSrem <;>
      rcases Finset.mem_union.mp hTD with hTP | hTrem
      · exact hP_disj hSP hTP hne
      · rw [Finset.disjoint_left]; intro e heS heT
        have heq : e = T := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heT).1
          (by rw [(Finset.mem_powersetCard.mp heT).2, hH T (Finset.mem_sdiff.mp hTrem).1])
        subst heq; exact (Finset.mem_sdiff.mp hTrem).2 (Finset.mem_biUnion.mpr ⟨S, hSP, heS⟩)
      · rw [Finset.disjoint_left]; intro e heS heT
        have heq : e = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heS).1
          (by rw [(Finset.mem_powersetCard.mp heS).2, hH S (Finset.mem_sdiff.mp hSrem).1])
        subst heq; exact (Finset.mem_sdiff.mp hSrem).2 (Finset.mem_biUnion.mpr ⟨T, hTP, heT⟩)
      · rw [Finset.disjoint_left]; intro e heS heT
        have h1 : e = S := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heS).1
          (by rw [(Finset.mem_powersetCard.mp heS).2, hH S (Finset.mem_sdiff.mp hSrem).1])
        have h2 : e = T := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp heT).1
          (by rw [(Finset.mem_powersetCard.mp heT).2, hH T (Finset.mem_sdiff.mp hTrem).1])
        exact hne (h1.symm.trans h2)
  have hD_card : D.card = H.card - r * P.card := by
    have hcov_le : covered.card ≤ H.card := Finset.card_le_card hcov_sub
    rw [Finset.card_union_of_disjoint hP_disj_rem, Finset.card_sdiff_of_subset hcov_sub, hcov_card]
    have hmul : (r + 1) * P.card = P.card + r * P.card := by ring
    omega
  let H' : Finset (Finset (Fin n)) := H \ F
  have hH'_sub : H' ⊆ (Finset.univ : Finset (Fin n)).powersetCard r := fun e he ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hH e (Finset.mem_sdiff.mp he).1⟩
  have hH'_free : ¬ H'.ContainsCompleteHypergraph r (r + 1) := by
    rintro ⟨S, hScard, hSsub⟩
    have hSinQ : S ∈ cliquesOf n r H := by
      rw [cliquesOf, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ S, hScard⟩, fun e he ↦ (Finset.mem_sdiff.mp (hSsub he)).1⟩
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

/-- Two distinct `(r + 1)`-sets share an `r`-face iff each is a single-vertex swap of the other. -/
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

/-- Uniqueness of the swap representation `B = insert x (A.erase u)` when `u ∈ A, x ∉ A`. -/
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

/-- Graham–Sloane modular coloring: `Q.card ≤ n * P.card` for any maximum packing `P ⊆ Q`. -/
theorem graham_sloane_card_le {n r : ℕ} (Q P : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    Q.card ≤ n * P.card := by
  by_cases hn : n = 0
  · subst hn
    have hQempty : Q = ∅ := by
      ext S; simp only [Finset.notMem_empty, iff_false]
      intro hSQ; have h1 := hQ S hSQ
      have h2 : S.card ≤ 0 := by simpa using Finset.card_le_univ S
      omega
    simp [hQempty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let cls : ℕ → Finset (Finset (Fin n)) := fun s ↦
      Q.filter fun S ↦ (∑ x ∈ S, x.val) % n = s
    have hcover : Q = (Finset.range n).biUnion cls := by
      ext S; simp only [Finset.mem_biUnion, Finset.mem_range, cls, Finset.mem_filter]
      exact ⟨fun hSQ ↦ ⟨(∑ x ∈ S, x.val) % n, Nat.mod_lt _ hn_pos, hSQ, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    have hcls_disj : ∀ s ∈ Finset.range n, IsFaceDisjoint r (cls s) := by
      intro s _ S hS T hT hne
      have hSQ := (Finset.mem_filter.mp hS).1
      have hTQ := (Finset.mem_filter.mp hT).1
      have hSmod := (Finset.mem_filter.mp hS).2
      have hTmod := (Finset.mem_filter.mp hT).2
      by_contra hnd
      rcases (share_face_iff_exists_swap (hQ S hSQ) (hQ T hTQ) hne).mp hnd with ⟨u, huS, x, hxS, rfl⟩
      have hSsum : ∑ y ∈ S, y.val = u.val + ∑ y ∈ S.erase u, y.val :=
        (Finset.add_sum_erase S (fun y : Fin n ↦ y.val) huS).symm
      have hx_not_er : x ∉ S.erase u := fun h ↦ hxS (Finset.mem_of_mem_erase h)
      have hTsum : ∑ y ∈ insert x (S.erase u), y.val = x.val + ∑ y ∈ S.erase u, y.val :=
        Finset.sum_insert hx_not_er
      rw [hSsum] at hSmod; rw [hTsum] at hTmod
      have hmod_eq : (u.val + ∑ y ∈ S.erase u, y.val) % n =
          (x.val + ∑ y ∈ S.erase u, y.val) % n := hSmod.trans hTmod.symm
      have hval_eq : u.val = x.val := by
        have hsub : ((u.val + ∑ y ∈ S.erase u, y.val) : ℤ) ≡
            ((x.val + ∑ y ∈ S.erase u, y.val) : ℤ) [ZMOD (n : ℤ)] := by
          rw [Int.ModEq]; exact_mod_cast hmod_eq
        have hsub' : (u.val : ℤ) ≡ (x.val : ℤ) [ZMOD (n : ℤ)] :=
          Int.ModEq.add_right_cancel' ((∑ y ∈ S.erase u, y.val : ℕ) : ℤ) hsub
        rw [Int.ModEq] at hsub'
        have h1 : u.val % n = x.val % n := by exact_mod_cast hsub'
        rwa [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt x.isLt] at h1
      exact hxS (Fin.ext hval_eq ▸ huS)
    calc Q.card = ((Finset.range n).biUnion cls).card := by rw [hcover]
      _ ≤ ∑ s ∈ Finset.range n, (cls s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.range n, P.card :=
          Finset.sum_le_sum fun s hs ↦ hP_max (cls s) (Finset.filter_subset _ Q) (hcls_disj s hs)
      _ = n * P.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Pure-`ℕ` Caro–Wei / Turán independent-set theorem via min-degree greedy induction. -/
theorem caro_wei_nat {α : Type*} [DecidableEq α] (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ S : Finset α, ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
      S.card ^ 2 ≤ I.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, fun _ h ↦ by simp at h, by simp at hn; subst hn; simp⟩
    · obtain ⟨u, huS, hu_min⟩ := S.exists_min_image (fun v ↦ (S.filter (adj v)).card) hne
      let d := (S.filter (adj u)).card
      let N := insert u (S.filter (adj u))
      let S' := S \ N
      have hu_not_f : u ∉ S.filter (adj u) := fun h ↦ hirr u (Finset.mem_filter.mp h).2
      have hN_sub : N ⊆ S := Finset.insert_subset huS (Finset.filter_subset _ S)
      have hN_card : N.card = d + 1 := Finset.card_insert_of_notMem hu_not_f
      have hS'_card : S'.card + (d + 1) = m := by
        rw [← hN_card, Finset.card_sdiff_of_subset hN_sub, hn]
        have hle : N.card ≤ m := hn ▸ Finset.card_le_card hN_sub
        omega
      have hlt : S'.card < m := by omega
      obtain ⟨I', hI'sub, hI'ind, hI'cw⟩ := ih S'.card hlt S' rfl
      let I := insert u I'
      have hu_not_I' : u ∉ I' := fun h ↦ (Finset.mem_sdiff.mp (hI'sub h)).2 (Finset.mem_insert_self u _)
      have hI_card : I.card = I'.card + 1 := Finset.card_insert_of_notMem hu_not_I'
      have hI_sub : I ⊆ S := Finset.insert_subset huS (hI'sub.trans Finset.sdiff_subset)
      have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y := by
        intro x hx y hy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hirr _
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'sub hy')).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'sub hy')).1, hadj⟩))
        · intro hadj
          exact (Finset.mem_sdiff.mp (hI'sub hx')).2
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'sub hx')).1, hsym _ _ hadj⟩))
        · exact hI'ind x hx' y hy'
      -- Sum of degrees on `S` exceeds sum on `S'` by at least `d * (d + 1)` (actually `≥ (d+1) * d` from `N` alone,
      -- and even better: every edge with ≥ 1 endpoint in `N` contributes `≥ 1` inside `N` and `2` if cross-edge;
      -- counting `∑_{v ∈ S} deg_S(v) ≥ ∑_{v ∈ N} deg_S(v) + ∑_{v ∈ S'} deg_{S'}(v)` is enough!).
      -- Wait: check algebra! Need `S.card^2 ≤ (I'+1) * (S.card + E_S)`.
      -- Let `E_S = ∑_{v ∈ S} deg_S(v)`, `E' = ∑_{v ∈ S'} deg_{S'}(v)`.
      -- Since every `v ∈ N` has `deg_S(v) ≥ d`, `E_S = ∑_{v ∈ N} deg_S(v) + ∑_{v ∈ S'} deg_S(v)`.
      -- Moreover, `∑_{v ∈ S'} deg_S(v) = E' + (# cross-edges)`, and for `v ∈ N`:
      -- `∑_{v ∈ N} deg_S(v) ≥ (d + 1) * d`, wait: `∑_{v ∈ S'} deg_S(v) ≥ E'`!
      -- Wait: if `N` has `d + 1` vertices, `E_S ≥ E' + (d + 1) * d` isn't tight enough for `(S'+d+1)^2` unless
      -- we also count the cross-edges OR use `deg_S(v) ≥ d` cleanly!
      -- CHECK: For every `v ∈ N`, `deg_S(v) = deg_N(v) + deg_{S'}(v) ≥ d`, so
      -- `E_S - E' = ∑_{v ∈ N} deg_S(v) + ∑_{v ∈ S'} deg_N(v) = ∑_{v ∈ N} (deg_S(v) + deg_{S'}(v))`?
      -- Even better: `∑_{v ∈ S'} deg_N(v) = ∑_{v ∈ N} deg_{S'}(v)`!
      -- And `deg_N(v) ≤ d` for `v ∈ N` (since `|N| = d + 1` and irreflexive!), so `deg_{S'}(v) = deg_S(v) - deg_N(v) ≥ d - deg_N(v)`?
      -- Wait: check standard Turán/Caro–Wei identity!
      -- `S' = m - (d+1)`, `I = I' + 1`, `E_S ≥ (d+1)*d + E'` gives:
      -- `(I'+1)*(m + E_S) = I'*(m + E_S) + (m + E_S)`.
      -- Notice `m + E_S ≥ (S' + d + 1) + (E' + (d+1)*d) = (S' + E') + (d+1)^2`!
      -- Now apply Cauchy–Schwarz `(a + b)^2 ≤ (x + y) * (a^2/x + b^2/y)` with `a = S'`, `b = d+1`, `x = I'`, `y = 1`!!
      -- WAIT A SECOND!! CHECK THAT!!
      -- `I' * (S' + E') ≥ S'^2` AND `1 * (d + 1)^2 = (d + 1)^2`!
      -- By Cauchy–Schwarz (`(S' + (d+1))^2 ≤ (I' + 1) * (S'^2 / I' + (d+1)^2)`), i.e., in pure `ℕ`:
      -- `I' * (S' + d + 1)^2 ≤ (I' + 1) * (S'^2 + I' * (d+1)^2)` because
      -- `(I'+1)*(S'^2 + I'*(d+1)^2) - I'*(S' + d+1)^2 = (S' - I'*(d+1))^2 ≥ 0`!!
      -- SO `E_S ≥ E' + (d + 1) * d` IS 100% ENOUGH!!
      have hdeg_split :
          ∑ v ∈ S', (S'.filter (adj v)).card + (d + 1) * d ≤ ∑ v ∈ S, (S.filter (adj v)).card := by
        have hpart : ∑ v ∈ S, (S.filter (adj v)).card =
            ∑ v ∈ N, (S.filter (adj v)).card + ∑ v ∈ S', (S.filter (adj v)).card := by
          have hun : N ∪ S' = S := Finset.union_sdiff_of_subset hN_sub
          rw [← hun, Finset.sum_union Finset.disjoint_sdiff]
        have hN_sum : (d + 1) * d ≤ ∑ v ∈ N, (S.filter (adj v)).card := by
          calc (d + 1) * d = ∑ _v ∈ N, d := by rw [Finset.sum_const, hN_card, smul_eq_mul]
            _ ≤ ∑ v ∈ N, (S.filter (adj v)).card :=
                Finset.sum_le_sum fun v hv ↦ hu_min v (hN_sub hv)
        have hS'_sum : ∑ v ∈ S', (S'.filter (adj v)).card ≤ ∑ v ∈ S', (S.filter (adj v)).card :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        omega
      refine ⟨I, hI_sub, hI_ind, ?_⟩
      have htot : (S'.card + ∑ v ∈ S', (S'.filter (adj v)).card) + (d + 1) ^ 2 ≤
          S.card + ∑ v ∈ S, (S.filter (adj v)).card := by
        have : (d + 1) ^ 2 = (d + 1) + (d + 1) * d := by ring
        omega
      by_cases hI'0 : I'.card = 0
      · have hS'0 : S'.card = 0 := by
          rw [hI'0, zero_mul] at hI'cw
          nlinarith
        rw [hI_card, hI'0, ← hS'_card, hS'0]
        rw [hn] at htot
        have : (0 + (d + 1)) ^ 2 = (d + 1) ^ 2 := by ring
        omega
      · have hI'_pos : 0 < I'.card := Nat.pos_of_ne_zero hI'0
        have hcs : I'.card * (S'.card + (d + 1)) ^ 2 ≤
            (I'.card + 1) * (S'.card ^ 2 + I'.card * (d + 1) ^ 2) := by
          zify
          nlinarith [sq_nonneg ((S'.card : ℤ) - (I'.card : ℤ) * ((d : ℤ) + 1))]
        have hstep : S'.card ^ 2 + I'.card * (d + 1) ^ 2 ≤
            I'.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) := by
          calc S'.card ^ 2 + I'.card * (d + 1) ^ 2
              ≤ I'.card * (S'.card + ∑ v ∈ S', (S'.filter (adj v)).card) + I'.card * (d + 1) ^ 2 :=
                Nat.add_le_add_right hI'cw _
            _ = I'.card * ((S'.card + ∑ v ∈ S', (S'.filter (adj v)).card) + (d + 1) ^ 2) := by ring
            _ ≤ I'.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card) := Nat.mul_le_mul_left _ htot
        have hmul_le : I'.card * m ^ 2 ≤
            I'.card * (I.card * (m + ∑ v ∈ S, (S.filter (adj v)).card)) := by
          calc I'.card * m ^ 2
              = I'.card * (S'.card + (d + 1)) ^ 2 := by rw [← hS'_card]
            _ ≤ (I'.card + 1) * (S'.card ^ 2 + I'.card * (d + 1) ^ 2) := hcs
            _ ≤ (I'.card + 1) * (I'.card * (S.card + ∑ v ∈ S, (S.filter (adj v)).card)) :=
                Nat.mul_le_mul_left _ hstep
            _ = I'.card * (I.card * (m + ∑ v ∈ S, (S.filter (adj v)).card)) := by
                rw [hI_card, hn]; ring
        exact Nat.le_of_mul_le_mul_left hmul_le hI'_pos

/-! ## Section 2: Finite Product-Weight Expectation and Subgraph Bridge Lemma -/

/-- General finite Bernoulli product marginal identity on `ι → Bool`:
summing `∏ i, (if b i then q i else 1 - q i)` over all `b : ι → Bool` matching `f` on `S ⊆ univ`
equals `∏ i ∈ S, (if f i then q i else 1 - q i)`. -/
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

/-- Two-base bridges of `Q` relative to a face-disjoint packing `P`:
cliques `B ∈ Q \ P` hitting exactly two centers of `P`. -/
noncomputable def twoBridges (r : ℕ) {n : ℕ} (P Q : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  open scoped Classical in
  (Q \ P).filter fun B ↦
    (P.filter fun C ↦ ¬ Disjoint (B.powersetCard r) (C.powersetCard r)).card = 2

/-- For any clique `B ∈ Q \ P` and center `C ∈ P` sharing an `r`-face with `B`,
that shared `r`-face is `B ∩ C` (unique!). -/
private lemma inter_mem_powersetCard_of_share {n r : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = r + 1) (hB : B.card = r + 1) (hne : A ≠ B)
    (hnd : ¬ Disjoint (A.powersetCard r) (B.powersetCard r)) :
    A ∩ B ∈ A.powersetCard r ∧ A ∩ B ∈ B.powersetCard r := by
  have hc := (share_face_iff_card_inter hA hB hne).mp hnd
  exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hc⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩⟩

/-- Every bridge `B` touching two distinct centers `C₁, C₂ ∈ P` (which are face-disjoint!)
forces `(C₁ ∩ C₂).card = r - 1`, `(C₁ \ C₂).card = 2`, `(C₂ \ C₁).card = 2`, and
`B = (C₁ ∩ C₂) ∪ {x, y}` for unique `x ∈ C₁ \ C₂`, `y ∈ C₂ \ C₁`. -/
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

/-- **Subgraph Bridge Lemma (`e / t ≤ 2 √(2 r n) + 2 D + 2 r`):**
For any subcollection `E ⊆ twoBridges r P Q` of two-base bridges relative to a maximum packing `P`
(`t = P.card ≥ 1`) with `r ≥ 2`, `n ≥ 1`, and maximum base-face degree `D`, we have:
`(E.card : ℝ) ≤ (2 * Real.sqrt (2 * r * n) + 2 * D + 2 * r) * P.card`. -/
theorem subgraph_bridge_bound {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (P Q E : Finset (Finset (Fin n)))
    (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hE_sub : E ⊆ twoBridges r P Q)
    (D : ℕ)
    (hD : ∀ C ∈ P, ∀ e ∈ C.powersetCard r,
      (E.filter fun B ↦ e ∈ B.powersetCard r).card ≤ D) :
    (E.card : ℝ) ≤ (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (D : ℝ) + 2 * (r : ℝ)) * (P.card : ℝ) := by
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
  -- For each bridge `B ∈ E`, extract its unique unordered pair of center indices `iB B < jB B`
  -- and its canonical 2x2 matching parity bit `bitB B : Bool`!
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
  -- Canonical 2x2 matching bit for `B ∈ E`: compares whether `x_B = min(C₁\C₂)` equals `y_B = min(C₂\C₁)`!
  let bitB (B : Finset (Fin n)) : Bool :=
    let C₁ := ctr (idx1 B)
    let C₂ := ctr (idx2 B)
    if h1 : (C₁ \ C₂).Nonempty then
      if h2 : (C₂ \ C₁).Nonempty then
        decide (((C₁ \ C₂).min' h1 ∈ B) ↔ ((C₂ \ C₁).min' h2 ∈ B))
      else false
    else false
  -- Key property 1: two distinct bridges `B₁ ≠ B₂` with the SAME `(idx1, idx2)` and SAME `bitB`
  -- are face-disjoint!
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
    -- On 2-element sets, same matching bit and `B₁ ≠ B₂` implies `x₁ ≠ x₂` AND `y₁ ≠ y₂`!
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
    -- Hence `B₁ ∩ B₂ ⊆ C₁ ∩ C₂`, which has card `r - 1 < r`!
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
  -- Key property 2: Counting conflicts for a fixed `B₁ ∈ E`!
  -- (2a) Sharing exactly ONE center with `B₁`: at most `2 * (D + r)` bridges `B₂ ∈ E`!
  have hcnt_share1 : ∀ B₁ ∈ E,
      (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        s(idx1 B₁, idx2 B₁) ≠ s(idx1 B₂, idx2 B₂) ∧
        (idx1 B₂ = idx1 B₁ ∨ idx1 B₂ = idx2 B₁ ∨ idx2 B₂ = idx1 B₁ ∨ idx2 B₂ = idx2 B₁)).card
      ≤ 2 * (D + r) := by
    intro B₁ hB₁
    -- For each of the two centers `C ∈ {ctr (idx1 B₁), ctr (idx2 B₁)}`, count bridges `B₂ ∈ E \ {B₁}`
    -- touching `C` and conflicting with `B₁`: either `B₂` shares `B₁ ∩ C` (`≤ D`), OR `B₂ = insert u (C.erase j)`
    -- with the same apex `u ∈ B₁ \ C` and `j ∈ C \ {i}` (`≤ r` choices)!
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
  -- (2b) Disjoint center pairs (`4` distinct centers): at most `r * n` conflicting bridges `B₂ ∈ E`!
  have hcnt_share0 : ∀ B₁ ∈ E,
      (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
        idx1 B₂ ≠ idx1 B₁ ∧ idx1 B₂ ≠ idx2 B₁ ∧ idx2 B₂ ≠ idx1 B₁ ∧ idx2 B₂ ≠ idx2 B₁).card
      ≤ r * n := by
    intro B₁ hB₁
    -- Every conflicting `B₂` with `B₁` shares an `r`-face `F ∈ B₁.powersetCard r` that is NOT a base
    -- face of `ctr (idx1 B₁)` or `ctr (idx2 B₁)` (since `B₂` hits neither center!).
    -- There are `(r + 1) - 2 = r - 1 ≤ r` such faces `F`, and for each `F`, `B₂ = insert z F` for `z ∈ Fin n`!
    let F_nb := (B₁.powersetCard r).filter fun F ↦
      F ≠ B₁ ∩ ctr (idx1 B₁) ∧ F ≠ B₁ ∩ ctr (idx2 B₁)
    have hF_nb_card : F_nb.card ≤ r := by
      have h1_in : B₁ ∩ ctr (idx1 B₁) ∈ B₁.powersetCard r :=
        (inter_mem_powersetCard_of_share (hB_card B₁ hB₁) (hctr_card _)
          (fun h ↦ hB_notP B₁ hB₁ (h ▸ hctr_mem _)) (hB_hits B₁ hB₁).1).1
      have hsub : F_nb ⊆ (B₁.powersetCard r).erase (B₁ ∩ ctr (idx1 B₁)) := fun F hF ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hF).2.1, (Finset.mem_filter.mp hF).1⟩
      calc F_nb.card ≤ ((B₁.powersetCard r).erase (B₁ ∩ ctr (idx1 B₁))).card := Finset.card_le_card hsub
        _ = (B₁.powersetCard r).card - 1 := Finset.card_erase_of_mem h1_in
        _ = r := by rw [Finset.card_powersetCard, hB_card B₁ hB₁]; simp [Nat.choose_succ_self_right]
    let img := (F_nb ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦ insert p.2 p.1
    have hsub : (E.filter fun B₂ ↦ B₁ ≠ B₂ ∧ ¬ Disjoint (B₁.powersetCard r) (B₂.powersetCard r) ∧
          idx1 B₂ ≠ idx1 B₁ ∧ idx1 B₂ ≠ idx2 B₁ ∧ idx2 B₂ ≠ idx1 B₁ ∧ idx2 B₂ ≠ idx2 B₁) ⊆ img := by
      intro B₂ hB₂
      obtain ⟨hB₂E, hne12, hnd12, h11, h12', h21, h22⟩ := Finset.mem_filter.mp hB₂
      let F := B₁ ∩ B₂
      have hF_card : F.card = r := (share_face_iff_card_inter (hB_card B₁ hB₁) (hB_card B₂ hB₂E) hne12).mp hnd12
      have hF_B1 : F ∈ B₁.powersetCard r := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hF_card⟩
      have hF_B2 : F ∈ B₂.powersetCard r := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hF_card⟩
      have hF_ne_ctr : ∀ k : Fin t, k ≠ idx1 B₂ → k ≠ idx2 B₂ → F ≠ B₁ ∩ ctr k := by
        intro k hk1 hk2 heq
        have hFk : F ∈ (ctr k).powersetCard r :=
          Finset.mem_powersetCard.mpr ⟨heq ▸ Finset.inter_subset_right, hF_card⟩
        have hnd2k : ¬ Disjoint (B₂.powersetCard r) ((ctr k).powersetCard r) :=
          Finset.not_disjoint_iff.mpr ⟨F, hF_B2, hFk⟩
        have hkin : ctr k ∈ P.filter fun C ↦ ¬ Disjoint (B₂.powersetCard r) (C.powersetCard r) :=
          Finset.mem_filter.mpr ⟨hctr_mem k, hnd2k⟩
        rw [(hidx_spec B₂ hB₂E).2, Finset.mem_insert, Finset.mem_singleton] at hkin
        rcases hkin with h | h
        · exact hk1 (hctr_inj h)
        · exact hk2 (hctr_inj h)
      have hF_nb : F ∈ F_nb := Finset.mem_filter.mpr
        ⟨hF_B1, hF_ne_ctr (idx1 B₁) h11.symm h21.symm, hF_ne_ctr (idx2 B₁) h12'.symm h22.symm⟩
      have hsdiff : (B₂ \ F).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hB_card B₂ hB₂E, hF_card]; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hzB2 : z ∈ B₂ := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).1
      have hB2_eq : insert z F = B₂ := by
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy); exact hzB2; exact Finset.inter_subset_right hy
        · intro hyB2
          by_cases hyF : y ∈ F
          · exact Or.inr hyF
          · have : y ∈ B₂ \ F := Finset.mem_sdiff.mpr ⟨hyB2, hyF⟩
            rw [hz_eq, Finset.mem_singleton] at this; exact Or.inl this
      exact Finset.mem_image.mpr ⟨⟨F, z⟩, Finset.mem_product.mpr ⟨hF_nb, Finset.mem_univ z⟩, hB2_eq⟩
    calc _ ≤ img.card := Finset.card_le_card hsub
      _ ≤ (F_nb ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
      _ = F_nb.card * n := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ r * n := Nat.mul_le_mul_right n hF_nb_card
  -- Now set up the finite product probability space `Ω := (Fin t → Bool) × (Sym2 (Fin t) → Bool)`
  -- with parameter `p := Real.sqrt (2 / (r * n)) ∈ (0, 1]`!
  let p : ℝ := Real.sqrt (2 / ((r : ℝ) * (n : ℝ)))
  have hrn_ge2 : (2 : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
    have : 2 ≤ r * n := by nlinarith
    exact_mod_cast this
  have hp_pos : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have hp_le1 : p ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one (by positivity)).mpr hrn_ge2
  have hp_sq : p ^ 2 = 2 / ((r : ℝ) * (n : ℝ)) :=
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
  -- Pointwise Caro–Wei + local replacement bound for EVERY `ω`:
  -- `(Sset ω).card ^ 2 ≤ (Rset ω.1).card * ((Sset ω).card + Ccnt ω)`!
  have hpointwise : ∀ ω,
      ((Sset ω).card : ℝ) ^ 2 ≤ ((Rset ω.1).card : ℝ) * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) := by
    intro ω
    let adj : Finset (Fin n) → Finset (Fin n) → Prop :=
      fun A B ↦ A ≠ B ∧ ¬ Disjoint (A.powersetCard r) (B.powersetCard r)
    obtain ⟨I, hIsub, hIind, hIcw⟩ := caro_wei_nat adj
      (fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun h ↦ hnd h.symm⟩)
      (fun _ ⟨hne, _⟩ ↦ hne rfl) (Sset ω)
    -- Local replacement: `I ∪ (P \ ctr '' Rset ω.1)` is a face-disjoint packing in `Q`!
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
  -- Exact expectations `E[|R|]`, `E[|S|]`, and upper bound on `E[C]`!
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
  -- Joint retention probability for any conflicting pair `B₁ ≠ B₂` in `E`:
  -- `0` if same center pair; `p^3/4` if 3 distinct centers; `p^4/4` if 4 distinct centers!
  have hEC : ∑ ω, w ω * (Ccnt ω : ℝ) ≤
      (E.card : ℝ) * (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) := by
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
    -- Bound each single ordered pair `(B₁, B₂)`!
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
    -- Sum `hpair_prob` over `B₂ ∈ E`, then over `B₁ ∈ E`!
    have hper_B1 : ∀ B₁ ∈ E,
        (∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0) ≤
        (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) := by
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
        _ ≤ (2 * ((D : ℝ) + (r : ℝ))) * (p ^ 3 / 4) + ((r : ℝ) * (n : ℝ)) * (p ^ 4 / 4) := by
            have h1 : (S1.card : ℝ) ≤ 2 * ((D : ℝ) + (r : ℝ)) := by
              have := hcnt_share1 B₁ hB₁; exact_mod_cast this
            have h0 : (S0.card : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
              have := hcnt_share0 B₁ hB₁; exact_mod_cast this
            have hp3 : (0 : ℝ) ≤ p ^ 3 / 4 := by positivity
            have hp4 : (0 : ℝ) ≤ p ^ 4 / 4 := by positivity
            nlinarith
        _ = (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) := by ring
    calc (∑ B₁ ∈ E, ∑ B₂ ∈ E, ∑ ω, if pairOK B₁ B₂ ω then w ω else 0)
        ≤ ∑ _B₁ ∈ E, (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) :=
          Finset.sum_le_sum hper_B1
      _ = (E.card : ℝ) * (p ^ 2 / 2) * (p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Finite Cauchy–Schwarz on `√(w ω * |R|)` and `√(w ω * (|S| + C))`!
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
  -- Cancel `E[|S|] = E.card * p^2 / 2 > 0` and substitute `p = √(2 / (r * n))`!
  have hsum_add : ∑ ω, w ω * (((Sset ω).card : ℝ) + (Ccnt ω : ℝ)) =
      (∑ ω, w ω * ((Sset ω).card : ℝ)) + (∑ ω, w ω * (Ccnt ω : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum_add, hER, hES] at hCS
  have hES_pos : 0 < (E.card : ℝ) * (p ^ 2 / 2) :=
    mul_pos (Nat.cast_pos.mpr hE_pos) (div_pos (pow_pos hp_pos 2) two_pos)
  have hpt_nn : 0 ≤ p * (t : ℝ) := mul_nonneg hp_pos.le (Nat.cast_nonneg _)
  have hstep1 : ((E.card : ℝ) * (p ^ 2 / 2)) ^ 2 ≤
      (p * (t : ℝ)) * ((E.card : ℝ) * (p ^ 2 / 2) *
        (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2)) := by
    refine hCS.trans (mul_le_mul_of_nonneg_left ?_ hpt_nn)
    linarith [hEC]
  have hstep2 : (E.card : ℝ) * (p ^ 2 / 2) ≤
      (p * (t : ℝ)) * (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2) := by
    have hmul : (E.card : ℝ) * (p ^ 2 / 2) * ((E.card : ℝ) * (p ^ 2 / 2)) ≤
        (E.card : ℝ) * (p ^ 2 / 2) * ((p * (t : ℝ)) *
          (1 + p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ) / 2)) := by
      linarith [hstep1]
    exact le_of_mul_le_mul_left hmul hES_pos
  have hstep3 : (E.card : ℝ) * p ≤
      (t : ℝ) * (2 + 2 * p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ)) := by
    have hmul : p * ((E.card : ℝ) * p) ≤
        p * ((t : ℝ) * (2 + 2 * p * ((D : ℝ) + (r : ℝ)) + p ^ 2 * (r : ℝ) * (n : ℝ))) := by
      linarith [hstep2]
    exact le_of_mul_le_mul_left hmul hp_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_rn : p ^ 2 * (r : ℝ) * (n : ℝ) = 2 := by
    rw [hp_sq]
    have hrn_ne : ((r : ℝ) * (n : ℝ)) ≠ 0 := ne_of_gt (mul_pos hr_pos hn_pos)
    calc 2 / ((r : ℝ) * (n : ℝ)) * (r : ℝ) * (n : ℝ)
        = 2 / ((r : ℝ) * (n : ℝ)) * ((r : ℝ) * (n : ℝ)) := by ring
      _ = 2 := div_mul_cancel₀ 2 hrn_ne
  have h2_over_p : 2 / p = Real.sqrt (2 * (r : ℝ) * (n : ℝ)) := by
    have hsq : (2 / p) ^ 2 = 2 * (r : ℝ) * (n : ℝ) := by
      rw [div_pow, hp_sq]
      calc (2 : ℝ) ^ 2 / (2 / ((r : ℝ) * (n : ℝ)))
          = 4 * ((r : ℝ) * (n : ℝ)) / 2 := by rw [div_div_eq_mul_div]; norm_num
        _ = 2 * (r : ℝ) * (n : ℝ) := by ring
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
  have h4p : 4 / p = 2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) := by
    rw [← h2_over_p]; ring
  rw [h4p] at hstep4
  have hteq : (t : ℝ) = (P.card : ℝ) := rfl
  rw [hteq] at hstep4
  linarith

/-! ## Section 3: Non-Backtracking Cycle-Peeling, Universal `d ≥ 3` Exclusion, and Free-Face Reserve -/

/-- Closed choice systems with `≥ 2` choices per vertex contain a directed cycle of length `≥ 3`. -/
private lemma exists_directed_cycle_ge3 {α : Type*} [DecidableEq α]
    (S : Finset α) (C : α → Finset α)
    (hclosed : ∀ x ∈ S, x ∉ C x ∧ 2 ≤ (C x).card ∧ C x ⊆ S) :
    ∀ k : ℕ, ∀ L : List α, L ≠ [] → L.length + k = S.card + 1 →
      L.Nodup → (∀ x ∈ L, x ∈ S) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), L[i + 1] ∈ C L[i]) →
      ∃ T : List α, 3 ≤ T.length ∧ T.Nodup ∧ (∀ x ∈ T, x ∈ S) ∧
        ∀ (i : ℕ) (hi : i < T.length),
          T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) ∈ C T[i] := by
  intro k
  induction k with
  | zero =>
    intro L _ hlen hnd hsub _
    exfalso
    have h1 : L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    have h2 : L.toFinset.card ≤ S.card :=
      Finset.card_le_card (fun x hx ↦ hsub x (List.mem_toFinset.mp hx))
    omega
  | succ k ih =>
    intro L hLne hlen hnd hsub hstep
    let u := L.getLast hLne
    have huS : u ∈ S := hsub u (List.getLast_mem hLne)
    obtain ⟨huNotC, hCu_ge2, hCu_sub⟩ := hclosed u huS
    have hnext_exists : ∃ w ∈ C u, ∀ hgt : 2 ≤ L.length, w ≠ L[L.length - 2]'(by omega) := by
      by_cases h2 : 2 ≤ L.length
      · let prev := L[L.length - 2]'(by omega)
        have hpos : 0 < ((C u).erase prev).card := by
          have := Finset.card_erase_le (s := C u) (a := prev)
          by_cases hp : prev ∈ C u
          · rw [Finset.card_erase_of_mem hp]; omega
          · rw [Finset.erase_eq_of_notMem hp]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_erase.mp hw).2, fun _ ↦ (Finset.mem_erase.mp hw).1⟩
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (C u).card)
        exact ⟨w, hw, fun h ↦ (h2 h).elim⟩
    obtain ⟨w, hwCu, hw_ne_prev⟩ := hnext_exists
    by_cases hwL : w ∈ L
    · let idx := L.idxOf w
      have hidx_lt : idx < L.length := List.idxOf_lt_length_of_mem hwL
      have hLidx : L[idx] = w := List.getElem_idxOf hidx_lt
      have hidx_ne_last : idx ≠ L.length - 1 := by
        intro heq
        have hwu : w = u := by
          rw [← hLidx]; simp only [u, List.getLast_eq_getElem]; congr 1
        exact huNotC (hwu ▸ hwCu)
      have hidx_ne_prev : idx + 2 ≠ L.length := by
        intro heq
        have h2 : 2 ≤ L.length := by omega
        have heq' : idx = L.length - 2 := by omega
        have hwp' : L[idx]'hidx_lt = L[L.length - 2]'(by omega) := by congr 1
        exact hw_ne_prev h2 (hLidx.symm.trans hwp')
      have hge3 : 3 ≤ L.length - idx := by omega
      let T := L.drop idx
      have hTlen : T.length = L.length - idx := List.length_drop
      have hTnd : T.Nodup := hnd.sublist (List.drop_sublist idx L)
      have hTsub : ∀ x ∈ T, x ∈ S := fun x hx ↦ hsub x (List.mem_of_mem_drop hx)
      refine ⟨T, by omega, hTnd, hTsub, fun i hi ↦ ?_⟩
      by_cases hlast : i + 1 = T.length
      · have hmod : (i + 1) % T.length = 0 := by rw [hlast, Nat.mod_self]
        have h0 : T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)) = w := by
          simp only [hmod, T, List.getElem_drop, Nat.add_zero]; exact hLidx
        have hi_eq : T[i] = u := by
          simp only [T, List.getElem_drop, u, List.getLast_eq_getElem]
          congr 1; omega
        rw [h0, hi_eq]; exact hwCu
      · have hlt_T : i + 1 < T.length := by omega
        have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt hlt_T
        simp only [hmod, T, List.getElem_drop]
        have hst := hstep (idx + i) (by omega)
        simpa [Nat.add_assoc] using hst
    · let L' := L ++ [w]
      have hL'ne : L' ≠ [] := by simp [L']
      have hL'len : L'.length + k = S.card + 1 := by simp [L']; omega
      have hL'nd : L'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton w, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton.mp hy] at hxy
        exact hwL (hxy ▸ hx)
      have hL'sub : ∀ x ∈ L', x ∈ S := by
        intro x hx; simp only [L', List.mem_append, List.mem_singleton] at hx
        rcases hx with hxL | rfl; exact hsub x hxL; exact hCu_sub hwCu
      have hL'step : ∀ (i : ℕ) (hi : i + 1 < L'.length), L'[i + 1] ∈ C L'[i] := by
        intro i hi
        have hlenL' : L'.length = L.length + 1 := by simp [L']
        by_cases hlt : i + 1 < L.length
        · have h1 : L'[i + 1] = L[i + 1] := List.getElem_append_left hlt
          have h2 : L'[i] = L[i] := List.getElem_append_left (by omega)
          rw [h1, h2]; exact hstep i hlt
        · have hi_eq : i = L.length - 1 := by omega
          have h1 : L'[i + 1] = w := by
            have hge : L.length ≤ i + 1 := by omega
            have h1' : (L ++ [w])[i + 1]'(by rw [List.length_append]; simp; omega) =
                ([w])[i + 1 - L.length]'(by simp; omega) := List.getElem_append_right hge
            simpa [L', show i + 1 - L.length = 0 by omega] using h1'
          have h2 : L'[i] = u := by
            have hi_lt : i < L.length := by omega
            have h2' : (L ++ [w])[i]'(by rw [List.length_append]; simp; omega) = L[i]'hi_lt :=
              List.getElem_append_left hi_lt
            simp only [L'] at h2' ⊢
            rw [h2']; simp only [u, List.getLast_eq_getElem]; congr 1
          rw [h1, h2]; exact hwCu
      exact ih L' hL'ne hL'len hL'nd hL'sub hL'step

/-- Non-backtracking cycle-peeling lemma: if every `u ∈ S` has `≥ 2` choices outside `{u}`,
there is a 2-cycle-free choice map `f : α → α`. -/
private lemma exists_no_two_cycle_choice {α : Type*} [DecidableEq α]
    (C : α → Finset α) :
    ∀ m : ℕ, ∀ S : Finset α, S.card ≤ m →
      (∀ u ∈ S, u ∉ C u ∧ 2 ≤ (C u).card) →
      ∃ f : α → α, (∀ u ∈ S, f u ∈ C u) ∧
        (∀ u ∈ S, ∀ v ∈ S, ¬ (f u = v ∧ f v = u)) := by
  intro m
  induction m with
  | zero =>
    intro S hcard _
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact ⟨id, fun _ h ↦ by simp [hSe] at h, fun _ h ↦ by simp [hSe] at h⟩
  | succ m ih =>
    intro S hcard hC
    by_cases hSe : S = ∅
    · exact ⟨id, fun _ h ↦ by simp [hSe] at h, fun _ h ↦ by simp [hSe] at h⟩
    · by_cases hexit : ∃ u ∈ S, ∃ c ∈ C u, c ∉ S
      · obtain ⟨u, huS, c, hcCu, hcNotS⟩ := hexit
        have hSer_card : (S.erase u).card ≤ m := by rw [Finset.card_erase_of_mem huS]; omega
        obtain ⟨f', hf'_mem, hf'_no2⟩ := ih (S.erase u) hSer_card (fun x hx ↦ hC x (Finset.mem_of_mem_erase hx))
        let f : α → α := fun x ↦ if x = u then c else f' x
        refine ⟨f, ?_, ?_⟩
        · intro x hx; dsimp only [f]; split_ifs with hxu
          · exact hxu ▸ hcCu
          · exact hf'_mem x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        · intro x hx y hy h2; dsimp only [f] at h2
          by_cases hxu : x = u <;> by_cases hyu : y = u
          · subst hxu; subst hyu; simp at h2; exact hcNotS (h2 ▸ huS)
          · simp only [hxu, hyu, ↓reduceIte] at h2; exact hcNotS (h2.1 ▸ hy)
          · simp only [hxu, hyu, ↓reduceIte] at h2; exact hcNotS (h2.2 ▸ hx)
          · simp only [hxu, hyu, ↓reduceIte] at h2
            exact hf'_no2 x (Finset.mem_erase.mpr ⟨hxu, hx⟩) y (Finset.mem_erase.mpr ⟨hyu, hy⟩) h2
      · have hclosed : ∀ u ∈ S, u ∉ C u ∧ 2 ≤ (C u).card ∧ C u ⊆ S := by
          intro u hu
          refine ⟨(hC u hu).1, (hC u hu).2, fun c hc ↦ ?_⟩
          by_contra hcNot; exact hexit ⟨u, hu, c, hc, hcNot⟩
        obtain ⟨u₀, hu₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        obtain ⟨T, hT_ge3, hT_nodup, hT_sub, hT_cyc⟩ :=
          exists_directed_cycle_ge3 S C hclosed S.card [u₀] (by simp) (by simp [Nat.add_comm])
            (List.nodup_singleton u₀) (by simp [hu₀S]) (by intro i hi; simp at hi)
        let S' : Finset α := S \ T.toFinset
        have hT_to_sub : T.toFinset ⊆ S := fun x hx ↦ hT_sub x (List.mem_toFinset.mp hx)
        have hS'_card : S'.card ≤ m := by
          rw [Finset.card_sdiff_of_subset hT_to_sub, List.toFinset_card_of_nodup hT_nodup]; omega
        obtain ⟨f', hf'_mem, hf'_no2⟩ := ih S' hS'_card (fun x hx ↦ hC x (Finset.mem_sdiff.mp hx).1)
        let f : α → α := fun x ↦
          if hx : x ∈ T then T[(T.idxOf x + 1) % T.length]'(Nat.mod_lt _ (by omega)) else f' x
        refine ⟨f, ?_, ?_⟩
        · intro x hx; dsimp only [f]; split_ifs with hxT
          · have hi_lt := List.idxOf_lt_length_of_mem hxT
            have htx := List.getElem_idxOf hi_lt
            simpa only [htx] using hT_cyc (T.idxOf x) hi_lt
          · exact hf'_mem x (Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxT (List.mem_toFinset.mp h)⟩)
        · intro x hx y hy h2; dsimp only [f] at h2
          by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
          · simp only [hxT, hyT, ↓reduceDIte] at h2
            let ix := T.idxOf x; let iy := T.idxOf y
            have hix := List.idxOf_lt_length_of_mem hxT; have hiy := List.idxOf_lt_length_of_mem hyT
            have htx := List.getElem_idxOf hix; have hty := List.getElem_idxOf hiy
            have h1 : (ix + 1) % T.length = iy :=
              (List.Nodup.getElem_inj_iff hT_nodup).mp (h2.1.trans hty.symm)
            have h2' : (iy + 1) % T.length = ix :=
              (List.Nodup.getElem_inj_iff hT_nodup).mp (h2.2.trans htx.symm)
            have hmod_step : ∀ {k : ℕ}, k < T.length →
                (k + 1) % T.length = if k + 1 = T.length then 0 else k + 1 := fun {k} hk ↦ by
              split_ifs with heq; rw [heq, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)
            rw [hmod_step hix] at h1; rw [hmod_step hiy] at h2'
            split_ifs at h1 h2' <;> omega
          · simp only [hxT, ↓reduceDIte] at h2; exact hyT (h2.1 ▸ List.getElem_mem _)
          · simp only [hyT, ↓reduceDIte] at h2; exact hxT (h2.2 ▸ List.getElem_mem _)
          · simp only [hxT, hyT, ↓reduceDIte] at h2
            exact hf'_no2 x (Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxT (List.mem_toFinset.mp h)⟩)
              y (Finset.mem_sdiff.mpr ⟨hy, fun h ↦ hyT (List.mem_toFinset.mp h)⟩) h2

/-- Private neighbors of `C ∈ P` inside `Q`. -/
noncomputable def privOf (r : ℕ) {n : ℕ} (P Q : Finset (Finset (Fin n)))
    (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  open scoped Classical in
  (Q \ P).filter fun S ↦
    (P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r)) = {C}

private lemma privOf_pairwise_share_face {n r : ℕ} (P Q : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {C : Finset (Fin n)} (hCP : C ∈ P)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ∈ privOf r P Q C) (hS₂ : S₂ ∈ privOf r P Q C) :
    ¬ Disjoint (S₁.powersetCard r) (S₂.powersetCard r) := by
  classical
  intro hdisj12
  have hS₁_QP := (Finset.mem_filter.mp hS₁).1
  have hS₂_QP := (Finset.mem_filter.mp hS₂).1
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
    intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact (Finset.mem_sdiff.mp hS₁_QP).1
    · rcases Finset.mem_insert.mp hX' with rfl | hX''
      · exact (Finset.mem_sdiff.mp hS₂_QP).1
      · exact hP_sub (Finset.mem_of_mem_erase hX'')
  have hdisj_other : ∀ {S : Finset (Fin n)},
      (P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r)) = {C} →
      ∀ X ∈ P.erase C, Disjoint (S.powersetCard r) (X.powersetCard r) := by
    intro S hnbr X hX; by_contra hnd
    have hXin : X ∈ P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hX, hnd⟩
    rw [hnbr, Finset.mem_singleton] at hXin; exact (Finset.mem_erase.mp hX).1 hXin
  have hP'_disj : IsFaceDisjoint r P' := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX' <;> rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact (hXY rfl).elim
    · rcases Finset.mem_insert.mp hY' with rfl | hY''; exact hdisj12; exact hdisj_other hS₁_nbr Y hY''
    · rcases Finset.mem_insert.mp hX' with rfl | hX''; exact hdisj12.symm; exact (hdisj_other hS₁_nbr X hX'').symm
    · rcases Finset.mem_insert.mp hX' with rfl | hX'' <;> rcases Finset.mem_insert.mp hY' with rfl | hY''
      · exact (hXY rfl).elim
      · exact hdisj_other hS₂_nbr Y hY''
      · exact (hdisj_other hS₂_nbr X hX'').symm
      · exact hP_disj (Finset.mem_of_mem_erase hX'') (Finset.mem_of_mem_erase hY'') hXY
  have hS₂_not_er : S₂ ∉ P.erase C := fun h ↦ (Finset.mem_sdiff.mp hS₂_QP).2 (Finset.mem_of_mem_erase h)
  have hS₁_not_ins : S₁ ∉ insert S₂ (P.erase C) := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hne12 h1
    · exact (Finset.mem_sdiff.mp hS₁_QP).2 (Finset.mem_of_mem_erase h2)
  have hP'_card : P'.card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem hS₁_not_ins, Finset.card_insert_of_notMem hS₂_not_er,
      Finset.card_erase_of_mem hCP]
    have hpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨C, hCP⟩; omega
  have hle := hP_max P' hP'_sub hP'_disj; omega

/-- 2-for-1 star classification of `privOf r P Q C`. -/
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
    have hSQ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).1
    have hne : C ≠ S := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hCP)
    have hCin : C ∈ P.filter fun C' ↦ ¬ Disjoint (S.powersetCard r) (C'.powersetCard r) := by
      rw [(Finset.mem_filter.mp hS).2]; exact Finset.mem_singleton_self C
    exact (share_face_iff_exists_swap hC_card (hQ S hSQ) hne).mp (fun hd ↦ (Finset.mem_filter.mp hCin).2 hd.symm)
  by_cases hempty : (privOf r P Q C).Nonempty
  · obtain ⟨S₁, hS₁⟩ := hempty
    obtain ⟨u₁, hu₁C, x₁, hx₁C, hS₁_eq⟩ := hpriv_swap S₁ hS₁
    by_cases hall_u1 : ∀ S ∈ privOf r P Q C, C.erase u₁ ∈ S.powersetCard r
    · exact Or.inr (Or.inl ⟨⟨S₁, hS₁⟩, u₁, hu₁C, hall_u1⟩)
    · push Not at hall_u1
      obtain ⟨S₂, hS₂, hS₂_not_u1⟩ := hall_u1
      obtain ⟨u₂, hu₂C, x₂, hx₂C, hS₂_eq⟩ := hpriv_swap S₂ hS₂
      have hu2_ne_u1 : u₂ ≠ u₁ := by
        rintro rfl; apply hS₂_not_u1
        rw [hS₂_eq, Finset.mem_powersetCard]
        exact ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem hu₁C, hC_card]; omega⟩
      have hswap_conflict : ∀ {ua ub xa xb : Fin n},
          ua ∈ C → xa ∉ C → ub ∈ C → xb ∉ C →
          ¬ Disjoint ((insert xa (C.erase ua)).powersetCard r) ((insert xb (C.erase ub)).powersetCard r) →
          ua = ub ∨ xa = xb := by
        intro ua ub xa xb hua hxa hub hxb hnd; by_contra hneither; push Not at hneither
        rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
        rcases Finset.mem_powersetCard.mp he1 with ⟨he1_sub, he_card⟩
        rcases Finset.mem_powersetCard.mp he2 with ⟨he2_sub, _⟩
        have he_sub : e ⊆ (C.erase ua).erase ub := by
          intro y hy; have h1 := he1_sub hy; have h2 := he2_sub hy
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rcases Finset.mem_insert.mp h2 with h2' | h2'
            · exact (hneither.2 h2').elim
            · exact (hxa (Finset.mem_of_mem_erase h2')).elim
          · rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact (hxb (Finset.mem_of_mem_erase h1')).elim
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h2').1, h1'⟩
        have hle := Finset.card_le_card he_sub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hneither.1, hub⟩),
          Finset.card_erase_of_mem hua, hC_card] at hle; omega
      have hx2_eq_x1 : x₂ = x₁ := by
        have hnd12 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₁ hS₂
        rw [hS₁_eq, hS₂_eq] at hnd12
        rcases hswap_conflict hu₁C hx₁C hu₂C hx₂C hnd12 with h | h
        · exact (hu2_ne_u1 h.symm).elim
        · exact h.symm
      have hall_x1 : ∀ S ∈ privOf r P Q C, ∃ u ∈ C, S = insert x₁ (C.erase u) := by
        intro S hS; obtain ⟨u, huC, x, hxC, hS_eq⟩ := hpriv_swap S hS
        have hx_eq : x = x₁ := by
          have hnd1 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₁ hS
          have hnd2 := privOf_pairwise_share_face P Q hP_sub hP_disj hP_max hCP hS₂ hS
          rw [hS₁_eq, hS_eq] at hnd1; rw [hS₂_eq, hx2_eq_x1, hS_eq] at hnd2
          rcases hswap_conflict hu₁C hx₁C huC hxC hnd1 with h1 | h1
          · rcases hswap_conflict hu₂C hx₁C huC hxC hnd2 with h2 | h2
            · exact (hu2_ne_u1 (h2.trans h1.symm)).elim
            · exact h2.symm
          · exact h1.symm
        exact ⟨u, huC, hx_eq ▸ hS_eq⟩
      let D_C : Finset (Fin n) := C.filter fun u ↦ insert x₁ (C.erase u) ∈ privOf r P Q C
      have hu1_D : u₁ ∈ D_C := Finset.mem_filter.mpr ⟨hu₁C, hS₁_eq ▸ hS₁⟩
      have hu2_D : u₂ ∈ D_C := Finset.mem_filter.mpr ⟨hu₂C, (hx2_eq_x1 ▸ hS₂_eq) ▸ hS₂⟩
      have hD_card : 2 ≤ D_C.card := by
        have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ D_C := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hu1_D
          · rw [Finset.mem_singleton] at hz'; subst hz'; exact hu2_D
        calc 2 = ({u₁, u₂} : Finset (Fin n)).card := (Finset.card_pair hu2_ne_u1.symm).symm
          _ ≤ D_C.card := Finset.card_le_card hsub
      have hpriv_eq : privOf r P Q C = D_C.image fun u ↦ insert x₁ (C.erase u) := by
        ext S; simp only [Finset.mem_image, D_C, Finset.mem_filter]
        exact ⟨fun hS ↦ by obtain ⟨u, huC, rfl⟩ := hall_x1 S hS; exact ⟨u, ⟨huC, hS⟩, rfl⟩,
          fun ⟨_, ⟨_, hS⟩, h⟩ ↦ h ▸ hS⟩
      exact Or.inr (Or.inr ⟨x₁, hx₁C, D_C, Finset.filter_subset _ C, hD_card, hpriv_eq⟩)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hempty)

/-- **Universal `d ≥ 3` Heavy-Private Bridge Exclusion:**
No bridge `B₀ ∈ Q \ P` of degree `≥ 2` can have every base face be a private-supporting face
of a heavy Type-2 center (`|D_C| ≥ 3`). -/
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
  let S_B := P.filter fun C ↦ ¬ Disjoint (B₀.powersetCard r) (C.powersetCard r)
  have hB₀_Q := (Finset.mem_sdiff.mp hB₀_QP).1
  have hB₀_notP := (Finset.mem_sdiff.mp hB₀_QP).2
  have hB₀_card := hQ B₀ hB₀_Q
  have hC_data : ∀ C ∈ S_B,
      ∃ (a_C v_C z_C : Fin n) (D_C : Finset (Fin n)),
        a_C ∈ B₀ ∧ a_C ∉ C ∧ v_C ∈ C ∧ v_C ∉ B₀ ∧
        C = insert v_C (B₀.erase a_C) ∧ B₀ = insert a_C (C.erase v_C) ∧
        z_C ∉ C ∧ D_C ⊆ C ∧ 3 ≤ D_C.card ∧ v_C ∈ D_C ∧
        privOf r P Q C = D_C.image (fun u ↦ insert z_C (C.erase u)) := by
    intro C hC
    have hCP := (Finset.mem_filter.mp hC).1
    have hne : B₀ ≠ C := fun h ↦ hB₀_notP (h ▸ hCP)
    obtain ⟨z_C, hzC, D_C, hDC_sub, hDC_ge3, hpriv_eq, v_C, hvD, hv_face⟩ := hAllHeavy C hC
    have hvC := hDC_sub hvD
    have hface_sub := (Finset.mem_powersetCard.mp hv_face).1
    have hface_card := (Finset.mem_powersetCard.mp hv_face).2
    have hsdiff : (B₀ \ C.erase v_C).card = 1 := by
      rw [Finset.card_sdiff_of_subset hface_sub, hB₀_card, hface_card]; omega
    rcases Finset.card_eq_one.mp hsdiff with ⟨a_C, ha_eq⟩
    have haB := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a_C)).1
    have haNotEr := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a_C)).2
    have hB_eq : B₀ = insert a_C (C.erase v_C) := by
      ext y; simp only [Finset.mem_insert]
      exact ⟨fun hyB ↦ if hy : y ∈ C.erase v_C then Or.inr hy else
        Or.inl (by have : y ∈ B₀ \ C.erase v_C := Finset.mem_sdiff.mpr ⟨hyB, hy⟩; rwa [ha_eq, Finset.mem_singleton] at this),
        by rintro (rfl | hy); exact haB; exact hface_sub hy⟩
    have haNotC : a_C ∉ C := fun haC ↦ by
      have hav : a_C = v_C := by by_contra h'; exact haNotEr (Finset.mem_erase.mpr ⟨h', haC⟩)
      exact hne (by rw [hB_eq, hav, Finset.insert_erase hvC])
    have hvNotB : v_C ∉ B₀ := by
      rw [hB_eq]; intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact haNotC (h1 ▸ hvC)
      · exact (Finset.mem_erase.mp h2).1 rfl
    have hC_eq : C = insert v_C (B₀.erase a_C) := by
      rw [show B₀.erase a_C = C.erase v_C by rw [hB_eq, Finset.erase_insert haNotEr], Finset.insert_erase hvC]
    exact ⟨a_C, v_C, z_C, D_C, haB, haNotC, hvC, hvNotB, hC_eq, hB_eq, hzC, hDC_sub, hDC_ge3, hvD, hpriv_eq⟩
  have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by omega)
  let dummy := Classical.choose hB₀_ne
  let aF C := if h : C ∈ S_B then Classical.choose (hC_data C h) else dummy
  let vF C := if h : C ∈ S_B then Classical.choose (Classical.choose_spec (hC_data C h)) else dummy
  let zF C := if h : C ∈ S_B then Classical.choose (Classical.choose_spec (Classical.choose_spec (hC_data C h))) else dummy
  let DF C := if h : C ∈ S_B then Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hC_data C h)))) else ∅
  have hspec : ∀ C ∈ S_B,
      aF C ∈ B₀ ∧ aF C ∉ C ∧ vF C ∈ C ∧ vF C ∉ B₀ ∧
      C = insert (vF C) (B₀.erase (aF C)) ∧ B₀ = insert (aF C) (C.erase (vF C)) ∧
      zF C ∉ C ∧ DF C ⊆ C ∧ 3 ≤ (DF C).card ∧ vF C ∈ DF C ∧
      privOf r P Q C = (DF C).image (fun u ↦ insert (zF C) (C.erase u)) := fun C hC ↦ by
    simp only [aF, vF, zF, DF, hC, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hC_data C hC))))
  have ha_inj : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, aF C₁ = aF C₂ → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq; by_contra hne
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, _, hC1_eq, _⟩
    rcases hspec C₂ hC₂ with ⟨_, _, _, _, hC2_eq, _⟩
    have hcard_er : (B₀.erase (aF C₁)).card = r := by rw [Finset.card_erase_of_mem ha1B, hB₀_card]; omega
    have hshare : ¬ Disjoint (C₁.powersetCard r) (C₂.powersetCard r) :=
      Finset.not_disjoint_iff.mpr ⟨B₀.erase (aF C₁),
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by rw [hC1_eq]; exact Finset.mem_insert_of_mem hx, hcard_er⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by rw [hC2_eq, ← heq]; exact Finset.mem_insert_of_mem hx, hcard_er⟩⟩
    exact hshare (hP_disj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hne)
  have hv_inj : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ → vF C₁ ≠ vF C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne hv_eq
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, hv1NotB, hC1_eq, _⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, _, _, _, hC2_eq, _⟩
    have ha_ne : aF C₁ ≠ aF C₂ := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    let e := insert (vF C₁) ((B₀.erase (aF C₁)).erase (aF C₂))
    have he_card : e.card = r := by
      have hv_not : vF C₁ ∉ (B₀.erase (aF C₁)).erase (aF C₂) := fun h ↦
        hv1NotB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha_ne, ha2B⟩),
        Finset.card_erase_of_mem ha1B, hB₀_card]; omega
    exact Finset.disjoint_left.mp (hP_disj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hne)
      (Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        rw [hC1_eq]; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx'), he_card⟩)
      (Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
        rw [hC2_eq, ← hv_eq]; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1,
            Finset.mem_of_mem_erase (Finset.mem_erase.mp hx').2⟩), he_card⟩)
  have hz_not_B₀ : ∀ C ∈ S_B, zF C ∉ B₀ := by
    intro C hC hzB
    rcases hspec C hC with ⟨_, _, _, _, hC_eq, hB_eq, hzNotC, _, _, hvDF, hpriv_eq⟩
    have hz_eq_a : zF C = aF C := by
      by_contra hne
      have hzC : zF C ∈ insert (vF C) (B₀.erase (aF C)) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hzB⟩)
      exact hzNotC ((Finset.ext_iff.mp hC_eq (zF C)).mpr hzC)
    have hP0_priv : insert (zF C) (C.erase (vF C)) ∈ privOf r P Q C := by
      rw [hpriv_eq]; exact Finset.mem_image_of_mem _ hvDF
    have hnbr_eq : S_B = {C} := by
      have h := (Finset.mem_filter.mp hP0_priv).2
      rw [hz_eq_a, ← hB_eq] at h; exact h
    have hdeg_SB : 2 ≤ S_B.card := hB₀_deg
    rw [hnbr_eq, Finset.card_singleton] at hdeg_SB; omega
  have hz_ne_v : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ → zF C₁ ≠ vF C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne hzv
    rcases hspec C₁ hC₁ with ⟨ha1B, _, _, hv1NotB, hC1_eq, _, _, _, _, hv1DF, hpriv1⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, _, _, hv2NotB, hC2_eq, _⟩
    have ha_ne : aF C₁ ≠ aF C₂ := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    let P₀ := insert (zF C₁) (C₁.erase (vF C₁))
    have hP₀_priv : P₀ ∈ privOf r P Q C₁ := by rw [hpriv1]; exact Finset.mem_image_of_mem _ hv1DF
    have hEr_eq : C₁.erase (vF C₁) = B₀.erase (aF C₁) := by
      have hv_not : vF C₁ ∉ B₀.erase (aF C₁) := fun h ↦ hv1NotB (Finset.mem_of_mem_erase h)
      calc C₁.erase (vF C₁) = (insert (vF C₁) (B₀.erase (aF C₁))).erase (vF C₁) := congrArg (·.erase (vF C₁)) hC1_eq
        _ = B₀.erase (aF C₁) := Finset.erase_insert hv_not
    let e := insert (vF C₂) ((B₀.erase (aF C₁)).erase (aF C₂))
    have he_card : e.card = r := by
      have hv2_not : vF C₂ ∉ (B₀.erase (aF C₁)).erase (aF C₂) := fun h ↦
        hv2NotB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hv2_not,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha_ne, ha2B⟩),
        Finset.card_erase_of_mem ha1B, hB₀_card]; omega
    have hnd : ¬ Disjoint (P₀.powersetCard r) (C₂.powersetCard r) :=
      Finset.not_disjoint_iff.mpr ⟨e,
        Finset.mem_powersetCard.mpr ⟨by dsimp only [P₀]; rw [hzv, hEr_eq]; exact Finset.insert_subset_insert _ (Finset.erase_subset _ _), he_card⟩,
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ by
          rw [hC2_eq]; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1,
              Finset.mem_of_mem_erase (Finset.mem_erase.mp hx').2⟩), he_card⟩⟩
    have hC₂_in : C₂ ∈ P.filter fun C' ↦ ¬ Disjoint (P₀.powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC₂).1, hnd⟩
    rw [(Finset.mem_filter.mp hP₀_priv).2, Finset.mem_singleton] at hC₂_in
    exact hne hC₂_in.symm
  let A := S_B.image aF
  let invA a := if h : ∃ C ∈ S_B, aF C = a then Classical.choose h else ∅
  have hinvA : ∀ C ∈ S_B, invA (aF C) = C := fun C hC ↦ by
    have hex : ∃ C' ∈ S_B, aF C' = aF C := ⟨C, hC, rfl⟩
    simp only [invA, hex, ↓reduceDIte]
    exact ha_inj _ (Classical.choose_spec hex).1 C hC (Classical.choose_spec hex).2
  let Ch a := (DF (invA a)).erase (vF (invA a))
  have hCh_cond : ∀ a ∈ A, a ∉ Ch a ∧ 2 ≤ (Ch a).card := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨C, hC, rfl⟩
    rcases hspec C hC with ⟨_, haNotC, _, _, _, _, _, hDF_sub, hDF_ge3, hvDF, _⟩
    rw [show Ch (aF C) = (DF C).erase (vF C) by simp only [Ch, hinvA C hC]]
    exact ⟨fun h ↦ haNotC (hDF_sub (Finset.mem_of_mem_erase h)), by rw [Finset.card_erase_of_mem hvDF]; omega⟩
  obtain ⟨yMap, hy_mem, hy_no2⟩ := exists_no_two_cycle_choice Ch A.card A le_rfl hCh_cond
  let W C := insert (zF C) (C.erase (yMap (aF C)))
  have hW_priv : ∀ C ∈ S_B, W C ∈ privOf r P Q C := fun C hC ↦ by
    rcases hspec C hC with ⟨_, _, _, _, _, _, _, _, _, _, hpriv_eq⟩
    have hy_in : yMap (aF C) ∈ (DF C).erase (vF C) := by
      have := hy_mem (aF C) (Finset.mem_image_of_mem aF hC); simpa only [Ch, hinvA C hC] using this
    rw [hpriv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hy_in)
  have hW_disj_B₀ : ∀ C ∈ S_B, Disjoint ((W C).powersetCard r) (B₀.powersetCard r) := by
    intro C hC; rcases hspec C hC with ⟨haB, haNotC, _, _, hC_eq, _, _, hDF_sub, _, _, _⟩
    have hy_in : yMap (aF C) ∈ (DF C).erase (vF C) := by
      have := hy_mem (aF C) (Finset.mem_image_of_mem aF hC); simpa only [Ch, hinvA C hC] using this
    have hy_ne_v := (Finset.mem_erase.mp hy_in).1
    have hyC := hDF_sub (Finset.mem_of_mem_erase hy_in)
    have hyB : yMap (aF C) ∈ B₀ := by
      have hyC' : yMap (aF C) ∈ insert (vF C) (B₀.erase (aF C)) := hC_eq ▸ hyC
      rcases Finset.mem_insert.mp hyC' with h | h
      · exact (hy_ne_v h).elim
      · exact Finset.mem_of_mem_erase h
    have hy_ne_a : yMap (aF C) ≠ aF C := fun h ↦ haNotC (h ▸ hyC)
    by_contra hnd
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e, heW, heB⟩
    have he_sub : e ⊆ (B₀.erase (aF C)).erase (yMap (aF C)) := by
      intro x hx
      have h1 := (Finset.mem_powersetCard.mp heW).1 hx
      have h2 := (Finset.mem_powersetCard.mp heB).1 hx
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact (hz_not_B₀ C hC h2).elim
      · have hxne_y := (Finset.mem_erase.mp h1').1
        have hxC := (Finset.mem_erase.mp h1').2
        exact Finset.mem_erase.mpr ⟨hxne_y, Finset.mem_erase.mpr ⟨fun h ↦ haNotC (h ▸ hxC), h2⟩⟩
    have hle := Finset.card_le_card he_sub
    rw [(Finset.mem_powersetCard.mp heW).2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy_ne_a, hyB⟩),
      Finset.card_erase_of_mem haB, hB₀_card] at hle; omega
  have hW_disj_W : ∀ C₁ ∈ S_B, ∀ C₂ ∈ S_B, C₁ ≠ C₂ → Disjoint ((W C₁).powersetCard r) ((W C₂).powersetCard r) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases hspec C₁ hC₁ with ⟨ha1B, ha1NotC, _, hv1NotB, hC1_eq, _, _, hDF1, _, _, _⟩
    rcases hspec C₂ hC₂ with ⟨ha2B, ha2NotC, _, hv2NotB, hC2_eq, _, _, hDF2, _, _, _⟩
    have hy1_in : yMap (aF C₁) ∈ (DF C₁).erase (vF C₁) := by
      have := hy_mem (aF C₁) (Finset.mem_image_of_mem aF hC₁); simpa only [Ch, hinvA C₁ hC₁] using this
    have hy2_in : yMap (aF C₂) ∈ (DF C₂).erase (vF C₂) := by
      have := hy_mem (aF C₂) (Finset.mem_image_of_mem aF hC₂); simpa only [Ch, hinvA C₂ hC₂] using this
    have hy1_ne_v1 := (Finset.mem_erase.mp hy1_in).1; have hy2_ne_v2 := (Finset.mem_erase.mp hy2_in).1
    have hy1_C1 := hDF1 (Finset.mem_of_mem_erase hy1_in); have hy2_C2 := hDF2 (Finset.mem_of_mem_erase hy2_in)
    have hy1_B : yMap (aF C₁) ∈ B₀ := by
      have hy1' : yMap (aF C₁) ∈ insert (vF C₁) (B₀.erase (aF C₁)) := hC1_eq ▸ hy1_C1
      rcases Finset.mem_insert.mp hy1' with h | h; exact (hy1_ne_v1 h).elim; exact Finset.mem_of_mem_erase h
    have hy2_B : yMap (aF C₂) ∈ B₀ := by
      have hy2' : yMap (aF C₂) ∈ insert (vF C₂) (B₀.erase (aF C₂)) := hC2_eq ▸ hy2_C2
      rcases Finset.mem_insert.mp hy2' with h | h; exact (hy2_ne_v2 h).elim; exact Finset.mem_of_mem_erase h
    have ha_ne : aF C₁ ≠ aF C₂ := fun h ↦ hne (ha_inj C₁ hC₁ C₂ hC₂ h)
    have hnot2 : ¬ (yMap (aF C₁) = aF C₂ ∧ yMap (aF C₂) = aF C₁) :=
      hy_no2 (aF C₁) (Finset.mem_image_of_mem aF hC₁) (aF C₂) (Finset.mem_image_of_mem aF hC₂)
    by_contra hnd
    rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
    have he_card := (Finset.mem_powersetCard.mp he1).2
    have h1_sub := (Finset.mem_powersetCard.mp he1).1; have h2_sub := (Finset.mem_powersetCard.mp he2).1
    -- Every `x ∈ e` lies either in `B₀ \ {a₁, a₂, y₁, y₂}` OR `x = z₁ = z₂`!
    have he_sub : e ⊆ (if zF C₁ = zF C₂ then {zF C₁} else ∅) ∪
        (((B₀.erase (aF C₁)).erase (aF C₂)).erase (yMap (aF C₁))).erase (yMap (aF C₂)) := by
      intro x hx
      have hx1 := h1_sub hx; have hx2 := h2_sub hx
      rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · rcases Finset.mem_insert.mp hx2 with hzeq | hx2'
        · exact Finset.mem_union_left _ (by simp [hzeq])
        · have hx2C := (Finset.mem_erase.mp hx2').2
          rw [hC2_eq] at hx2C
          rcases Finset.mem_insert.mp hx2C with hzv | hx2B
          · exact (hz_ne_v C₁ hC₁ C₂ hC₂ hne hzv).elim
          · exact (hz_not_B₀ C₁ hC₁ (Finset.mem_of_mem_erase hx2B)).elim
      · rcases Finset.mem_insert.mp hx2 with rfl | hx2'
        · have hx1C := (Finset.mem_erase.mp hx1').2
          rw [hC1_eq] at hx1C
          rcases Finset.mem_insert.mp hx1C with hzv | hx1B
          · exact (hz_ne_v C₂ hC₂ C₁ hC₁ hne.symm hzv).elim
          · exact (hz_not_B₀ C₂ hC₂ (Finset.mem_of_mem_erase hx1B)).elim
        · refine Finset.mem_union_right _ ?_
          have hxC1 := (Finset.mem_erase.mp hx1').2; have hxC2 := (Finset.mem_erase.mp hx2').2
          rw [hC1_eq] at hxC1; rw [hC2_eq] at hxC2
          rcases Finset.mem_insert.mp hxC1 with rfl | hxB1
          · rcases Finset.mem_insert.mp hxC2 with hv | hxB2
            · exact (hv_inj C₁ hC₁ C₂ hC₂ hne hv).elim
            · exact (hv1NotB (Finset.mem_of_mem_erase hxB2)).elim
          · rcases Finset.mem_insert.mp hxC2 with rfl | hxB2
            · exact (hv2NotB (Finset.mem_of_mem_erase hxB1)).elim
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx2').1,
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx1').1,
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxB2).1, hxB1⟩⟩⟩
    -- Wait: the set `{a₁, a₂, y₁, y₂} ⊆ B₀` has size `≥ 3` because `a₁ ≠ a₂` and `¬(y₁ = a₂ ∧ y₂ = a₁)`
    -- and `y₁ ≠ a₁` (`a₁ ∉ C₁`) and `y₂ ≠ a₂` (`a₂ ∉ C₂`)!
    have h4_ge3 : 3 ≤ ({aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)} : Finset (Fin n)).card := by
      have hy1_ne_a1 : yMap (aF C₁) ≠ aF C₁ := fun h ↦ ha1NotC (h ▸ hy1_C1)
      have hy2_ne_a2 : yMap (aF C₂) ≠ aF C₂ := fun h ↦ ha2NotC (h ▸ hy2_C2)
      by_cases h1 : yMap (aF C₁) = aF C₂
      · have h2 : yMap (aF C₂) ≠ aF C₁ := fun h ↦ hnot2 ⟨h1, h⟩
        have hsub3 : ({aF C₁, aF C₂, yMap (aF C₂)} : Finset (Fin n)) ⊆ {aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
        have h3 : ({aF C₁, aF C₂, yMap (aF C₂)} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ha_ne, h2.symm]), Finset.card_pair hy2_ne_a2.symm]
        exact h3 ▸ Finset.card_le_card hsub3
      · have hsub3 : ({aF C₁, aF C₂, yMap (aF C₁)} : Finset (Fin n)) ⊆ {aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)} := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        have h3 : ({aF C₁, aF C₂, yMap (aF C₁)} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ha_ne, hy1_ne_a1.symm]), Finset.card_pair (Ne.symm h1)]
        exact h3 ▸ Finset.card_le_card hsub3
    have hrem_eq : (((B₀.erase (aF C₁)).erase (aF C₂)).erase (yMap (aF C₁))).erase (yMap (aF C₂)) =
        B₀ \ {aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h4, h3, h2, h1, hB⟩ ↦ ⟨hB, h1, h2, h3, h4⟩, fun ⟨hB, h1, h2, h3, h4⟩ ↦ ⟨h4, h3, h2, h1, hB⟩⟩
    have h4_sub : ({aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)} : Finset (Fin n)) ⊆ B₀ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hrem_card : (B₀ \ {aF C₁, aF C₂, yMap (aF C₁), yMap (aF C₂)}).card ≤ r - 2 := by
      rw [Finset.card_sdiff_of_subset h4_sub, hB₀_card]; omega
    rw [hrem_eq] at he_sub
    have hle := (Finset.card_le_card he_sub).trans (Finset.card_union_le _ _)
    have h1_le : (if zF C₁ = zF C₂ then ({zF C₁} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  -- Now pack `P' := insert B₀ (S_B.image W ∪ (P \ S_B))` of size `P.card + 1`!
  let P' := insert B₀ (S_B.image W ∪ (P \ S_B))
  have hP'_sub : P' ⊆ Q := by
    intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB₀_Q
    · rcases Finset.mem_union.mp hX' with hXW | hXP
      · rcases Finset.mem_image.mp hXW with ⟨C, hC, rfl⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_priv C hC)).1).1
      · exact hP_sub (Finset.mem_sdiff.mp hXP).1
  have hW_disj_other : ∀ C ∈ S_B, ∀ X ∈ P \ S_B, Disjoint ((W C).powersetCard r) (X.powersetCard r) := by
    intro C hC X hX; by_contra hnd
    have hXin : X ∈ P.filter fun C' ↦ ¬ Disjoint ((W C).powersetCard r) (C'.powersetCard r) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hX).1, hnd⟩
    rw [(Finset.mem_filter.mp (hW_priv C hC)).2, Finset.mem_singleton] at hXin
    exact (Finset.mem_sdiff.mp hX).2 (hXin ▸ hC)
  have hB₀_disj_other : ∀ X ∈ P \ S_B, Disjoint (B₀.powersetCard r) (X.powersetCard r) := by
    intro X hX; by_contra hnd
    exact (Finset.mem_sdiff.mp hX).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hX).1, hnd⟩)
  have hW_inj : Set.InjOn W S_B := fun C₁ hC₁ C₂ hC₂ heq ↦ by
    by_contra hne
    have hdisj := hW_disj_W C₁ hC₁ C₂ hC₂ hne
    rw [heq] at hdisj
    have hcard_W := hQ (W C₂) (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_priv C₂ hC₂)).1).1
    have hne_f : ((W C₂).powersetCard r).Nonempty := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hcard_W]; simp)
    obtain ⟨e, he⟩ := hne_f
    exact Finset.disjoint_left.mp hdisj he he
  have hP'_disj : IsFaceDisjoint r P' := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX' <;> rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact (hXY rfl).elim
    · rcases Finset.mem_union.mp hY' with hYW | hYP
      · rcases Finset.mem_image.mp hYW with ⟨C, hC, rfl⟩; exact (hW_disj_B₀ C hC).symm
      · exact hB₀_disj_other Y hYP
    · rcases Finset.mem_union.mp hX' with hXW | hXP
      · rcases Finset.mem_image.mp hXW with ⟨C, hC, rfl⟩; exact hW_disj_B₀ C hC
      · exact (hB₀_disj_other X hXP).symm
    · rcases Finset.mem_union.mp hX' with hXW | hXP <;> rcases Finset.mem_union.mp hY' with hYW | hYP
      · rcases Finset.mem_image.mp hXW with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hYW with ⟨C₂, hC₂, rfl⟩
        exact hW_disj_W C₁ hC₁ C₂ hC₂ (fun h ↦ hXY (congrArg W h))
      · rcases Finset.mem_image.mp hXW with ⟨C, hC, rfl⟩; exact hW_disj_other C hC Y hYP
      · rcases Finset.mem_image.mp hYW with ⟨C, hC, rfl⟩; exact (hW_disj_other C hC X hXP).symm
      · exact hP_disj (Finset.mem_sdiff.mp hXP).1 (Finset.mem_sdiff.mp hYP).1 hXY
  have hB₀_not_u : B₀ ∉ S_B.image W ∪ (P \ S_B) := by
    intro h; rcases Finset.mem_union.mp h with hW | hP
    · rcases Finset.mem_image.mp hW with ⟨C, hC, heq⟩
      have hdisj := hW_disj_B₀ C hC; rw [heq] at hdisj
      have hne_f : (B₀.powersetCard r).Nonempty := Finset.card_pos.mp (by rw [Finset.card_powersetCard, hB₀_card]; simp)
      obtain ⟨e, he⟩ := hne_f; exact Finset.disjoint_left.mp hdisj he he
    · exact hB₀_notP (Finset.mem_sdiff.mp hP).1
  have hdisj_WP : Disjoint (S_B.image W) (P \ S_B) := by
    rw [Finset.disjoint_left]; intro X hXW hXP
    rcases Finset.mem_image.mp hXW with ⟨C, hC, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hW_priv C hC)).1).2 (Finset.mem_sdiff.mp hXP).1
  have hP'_card : P'.card = P.card + 1 := by
    have hSB_sub : S_B ⊆ P := Finset.filter_subset _ P
    have hle : S_B.card ≤ P.card := Finset.card_le_card hSB_sub
    rw [Finset.card_insert_of_notMem hB₀_not_u, Finset.card_union_of_disjoint hdisj_WP,
      Finset.card_image_of_injOn hW_inj, Finset.card_sdiff_of_subset hSB_sub, Nat.add_sub_of_le hle]
  have hle_max := hP_max P' hP'_sub hP'_disj
  rw [hP'_card] at hle_max
  exact Nat.not_succ_le_self P.card hle_max

/-- Helper: given any subset `D` of size `≥ 2 * m`, extract `m` pairwise-disjoint pairs inside `D`. -/
private lemma exists_disjoint_pairs {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ D : Finset α, 2 * m ≤ D.card →
      ∃ L : List (α × α), L.length = m ∧
        (∀ p ∈ L, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 ≠ p.2) ∧
        (L.flatMap fun p ↦ [p.1, p.2]).Nodup := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨[], rfl, by simp, List.nodup_nil⟩
  | succ m ih =>
    intro D hD
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (D.erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbD : b ∈ D := (Finset.mem_erase.mp hb).2
    let D' := (D.erase a).erase b
    have hD'_card : 2 * m ≤ D'.card := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
    obtain ⟨L, hLlen, hLmem, hLnd⟩ := ih D' hD'_card
    refine ⟨(a, b) :: L, by simp [hLlen], ?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨ha, hbD, hab.symm⟩
      · have h := hLmem p hp'
        exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.1),
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.2.1), h.2.2⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hnot : ∀ x : α, x = a ∨ x = b → x ∉ L.flatMap fun p ↦ [p.1, p.2] := by
        intro x hx hmem
        rcases List.mem_flatMap.mp hmem with ⟨p, hpL, hxp⟩
        have hp' := hLmem p hpL
        have hxD' : x ∈ D' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
          rcases hxp with rfl | rfl; exact hp'.1; exact hp'.2.1
        rcases hx with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hxD')).1 rfl
        · exact (Finset.mem_erase.mp hxD').1 rfl
      refine ⟨fun h ↦ by
        rcases List.mem_cons.mp h with h1 | h2
        · exact hab h1.symm
        · exact hnot a (Or.inl rfl) h2,
        hnot b (Or.inr rfl), hLnd⟩

/-- **Private-Face Pairing Dichotomy:**
Either we already have a hitting set `F ⊆ H` for `Q` with `F.card ≤ r * P.card`,
OR the set `U₀` of non-private base faces satisfies:
1. `U₀ ⊆ baseFaces`, `(r - 3) * P.card ≤ U₀.card`, and
2. `baseFaces \ U₀` hits EVERY private neighbor in `Q \ P` (so every clique in `Q` not hit by
   `baseFaces \ U₀` is either a center in `P` or has `≥ 2` base faces, all in `U₀`)! -/
theorem private_pairing_or_free_faces {n r : ℕ} (hr : 3 ≤ r)
    (H : Finset (Finset (Fin n))) (P : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ cliquesOf n r H) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ cliquesOf n r H, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    let Q := cliquesOf n r H
    let baseFaces := P.biUnion fun C ↦ C.powersetCard r
    (∃ F ⊆ H, HitsCliques r F Q ∧ F.card ≤ r * P.card) ∨
    (∃ U₀ ⊆ baseFaces, (r - 3) * P.card ≤ U₀.card ∧
      ∀ S ∈ Q \ P, (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card = 1 →
        ∃ e ∈ baseFaces \ U₀, e ∈ S.powersetCard r) := by
  classical
  intro Q baseFaces
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hbase_sub_H : baseFaces ⊆ H := fun e he ↦ by
    rcases Finset.mem_biUnion.mp he with ⟨C, hCP, heC⟩
    exact (Finset.mem_filter.mp (hP_sub hCP)).2 heC
  have hbase_card : baseFaces.card = (r + 1) * P.card := by
    rw [Finset.card_biUnion hP_disj]
    have hterm : ∀ C ∈ P, (C.powersetCard r).card = r + 1 := fun C hC ↦ by
      rw [Finset.card_powersetCard, hQ_card C (hP_sub hC)]; simp [Nat.choose_succ_self_right]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Define `privFaces C` = base faces of `C` supporting ≥ 1 private neighbor of `C`
  let privFaces (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    (C.powersetCard r).filter fun e ↦ ∃ S ∈ privOf r P Q C, e ∈ S.powersetCard r
  -- For each `C ∈ P`, `save C := if 3 ≤ (privFaces C).card then min ((privFaces C).card / 2) (r / 2) else 0`
  let save (C : Finset (Fin n)) : ℕ :=
    if 3 ≤ (privFaces C).card then min ((privFaces C).card / 2) (r / 2) else 0
  by_cases hwin : P.card ≤ ∑ C ∈ P, save C
  · -- Case 1: Pairing `2 * save C` private-supporting faces at each heavy `C` saves `≥ P.card`!
    left
    -- For each heavy `C ∈ P` (`3 ≤ (privFaces C).card`), extract star data and `save C` disjoint pairs!
    have hheavy_data : ∀ C ∈ P, 3 ≤ (privFaces C).card →
        ∃ (O_C A_C : Finset (Finset (Fin n))),
          O_C ⊆ privFaces C ∧ O_C.card = 2 * save C ∧
          A_C ⊆ H ∧ A_C.card ≤ save C ∧
          (∀ S ∈ privOf r P Q C, (∃ e ∈ C.powersetCard r \ O_C, e ∈ S.powersetCard r) ∨
            (∃ e ∈ A_C, e ∈ S.powersetCard r)) := by
      intro C hCP hge3
      have hC_card := hQ_card C (hP_sub hCP)
      rcases privOf_classify (by omega) P Q hQ_card hP_sub hP_disj hP_max hCP with h0 | ⟨_, u₀, hu₀C, h1⟩ | ⟨x_C, hxC, D_C, hDC_sub, _, hpriv_eq⟩
      · exfalso
        have hemp : privFaces C = ∅ := by ext e; simp [privFaces, h0]
        rw [hemp] at hge3; simp at hge3
      · exfalso
        have hsub1 : privFaces C ⊆ {C.erase u₀} := by
          intro e he
          obtain ⟨heC, S, hS, heS⟩ := Finset.mem_filter.mp he
          have h1' := h1 S hS
          have hSC : S ≠ C := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).2 (h ▸ hCP)
          have hinter := (share_face_iff_card_inter hC_card (hQ_card S (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).1) hSC.symm).mp
            (Finset.not_disjoint_iff.mpr ⟨e, heC, heS⟩)
          have he_eq : e = C ∩ S := Finset.eq_of_subset_of_card_le
            (Finset.subset_inter (Finset.mem_powersetCard.mp heC).1 (Finset.mem_powersetCard.mp heS).1)
            (by rw [(Finset.mem_powersetCard.mp heC).2, hinter])
          have hu_eq : C.erase u₀ = C ∩ S := Finset.eq_of_subset_of_card_le
            (Finset.subset_inter (Finset.erase_subset _ _) (Finset.mem_powersetCard.mp h1').1)
            (by rw [Finset.card_erase_of_mem hu₀C, hC_card, hinter]; omega)
          exact Finset.mem_singleton.mpr (he_eq.trans hu_eq.symm)
        have hle1 := (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le
        omega
      · -- Type 2 star: `privFaces C = D_C.image (C.erase ·)`, so `D_C.card = (privFaces C).card ≥ 3`!
        have hpf_eq : privFaces C = D_C.image (fun u ↦ C.erase u) := by
          ext e; simp only [privFaces, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨heC, S, hS, heS⟩
            rw [hpriv_eq] at hS; rcases Finset.mem_image.mp hS with ⟨u, huD, rfl⟩
            have huC := hDC_sub huD
            have hne : C ≠ insert x_C (C.erase u) := fun h ↦ hxC (h ▸ Finset.mem_insert_self _ _)
            have hinter := (share_face_iff_card_inter hC_card
              (by rw [Finset.card_insert_of_notMem (fun h ↦ hxC (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem huC, hC_card]; omega) hne).mp
              (Finset.not_disjoint_iff.mpr ⟨e, heC, heS⟩)
            have h1 : e = C ∩ insert x_C (C.erase u) := Finset.eq_of_subset_of_card_le
              (Finset.subset_inter (Finset.mem_powersetCard.mp heC).1 (Finset.mem_powersetCard.mp heS).1)
              (by rw [(Finset.mem_powersetCard.mp heC).2, hinter])
            have h2 : C.erase u = C ∩ insert x_C (C.erase u) := Finset.eq_of_subset_of_card_le
              (Finset.subset_inter (Finset.erase_subset _ _) (Finset.subset_insert _ _))
              (by rw [Finset.card_erase_of_mem huC, hC_card, hinter]; omega)
            exact ⟨u, huD, h2.trans h1.symm⟩
          · rintro ⟨u, huD, rfl⟩
            have huC := hDC_sub huD
            refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩,
              insert x_C (C.erase u), ?_, Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩⟩
            rw [hpriv_eq]; exact Finset.mem_image_of_mem _ huD
        have hinj_er : Set.InjOn (fun u ↦ C.erase u) D_C := fun u hu v hv heq ↦ by
          dsimp only at heq
          by_contra hne
          have h1 : u ∈ C.erase v := Finset.mem_erase.mpr ⟨hne, hDC_sub hu⟩
          rw [← heq] at h1; exact (Finset.mem_erase.mp h1).1 rfl
        have hDC_card : D_C.card = (privFaces C).card := by
          rw [hpf_eq, Finset.card_image_of_injOn hinj_er]
        have h2m : 2 * save C ≤ D_C.card := by
          dsimp only [save]; rw [← hDC_card]; split_ifs <;> omega
        obtain ⟨L, hLlen, hLmem, hLnd⟩ := exists_disjoint_pairs (save C) D_C h2m
        let O_verts : Finset (Fin n) := (L.flatMap fun p ↦ [p.1, p.2]).toFinset
        have hOv_sub : O_verts ⊆ D_C := fun u hu ↦ by
          rcases List.mem_flatMap.mp (List.mem_toFinset.mp hu) with ⟨p, hpL, hup⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
          rcases hup with rfl | rfl; exact (hLmem p hpL).1; exact (hLmem p hpL).2.1
        have hOv_card : O_verts.card = 2 * save C := by
          rw [List.toFinset_card_of_nodup hLnd, List.length_flatMap]
          have hmap : ∀ l : List (Fin n × Fin n),
              (l.map fun p ↦ ([p.1, p.2] : List (Fin n)).length) = List.replicate l.length 2 := fun l ↦ by
            induction l with
            | nil => rfl
            | cons _ _ ih =>
              rw [List.map_cons, ih]
              change 2 :: List.replicate _ 2 = List.replicate (_ + 1) 2
              rw [List.replicate_succ]
          rw [hmap L, List.sum_replicate, smul_eq_mul, hLlen, mul_comm]
        let O_C := O_verts.image fun u ↦ C.erase u
        let A_C := L.toFinset.image fun p ↦ insert x_C ((C.erase p.1).erase p.2)
        refine ⟨O_C, A_C, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hpf_eq]; exact Finset.image_subset_image hOv_sub
        · rw [Finset.card_image_of_injOn (hinj_er.mono hOv_sub), hOv_card]
        · intro e heA
          rcases Finset.mem_image.mp heA with ⟨p, hpL, rfl⟩
          have hp := hLmem p (List.mem_toFinset.mp hpL)
          have hS_priv : insert x_C (C.erase p.1) ∈ privOf r P Q C := by
            rw [hpriv_eq]; exact Finset.mem_image_of_mem _ hp.1
          have hS_Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS_priv).1).1
          have he_in_S : insert x_C ((C.erase p.1).erase p.2) ∈ (insert x_C (C.erase p.1)).powersetCard r := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.insert_subset_insert _ (Finset.erase_subset _ _), ?_⟩
            have hx_not : x_C ∉ (C.erase p.1).erase p.2 := fun h ↦ hxC (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
            rw [Finset.card_insert_of_notMem hx_not,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.2.2.symm, hDC_sub hp.2.1⟩),
              Finset.card_erase_of_mem (hDC_sub hp.1), hC_card]; omega
          exact (Finset.mem_filter.mp hS_Q).2 he_in_S
        · calc A_C.card ≤ L.toFinset.card := Finset.card_image_le
            _ ≤ L.length := List.toFinset_card_le L
            _ = save C := hLlen
        · intro S hS
          rw [hpriv_eq] at hS; rcases Finset.mem_image.mp hS with ⟨u, huD, rfl⟩
          have huC := hDC_sub huD
          by_cases huO : u ∈ O_verts
          · right
            rcases List.mem_flatMap.mp (List.mem_toFinset.mp huO) with ⟨p, hpL, hup⟩
            have hp := hLmem p hpL
            refine ⟨insert x_C ((C.erase p.1).erase p.2), Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hpL), ?_⟩
            rw [Finset.mem_powersetCard]
            have hx_not : x_C ∉ (C.erase p.1).erase p.2 := fun h ↦ hxC (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
            have hcard_e : (insert x_C ((C.erase p.1).erase p.2)).card = r := by
              rw [Finset.card_insert_of_notMem hx_not,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.2.2.symm, hDC_sub hp.2.1⟩),
                Finset.card_erase_of_mem (hDC_sub hp.1), hC_card]; omega
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hup
            rcases hup with rfl | rfl
            · exact ⟨Finset.insert_subset_insert _ (Finset.erase_subset _ _), hcard_e⟩
            · exact ⟨Finset.insert_subset_insert _ (by rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _), hcard_e⟩
          · left
            refine ⟨C.erase u, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,
              by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩, fun hmem ↦ ?_⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩⟩
            rcases Finset.mem_image.mp hmem with ⟨v, hvO, heq⟩
            have huv : v = u := hinj_er (hOv_sub hvO) huD heq
            exact huO (huv ▸ hvO)
    -- Assemble global `O := ⋃_{C ∈ P, heavy} O_C` and `A := ⋃_{C ∈ P, heavy} A_C`!
    let O_of (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
      if h : C ∈ P ∧ 3 ≤ (privFaces C).card then Classical.choose (hheavy_data C h.1 h.2) else ∅
    let A_of (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
      if h : C ∈ P ∧ 3 ≤ (privFaces C).card then Classical.choose (Classical.choose_spec (hheavy_data C h.1 h.2)) else ∅
    have hOA : ∀ C ∈ P, O_of C ⊆ privFaces C ∧ O_of C ⊆ C.powersetCard r ∧ (O_of C).card = 2 * save C ∧
        A_of C ⊆ H ∧ (A_of C).card ≤ save C ∧
        (3 ≤ (privFaces C).card → ∀ S ∈ privOf r P Q C,
          (∃ e ∈ C.powersetCard r \ O_of C, e ∈ S.powersetCard r) ∨ (∃ e ∈ A_of C, e ∈ S.powersetCard r)) := by
      intro C hCP
      by_cases h3 : 3 ≤ (privFaces C).card
      · have hs := Classical.choose_spec (Classical.choose_spec (hheavy_data C hCP h3))
        simp only [O_of, A_of, hCP, h3, and_self, ↓reduceDIte]
        exact ⟨hs.1, hs.1.trans (Finset.filter_subset _ _), hs.2.1, hs.2.2.1, hs.2.2.2.1, fun _ ↦ hs.2.2.2.2⟩
      · simp only [O_of, A_of, h3, and_false, ↓reduceDIte, save, ↓reduceIte]
        exact ⟨Finset.empty_subset _, Finset.empty_subset _, by simp, Finset.empty_subset _, by simp, fun h ↦ h.elim⟩
    let O_all := P.biUnion O_of
    let A_all := P.biUnion A_of
    let F := (baseFaces \ O_all) ∪ A_all
    have hO_sub_base : O_all ⊆ baseFaces := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨C, hCP, heO⟩
      exact Finset.mem_biUnion.mpr ⟨C, hCP, (hOA C hCP).2.1 heO⟩
    have hO_card : O_all.card = 2 * ∑ C ∈ P, save C := by
      rw [Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne ↦
        (hP_disj h₁ h₂ hne).mono (hOA C₁ h₁).2.1 (hOA C₂ h₂).2.1)]
      rw [Finset.sum_congr rfl fun C hC ↦ (hOA C hC).2.2.1, ← Finset.mul_sum]
    have hA_card : A_all.card ≤ ∑ C ∈ P, save C :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun C hC ↦ (hOA C hC).2.2.2.2.1)
    have hF_sub : F ⊆ H := Finset.union_subset (Finset.sdiff_subset.trans hbase_sub_H)
      (Finset.biUnion_subset.mpr fun C hC ↦ (hOA C hC).2.2.2.1)
    have hF_card : F.card ≤ r * P.card := by
      calc F.card ≤ (baseFaces \ O_all).card + A_all.card := Finset.card_union_le _ _
        _ = (r + 1) * P.card - 2 * ∑ C ∈ P, save C + A_all.card := by
            rw [Finset.card_sdiff_of_subset hO_sub_base, hbase_card, hO_card]
        _ ≤ r * P.card := by
            have hle_b : O_all.card ≤ baseFaces.card := Finset.card_le_card hO_sub_base
            rw [hO_card, hbase_card] at hle_b
            have hmul : (r + 1) * P.card = P.card + r * P.card := by ring
            omega
    have hF_hit : HitsCliques r F Q := by
      intro S hSQ
      by_cases hSP : S ∈ P
      · -- Center `S ∈ P`: `2 * save S ≤ r < r + 1`, so `S.powersetCard r \ O_of S` is nonempty!
        have hlt : (O_of S).card < (S.powersetCard r).card := by
          rw [(hOA S hSP).2.2.1, Finset.card_powersetCard, hQ_card S hSQ]
          simp only [Nat.choose_succ_self_right, save]; split_ifs <;> omega
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (hOA S hSP).2.1]; omega :
          0 < (S.powersetCard r \ O_of S).card)
        obtain ⟨heS, heNotO⟩ := Finset.mem_sdiff.mp he
        refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, heS⟩, ?_⟩), heS⟩
        intro heOall; rcases Finset.mem_biUnion.mp heOall with ⟨C', hC'P, heOC'⟩
        by_cases hSC' : S = C'
        · exact heNotO (hSC' ▸ heOC')
        · exact Finset.disjoint_left.mp (hP_disj hSP hC'P hSC') heS ((hOA C' hC'P).2.1 heOC')
      · -- Outside clique `S ∈ Q \ P`: by maximality of `P`, `S` hits `≥ 1` center in `P`!
        let S_nbr := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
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
        by_cases hdeg1 : S_nbr.card = 1
        · obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hdeg1
          have hCP : C ∈ P := (Finset.mem_filter.mp (hCeq ▸ Finset.mem_singleton_self C)).1
          have hS_priv : S ∈ privOf r P Q C := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩, hCeq⟩
          by_cases h3 : 3 ≤ (privFaces C).card
          · rcases (hOA C hCP).2.2.2.2.2 h3 S hS_priv with ⟨e, heDiff, heS⟩ | ⟨e, heA, heS⟩
            · obtain ⟨heC, heNotO⟩ := Finset.mem_sdiff.mp heDiff
              refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, ?_⟩), heS⟩
              intro heOall; rcases Finset.mem_biUnion.mp heOall with ⟨C', hC'P, heOC'⟩
              by_cases hCC' : C = C'
              · exact heNotO (hCC' ▸ heOC')
              · exact Finset.disjoint_left.mp (hP_disj hCP hC'P hCC') heC ((hOA C' hC'P).2.1 heOC')
            · exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCP, heA⟩), heS⟩
          · have hC_mem_nbr : C ∈ S_nbr := hCeq.symm ▸ Finset.mem_singleton_self C
            obtain ⟨e, heS, heC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC_mem_nbr).2
            refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, ?_⟩), heS⟩
            intro heOall; rcases Finset.mem_biUnion.mp heOall with ⟨C', hC'P, heOC'⟩
            by_cases hCC' : C = C'
            · have hOemp : O_of C = ∅ := by
                have hcond : ¬ (C ∈ P ∧ 3 ≤ (privFaces C).card) := fun h ↦ h3 h.2
                simp [O_of, hcond]
              rw [← hCC', hOemp] at heOC'; simp at heOC'
            · exact Finset.disjoint_left.mp (hP_disj hCP hC'P hCC') heC ((hOA C' hC'P).2.1 heOC')
        · -- Degree `≥ 2` bridge `S`: by `universal_d0_three_exclusion`, some base face of `S` is NOT in `O_all`!
          by_contra hnot_hit
          push Not at hnot_hit
          have hAllHeavy : ∀ C ∈ S_nbr, ∃ x_C ∉ C, ∃ D_C ⊆ C, 3 ≤ D_C.card ∧
              privOf r P Q C = D_C.image (fun u ↦ insert x_C (C.erase u)) ∧
              ∃ u_C ∈ D_C, C.erase u_C ∈ S.powersetCard r := by
            intro C hCS
            have hCP := (Finset.mem_filter.mp hCS).1
            obtain ⟨e, heS, heC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCS).2
            have heBase : e ∈ baseFaces := Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩
            have heOall : e ∈ O_all := by
              by_contra hnotO
              exact hnot_hit e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heBase, hnotO⟩)) heS
            rcases Finset.mem_biUnion.mp heOall with ⟨C', hC'P, heOC'⟩
            have hCC' : C = C' := by
              by_contra hne
              exact Finset.disjoint_left.mp (hP_disj hCP hC'P hne) heC ((hOA C' hC'P).2.1 heOC')
            rw [← hCC'] at heOC'
            have h3 : 3 ≤ (privFaces C).card := by
              by_contra hlt3
              have hOemp : O_of C = ∅ := by simp [O_of, hlt3]
              rw [hOemp] at heOC'; simp at heOC'
            have hePF : e ∈ privFaces C := (hOA C hCP).1 heOC'
            rcases privOf_classify (by omega) P Q hQ_card hP_sub hP_disj hP_max hCP with h0 | ⟨_, u₀, hu₀C, h1⟩ | ⟨x_C, hxC, D_C, hDC_sub, _, hpriv_eq⟩
            · exfalso; have : privFaces C = ∅ := by ext f; simp [privFaces, h0]
              rw [this] at h3; simp at h3
            · exfalso
              have hsub1 : privFaces C ⊆ {C.erase u₀} := by
                intro f hf; obtain ⟨hfC, S', hS', hfS'⟩ := Finset.mem_filter.mp hf
                have h1' := h1 S' hS'
                have hSC' : S' ≠ C := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS').1).2 (h ▸ hCP)
                have hC_card := hQ_card C (hP_sub hCP)
                have hinter := (share_face_iff_card_inter hC_card (hQ_card S' (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS').1).1) hSC'.symm).mp
                  (Finset.not_disjoint_iff.mpr ⟨f, hfC, hfS'⟩)
                have hf_eq : f = C ∩ S' := Finset.eq_of_subset_of_card_le
                  (Finset.subset_inter (Finset.mem_powersetCard.mp hfC).1 (Finset.mem_powersetCard.mp hfS').1)
                  (by rw [(Finset.mem_powersetCard.mp hfC).2, hinter])
                have hu_eq : C.erase u₀ = C ∩ S' := Finset.eq_of_subset_of_card_le
                  (Finset.subset_inter (Finset.erase_subset _ _) (Finset.mem_powersetCard.mp h1').1)
                  (by rw [Finset.card_erase_of_mem hu₀C, hC_card, hinter]; omega)
                exact Finset.mem_singleton.mpr (hf_eq.trans hu_eq.symm)
              have := (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le; omega
            · obtain ⟨_, S', hS', heS'⟩ := Finset.mem_filter.mp hePF
              rw [hpriv_eq] at hS'; rcases Finset.mem_image.mp hS' with ⟨u, huD, rfl⟩
              have huC := hDC_sub huD
              have hC_card := hQ_card C (hP_sub hCP)
              have hne_CS' : C ≠ insert x_C (C.erase u) := fun h ↦ hxC (h ▸ Finset.mem_insert_self _ _)
              have hinter := (share_face_iff_card_inter hC_card
                (by rw [Finset.card_insert_of_notMem (fun h ↦ hxC (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_of_mem huC, hC_card]; omega) hne_CS').mp
                (Finset.not_disjoint_iff.mpr ⟨e, heC, heS'⟩)
              have he_eq : e = C.erase u := by
                have h1 : e = C ∩ insert x_C (C.erase u) := Finset.eq_of_subset_of_card_le
                  (Finset.subset_inter (Finset.mem_powersetCard.mp heC).1 (Finset.mem_powersetCard.mp heS').1)
                  (by rw [(Finset.mem_powersetCard.mp heC).2, hinter])
                have h2 : C.erase u = C ∩ insert x_C (C.erase u) := Finset.eq_of_subset_of_card_le
                  (Finset.subset_inter (Finset.erase_subset _ _) (Finset.subset_insert _ _))
                  (by rw [Finset.card_erase_of_mem huC, hC_card, hinter]; omega)
                exact h1.trans h2.symm
              have hDC_ge3 : 3 ≤ D_C.card := by
                have hsub_pf : privFaces C ⊆ D_C.image (fun v ↦ C.erase v) := by
                  intro f hf; obtain ⟨hfC, S'', hS'', hfS''⟩ := Finset.mem_filter.mp hf
                  rw [hpriv_eq] at hS''; rcases Finset.mem_image.mp hS'' with ⟨v, hvD, rfl⟩
                  have hvC := hDC_sub hvD
                  have hne_v : C ≠ insert x_C (C.erase v) := fun h ↦ hxC (h ▸ Finset.mem_insert_self _ _)
                  have hi_v := (share_face_iff_card_inter hC_card
                    (by rw [Finset.card_insert_of_notMem (fun h ↦ hxC (Finset.mem_of_mem_erase h)),
                      Finset.card_erase_of_mem hvC, hC_card]; omega) hne_v).mp
                    (Finset.not_disjoint_iff.mpr ⟨f, hfC, hfS''⟩)
                  have hf_eq : f = C.erase v := by
                    have h1 : f = C ∩ insert x_C (C.erase v) := Finset.eq_of_subset_of_card_le
                      (Finset.subset_inter (Finset.mem_powersetCard.mp hfC).1 (Finset.mem_powersetCard.mp hfS'').1)
                      (by rw [(Finset.mem_powersetCard.mp hfC).2, hi_v])
                    have h2 : C.erase v = C ∩ insert x_C (C.erase v) := Finset.eq_of_subset_of_card_le
                      (Finset.subset_inter (Finset.erase_subset _ _) (Finset.subset_insert _ _))
                      (by rw [Finset.card_erase_of_mem hvC, hC_card, hi_v]; omega)
                    exact h1.trans h2.symm
                  exact Finset.mem_image.mpr ⟨v, hvD, hf_eq.symm⟩
                exact h3.trans ((Finset.card_le_card hsub_pf).trans Finset.card_image_le)
              exact ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq ▸ heS⟩
          exact (universal_d0_three_exclusion (by omega) P Q hQ_card hP_sub hP_disj hP_max
            S (Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩) (show 2 ≤ S_nbr.card by omega) hAllHeavy).elim
    exact ⟨F, hF_sub, hF_hit, hF_card⟩
  · -- Case 2: `∑ save C < P.card` -> `< 4 * P.card` private-supporting faces, so `≥ (r - 3) * P.card` free!
    right
    let privAll := P.biUnion privFaces
    let U₀ := baseFaces \ privAll
    have hpriv_sub : privAll ⊆ baseFaces := Finset.biUnion_subset.mpr fun C hC ↦
      (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem _ hC)
    have hper_le : ∀ C ∈ P, (privFaces C).card ≤ 2 + 2 * save C := by
      intro C hC
      have hle_r1 : (privFaces C).card ≤ r + 1 := by
        calc (privFaces C).card ≤ (C.powersetCard r).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = r + 1 := by rw [Finset.card_powersetCard, hQ_card C (hP_sub hC)]; simp [Nat.choose_succ_self_right]
      dsimp only [save]; split_ifs with h3 <;> omega
    have hpriv_card : privAll.card ≤ 4 * P.card := by
      calc privAll.card ≤ ∑ C ∈ P, (privFaces C).card := Finset.card_biUnion_le
        _ ≤ ∑ C ∈ P, (2 + 2 * save C) := Finset.sum_le_sum hper_le
        _ = 2 * P.card + 2 * ∑ C ∈ P, save C := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 4 * P.card := by omega
    refine ⟨U₀, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hpriv_sub, hbase_card]
      have hmul : (r - 3) * P.card + 4 * P.card = (r + 1) * P.card := by
        rw [← Nat.add_mul, show r - 3 + 4 = r + 1 by omega]
      omega
    · intro S hSQP hdeg1
      obtain ⟨C, hCeq⟩ := Finset.card_eq_one.mp hdeg1
      have hC_mem : C ∈ P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r) :=
        hCeq.symm ▸ Finset.mem_singleton_self C
      have hCP := (Finset.mem_filter.mp hC_mem).1
      obtain ⟨e, heS, heC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC_mem).2
      have hS_priv : S ∈ privOf r P Q C := Finset.mem_filter.mpr ⟨hSQP, hCeq⟩
      have he_priv : e ∈ privAll := Finset.mem_biUnion.mpr ⟨C, hCP, Finset.mem_filter.mpr ⟨heC, S, hS_priv, heS⟩⟩
      exact ⟨e, Finset.mem_sdiff.mpr ⟨hpriv_sub he_priv, fun h ↦ (Finset.mem_sdiff.mp h).2 he_priv⟩, heS⟩


/-! ## Section 4: Exponential Degree-Peeling -/

/-- Exact Taylor lower bound `Real.exp (-(1 / 2)) ≤ 607 / 1000` from the 6-term series of `exp (1 / 2)`. -/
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

/-- Two-base bridges whose base faces all lie inside `U`. -/
noncomputable def inducedTwoBridges {n : ℕ} (r : ℕ) (P Q U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (twoBridges r P Q).filter fun B ↦ (P.biUnion fun C ↦ C.powersetCard r) ∩ B.powersetCard r ⊆ U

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

/-- Every 2-bridge `B ∈ inducedTwoBridges r P Q U` has exactly `2` faces in `U` (its two base faces). -/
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

/-- One greedy max-degree peeling step shrinks `max 0 (|E| - A)` by at most `1 - 1 / (2 * |P|)`. -/
private lemma peel_one_step {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (P Q : Finset (Finset (Fin n))) (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hP_pos : 0 < P.card)
    (U : Finset (Finset (Fin n))) (hU_sub : U ⊆ P.biUnion fun C ↦ C.powersetCard r)
    (hU_ne : U.Nonempty) :
    let A : ℝ := (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (P.card : ℝ)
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
  have hbridge := subgraph_bridge_bound hr hn P Q E hQ hP_sub hP_disj hP_max
    (Finset.filter_subset _ _) D hD_all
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

/-- Iterated `m`-step greedy degree-peeling. -/
private lemma peel_steps {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (P Q : Finset (Finset (Fin n))) (hQ : ∀ S ∈ Q, S.card = r + 1)
    (hP_sub : P ⊆ Q) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card)
    (hP_pos : 0 < P.card) :
    ∀ m : ℕ, ∀ U₀ : Finset (Finset (Fin n)),
      U₀ ⊆ P.biUnion (fun C ↦ C.powersetCard r) → m ≤ U₀.card →
      let A : ℝ := (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (P.card : ℝ)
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

/-- Decay factor `(1 - 1 / (2 * t)) ^ (j * t) ≤ (607 / 1000) ^ j` for all `t ≥ 1`. -/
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
      _ = Real.exp ((t : ℝ) * -(1 / (2 * (t : ℝ)))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(1 / 2 : ℝ)) := by
          congr 1; field_simp [ne_of_gt ht_pos]
      _ ≤ 607 / 1000 := exp_neg_half_le
  rw [mul_comm j t, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h1sub_nn t) hpow_t j

/-- Dyadic step count `s` giving `r ≤ H * 2 ^ s` and linear vertex-loss bound `H * (k + 2 * s + 3) ≤ (k + 5) * r`. -/
private lemma dyadic_peel_params {H r k : ℕ} (hH : 1 ≤ H) (hrH : H ≤ r) :
    ∃ s : ℕ, r ≤ H * 2 ^ s ∧ H * (k + 2 * s + 3) ≤ (k + 5) * r := by
  classical
  have hex : ∃ s : ℕ, r ≤ H * 2 ^ s :=
    ⟨r, by have h1 : r < 2 ^ r := Nat.lt_two_pow_self; nlinarith⟩
  let s := Nat.find hex
  have hs_le : r ≤ H * 2 ^ s := Nat.find_spec hex
  refine ⟨s, hs_le, ?_⟩
  cases hs : s with
  | zero =>
    rw [hs, pow_zero, mul_one] at hs_le
    have hr_eq : r = H := Nat.le_antisymm hs_le hrH
    subst hr_eq; nlinarith
  | succ s' =>
    have hs_eq : Nat.find hex = s' + 1 := hs
    have hlt : ¬ (r ≤ H * 2 ^ s') := Nat.find_min hex (by rw [hs_eq]; exact Nat.lt_succ_self s')
    have hge : H * 2 ^ s' ≤ r := by omega
    have haux : ∀ m : ℕ, 2 * (m + 1) + 3 ≤ 5 * 2 ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [pow_succ]; omega
    have h1 : 1 ≤ 2 ^ s' := Nat.one_le_pow s' 2 (by norm_num)
    have hlin : k + 2 * (s' + 1) + 3 ≤ (k + 5) * 2 ^ s' := by
      have h2 := haux s'
      have hk : k ≤ k * 2 ^ s' := Nat.le_mul_of_pos_right k (by omega)
      nlinarith
    calc H * (k + 2 * (s' + 1) + 3)
        ≤ H * ((k + 5) * 2 ^ s') := Nat.mul_le_mul_left H hlin
      _ = (k + 5) * (H * 2 ^ s') := by ring
      _ ≤ (k + 5) * r := Nat.mul_le_mul_left (k + 5) hge

/-! ## Section 5: Finite Discrete Harris/FKG, Binned Jensen, and Pure-`ℕ` 256-Bin Certificate -/

/-- One-dimensional discrete Chebyshev inequality on `Fin M`. -/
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

/-- Finite product Harris/FKG inequality on `Fin d → Fin M` via induction on `d`. -/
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

/-- Finite product Harris/FKG inequality on arbitrary finite index types `ι`. -/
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

/-- Multi-factor finite Harris/FKG inequality for a finite list of nonneg increasing functions. -/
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

/-- Exact finite-product marginal sum on `ι → Fin M`. -/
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

/-- Elementary exponential lower bound: for `0 ≤ w ≤ u < 1`, `exp (-w / (1 - u)) ≤ 1 - w`. -/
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

/-- Closed-form sum `2 * ∑ s ∈ range K, (i * K + s + 1) = K * (2 * i * K + K + 1)`. -/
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

/-- Closed-form sum `6 * ∑ s ∈ range K, (i * K + s + 1) ^ 2 = K * (6 * i^2 * K^2 + 6 * i * K * (K + 1) + (K + 1) * (2 * K + 1))`. -/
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

/-! ### Zero-GCD Tail-Recursive Pure-`ℕ` 256-Bin Certificate -/

def K_BINS : ℕ := 100000
def D_SCALE : ℕ := 1000000000
def A_SCALE : ℕ := 10000000000
def CERT_SCALE : ℕ := 1000000000000000000
def N_POW : ℕ := 65536

def sqIter (z : ℕ) : ℕ → ℕ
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

def binVal (H d_num l_num i : ℕ) : ℕ :=
  let num_a := CERT_SCALE * d_num * (2 * i * K_BINS + K_BINS + 1) * H
  let den_a := N_POW * D_SCALE * 2 * K_BINS * (32 * H - (i + 1))
  let a_i := (num_a + den_a - 1) / den_a
  let q_poly := 6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1)
  let num_b := CERT_SCALE * l_num * q_poly * H * H
  let den_b := N_POW * D_SCALE * 6 * K_BINS * K_BINS * (1024 * H * H - (i + 1) * (i + 1))
  let b_i := (num_b + den_b - 1) / den_b
  if a_i + b_i < CERT_SCALE then sqIter (CERT_SCALE - (a_i + b_i)) 16 else 0

def sumBinsTree (H d_num l_num : ℕ) : ℕ → ℕ → ℕ
  | lo, 0 => binVal H d_num l_num lo
  | lo, k + 1 => sumBinsTree H d_num l_num lo k + sumBinsTree H d_num l_num (lo + 2 ^ k) k

def cubicCertOk (H v_num d_num l_num : ℕ) : Bool :=
  decide (32 * H * CERT_SCALE < v_num * sumBinsTree H d_num l_num 0 8)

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

/-- Soundness of a single certified bin `i < 256` against the exact bin-averaged exponential. -/
private lemma binVal_le_exp {H d_num l_num i : ℕ} (hH : 70 ≤ H) (hi : i < 256) :
    let u_i : ℝ := ((i + 1 : ℕ) : ℝ) / (32 * (H : ℝ))
    let xbar_i : ℝ := ((2 * i * K_BINS + K_BINS + 1 : ℕ) : ℝ) / (64 * (K_BINS : ℝ))
    let x2bar_i : ℝ :=
      ((6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1) : ℕ) : ℝ) /
        (6 * 1024 * ((K_BINS : ℝ) ^ 2))
    let X_i : ℝ :=
      ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) +
        ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2)
    ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) ≤ Real.exp (-X_i) := by
  intro u_i xbar_i x2bar_i X_i
  dsimp only [binVal]
  set num_a := CERT_SCALE * d_num * (2 * i * K_BINS + K_BINS + 1) * H
  set den_a := N_POW * D_SCALE * 2 * K_BINS * (32 * H - (i + 1))
  set a_i := (num_a + den_a - 1) / den_a
  set q_poly := 6 * i * i * K_BINS * K_BINS + 6 * i * K_BINS * (K_BINS + 1) + (K_BINS + 1) * (2 * K_BINS + 1)
  set num_b := CERT_SCALE * l_num * q_poly * H * H
  set den_b := N_POW * D_SCALE * 6 * K_BINS * K_BINS * (1024 * H * H - (i + 1) * (i + 1))
  set b_i := (num_b + den_b - 1) / den_b
  by_cases hlt : a_i + b_i < CERT_SCALE
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim]
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : i + 1 < 32 * H := by omega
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
    have h1mu : 1 - u_i = ((32 * H - (i + 1) : ℕ) : ℝ) / (32 * (H : ℝ)) := by
      dsimp only [u_i]
      rw [Nat.cast_sub (Nat.le_of_lt hsub1)]
      push_cast; field_simp [ne_of_gt hH_pos]
    have h1mu2 : 1 - u_i ^ 2 = ((1024 * H * H - (i + 1) * (i + 1) : ℕ) : ℝ) / (1024 * (H : ℝ) ^ 2) := by
      dsimp only [u_i]
      rw [Nat.cast_sub (Nat.le_of_lt hsub2)]
      push_cast; field_simp [ne_of_gt hH_pos]; ring
    have h1mu_pos : 0 < 1 - u_i := by
      rw [h1mu]; exact div_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
    have h1mu2_pos : 0 < 1 - u_i ^ 2 := by
      rw [h1mu2]; exact div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
    have ha_R : ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) / (N_POW : ℝ) ≤
        (a_i : ℝ) / (CERT_SCALE : ℝ) := by
      have ha_cast : (num_a : ℝ) ≤ (a_i : ℝ) * (den_a : ℝ) := by exact_mod_cast ha_nat
      have hden_a_R : (0 : ℝ) < (den_a : ℝ) := Nat.cast_pos.mpr hden_a_pos
      have heq : ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) / (N_POW : ℝ) =
          (num_a : ℝ) / ((den_a : ℝ) * (CERT_SCALE : ℝ)) := by
        rw [h1mu]; dsimp only [xbar_i, num_a, den_a]
        push_cast
        have hsub1_ne : ((32 * H - (i + 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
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
          ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) / (N_POW : ℝ) +
            ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2) / (N_POW : ℝ) := by
        dsimp only [X_i]; ring
      linarith
    calc ((sqIter (CERT_SCALE - (a_i + b_i)) 16 : ℝ) / (CERT_SCALE : ℝ))
        ≤ (((CERT_SCALE - (a_i + b_i) : ℕ) : ℝ) / (CERT_SCALE : ℝ)) ^ (2 ^ 16) := sqIter_le _ 16
      _ ≤ (Real.exp (-X_i / (N_POW : ℝ))) ^ (2 ^ 16) :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hz_le (2 ^ 16)
      _ = Real.exp (((2 ^ 16 : ℕ) : ℝ) * (-X_i / (N_POW : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-X_i) := by
          congr 1
          have hN : ((2 ^ 16 : ℕ) : ℝ) = (N_POW : ℝ) := by norm_num [N_POW]
          have hN_ne : (N_POW : ℝ) ≠ 0 := by norm_num [N_POW]
          rw [hN, mul_div_cancel₀ (-X_i) hN_ne]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (hlt hp).elim]
    simp [Real.exp_nonneg]

/-- Helper: discrete priority omission set for a fixed priority map `π : U → Fin M`. -/
private noncomputable def priorityOmitSet {α β γ : Type*} [DecidableEq α]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    {M : ℕ} (π : {x : α // x ∈ U} → Fin M) : Finset α := by
  classical
  exact U.filter fun u ↦
    (∀ e ∈ E_pairs, u ∈ supp2 e → ∃ w, ∃ hw : w ∈ U, w ∈ supp2 e ∧
      ∀ hu : u ∈ U, π ⟨u, hu⟩ < π ⟨w, hw⟩) ∧
    (∀ q ∈ Q_tri, u ∈ supp3 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp3 q ∧
      ∀ hu : u ∈ U, π ⟨u, hu⟩ < π ⟨w, hw⟩)

/-- Helper: Harris/FKG conditional omission probability lower bound for a fixed vertex `u ∈ U` and
fixed priority `a : Fin M`. -/
private lemma priority_cond_fkg {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (h2 : ∀ e ∈ E_pairs, supp2 e ⊆ U ∧ (supp2 e).card = 2)
    (h3 : ∀ q ∈ Q_tri, supp3 q ⊆ U ∧ (supp3 q).card = 3)
    {M : ℕ} (hM_pos : 0 < M) (u : {x : α // x ∈ U}) (a : Fin M) :
    (1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ (E_pairs.filter fun e ↦ u.1 ∈ supp2 e).card *
      (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ^ (Q_tri.filter fun q ↦ u.1 ∈ supp3 q).card ≤
    (∑ π : {x : α // x ∈ U} → Fin M,
      if π u = a ∧ u.1 ∈ priorityOmitSet U E_pairs supp2 Q_tri supp3 π then (1 : ℝ) else 0) /
      ((M : ℝ) ^ (U.card - 1)) := by
  classical
  let O_of := priorityOmitSet U E_pairs supp2 Q_tri supp3 (M := M)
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
  let ind2 (e : β) (π' : ι → Fin M) : ℝ :=
    if ∃ w : ι, w.1.1 ∈ supp2 e ∧ a < π' w then 1 else 0
  let ind3 (q : γ) (π' : ι → Fin M) : ℝ :=
    if ∃ w : ι, w.1.1 ∈ supp3 q ∧ a < π' w then 1 else 0
  let L : List ((ι → Fin M) → ℝ) := (E_u.toList.map ind2) ++ (Q_u.toList.map ind3)
  have hL_props : ∀ f ∈ L, (∀ π', 0 ≤ f π') ∧ (∀ π₁ π₂, (∀ i, π₁ i ≤ π₂ i) → f π₁ ≤ f π₂) := by
    intro f hfL
    rcases List.mem_append.mp hfL with h2m | h3m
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
      rcases List.mem_append.mp hfL with h2m | h3m
      · rcases List.mem_map.mp h2m with ⟨e, _, rfl⟩; dsimp only [ind2]; split_ifs <;> norm_num
      · rcases List.mem_map.mp h3m with ⟨q, _, rfl⟩; dsimp only [ind3]; split_ifs <;> norm_num
    · rw [ite_eq_right_iff.mpr fun hp ↦ (hO hp).elim]
      apply le_of_eq
      refine List.prod_eq_zero ?_
      have hnot : ¬ ((∀ e ∈ E_pairs, u.1 ∈ supp2 e → ∃ w, ∃ hw : w ∈ U, w ∈ supp2 e ∧
            ∀ hu : u.1 ∈ U, ext_π π' ⟨u.1, hu⟩ < ext_π π' ⟨w, hw⟩) ∧
          (∀ q ∈ Q_tri, u.1 ∈ supp3 q → ∃ w, ∃ hw : w ∈ U, w ∈ supp3 q ∧
            ∀ hu : u.1 ∈ U, ext_π π' ⟨u.1, hu⟩ < ext_π π' ⟨w, hw⟩)) := by
        intro h; exact hO (Finset.mem_filter.mpr ⟨u.2, h⟩)
      rw [not_and_or] at hnot
      rcases hnot with hnot2 | hnot3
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
        exact List.mem_map.mpr ⟨ind2 e, List.mem_append_left _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heEu, rfl⟩), rfl⟩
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
        exact List.mem_map.mpr ⟨ind3 q, List.mem_append_right _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqQu, rfl⟩), rfl⟩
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
  have hlist := harris_fin_list hM_pos L hL_props
  have hL_prod_eq : (L.map fun f ↦ (∑ π' : ι → Fin M, f π') / ((M : ℝ) ^ Fintype.card ι)).prod =
      (1 - ((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ E_u.card *
        (1 - (((a.val + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2) ^ Q_u.card := by
    dsimp only [L]
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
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
    rw [h2m, h3m, List.prod_replicate, List.prod_replicate, Finset.length_toList, Finset.length_toList]
  rw [hL_prod_eq] at hlist
  refine hlist.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun π' _ ↦ hprod_le π') ?_)
  exact pow_nonneg (Nat.cast_nonneg M) _

/-- Helper: per-bin Jensen lower bound against `binVal H d_num l_num i`. -/
private lemma priority_bin_lb {α : Type*} [DecidableEq α]
    (U : Finset α) (deg2 deg3 : α → ℕ)
    {r H d_num l_num i : ℕ} (hU_pos : 0 < U.card) (hH : 70 ≤ H) (hrH : H ≤ r) (hi : i < 256)
    (hd_sum : ((∑ u ∈ U, deg2 u : ℕ) : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ))
    (hl_sum : ((∑ u ∈ U, deg3 u : ℕ) : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ)) :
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
  have h1u_pos : 0 < 1 - u_i := by linarith
  have hu_nn : 0 ≤ u_i := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h1u2_pos : 0 < 1 - u_i ^ 2 := by nlinarith
  have hM_eq : (M : ℝ) = 32 * (K_BINS : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
  let f_us (p : {x : α // x ∈ U} × ℕ) : ℝ :=
    let x_s : ℝ := ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ));
    -(((deg2 p.1.1 : ℝ) * (x_s / (r : ℝ)) / (1 - u_i)) +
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
    have h1y : Real.exp (-y_s / (1 - u_i)) ≤ 1 - y_s := exp_neg_div_le_one_sub hy_nn hy_le_u hu_lt1
    have hy2_le : y_s ^ 2 ≤ u_i ^ 2 := by nlinarith
    have hu2_lt1 : u_i ^ 2 < 1 := by nlinarith
    have h1y2 : Real.exp (-(y_s ^ 2) / (1 - u_i ^ 2)) ≤ 1 - y_s ^ 2 :=
      exp_neg_div_le_one_sub (sq_nonneg y_s) hy2_le hu2_lt1
    have hy_eq : ((i * K_BINS + p.2 + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ) = y_s := by
      dsimp only [y_s]; rw [hM_eq, div_div]
    have hf_eq : Real.exp (f_us p) =
        (Real.exp (-y_s / (1 - u_i))) ^ deg2 p.1.1 * (Real.exp (-(y_s ^ 2) / (1 - u_i ^ 2))) ^ deg3 p.1.1 := by
      dsimp only [f_us]
      rw [hy_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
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
    ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) +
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
        -(D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i) +
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) := by
      dsimp only [S_prod]
      rw [Finset.sum_product]
      have hinner : ∀ u : {x : α // x ∈ U},
          (∑ s ∈ Finset.range K_BINS, f_us (u, s)) =
          -((deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i) +
            (deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) := by
        intro u
        dsimp only [f_us]
        simp_rw [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        have h1 : (∑ s ∈ Finset.range K_BINS, (deg2 u.1 : ℝ) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) / (1 - u_i)) =
            (deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i) := by
          rw [← hsum_lin]
          have hrew : ∀ s ∈ Finset.range K_BINS,
              (deg2 u.1 : ℝ) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ)) / (r : ℝ)) / (1 - u_i) =
              ((deg2 u.1 : ℝ) / (r : ℝ) / (1 - u_i)) * (((i * K_BINS + s + 1 : ℕ) : ℝ) / (32 * (K_BINS : ℝ))) :=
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
      have hA : (∑ u : {x : α // x ∈ U}, (deg2 u.1 : ℝ) / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i)) =
          D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i) := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hsd2]
      have hB : (∑ u : {x : α // x ∈ U}, (deg3 u.1 : ℝ) / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) =
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2) := by
        simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div, hsd3]
      rw [hA, hB]
    have hrew_w : ∑ p ∈ S_prod, w_unif p * f_us p = (∑ p ∈ S_prod, f_us p) / (S_prod.card : ℝ) := by
      dsimp only [w_unif]; rw [← Finset.mul_sum]; ring
    rw [hrew_w, hsum_f, hS_card]
    have hd_bd : D2 / ((U.card : ℝ) * (r : ℝ)) ≤ (d_num : ℝ) / (D_SCALE : ℝ) := by
      rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hU_pos) hr_pos)]; dsimp only [D2]; linarith
    have hl_bd : D3 / ((U.card : ℝ) * (r : ℝ) ^ 2) ≤ (l_num : ℝ) / (D_SCALE : ℝ) := by
      rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hU_pos) (pow_pos hr_pos 2))]; dsimp only [D3]; linarith
    have hxbar_nn : 0 ≤ xbar_i := div_nonneg (Nat.cast_nonneg _) (by linarith)
    have hx2bar_nn : 0 ≤ x2bar_i := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hU_ne : (U.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hU_pos)
    have hK_ne : (K_BINS : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have heq_div : -(D2 / (r : ℝ) * ((K_BINS : ℝ) * xbar_i) / (1 - u_i) +
          D3 / ((r : ℝ) ^ 2) * ((K_BINS : ℝ) * x2bar_i) / (1 - u_i ^ 2)) /
          ((U.card : ℝ) * (K_BINS : ℝ)) =
        -(D2 / ((U.card : ℝ) * (r : ℝ)) * xbar_i / (1 - u_i) +
          D3 / ((U.card : ℝ) * (r : ℝ) ^ 2) * x2bar_i / (1 - u_i ^ 2)) := by
      field_simp [hU_ne, hK_ne, hr_ne, ne_of_gt h1u_pos, ne_of_gt h1u2_pos]
    rw [heq_div]
    dsimp only [X_i]
    have hterm1 : D2 / ((U.card : ℝ) * (r : ℝ)) * xbar_i / (1 - u_i) ≤
        ((d_num : ℝ) / (D_SCALE : ℝ)) * xbar_i / (1 - u_i) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_bd hxbar_nn) h1u_pos.le
    have hterm2 : D3 / ((U.card : ℝ) * (r : ℝ) ^ 2) * x2bar_i / (1 - u_i ^ 2) ≤
        ((l_num : ℝ) / (D_SCALE : ℝ)) * x2bar_i / (1 - u_i ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl_bd hx2bar_nn) h1u2_pos.le
    linarith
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

/-- Helper: summing a nonneg function on `Fin M` over `B` blocks of `K` indices (`B * K ≤ M`)
is bounded above by the full sum over `Fin M` (abstract `B, K` so no `range` literal is ever expanded). -/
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

/-- **Discrete Priority Omission Theorem:**
Given a vertex set `U` of size `≥ (v_num / H) * r * t`, pair constraints `E_pairs` of average degree
`≤ (d_num / 10^9) * r`, and triple constraints `Q_tri` of average degree `≤ (l_num / 10^9) * r^2`,
whenever the pure-`ℕ` 256-bin certificate `cubicCertOk H v_num d_num l_num = true` holds, there
exists an omitted subset `O ⊆ U` of size `≥ t` containing no full pair and no full triple! -/
theorem priority_omission_exists {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Finset α) (E_pairs : Finset β) (supp2 : β → Finset α)
    (Q_tri : Finset γ) (supp3 : γ → Finset α)
    (h2 : ∀ e ∈ E_pairs, supp2 e ⊆ U ∧ (supp2 e).card = 2)
    (h3 : ∀ q ∈ Q_tri, supp3 q ⊆ U ∧ (supp3 q).card = 3)
    {r t H v_num d_num l_num : ℕ} (ht : 1 ≤ t) (hH : 70 ≤ H) (hrH : H ≤ r) (hv_pos : 1 ≤ v_num)
    (hU_card : ((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) ≤ (U.card : ℝ))
    (hE_avg : 2 * (E_pairs.card : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ))
    (hQ_avg : 3 * (Q_tri.card : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ))
    (hcert : cubicCertOk H v_num d_num l_num = true) :
    ∃ O ⊆ U, t ≤ O.card ∧ (∀ e ∈ E_pairs, ¬ supp2 e ⊆ O) ∧ (∀ q ∈ Q_tri, ¬ supp3 q ⊆ O) := by
  classical
  have hU_pos : 0 < U.card := by
    have hpos : (0 : ℝ) < (U.card : ℝ) := by
      have hv : (0 : ℝ) < (v_num : ℝ) := Nat.cast_pos.mpr (by omega)
      have hHr : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have htr : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (0 : ℝ) < ((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) :=
        mul_pos (mul_pos (div_pos hv hHr) hrr) htr
      linarith
    exact Nat.cast_pos.mp hpos
  let M : ℕ := 32 * K_BINS * r
  have hM_pos : 0 < M := by dsimp only [M, K_BINS]; omega
  have hM_ge : 256 * K_BINS ≤ M := by dsimp only [M, K_BINS]; nlinarith
  let O_of := priorityOmitSet U E_pairs supp2 Q_tri supp3 (M := M)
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
      obtain ⟨w, hwU, hw_q, hlt⟩ := (Finset.mem_filter.mp (hsub hu)).2.2 q hq hu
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
  have hl_sum : ((∑ u ∈ U, deg3 u : ℕ) : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) := by
    rw [hsum_deg3, Nat.cast_mul]; simpa using hQ_avg
  let N_tot : ℝ := (M : ℝ) ^ U.card
  have hcond_fkg := fun u a ↦ priority_cond_fkg U E_pairs supp2 Q_tri supp3 h2 h3 hM_pos u a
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
  -- Combine all 256 bins to get `t * N_tot < ∑ π, |O_of π|`!
  have hsum_gt : (t : ℝ) * N_tot < ∑ π : {x : α // x ∈ U} → Fin M, ((O_of π).card : ℝ) := by
    -- Restrict the inner `a : Fin M` sum to `a.val < 256 * K_BINS` (all terms are ≥ 0)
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
      dsimp only [f_a]; linarith
    have hcert_nat : 32 * H * CERT_SCALE < v_num * ∑ i ∈ Finset.range 256, binVal H d_num l_num i := by
      have h1 := of_decide_eq_true hcert
      rw [sumBinsTree_eq] at h1
      have h28 : (2 : ℕ) ^ 8 = 256 := by decide
      rw [h28] at h1
      have hzero : (∑ i ∈ Finset.range 256, binVal H d_num l_num (0 + i)) =
          ∑ i ∈ Finset.range 256, binVal H d_num l_num i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.zero_add]
      rwa [hzero] at h1
    have hcert_R : (32 : ℝ) * (H : ℝ) * (CERT_SCALE : ℝ) <
        (v_num : ℝ) * ∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ) := by
      have h1 : ((32 * H * CERT_SCALE : ℕ) : ℝ) <
          ((v_num * ∑ i ∈ Finset.range 256, binVal H d_num l_num i : ℕ) : ℝ) := by exact_mod_cast hcert_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h1
      norm_num at h1 ⊢
      exact h1
    have hM_pow_eq : (M : ℝ) * (M : ℝ) ^ (U.card - 1) = N_tot := by
      dsimp only [N_tot]; conv_rhs => rw [show U.card = (U.card - 1) + 1 by omega, pow_succ']
    have hS_pos : (0 : ℝ) < (CERT_SCALE : ℝ) := by norm_num [CERT_SCALE]
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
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
      have hU_mul : ((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) ≤ (U.card : ℝ) * (K_BINS : ℝ) :=
        mul_le_mul_of_nonneg_right hU_card hK_pos.le
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ)) :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (Nat.cast_nonneg _) hS_pos.le
      have h1 : (t : ℝ) * N_tot <
          ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ)) *
            (∑ i ∈ Finset.range 256, ((binVal H d_num l_num i : ℝ) / (CERT_SCALE : ℝ))) := by
        have hM_R : (M : ℝ) = 32 * (K_BINS : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
        have hN_rew : (t : ℝ) * N_tot =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((H : ℝ) * (CERT_SCALE : ℝ)) *
              (32 * (H : ℝ) * (CERT_SCALE : ℝ)) := by
          rw [← hM_pow_eq]
          have h1' : (t : ℝ) * ((M : ℝ) * (M : ℝ) ^ (U.card - 1)) =
              (t : ℝ) * ((32 * (K_BINS : ℝ) * (r : ℝ)) * (M : ℝ) ^ (U.card - 1)) := by
            congr 2
          rw [h1']
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        have hfac2 : ((M : ℝ) ^ (U.card - 1)) * (((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ)) *
              ((∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ)) / (CERT_SCALE : ℝ)) =
            ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((H : ℝ) * (CERT_SCALE : ℝ)) *
              ((v_num : ℝ) * ∑ i ∈ Finset.range 256, (binVal H d_num l_num i : ℝ)) := by
          field_simp [ne_of_gt hH_pos, ne_of_gt hS_pos]
        rw [hN_rew, ← Finset.sum_div, hfac2]
        have hcoef_pos : 0 < ((M : ℝ) ^ (U.card - 1)) * (r : ℝ) * (t : ℝ) * (K_BINS : ℝ) / ((H : ℝ) * (CERT_SCALE : ℝ)) :=
          div_pos (mul_pos (mul_pos (mul_pos hMp_pos hr_pos) ht_pos) hK_pos) (mul_pos hH_pos hS_pos)
        exact mul_lt_mul_of_pos_left hcert_R hcoef_pos
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU_mul hMp_pos.le) hsum_nn)
    exact lt_of_lt_of_le hstrict hstep_sum
  -- Pigeonhole: since `∑ π, |O_of π| > t * #Ω`, some `π` has `|O_of π| ≥ t`!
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

/-! ## Section 6: Master Cubic Theorem, All 7 Certified Regimes, and Corollaries -/

/-- Pure real arithmetic lemma combining the peeled bridge bound with the dyadic decay and
integer certificate bounds `ha_sq`, `hd_nat`. -/
private lemma cubic_peel_edge_bound
    {H c_num k v_num a_num d_num r n t s e0 e_final u_card : ℕ}
    (hH : 70 ≤ H) (hrH : H ≤ r) (ht : 1 ≤ t) (hv_pos : 1 ≤ v_num)
    (hn_cubic : 10000 * n ≤ c_num * r ^ 3)
    (hs_pow : r ≤ H * 2 ^ s)
    (ha_sq : 8 * c_num * (10 ^ 16) ≤ a_num * a_num)
    (hd_nat : 2 * (a_num * H * (1000 ^ k) + 2 * (10 ^ 10) * (1000 ^ k) +
        (607 ^ k) * c_num * H * H * (10 ^ 6)) ≤ d_num * 10 * (1000 ^ k) * v_num)
    (he0_le : e0 ≤ n * t)
    (hU_card_lb : ((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ) ≤ (u_card : ℝ))
    (hpeel : max (0 : ℝ) ((e_final : ℝ) - (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (t : ℝ)) ≤
      (1 - 1 / (2 * (t : ℝ))) ^ ((k + 2 * s) * t) *
        max (0 : ℝ) ((e0 : ℝ) - (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (t : ℝ))) :
    2 * (e_final : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (u_card : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D_SCALE : ℝ) := by norm_num [D_SCALE]
  have hA_nn : 0 ≤ (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (t : ℝ) :=
    mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two hr_pos.le)) ht_pos.le
  have hmax0 : max (0 : ℝ) ((e0 : ℝ) - (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ)) * (t : ℝ)) ≤
      (n : ℝ) * (t : ℝ) := by
    refine max_le (mul_nonneg (Nat.cast_nonneg n) ht_pos.le) ?_
    have h1 : (e0 : ℝ) ≤ (n : ℝ) * (t : ℝ) := by exact_mod_cast he0_le
    linarith
  have hdecay : (1 - 1 / (2 * (t : ℝ))) ^ ((k + 2 * s) * t) ≤ (607 / 1000 : ℝ) ^ (k + 2 * s) :=
    one_sub_inv_two_t_pow_le ht (k + 2 * s)
  have hE_raw : (e_final : ℝ) ≤
      (2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ) + (607 / 1000 : ℝ) ^ (k + 2 * s) * (n : ℝ)) * (t : ℝ) := by
    have hle_m := (le_max_right (0 : ℝ) _).trans hpeel
    have h1 := mul_le_mul hdecay hmax0 (le_max_left _ _) (pow_nonneg (by norm_num) (k + 2 * s))
    linarith
  have hn_R : (n : ℝ) ≤ ((c_num : ℝ) / 10000) * (r : ℝ) ^ 3 := by
    have h1 : (10000 : ℝ) * (n : ℝ) ≤ (c_num : ℝ) * (r : ℝ) ^ 3 := by exact_mod_cast hn_cubic
    linarith
  have hterm1 : 2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) ≤ ((a_num : ℝ) / (A_SCALE : ℝ)) * (r : ℝ) ^ 2 := by
    have hsq_R : 8 * (c_num : ℝ) * (10 : ℝ) ^ 16 ≤ (a_num : ℝ) * (a_num : ℝ) := by exact_mod_cast ha_sq
    have hrad : 4 * (2 * (r : ℝ) * (n : ℝ)) ≤ (((a_num : ℝ) / (A_SCALE : ℝ)) * (r : ℝ) ^ 2) ^ 2 := by
      have h1 : 4 * (2 * (r : ℝ) * (n : ℝ)) ≤ (8 * (c_num : ℝ) / 10000) * (r : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hn_R (show (0 : ℝ) ≤ 8 * (r : ℝ) by linarith)
        linarith
      have h2 : 8 * (c_num : ℝ) / 10000 ≤ ((a_num : ℝ) / (A_SCALE : ℝ)) ^ 2 := by
        have hA_pos : (0 : ℝ) < (A_SCALE : ℝ) ^ 2 := by norm_num [A_SCALE]
        rw [div_pow, div_le_div_iff₀ (by norm_num) hA_pos]
        have hA_eq : (A_SCALE : ℝ) ^ 2 = (10 : ℝ) ^ 16 * 10000 := by norm_num [A_SCALE]
        rw [hA_eq]; nlinarith
      calc 4 * (2 * (r : ℝ) * (n : ℝ))
          ≤ (8 * (c_num : ℝ) / 10000) * (r : ℝ) ^ 4 := h1
        _ ≤ ((a_num : ℝ) / (A_SCALE : ℝ)) ^ 2 * (r : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hr_pos.le 4)
        _ = (((a_num : ℝ) / (A_SCALE : ℝ)) * (r : ℝ) ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ ((a_num : ℝ) / (A_SCALE : ℝ)) * (r : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num [A_SCALE])) (sq_nonneg _)
    have hsqrt_le := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt_le
    exact hsqrt_le
  have hterm2 : 2 * (r : ℝ) ≤ (2 / (H : ℝ)) * (r : ℝ) ^ 2 := by
    have hHr : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrH
    rw [div_mul_eq_mul_div, le_div_iff₀ hH_pos]; nlinarith
  have hterm3 : (607 / 1000 : ℝ) ^ (k + 2 * s) * (n : ℝ) ≤
      (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ) * (r : ℝ) ^ 2 := by
    have h2s : (607 / 1000 : ℝ) ^ (2 * s) ≤ (1 / 2 : ℝ) ^ s := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) s
    have hr_pow : (r : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast hs_pow
    have h2s_r : (1 / 2 : ℝ) ^ s * (r : ℝ) ≤ (H : ℝ) := by
      calc (1 / 2 : ℝ) ^ s * (r : ℝ)
          ≤ (1 / 2 : ℝ) ^ s * ((H : ℝ) * (2 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hr_pow (pow_nonneg (by norm_num) s)
        _ = (H : ℝ) * (((1 / 2 : ℝ) * 2) ^ s) := by rw [mul_pow]; ring
        _ = (H : ℝ) := by norm_num
    have h607_nn : (0 : ℝ) ≤ (607 / 1000 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have hc_nn : (0 : ℝ) ≤ (c_num : ℝ) / 10000 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    calc (607 / 1000 : ℝ) ^ (k + 2 * s) * (n : ℝ)
        = (607 / 1000 : ℝ) ^ k * (607 / 1000 : ℝ) ^ (2 * s) * (n : ℝ) := by rw [pow_add]
      _ ≤ (607 / 1000 : ℝ) ^ k * (1 / 2 : ℝ) ^ s * (((c_num : ℝ) / 10000) * (r : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2s h607_nn) hn_R (Nat.cast_nonneg n)
            (mul_nonneg h607_nn (pow_nonneg (by norm_num) s))
      _ = (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * ((1 / 2 : ℝ) ^ s * (r : ℝ)) * (r : ℝ) ^ 2 := by ring
      _ ≤ (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ) * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2s_r (mul_nonneg h607_nn hc_nn)) (sq_nonneg _)
  have hb_le : 2 * (((a_num : ℝ) / (A_SCALE : ℝ)) + 2 / (H : ℝ) +
        (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ)) ≤
      ((d_num : ℝ) / (D_SCALE : ℝ)) * ((v_num : ℝ) / (H : ℝ)) := by
    have hd_R : 2 * ((a_num : ℝ) * (H : ℝ) * (1000 : ℝ) ^ k + 2 * (10 : ℝ) ^ 10 * (1000 : ℝ) ^ k +
          (607 : ℝ) ^ k * (c_num : ℝ) * (H : ℝ) * (H : ℝ) * (10 : ℝ) ^ 6) ≤
        (d_num : ℝ) * 10 * (1000 : ℝ) ^ k * (v_num : ℝ) := by exact_mod_cast hd_nat
    have h1000_pos : (0 : ℝ) < (1000 : ℝ) ^ k := pow_pos (by norm_num) k
    have hden_nn : 0 ≤ (H : ℝ) * (10 : ℝ) ^ 10 * (1000 : ℝ) ^ k :=
      mul_nonneg (mul_nonneg hH_pos.le (by norm_num)) h1000_pos.le
    have hmul := div_le_div_of_nonneg_right hd_R hden_nn
    have hLHS : 2 * ((a_num : ℝ) * (H : ℝ) * (1000 : ℝ) ^ k + 2 * (10 : ℝ) ^ 10 * (1000 : ℝ) ^ k +
          (607 : ℝ) ^ k * (c_num : ℝ) * (H : ℝ) * (H : ℝ) * (10 : ℝ) ^ 6) /
          ((H : ℝ) * (10 : ℝ) ^ 10 * (1000 : ℝ) ^ k) =
        2 * (((a_num : ℝ) / (A_SCALE : ℝ)) + 2 / (H : ℝ) +
          (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ)) := by
      have hA_val : (A_SCALE : ℝ) = (10 : ℝ) ^ 10 := by norm_num [A_SCALE]
      rw [hA_val, div_pow]; field_simp [ne_of_gt hH_pos, ne_of_gt h1000_pos]; ring
    have hRHS : (d_num : ℝ) * 10 * (1000 : ℝ) ^ k * (v_num : ℝ) /
          ((H : ℝ) * (10 : ℝ) ^ 10 * (1000 : ℝ) ^ k) =
        ((d_num : ℝ) / (D_SCALE : ℝ)) * ((v_num : ℝ) / (H : ℝ)) := by
      have hD_val : (D_SCALE : ℝ) = (10 : ℝ) ^ 9 := by norm_num [D_SCALE]
      rw [hD_val]; field_simp [ne_of_gt hH_pos, ne_of_gt h1000_pos]
    rw [hLHS, hRHS] at hmul
    exact hmul
  calc 2 * (e_final : ℝ)
      ≤ 2 * (((a_num : ℝ) / (A_SCALE : ℝ)) + 2 / (H : ℝ) +
          (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ)) * (r : ℝ) ^ 2 * (t : ℝ) := by
        have hsum3 : 2 * Real.sqrt (2 * (r : ℝ) * (n : ℝ)) + 2 * (r : ℝ) + (607 / 1000 : ℝ) ^ (k + 2 * s) * (n : ℝ) ≤
            (((a_num : ℝ) / (A_SCALE : ℝ)) + 2 / (H : ℝ) +
              (607 / 1000 : ℝ) ^ k * ((c_num : ℝ) / 10000) * (H : ℝ)) * (r : ℝ) ^ 2 := by
          linarith [hterm1, hterm2, hterm3]
        have hmul := mul_le_mul_of_nonneg_right hsum3 ht_pos.le
        linarith [hE_raw]
    _ ≤ (((d_num : ℝ) / (D_SCALE : ℝ)) * ((v_num : ℝ) / (H : ℝ))) * (r : ℝ) ^ 2 * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le (sq_nonneg _)) ht_pos.le
    _ = ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (t : ℝ)) := by ring
    _ ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (u_card : ℝ) :=
        mul_le_mul_of_nonneg_left hU_card_lb (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD_pos.le) hr_pos.le)

/-- Master certified cubic theorem: any pure-`ℕ` parameter tuple passing the arithmetic checks and
256-bin certificate `cubicCertOk` yields Erdős Problem `#719` for all `r ≥ H` and
`10000 * n ≤ c_num * r ^ 3`. -/
theorem erdos_719_cubic_of_cert (H c_num k v_num a_num d_num l_num : ℕ)
    (hH : 70 ≤ H) (_hc_pos : 1 ≤ c_num) (hv_eq : v_num + 5 + k = H) (hv_pos : 1 ≤ v_num)
    (ha_sq : 8 * c_num * (10 ^ 16) ≤ a_num * a_num)
    (hd_nat : 2 * (a_num * H * (1000 ^ k) + 2 * (10 ^ 10) * (1000 ^ k) +
        (607 ^ k) * c_num * H * H * (10 ^ 6)) ≤ d_num * 10 * (1000 ^ k) * v_num)
    (hl_nat : 3 * c_num * H * (10 ^ 5) ≤ l_num * v_num)
    (hcert : cubicCertOk H v_num d_num l_num = true) :
    ∀ r : ℕ, H ≤ r → ∀ n : ℕ, 10000 * n ≤ c_num * r ^ 3 →
      ∀ G : Finset (Finset (Fin n)), G.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          G.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  classical
  intro r hrH n hn_cubic G hG
  let Q := cliquesOf n r G
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  -- Choose a maximum-size face-disjoint packing `P ⊆ Q`.
  let packings := Q.powerset.filter (IsFaceDisjoint r)
  have hemp_in : (∅ : Finset (Finset (Fin n))) ∈ packings :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Q), fun _ h ↦ by simp at h⟩
  obtain ⟨P, hP_mem, hP_max_pack⟩ := packings.exists_max_image Finset.card ⟨∅, hemp_in⟩
  have hP_sub : P ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hP_mem).1
  have hP_disj : IsFaceDisjoint r P := (Finset.mem_filter.mp hP_mem).2
  have hP_max : ∀ P' ⊆ Q, IsFaceDisjoint r P' → P'.card ≤ P.card := fun P' h1 h2 ↦
    hP_max_pack P' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩)
  -- Case `P.card = 0` (`Q = ∅`): trivial empty hitting set!
  by_cases hP0 : P.card = 0
  · have hQ_emp : Q = ∅ := by
      by_contra hne
      obtain ⟨S, hSQ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ)
        (fun X hX Y hY hXY ↦ (hXY ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm)).elim)
      rw [Finset.card_singleton, hP0] at h1; omega
    exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj
      ∅ (Finset.empty_subset G) (fun S hS ↦ by
        have hS' : S ∈ Q := hS
        rw [hQ_emp] at hS'; exact (Finset.notMem_empty S hS').elim) (by simp)
  have hP_pos : 0 < P.card := Nat.pos_of_ne_zero hP0
  have hn_pos : 1 ≤ n := by
    obtain ⟨C, hCP⟩ := Finset.card_pos.mp hP_pos
    have hC_card := hQ_card C (hP_sub hCP)
    have hle : C.card ≤ n := by simpa using Finset.card_le_univ C
    omega
  -- Step 1: Apply universal `d ≥ 3` private-face pairing dichotomy (`private_pairing_or_free_faces`).
  rcases private_pairing_or_free_faces (by omega) G P hP_sub hP_disj hP_max with
    ⟨F, hF_sub, hF_hit, hF_card⟩ | ⟨U₀, hU₀_sub, hU₀_card, hpriv_hit⟩
  · exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj F hF_sub hF_hit hF_card
  -- Step 2: Exponential degree-peeling over `m = (k + 2 * s) * P.card` steps.
  obtain ⟨s, hs_pow, hs_lin⟩ := dyadic_peel_params (k := k) (by omega) hrH
  let j := k + 2 * s
  let m := j * P.card
  have hj_le : j + 3 ≤ r := by
    have h1 : H * (j + 3) ≤ H * r := by
      have : k + 5 ≤ H := by omega
      calc H * (j + 3) ≤ (k + 5) * r := hs_lin
        _ ≤ H * r := Nat.mul_le_mul_right r this
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hm_le : m ≤ U₀.card := by
    calc m = j * P.card := rfl
      _ ≤ (r - 3) * P.card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ U₀.card := hU₀_card
  obtain ⟨U, hU_sub_U₀, hU_card_eq, hpeel⟩ := peel_steps (by omega) hn_pos P Q hQ_card hP_sub hP_disj
    hP_max hP_pos m U₀ hU₀_sub hm_le
  have hU_sub_base : U ⊆ P.biUnion fun C ↦ C.powersetCard r := hU_sub_U₀.trans hU₀_sub
  -- Vertex lower bound `((v_num : ℝ) / H) * r * P.card ≤ U.card`:
  have hU_card_lb : ((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (P.card : ℝ) ≤ (U.card : ℝ) := by
    have hnat : v_num * r * P.card ≤ H * U.card := by
      have h1 : v_num * r ≤ H * (r - 3 - j) := by
        have hv_r : v_num * r + (k + 5) * r = H * r := by rw [← Nat.add_mul, show v_num + (k + 5) = H by omega]
        have hHr : H * (r - 3 - j) + H * (j + 3) = H * r := by rw [← Nat.mul_add, show r - 3 - j + (j + 3) = r by omega]
        have hs_j : H * (j + 3) ≤ (k + 5) * r := hs_lin
        omega
      have h2 : (r - 3 - j) * P.card ≤ U.card := by
        rw [hU_card_eq]
        have : (r - 3 - j) * P.card + j * P.card = (r - 3) * P.card := by
          rw [← Nat.add_mul, show r - 3 - j + j = r - 3 by omega]
        omega
      calc v_num * r * P.card
          ≤ H * (r - 3 - j) * P.card := Nat.mul_le_mul_right P.card h1
        _ = H * ((r - 3 - j) * P.card) := by ring
        _ ≤ H * U.card := Nat.mul_le_mul_left H h2
    have hR : ((v_num : ℝ) * (r : ℝ) * (P.card : ℝ)) ≤ (H : ℝ) * (U.card : ℝ) := by exact_mod_cast hnat
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hH_pos]
    linarith
  -- Edge upper bound after peeling: `2 * E_final.card ≤ (d_num / 10^9) * r * U.card`:
  let E_final := inducedTwoBridges r P Q U
  have hQ_gs : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
  have hE0_le : (inducedTwoBridges r P Q U₀).card ≤ n * P.card :=
    (Finset.card_le_card ((Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans Finset.sdiff_subset))).trans hQ_gs
  have hE_final_ub : 2 * (E_final.card : ℝ) ≤ ((d_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) * (U.card : ℝ) :=
    cubic_peel_edge_bound hH hrH hP_pos hv_pos hn_cubic hs_pow ha_sq hd_nat hE0_le hU_card_lb hpeel
  -- Step 3: Build pair constraints (`E_final`) and triple constraints (`Q_tri ⊆ Q`) inside `U`!
  let baseFaces := P.biUnion fun C ↦ C.powersetCard r
  let supp2 (B : Finset (Fin n)) : Finset (Finset (Fin n)) := U ∩ B.powersetCard r
  have h2_spec : ∀ B ∈ E_final, supp2 B ⊆ U ∧ (supp2 B).card = 2 := fun B hB ↦
    ⟨Finset.inter_subset_left, inducedTwoBridges_inter_card P Q U hQ_card hP_sub hP_disj hU_sub_base hB⟩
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
  have hQ_tri_ub : 3 * (Q_tri.card : ℝ) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) := by
    have hQt_le : Q_tri.card ≤ n * P.card :=
      (Finset.card_le_card (Finset.filter_subset _ Q)).trans hQ_gs
    have hQt_R : (Q_tri.card : ℝ) ≤ (n : ℝ) * (P.card : ℝ) := by exact_mod_cast hQt_le
    have hn_R : (n : ℝ) ≤ ((c_num : ℝ) / 10000) * (r : ℝ) ^ 3 := by
      have h1 : (10000 : ℝ) * (n : ℝ) ≤ (c_num : ℝ) * (r : ℝ) ^ 3 := by exact_mod_cast hn_cubic
      linarith
    have hl_R : 3 * (c_num : ℝ) * (H : ℝ) * (10 : ℝ) ^ 5 ≤ (l_num : ℝ) * (v_num : ℝ) := by exact_mod_cast hl_nat
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3c : 3 * ((c_num : ℝ) / 10000) ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * ((v_num : ℝ) / (H : ℝ)) := by
      dsimp only [D_SCALE]
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith
    calc 3 * (Q_tri.card : ℝ)
        ≤ 3 * (((c_num : ℝ) / 10000) * (r : ℝ) ^ 3 * (P.card : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hn_R (Nat.cast_nonneg P.card)
          linarith
      _ = (3 * ((c_num : ℝ) / 10000)) * (r : ℝ) ^ 3 * (P.card : ℝ) := by ring
      _ ≤ (((l_num : ℝ) / (D_SCALE : ℝ)) * ((v_num : ℝ) / (H : ℝ))) * (r : ℝ) ^ 3 * (P.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3c (by positivity)) (Nat.cast_nonneg _)
      _ = ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (((v_num : ℝ) / (H : ℝ)) * (r : ℝ) * (P.card : ℝ)) := by ring
      _ ≤ ((l_num : ℝ) / (D_SCALE : ℝ)) * (r : ℝ) ^ 2 * (U.card : ℝ) :=
          mul_le_mul_of_nonneg_left hU_card_lb (by positivity)
  -- Step 4: Apply `priority_omission_exists` to obtain `O ⊆ U` of size `≥ P.card`!
  obtain ⟨O, hO_sub_U, hO_card, hO_no2, hO_no3⟩ :=
    priority_omission_exists U E_final supp2 Q_tri supp3 h2_spec h3_spec
      hP_pos hH hrH hv_pos hU_card_lb hE_final_ub hQ_tri_ub hcert
  -- Step 5: Set `F := baseFaces \ O`! It has `F ⊆ G`, `F.card ≤ r * P.card`, and hits ALL of `Q`!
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
  have hF_card : F.card ≤ r * P.card := by
    rw [Finset.card_sdiff_of_subset hO_sub_base, hbase_card]
    have : (r + 1) * P.card = P.card + r * P.card := by ring
    omega
  have hF_hit : HitsCliques r F Q := by
    intro S hSQ
    -- If `S` has any base face outside `U`, that face lies in `baseFaces \ U ⊆ F`!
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
      · -- Center `S ∈ P`: all `r + 1 ≥ 3` faces are in `U`, so `S ∈ Q_tri`!
        have hS_sub_U : S.powersetCard r ⊆ U := fun e he ↦
          hS_base_sub_U (Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he⟩, he⟩)
        have hS_tri : S ∈ Q_tri := by
          refine Finset.mem_filter.mpr ⟨hSQ, ?_⟩
          rw [Finset.inter_eq_right.mpr hS_sub_U, Finset.card_powersetCard, hQ_card S hSQ]
          simp only [Nat.choose_succ_self_right]; omega
        have hnot_sub := hO_no3 S hS_tri
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨e, he3, heNotO⟩ := hnot_sub
        exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base ((h3_spec S hS_tri).1 he3), heNotO⟩, h3_sub_S S hS_tri he3⟩
      · -- Outside clique `S ∈ Q \ P`: by maximality of `P`, `S` touches `≥ 1` center!
        let S_nbr := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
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
        · -- Private neighbor: hit by `baseFaces \ U₀ ⊆ baseFaces \ U`, contradicting `hout`!
          obtain ⟨e, heDiff0, heS⟩ := hpriv_hit S (Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩) h1
          obtain ⟨heBase, heNotU₀⟩ := Finset.mem_sdiff.mp heDiff0
          exact (hout e (Finset.mem_sdiff.mpr ⟨heBase, fun heU ↦ heNotU₀ (hU_sub_U₀ heU)⟩) heS).elim
        · by_cases h2 : S_nbr.card = 2
          · -- Two-base bridge with all base faces in `U`: `S ∈ E_final`!
            have hS_E : S ∈ E_final := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩, h2⟩, hS_base_sub_U⟩
            have hnot_sub := hO_no2 S hS_E
            rw [Finset.not_subset] at hnot_sub
            obtain ⟨e, he2, heNotO⟩ := hnot_sub
            exact ⟨e, Finset.mem_sdiff.mpr ⟨hU_sub_base (Finset.mem_inter.mp he2).1, heNotO⟩,
              (Finset.mem_inter.mp he2).2⟩
          · -- `≥ 3` base centers: distinct centers give distinct base faces in `U ∩ S.powersetCard r`, so `S ∈ Q_tri`!
            have hge3_nbr : 3 ≤ S_nbr.card := by omega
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
  exact exists_decomp_of_primal_packing_and_hit G hG P hP_sub hP_disj F hF_sub hF_hit hF_card

end Erdos719.Cubic

namespace Erdos719

open Erdos719.Cubic

/-- **Cubic theorem (`r ≥ 70`, `n ≤ 0.0081 r³`):**
For every `r ≥ 70` and `n` with `10000 * n ≤ 81 * r ^ 3`, every `r`-uniform hypergraph on `n`
vertices decomposes into at most `ex_r(n; K_{r+1}^r)` edge-disjoint copies of `K_r^r` and `K_{r+1}^r`. -/
theorem erdos_719_cubic_0081_ge_70 :
    ∀ r : ℕ, 70 ≤ r → ∀ n : ℕ, 10000 * n ≤ 81 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 70 81 5 60 2545584413 769655641 28350000
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 80`, `n ≤ 0.0092 r³`. -/
theorem erdos_719_cubic_0092_ge_80 :
    ∀ r : ℕ, 80 ≤ r → ∀ n : ℕ, 10000 * n ≤ 92 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 80 92 6 69 2712931994 772421893 32000000
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 100`, `n ≤ 0.0107 r³`. -/
theorem erdos_719_cubic_0107_ge_100 :
    ∀ r : ℕ, 100 ≤ r → ∀ n : ℕ, 10000 * n ≤ 107 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 100 107 7 88 2925747768 784230463 36477273
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 200`, `n ≤ 0.0154 r³`. -/
theorem erdos_719_cubic_0154_ge_200 :
    ∀ r : ℕ, 200 ≤ r → ∀ n : ℕ, 10000 * n ≤ 154 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 200 154 11 184 3509985755 812376933 50217392
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 1000`, `n ≤ 0.0212 r³`. -/
theorem erdos_719_cubic_0212_ge_1000 :
    ∀ r : ℕ, 1000 ≤ r → ∀ n : ℕ, 10000 * n ≤ 212 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 1000 212 17 978 4118252057 855206200 65030675
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 10000`, `n ≤ 0.0226 r³`. -/
theorem erdos_719_cubic_0226_ge_10000 :
    ∀ r : ℕ, 10000 ≤ r → ∀ n : ℕ, 10000 * n ≤ 226 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 10000 226 20 9975 4252058326 873836956 67969925
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Pure cubic theorem for `r ≥ 10⁶`, `n ≤ 0.0235 r³`. -/
theorem erdos_719_cubic_0235_ge_1000000 :
    ∀ r : ℕ, 1000000 ≤ r → ∀ n : ℕ, 10000 * n ≤ 235 * r ^ 3 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) :=
  erdos_719_cubic_of_cert 1000000 235 33 999962 4335896678 870507391 70502680
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

/-- Corollary of `erdos_719_cubic_0081_ge_70` (`r ≥ 70`, `n ≤ 0.55 (r + 1)²`), weaker than it:
`5500 (r + 1)² ≤ 81 r³` for `r ≥ 70` (`81 * 70³ = 27783000 ≥ 27725500 = 5500 * 71²`). -/
theorem erdos_719_quadratic_055_ge_70 :
    ∀ r : ℕ, 70 ≤ r → ∀ n : ℕ, 100 * n ≤ 55 * (r + 1) ^ 2 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  have hcubic : 10000 * n ≤ 81 * r ^ 3 := by
    have h1 : 5500 * (r + 1) ^ 2 ≤ 81 * r ^ 3 := by
      zify
      nlinarith [sq_nonneg ((r : ℤ) - 70), show (70 : ℤ) ≤ (r : ℤ) by exact_mod_cast hr]
    nlinarith
  exact erdos_719_cubic_0081_ge_70 r hr n hcubic H hH

/-- Corollary of `erdos_719_cubic_0081_ge_70` (`r ≥ 70`, `n ≤ 0.0081 r² log r`), weaker than it
because `log r ≤ r - 1`. -/
theorem erdos_719_r2_log_r_ge_70 :
    ∀ r : ℕ, 70 ≤ r → ∀ n : ℕ, (n : ℝ) ≤ (81 / 10000 : ℝ) * (r : ℝ) ^ 2 * Real.log (r : ℝ) →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  have hlog_le : Real.log (r : ℝ) ≤ (r : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (r : ℝ) by exact_mod_cast (by omega : 0 < r))
    linarith
  have hn_R : (10000 : ℝ) * (n : ℝ) ≤ 81 * (r : ℝ) ^ 3 := by
    have h2 : (81 / 10000 : ℝ) * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤ (81 / 10000 : ℝ) * (r : ℝ) ^ 2 * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    linarith
  have hcubic : 10000 * n ≤ 81 * r ^ 3 := by exact_mod_cast hn_R
  exact erdos_719_cubic_0081_ge_70 r hr n hcubic H hH

end Erdos719
