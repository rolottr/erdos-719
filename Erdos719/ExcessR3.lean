module

public import Erdos719.Definitions
public import Erdos719.Lemmas
public import Erdos719.ExtendedCone
public import Erdos719.QuadFinite

/-!
# Erdős Problem #719 — Quadratic Absent-Edge Excess (`r = 3`) & Unconditional `(3, 9)` Closure

Pure-kernel Lean 4 (`v4.37.0` / Mathlib `v4.37.0`, zero `sorry`, zero `native_decide`,
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) importing `Erdos719.{Definitions,Lemmas,ExtendedCone}`.

Proves:
1. **Quadratic Absent-Edge Excess Lemma (`r = 3`, `quadratic_excess_r3`):**
   For every `n ≥ 4` and `3`-uniform hypergraph `H` on `Fin n` with `m` missing `3`-edges and `g`
   copies of `K_4^3`,
   `2 * Nat.choose n 4 + 3 * m ≤ 2 * g + 2 * (n - 3) * m + Nat.choose n 2`
   (via `2 + j.choose 2 ≤ 2 * 1_{j = 0} + 2 * j` for `j ≤ 4`, exact pair-overlap bijection
   `∑_Q j(Q).choose 2 = ∑_p d_p.choose 2`, and `d_p ≤ d_p.choose 2 + 1`).
2. **Pure-Kernel Explicit Extremal Lower Bounds:**
   - `cliqueExtremalNumber_9_3_4_ge_54 : 54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4` (`cover3_9`).
   - `cliqueExtremalNumber_10_3_4_ge_75 : 75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4` (`cover3_10`).
   - `cliqueExtremalNumber_11_3_4_ge_102 : 102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4`
     (`cover3_11`, via O(1) pair-bitmask table `miss11Tab`).
   - `cliqueExtremalNumber_12_3_4_ge_136 : 136 ≤ Hypergraph.cliqueExtremalNumber 12 3 4`
     (algebraic Turán `3`-graph construction on `3 × 4 = 12` vertices).
3. **Unconditional `(3, 9)` Closure & `(3, 10), (3, 11), (3, 12)` Large-Packing Reductions:**
   - `erdos_719_r3_n9_of_cover30` and **unconditional `erdos_719_r3_n9`** (combining `cover3_9`,
     `18`-word code `ρ = 7`, `quadratic_excess_r3` ruling out `t ≥ 4`, and `t ≤ 3` Small-Packing Lemma).
   - `erdos_719_r3_n10_of_cover45_and_t_ge_6` and unconditional `erdos_719_r3_n10_of_t_not_4_5`
     (`t ≤ 3 ∨ 6 ≤ t` via `cover3_10` and `30`-word `S(3, 4, 10)` code `ρ = 7`).
   - `erdos_719_r3_n11_of_cover63_and_t_ge_10`, cover-free `erdos_719_r3_n11_of_density_and_t_ge_10`,
     and `erdos_719_r3_n11_of_density_and_t_not_4_to_9` (closing `t ≤ 3 ∨ 10 ≤ t` given `7 * g ≤ 66 * t`).
   - `erdos_719_r3_n12_of_density_and_t_ge_13` and `erdos_719_r3_n12_of_density_and_t_not_4_to_12`
     (closing `t ≤ 3 ∨ 13 ≤ t` given `17 * g ≤ 165 * t`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos719.ExcessR3

open Finset Erdos719Prep

/-! ## Section 1: Quadratic Absent-Edge Excess Lemma (`r = 3`) -/

private lemma four_set_local_bound (j : ℕ) (hj : j ≤ 4) :
    2 + j.choose 2 ≤ 2 * (if j = 0 then 1 else 0) + 2 * j := by
  interval_cases j <;> decide

private lemma linear_le_choose_two_add_one (d : ℕ) : d ≤ d.choose 2 + 1 := by
  rcases d with _ | _ | m
  · simp
  · simp
  · have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ (m + 2) * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
      have := Nat.mul_div_cancel' hdiv
      simpa [Nat.add_sub_cancel] using this
    nlinarith

/-- **Quadratic Absent-Edge Excess Lemma (`r = 3`):**
For every `n ≥ 4` and `3`-uniform `H` on `Fin n`, with `E_miss = (univ.powersetCard 3) \ H`
and `Q_cliques = (univ.powersetCard 4).filter (fun Q ↦ Q.powersetCard 3 ⊆ H)`:
`2 * Nat.choose n 4 + 3 * E_miss.card ≤ 2 * Q_cliques.card + 2 * (n - 3) * E_miss.card + Nat.choose n 2`. -/
theorem quadratic_excess_r3 {n : ℕ} (_hn : 4 ≤ n) {H : Finset (Finset (Fin n))} :
    let E_miss : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 3 \ H
    let Q_cliques : Finset (Finset (Fin n)) :=
      ((univ : Finset (Fin n)).powersetCard 4).filter fun Q ↦ Q.powersetCard 3 ⊆ H
    2 * Nat.choose n 4 + 3 * E_miss.card ≤
      2 * Q_cliques.card + 2 * (n - 3) * E_miss.card + Nat.choose n 2 := by
  intro E_miss Q_cliques
  let L2 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 2
  let L4 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 4
  have hE3 : ∀ e ∈ E_miss, e.card = 3 := fun e he ↦
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  let missIn (Q : Finset (Fin n)) : Finset (Finset (Fin n)) := Q.powersetCard 3 ∩ E_miss
  let degP (p : Finset (Fin n)) : Finset (Finset (Fin n)) := E_miss.filter fun e ↦ p ⊆ e
  -- 1. `Q ∈ Q_cliques ↔ (missIn Q).card = 0` for `Q ∈ L4`.
  have hzero_iff (Q : Finset (Fin n)) (hQ : Q ∈ L4) :
      (missIn Q).card = 0 ↔ Q ∈ Q_cliques := by
    rw [card_eq_zero]
    dsimp only [L4] at hQ
    simp only [missIn, Q_cliques, mem_filter, hQ, true_and, eq_empty_iff_forall_notMem, mem_inter,
      mem_sdiff, E_miss]
    constructor
    · intro h e heQ
      have he3 : e ∈ (univ : Finset (Fin n)).powersetCard 3 :=
        mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp heQ).2⟩
      by_contra henH
      exact h e ⟨heQ, he3, henH⟩
    · intro hsub e ⟨heQ, _, henH⟩
      exact henH (hsub heQ)
  -- 2. For every `Q ∈ L4`, `(missIn Q).card ≤ 4`.
  have hj_le4 (Q : Finset (Fin n)) (hQ : Q ∈ L4) : (missIn Q).card ≤ 4 := by
    calc (missIn Q).card ≤ (Q.powersetCard 3).card := card_le_card inter_subset_left
      _ = Q.card.choose 3 := card_powersetCard 3 Q
      _ = 4 := by rw [(mem_powersetCard.mp hQ).2]; rfl
  -- 3. Sum of `(missIn Q).card` over `Q ∈ L4` equals `(n - 3) * E_miss.card`.
  have hsum_j : ∑ Q ∈ L4, (missIn Q).card = (n - 3) * E_miss.card := by
    have h1 : ∑ Q ∈ L4, (missIn Q).card =
        ∑ e ∈ E_miss, (L4.filter fun Q ↦ e ⊆ Q).card := by
      have hrewrite : ∀ Q ∈ L4, (missIn Q).card = ∑ e ∈ E_miss, if e ⊆ Q then 1 else 0 := by
        intro Q _
        rw [← card_filter]
        refine congrArg card ?_
        ext e; simp only [missIn, mem_inter, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨⟨heQ, _⟩, heE⟩; exact ⟨heE, heQ⟩
        · rintro ⟨heE, heQ⟩; exact ⟨⟨heQ, hE3 e heE⟩, heE⟩
      rw [sum_congr rfl hrewrite, sum_comm]
      exact sum_congr rfl fun e _ ↦ (card_filter _ _).symm
    have hfiber (e : Finset (Fin n)) (he : e ∈ E_miss) :
        (L4.filter fun Q ↦ e ⊆ Q).card = n - 3 := by
      have he3 : e.card = 3 := hE3 e he
      have hbij : (complSet e).card = (L4.filter fun Q ↦ e ⊆ Q).card := by
        refine card_bij (fun v _ ↦ insert v e) ?_ ?_ ?_
        · intro v hv
          have hvn : v ∉ e := mem_complSet.mp hv
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert v e⟩
          rw [card_insert_of_notMem hvn, he3]
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1n : v₁ ∉ e := mem_complSet.mp hv₁
          have hmem : v₁ ∈ insert v₂ e := heq ▸ mem_insert_self v₁ e
          rcases mem_insert.mp hmem with h | h
          · exact h
          · exact False.elim (h1n h)
        · intro Q hQ
          have hQ4 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
          have heQ : e ⊆ Q := (mem_filter.mp hQ).2
          have hQe : (Q \ e).card = 1 := by rw [card_sdiff_of_subset heQ, hQ4, he3]
          obtain ⟨v, hv⟩ := card_eq_one.mp hQe
          have hvQ : v ∈ Q := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
          have hvn : v ∉ e := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
          refine ⟨v, mem_complSet.mpr hvn, ?_⟩
          calc insert v e = {v} ∪ e := (singleton_union v e).symm
            _ = (Q \ e) ∪ e := by rw [hv]
            _ = Q := sdiff_union_of_subset heQ
      rw [← hbij, complSet_card, he3]
    rw [h1, sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  -- 4. Sum of `(degP p).card` over `p ∈ L2` equals `3 * E_miss.card`.
  have hsum_d : ∑ p ∈ L2, (degP p).card = 3 * E_miss.card := by
    have h1 : ∑ p ∈ L2, (degP p).card = ∑ e ∈ E_miss, (L2.filter fun p ↦ p ⊆ e).card := by
      simp only [degP, card_filter]
      rw [sum_comm]
    have hfiber (e : Finset (Fin n)) (he : e ∈ E_miss) :
        (L2.filter fun p ↦ p ⊆ e).card = 3 := by
      have heq : L2.filter (fun p ↦ p ⊆ e) = e.powersetCard 2 := by
        ext p; simp only [L2, mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
      rw [heq, card_powersetCard, hE3 e he]; rfl
    rw [h1, sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]
  -- 5. Exact pair-overlap bijection: `∑ Q ∈ L4, (missIn Q).card.choose 2 = ∑ p ∈ L2, (degP p).card.choose 2`.
  have hpair_eq : ∑ Q ∈ L4, (missIn Q).card.choose 2 = ∑ p ∈ L2, (degP p).card.choose 2 := by
    -- Both sides equal the cardinality of `Pairs := (E_miss.powersetCard 2).filter (fun S ↦ (S.biUnion id).card = 4)`
    -- (Wait: two distinct `e₁, e₂ ∈ E_miss` satisfy `(e₁ ∪ e₂).card = 4 ↔ (e₁ ∩ e₂).card = 2`!).
    let Pairs : Finset (Finset (Finset (Fin n))) :=
      (E_miss.powersetCard 2).filter fun S ↦ (S.biUnion id).card = 4
    have hLHS : ∑ Q ∈ L4, (missIn Q).card.choose 2 = Pairs.card := by
      have hcard_p (Q : Finset (Fin n)) :
          (missIn Q).card.choose 2 = ((missIn Q).powersetCard 2).card := (card_powersetCard 2 _).symm
      rw [sum_congr rfl fun Q _ ↦ hcard_p Q, ← card_biUnion]
      · refine congrArg card ?_
        ext S; simp only [Pairs, mem_biUnion, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨Q, hQL4, hSsub, hS2⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1m : e₁ ∈ missIn Q := hSsub (mem_insert_self _ _)
          have he2m : e₂ ∈ missIn Q := hSsub (mem_insert_of_mem (mem_singleton_self _))
          have he1Q : e₁ ⊆ Q := (mem_powersetCard.mp (mem_inter.mp he1m).1).1
          have he2Q : e₂ ⊆ Q := (mem_powersetCard.mp (mem_inter.mp he2m).1).1
          have he1E : e₁ ∈ E_miss := (mem_inter.mp he1m).2
          have he2E : e₂ ∈ E_miss := (mem_inter.mp he2m).2
          have hUsub : e₁ ∪ e₂ ⊆ Q := union_subset he1Q he2Q
          have hUcard : (e₁ ∪ e₂).card = 4 := by
            have hQ4 := (mem_powersetCard.mp hQL4).2
            have hle := card_le_card hUsub
            have hlt : 3 < (e₁ ∪ e₂).card := by
              by_contra hle3
              have h1eq : e₁ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_left (by rw [hE3 e₁ he1E]; omega)
              have h2eq : e₂ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_right (by rw [hE3 e₂ he2E]; omega)
              exact he12 (h1eq.trans h2eq.symm)
            omega
          refine ⟨⟨?_, card_pair he12⟩, ?_⟩
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by
              ext x; simp
            rwa [hbi]
        · rintro ⟨⟨hSE, hS2⟩, hU4⟩
          refine ⟨S.biUnion id, mem_powersetCard.mpr ⟨subset_univ _, hU4⟩, ?_, hS2⟩
          intro e heS
          refine mem_inter.mpr ⟨mem_powersetCard.mpr ⟨?_, hE3 e (hSE heS)⟩, hSE heS⟩
          intro x hx; exact mem_biUnion.mpr ⟨e, heS, hx⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨hS1sub, hS12⟩ := mem_powersetCard.mp hS1
        obtain ⟨hS2sub, _⟩ := mem_powersetCard.mp hS2
        obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS12
        have he1Q1 : e₁ ⊆ Q₁ := (mem_powersetCard.mp (mem_inter.mp (hS1sub (by simp))).1).1
        have he2Q1 : e₂ ⊆ Q₁ := (mem_powersetCard.mp (mem_inter.mp (hS1sub (by simp))).1).1
        have he1Q2 : e₁ ⊆ Q₂ := (mem_powersetCard.mp (mem_inter.mp (hS2sub (by simp))).1).1
        have he2Q2 : e₂ ⊆ Q₂ := (mem_powersetCard.mp (mem_inter.mp (hS2sub (by simp))).1).1
        have he1E : e₁ ∈ E_miss := (mem_inter.mp (hS1sub (by simp))).2
        have he2E : e₂ ∈ E_miss := (mem_inter.mp (hS1sub (by simp))).2
        have hUgt3 : 3 < (e₁ ∪ e₂).card := by
          by_contra hle3
          have h1eq : e₁ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_left (by rw [hE3 e₁ he1E]; omega)
          have h2eq : e₂ = e₁ ∪ e₂ := eq_of_subset_of_card_le subset_union_right (by rw [hE3 e₂ he2E]; omega)
          exact he12 (h1eq.trans h2eq.symm)
        have hQ1eq : e₁ ∪ e₂ = Q₁ := eq_of_subset_of_card_le (union_subset he1Q1 he2Q1)
          (by rw [(mem_powersetCard.mp hQ₁).2]; omega)
        have hQ2eq : e₁ ∪ e₂ = Q₂ := eq_of_subset_of_card_le (union_subset he1Q2 he2Q2)
          (by rw [(mem_powersetCard.mp hQ₂).2]; omega)
        exact hne (hQ1eq.symm.trans hQ2eq)
    have hRHS : ∑ p ∈ L2, (degP p).card.choose 2 = Pairs.card := by
      have hcard_p (p : Finset (Fin n)) :
          (degP p).card.choose 2 = ((degP p).powersetCard 2).card := (card_powersetCard 2 _).symm
      rw [sum_congr rfl fun p _ ↦ hcard_p p, ← card_biUnion]
      · refine congrArg card ?_
        ext S; simp only [Pairs, mem_biUnion, mem_filter, mem_powersetCard]
        constructor
        · rintro ⟨p, hpL2, hSsub, hS2⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1E : e₁ ∈ E_miss := (mem_filter.mp (hSsub (by simp))).1
          have he2E : e₂ ∈ E_miss := (mem_filter.mp (hSsub (by simp))).1
          have hp1 : p ⊆ e₁ := (mem_filter.mp (hSsub (by simp))).2
          have hp2 : p ⊆ e₂ := (mem_filter.mp (hSsub (by simp))).2
          have hp_le : 2 ≤ (e₁ ∩ e₂).card := by
            rw [← (mem_powersetCard.mp hpL2).2]; exact card_le_card (subset_inter hp1 hp2)
          have hlt3 : (e₁ ∩ e₂).card < 3 := by
            by_contra hge3
            have h1eq : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left (by rw [hE3 e₁ he1E]; omega)
            have h2eq : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right (by rw [hE3 e₂ he2E]; omega)
            exact he12 (h1eq.symm.trans h2eq)
          have hu := card_union_add_card_inter e₁ e₂
          rw [hE3 e₁ he1E, hE3 e₂ he2E] at hu
          refine ⟨⟨?_, card_pair he12⟩, ?_⟩
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by ext x; simp
            rw [hbi]; omega
        · rintro ⟨⟨hSE, hS2⟩, hU4⟩
          obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS2
          have he1E : e₁ ∈ E_miss := hSE (by simp)
          have he2E : e₂ ∈ E_miss := hSE (by simp)
          have hbi : ({e₁, e₂} : Finset (Finset (Fin n))).biUnion id = e₁ ∪ e₂ := by ext x; simp
          rw [hbi] at hU4
          have hu := card_union_add_card_inter e₁ e₂
          rw [hE3 e₁ he1E, hE3 e₂ he2E, hU4] at hu
          refine ⟨e₁ ∩ e₂, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, ?_, card_pair he12⟩
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨he1E, inter_subset_left⟩
          · exact mem_filter.mpr ⟨he2E, inter_subset_right⟩
      · intro p₁ hp₁ p₂ hp₂ hne
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨hS1sub, hS12⟩ := mem_powersetCard.mp hS1
        obtain ⟨hS2sub, _⟩ := mem_powersetCard.mp hS2
        obtain ⟨e₁, e₂, he12, rfl⟩ := card_eq_two.mp hS12
        have he1E : e₁ ∈ E_miss := (mem_filter.mp (hS1sub (by simp))).1
        have he2E : e₂ ∈ E_miss := (mem_filter.mp (hS1sub (by simp))).1
        have hp1 : p₁ ⊆ e₁ ∩ e₂ := subset_inter (mem_filter.mp (hS1sub (by simp))).2 (mem_filter.mp (hS1sub (by simp))).2
        have hp2 : p₂ ⊆ e₁ ∩ e₂ := subset_inter (mem_filter.mp (hS2sub (by simp))).2 (mem_filter.mp (hS2sub (by simp))).2
        have hlt3 : (e₁ ∩ e₂).card < 3 := by
          by_contra hge3
          have h1eq : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left (by rw [hE3 e₁ he1E]; omega)
          have h2eq : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right (by rw [hE3 e₂ he2E]; omega)
          exact he12 (h1eq.symm.trans h2eq)
        have h1eq : p₁ = e₁ ∩ e₂ := eq_of_subset_of_card_le hp1 (by rw [(mem_powersetCard.mp hp₁).2]; omega)
        have h2eq : p₂ = e₁ ∩ e₂ := eq_of_subset_of_card_le hp2 (by rw [(mem_powersetCard.mp hp₂).2]; omega)
        exact hne (h1eq.trans h2eq.symm)
    rw [hLHS, hRHS]
  -- 6. Combine the L4 local bound with the L2 convexity bound!
  have hL4_sum :
      2 * Nat.choose n 4 + ∑ Q ∈ L4, (missIn Q).card.choose 2 ≤
        2 * Q_cliques.card + 2 * (n - 3) * E_miss.card := by
    have hstep :
        ∑ Q ∈ L4, (2 + (missIn Q).card.choose 2) ≤
          ∑ Q ∈ L4, (2 * (if (missIn Q).card = 0 then 1 else 0) + 2 * (missIn Q).card) :=
      sum_le_sum fun Q hQ ↦ four_set_local_bound (missIn Q).card (hj_le4 Q hQ)
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      show L4.card = Nat.choose n 4 by simp [L4, card_powersetCard], mul_comm (Nat.choose n 4) 2,
      ← mul_sum, ← mul_sum, hsum_j, ← Nat.mul_assoc] at hstep
    have hcl : (∑ Q ∈ L4, if (missIn Q).card = 0 then 1 else 0) = Q_cliques.card := by
      have hcongr : (∑ Q ∈ L4, if (missIn Q).card = 0 then 1 else 0) =
          ∑ Q ∈ L4, if Q ∈ Q_cliques then 1 else 0 :=
        sum_congr rfl fun Q hQ ↦ by simp [hzero_iff Q hQ]
      rw [hcongr, ← card_filter]
      refine congrArg card ?_
      ext Q; simp only [mem_filter, Q_cliques]; tauto
    rwa [hcl] at hstep
  have hL2_sum : 3 * E_miss.card ≤ ∑ p ∈ L2, (degP p).card.choose 2 + Nat.choose n 2 := by
    have hstep : ∑ p ∈ L2, (degP p).card ≤ ∑ p ∈ L2, ((degP p).card.choose 2 + 1) :=
      sum_le_sum fun p _ ↦ linear_le_choose_two_add_one (degP p).card
    rw [hsum_d, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      show L2.card = Nat.choose n 2 by simp [L2, card_powersetCard]] at hstep
    exact hstep
  rw [hpair_eq] at hL4_sum
  omega

/-! ## Section 2: Bridge to Complement Coordinates and Extremal Lower Bounds -/

private lemma card_uncovered_eq_cliques {k : ℕ} (hk : 1 ≤ k)
    (H : Finset (Finset (Fin (3 + k)))) :
    (uncovered 3 k H).card =
      (((univ : Finset (Fin (3 + k))).powersetCard 4).filter fun Q ↦ Q.powersetCard 3 ⊆ H).card := by
  refine card_bij (fun T _ ↦ complSet T) ?_ (fun _ _ _ _ h ↦ complSet_injective (3 + k) h) ?_
  · intro T hT
    obtain ⟨hTc, hTfree⟩ := mem_uncovered_iff.mp hT
    have hQ4 : (complSet T).card = 4 := by rw [complSet_card, hTc]; omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hQ4⟩, ?_⟩
    rw [powersetCard_subset_iff_missingCompl_avoids (by omega) hQ4, complSet_complSet]
    exact hTfree
  · intro Q hQ
    obtain ⟨hQ4', hQsub⟩ := mem_filter.mp hQ
    have hQ4 : Q.card = 4 := (mem_powersetCard.mp hQ4').2
    refine ⟨complSet Q, mem_uncovered_iff.mpr ⟨?_, ?_⟩, complSet_complSet Q⟩
    · rw [complSet_card, hQ4]; omega
    · rwa [powersetCard_subset_iff_missingCompl_avoids (by omega) hQ4] at hQsub

/-- If a maximum `k`-packing `P ⊆ uncovered r k H` satisfies `c ≤ m + r * P.card` where
`choose(r + k, r) - c ≤ cliqueExtremalNumber (r + k) r (r + 1)`, then Erdős #719 holds directly
for `H`. -/
theorem erdos_719_of_ex_lower_and_slack {r k c : ℕ} (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    (hex : Nat.choose (r + k) r - c ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1))
    {P : Finset (Finset (Fin (r + k)))} (hPG : P ⊆ uncovered r k H) (hPpack : Packing k P)
    (hslack : c ≤ ((univ : Finset (Fin (r + k))).powersetCard r \ H).card + r * P.card) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) := by
  obtain ⟨D, hD, hDcard⟩ := decomposition_of_packing hk hH hPG hPpack
  have hHsub : H ⊆ (univ : Finset (Fin (r + k))).powersetCard r := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ e, hH e he⟩
  have hsplit := card_sdiff_add_card_eq_card hHsub
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsplit
  refine ⟨D, hD, ?_⟩
  omega

/-- Master `r = 3` excess-contradiction helper: for any `k ≥ 1`, `3`-uniform `H` on `Fin (3 + k)`,
and `c` with `choose(3 + k, 3) - c ≤ ex_3(3 + k, K_4^3)`, EITHER Erdős #719 already holds for `H`,
OR a maximum packing `P` (`t = P.card`) satisfies BOTH `m + 3 * t < c` AND the quadratic excess
lower bound on `g = (uncovered 3 k H).card`. -/
theorem excess_r3_or_decomp {k c : ℕ} (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (3 + k)))} (hH : H.IsUniform 3)
    (hex : Nat.choose (3 + k) 3 - c ≤ Hypergraph.cliqueExtremalNumber (3 + k) 3 4) :
    (∃ D : Finset (Finset (Fin (3 + k))),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (3 + k) 3 4) ∨
    ∃ P : Finset (Finset (Fin (3 + k))),
      P ⊆ uncovered 3 k H ∧ Packing k P ∧ PackingBound k (uncovered 3 k H) P.card ∧
      let m := ((univ : Finset (Fin (3 + k))).powersetCard 3 \ H).card
      let g := (uncovered 3 k H).card
      m + 3 * P.card < c ∧
      2 * Nat.choose (3 + k) 4 + 3 * m ≤ 2 * g + 2 * k * m + Nat.choose (3 + k) 2 := by
  obtain ⟨P, hPG, hPpack, hPmax⟩ := exists_max_packing k (uncovered 3 k H)
  by_cases hslack : c ≤ ((univ : Finset (Fin (3 + k))).powersetCard 3 \ H).card + 3 * P.card
  · exact Or.inl (erdos_719_of_ex_lower_and_slack hk hH hex hPG hPpack hslack)
  · right
    refine ⟨P, hPG, hPpack, hPmax, by omega, ?_⟩
    have hq := quadratic_excess_r3 (n := 3 + k) (by omega) (H := H)
    dsimp only at hq
    have hsub : 3 + k - 3 = k := by omega
    rw [hsub, ← card_uncovered_eq_cliques hk H] at hq
    exact hq

/-! ## Section 3: Pure-Kernel Bitmask Verifier for `K_4^3`-Free Lower Bounds & Codes -/

/-- 4-bit popcount lookup table. -/
def pop4 (n : ℕ) : ℕ :=
  match n with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

/-- 12-bit popcount via three 4-bit nibble lookups. -/
def pop12 (m : ℕ) : ℕ :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15)

/-- Finset of indices in `Fin n` whose bit in `m` is set. -/
def maskFin (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun x ↦ m.testBit x.val = true

/-- Bitwise-OR mask of a finite subset `S ⊆ Fin n`. -/
def finsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  S.fold (· ||| ·) 0 fun x ↦ 1 <<< x.val

private lemma testBit_finsetMask {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (finsetMask S).testBit j = true ↔ ∃ h : j < n, ⟨j, h⟩ ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [finsetMask]
  | @insert a S ha ih =>
    unfold finsetMask at ih ⊢
    rw [fold_insert ha, Nat.testBit_or, Bool.or_eq_true, ih]
    have h1 : (1 <<< a.val).testBit j = true ↔ a.val = j := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      simp [eq_comm]
    rw [h1]
    constructor
    · rintro (rfl | ⟨hj, hjS⟩)
      · exact ⟨a.isLt, mem_insert_self a S⟩
      · exact ⟨hj, mem_insert_of_mem hjS⟩
    · rintro ⟨hj, hmem⟩
      rcases mem_insert.mp hmem with h | h
      · left; exact (congrArg Fin.val h).symm
      · right; exact ⟨hj, h⟩

private lemma finsetMask_lt {n : ℕ} (S : Finset (Fin n)) : finsetMask S < 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  induction S using Finset.induction_on with
  | empty => simp [finsetMask]
  | @insert a S ha ih =>
    unfold finsetMask at ih ⊢
    rw [fold_insert ha]
    have h1 : 1 <<< a.val < 2 ^ n := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by omega) a.isLt
    exact Nat.or_lt_two_pow h1 ih

private lemma maskFin_finsetMask {n : ℕ} (S : Finset (Fin n)) : maskFin n (finsetMask S) = S := by
  ext x
  simp only [maskFin, mem_filter, mem_univ, true_and, testBit_finsetMask]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.isLt, hx⟩⟩

private lemma pop4_eq_card (x : ℕ) (hx : x < 16) :
    pop4 x = ((range 4).filter fun i ↦ x.testBit i = true).card := by
  interval_cases x <;> decide

private lemma pop12_eq_card {n : ℕ} (hn : n ≤ 12) {m : ℕ} (hm : m < 1 <<< n) :
    pop12 m = (maskFin n m).card := by
  have hchunk (k : ℕ) :
      pop4 ((m >>> k) &&& 15) = ((range 4).filter fun i ↦ m.testBit (k + i) = true).card := by
    have hlt : (m >>> k) &&& 15 < 16 := by
      have := Nat.and_le_right (n := m >>> k) (m := 15); omega
    rw [pop4_eq_card _ hlt]
    refine congrArg card ?_
    ext i; simp only [mem_filter, mem_range, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hi, hmb, _⟩; exact ⟨hi, hmb⟩
    · rintro ⟨hi, hmb⟩
      have h15 : (15 : ℕ).testBit i = true := by interval_cases i <;> decide
      exact ⟨hi, hmb, h15⟩
  have hbi (k len : ℕ) :
      ((range len).filter fun i ↦ m.testBit (k + i) = true).card =
        ((Ico k (k + len)).filter fun j ↦ m.testBit j = true).card := by
    refine card_bij (fun i _ ↦ k + i) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro i hi
      obtain ⟨hir, hmb⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hir; omega⟩, hmb⟩
    · intro j hj
      obtain ⟨hjr, hmb⟩ := mem_filter.mp hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hjr
      exact ⟨j - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.add_sub_cancel' h1]⟩,
        Nat.add_sub_cancel' h1⟩
  have hhi (j : ℕ) (hj : n ≤ j) : m.testBit j = false := by
    have hpow : m < 2 ^ j := by
      have h1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h2 : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      omega
    exact Nat.testBit_lt_two_pow hpow
  have h12 : ((range 12).filter fun j ↦ m.testBit j = true).card = (maskFin n m).card := by
    have hfilt : (range 12).filter (fun j ↦ m.testBit j = true) =
        (range n).filter (fun j ↦ m.testBit j = true) := by
      ext j; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨_, hmb⟩
        refine ⟨?_, hmb⟩
        by_contra hge
        have := hhi j (by omega)
        rw [this] at hmb; contradiction
      · rintro ⟨hjn, hmb⟩; exact ⟨by omega, hmb⟩
    rw [hfilt]
    refine card_bij (fun j hj ↦ ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro x hx; exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩, rfl⟩
  have hunion :
      (range 12).filter (fun j ↦ m.testBit j = true) =
        ((Ico 0 4).filter fun j ↦ m.testBit j = true) ∪
        (((Ico 4 8).filter fun j ↦ m.testBit j = true) ∪
         ((Ico 8 12).filter fun j ↦ m.testBit j = true)) := by
    ext j; simp only [mem_union, mem_filter, mem_range, mem_Ico]
    by_cases hmb : m.testBit j = true
    · simp only [hmb, and_true]; omega
    · simp [hmb]
  have hchunk0 : pop4 (m &&& 15) = ((range 4).filter fun i ↦ m.testBit (0 + i) = true).card := by
    simpa using hchunk 0
  unfold pop12
  rw [hchunk0, hchunk 4, hchunk 8, hbi 0 4, hbi 4 4, hbi 8 4, ← h12, hunion]
  rw [card_union_of_disjoint, card_union_of_disjoint]
  · simp [Nat.add_assoc]
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_union, mem_filter, mem_Ico] at h1 h2; omega

/-- Check that every `4`-subset `{a < b < c < d}` of `Fin n` (`n ≤ 12`) contains at least one
`3`-edge from `miss`. Uses depth-`n` nested loops (avoiding `2^n`-depth recursion). -/
def checkHitting4 (n : ℕ) (miss : List ℕ) : Bool :=
  miss.all (fun e ↦ decide (e < 1 <<< n) && (pop12 e == 3)) &&
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      (List.range n).all fun c ↦
        (List.range n).all fun d ↦
          if decide (a < b) && decide (b < c) && decide (c < d) then
            let q := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
            miss.any (fun e ↦ (e &&& q) == e)
          else true

/-- Any list `miss` passing `checkHitting4 n miss` certifies
`Nat.choose n 3 - miss.length ≤ Hypergraph.cliqueExtremalNumber n 3 4`. -/
theorem cliqueExtremalNumber_ge_of_checkHitting4 {n : ℕ} (hn : n ≤ 12) (miss : List ℕ)
    (hchk : checkHitting4 n miss = true) :
    Nat.choose n 3 - miss.length ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  simp only [checkHitting4, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨hmeta, hhit⟩ := hchk
  let M : Finset (Finset (Fin n)) := (miss.map (maskFin n)).toFinset
  let H' : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard 3 \ M
  have hH'u : H'.IsUniform 3 := fun e he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hH'free : ¬ H'.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q, hQ4, hQsub⟩
    let emb := Q.orderEmbOfFin hQ4
    let a := emb 0; let b := emb 1; let c := emb 2; let d := emb 3
    have hab : a.val < b.val := emb.strictMono (by decide : (0 : Fin 4) < 1)
    have hbc : b.val < c.val := emb.strictMono (by decide : (1 : Fin 4) < 2)
    have hcd : c.val < d.val := emb.strictMono (by decide : (2 : Fin 4) < 3)
    have h := hhit a.val a.isLt b.val b.isLt c.val c.isLt d.val d.isLt
    simp only [hab, hbc, hcd, and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨e, he_in, hand⟩ := h
    have he_lt : e < 1 <<< n := (hmeta e he_in).1
    have he_pop : pop12 e = 3 := (hmeta e he_in).2
    have hQmem : ∀ i : Fin 4, emb i ∈ Q := fun i ↦ orderEmbOfFin_mem Q hQ4 i
    have he_sub : maskFin n e ⊆ Q := by
      intro x hx
      have h1 : e.testBit x.val = true := (mem_filter.mp hx).2
      have h2 : (e &&& ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) ||| (1 <<< d.val))).testBit x.val = true := by
        rw [hand]; exact h1
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2.2 with ((hxa | hxb) | hxc) | hxd
      · exact Fin.ext hxa.symm ▸ hQmem 0
      · exact Fin.ext hxb.symm ▸ hQmem 1
      · exact Fin.ext hxc.symm ▸ hQmem 2
      · exact Fin.ext hxd.symm ▸ hQmem 3
    have he_card : (maskFin n e).card = 3 := by rw [← pop12_eq_card hn he_lt, he_pop]
    have he_H' : maskFin n e ∈ H' := hQsub (mem_powersetCard.mpr ⟨he_sub, he_card⟩)
    have he_M : maskFin n e ∈ M := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he_in, rfl⟩)
    exact (mem_sdiff.mp he_H').2 he_M
  have hcard : Nat.choose n 3 - miss.length ≤ H'.card := by
    have hMle : M.card ≤ miss.length := by
      calc M.card ≤ (miss.map (maskFin n)).length := List.toFinset_card_le _
        _ = miss.length := List.length_map _
    have hdiff := card_sdiff_add_card_inter ((univ : Finset (Fin n)).powersetCard 3) M
    have hi : ((univ : Finset (Fin n)).powersetCard 3 ∩ M).card ≤ M.card :=
      card_le_card inter_subset_right
    have hp : ((univ : Finset (Fin n)).powersetCard 3).card = Nat.choose n 3 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    change Nat.choose n 3 - miss.length ≤ ((univ : Finset (Fin n)).powersetCard 3 \ M).card
    omega
  exact hcard.trans (card_le_cliqueExtremalNumber hH'u hH'free)

/-- Upper-triangle distance-`≥ 4` verifier for `n`-bit (`n ≤ 12`) weight-`w` codes. -/
def checkCode12 (n w : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m ↦ decide (m < 1 <<< n) && (pop12 m == w)) &&
  (List.range ms.length).all fun i ↦
    (List.range (ms.length - i - 1)).all fun d ↦
      decide (pop12 (ms[i]! &&& ms[i + 1 + d]!) + 2 ≤ w)

private lemma packing_compl {n w : ℕ} (hwn : w ≤ n) {D : Finset (Finset (Fin n))}
    (hDu : ∀ A ∈ D, A.card = w) (hDp : Packing (w + 1) D) :
    (D.image complSet).card = D.card ∧
    (∀ A ∈ D.image complSet, A.card = n - w) ∧
    Packing (n - w + 1) (D.image complSet) := by
  refine ⟨card_image_of_injective D (complSet_injective n), ?_, ?_⟩
  · intro B hB; obtain ⟨A, hAD, rfl⟩ := mem_image.mp hB; rw [complSet_card, hDu A hAD]
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    have hp := hDp A₁ hA₁ A₂ hA₂ (fun h ↦ hne (congrArg complSet h))
    have hid := card_inter_add_complSet A₁ A₂
    rw [complSet_card, complSet_card, hDu A₁ hA₁, hDu A₂ hA₂] at hid
    omega

private lemma packing_of_checkCode12 {n w : ℕ} (hn : n ≤ 12) (ms : List ℕ)
    (hchk : checkCode12 n w ms = true) :
    ∃ D : Finset (Finset (Fin n)),
      D.card = ms.length ∧ (∀ A ∈ D, A.card = w) ∧ Packing (w + 1) D := by
  simp only [checkCode12, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨hmeta, hpair⟩ := hchk
  let f : Fin ms.length → Finset (Fin n) := fun i ↦ maskFin n ms[i.val]
  have hlt (i : Fin ms.length) : ms[i.val] < 1 <<< n :=
    (hmeta ms[i.val] (List.getElem_mem i.isLt)).1
  have hpop (i : Fin ms.length) : pop12 ms[i.val] = w :=
    (hmeta ms[i.val] (List.getElem_mem i.isLt)).2
  have hfcard (i : Fin ms.length) : (f i).card = w := by
    dsimp only [f]; rw [← pop12_eq_card hn (hlt i), hpop i]
  have hfinter_lt {i j : Fin ms.length} (hij : i.val < j.val) :
      (f i ∩ f j).card + 2 < w + 1 := by
    have hd : j.val - i.val - 1 < ms.length - i.val - 1 := by omega
    have hp := hpair i.val i.isLt (j.val - i.val - 1) hd
    have hidx : i.val + 1 + (j.val - i.val - 1) = j.val := by omega
    rw [hidx] at hp
    have hle : pop12 (ms[i.val] &&& ms[j.val]) + 2 ≤ w := by
      simpa [List.getElem!_eq_getElem?_getD, i.isLt, j.isLt] using hp
    have hand_lt : ms[i.val] &&& ms[j.val] < 1 <<< n :=
      lt_of_le_of_lt (Nat.and_le_left (n := ms[i.val]) (m := ms[j.val])) (hlt i)
    have hinter_eq : f i ∩ f j = maskFin n (ms[i.val] &&& ms[j.val]) := by
      ext x; simp [f, maskFin, Nat.testBit_and, Bool.and_eq_true]
    rw [hinter_eq, ← pop12_eq_card hn hand_lt]; omega
  have hfinter {i j : Fin ms.length} (hne : i ≠ j) : (f i ∩ f j).card + 2 < w + 1 := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt' | hgt'
    · exact hfinter_lt hlt'
    · rw [inter_comm]; exact hfinter_lt hgt'
  have hfinj : Function.Injective f := by
    intro i j heq; by_contra hne
    have h := hfinter hne; rw [heq, inter_self, hfcard j] at h; omega
  refine ⟨(univ : Finset (Fin ms.length)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  · intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hfcard i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun h ↦ hne (congrArg f h))

/-! ## Section 4: Unconditional `(3, 9)` Closure & `(3, 10), (3, 11), (3, 12)` Excess Reductions -/

/-- `30` missing `3`-edges on `Fin 9` (complements of `cover3_9.json`), certifying `ex_3(9, K_4^3) ≥ 54`. -/
def miss30Fin9 : List ℕ :=
  ([95, 175, 335, 311, 407, 231, 123, 219, 347, 363, 459, 435, 189, 349, 237, 429, 245, 485,
    441, 497, 318, 414, 238, 374, 438, 470, 250, 490, 380, 476]).map (511 ^^^ ·)

/-- `45` missing `3`-edges on `Fin 10` (complements of `cover3_10.json`), certifying `ex_3(10, K_4^3) ≥ 75`. -/
def miss45Fin10 : List ℕ :=
  ([319, 223, 671, 623, 431, 847, 247, 695, 471, 727, 919, 871, 379, 443, 827, 859, 491, 939,
    971, 755, 253, 637, 477, 925, 749, 877, 501, 885, 997, 761, 1009, 382, 702, 830, 734, 926,
    494, 758, 950, 982, 506, 890, 1002, 956, 988]).map (1023 ^^^ ·)

/-- `30`-word Steiner system `S(3, 4, 10)` on `Fin 10` (`w = 4`, complement `w = 6`, `ρ = 7`). -/
def code30Fin10 : List ℕ :=
  [23, 57, 77, 106, 116, 142, 165, 178, 195, 216, 282, 291, 300, 326, 337, 393, 404, 480,
   523, 540, 550, 594, 609, 657, 680, 708, 773, 816, 840, 898]

private theorem miss30_ok : checkHitting4 9 miss30Fin9 = true := by decide
private theorem miss45_ok : checkHitting4 10 miss45Fin10 = true := by decide
private theorem code30_ok : checkCode12 10 4 code30Fin10 = true := by decide

/-- Pure-kernel extremal lower bound `54 ≤ ex_3(9, K_4^3)` (`C(9, 6, 5) ≤ 30`). -/
theorem cliqueExtremalNumber_9_3_4_ge_54 :
    54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4 := by
  have h := cliqueExtremalNumber_ge_of_checkHitting4 (n := 9) (by omega) miss30Fin9 miss30_ok
  rw [show miss30Fin9.length = 30 by rfl, show Nat.choose 9 3 = 84 by rfl] at h
  exact h

/-- Pure-kernel extremal lower bound `75 ≤ ex_3(10, K_4^3)` (`C(10, 7, 6) ≤ 45`). -/
theorem cliqueExtremalNumber_10_3_4_ge_75 :
    75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4 := by
  have h := cliqueExtremalNumber_ge_of_checkHitting4 (n := 10) (by omega) miss45Fin10 miss45_ok
  rw [show miss45Fin10.length = 45 by rfl, show Nat.choose 10 3 = 120 by rfl] at h
  exact h

/-- Pair-to-bitmask table for the `63` missing `3`-edges on `Fin 11` (complements of
`cover3_11.json`): bit `c` of `miss11Tab a b` is set iff `{a, b, c}` (`a < b < c < 11`) is missing. -/
def miss11Tab : ℕ → ℕ → ℕ
  | 0, 1 => 1120 | 0, 2 => 400  | 0, 3 => 1120 | 0, 4 => 1280 | 0, 5 => 1088
  | 0, 6 => 1536 | 0, 7 => 256  | 0, 8 => 512  | 0, 9 => 1024
  | 1, 2 => 520  | 1, 3 => 912  | 1, 4 => 640  | 1, 5 => 1344 | 1, 6 => 1280 | 1, 7 => 512
  | 2, 3 => 512  | 2, 4 => 1376 | 2, 5 => 640  | 2, 6 => 128  | 2, 7 => 1280 | 2, 8 => 1024
  | 3, 4 => 640  | 3, 5 => 1344 | 3, 6 => 1280 | 3, 7 => 512
  | 4, 5 => 640  | 4, 6 => 128  | 4, 7 => 512  | 4, 8 => 1024
  | 5, 6 => 1280 | 5, 7 => 512
  | 6, 8 => 512  | 6, 9 => 1024
  | 7, 8 => 1024
  | 8, 9 => 1024
  | _, _ => 0

private def miss11List : List ℕ :=
  (List.range 11).flatMap fun a ↦
    (List.range 11).flatMap fun b ↦
      if a < b then
        (List.range 11).flatMap fun c ↦
          if b < c && (miss11Tab a b).testBit c then
            [(1 <<< a) ||| (1 <<< b) ||| (1 <<< c)]
          else []
      else []

private def checkHit11 : Bool :=
  (List.range 11).all fun a ↦
    (List.range 11).all fun b ↦
      if a < b then
        (List.range 11).all fun c ↦
          if b < c then
            (List.range 11).all fun d ↦
              if c < d then
                (miss11Tab a b).testBit c || (miss11Tab a b).testBit d ||
                (miss11Tab a c).testBit d || (miss11Tab b c).testBit d
              else true
          else true
      else true

private theorem miss11List_len : miss11List.length = 63 := by rfl
private theorem checkHit11_ok : checkHit11 = true := by decide

/-- Pure-kernel extremal lower bound `102 ≤ ex_3(11, K_4^3)` (`C(11, 8, 7) ≤ 63`),
certified via O(1) pair-bitmask lookup `miss11Tab` from `cover3_11.json`. -/
theorem cliqueExtremalNumber_11_3_4_ge_102 :
    102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4 := by
  let M : Finset (Finset (Fin 11)) := (miss11List.map (maskFin 11)).toFinset
  let H' : Finset (Finset (Fin 11)) := (univ : Finset (Fin 11)).powersetCard 3 \ M
  have hH'u : H'.IsUniform 3 := fun e he ↦ (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have hmem_M {x y z : Fin 11} (hxy : x.val < y.val) (hyz : y.val < z.val)
      (hbit : (miss11Tab x.val y.val).testBit z.val = true) :
      ({x, y, z} : Finset (Fin 11)) ∈ M := by
    let e : ℕ := (1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)
    have he_in : e ∈ miss11List := by
      simp only [miss11List, List.mem_flatMap, List.mem_range]
      refine ⟨x.val, x.isLt, y.val, y.isLt, ?_⟩
      simp only [hxy, ↓reduceIte, List.mem_flatMap, List.mem_range]
      refine ⟨z.val, z.isLt, ?_⟩
      simp [hyz, hbit, e]
    have hmask : maskFin 11 e = {x, y, z} := by
      ext u
      simp only [maskFin, e, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
      omega
    rw [← hmask]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he_in, rfl⟩)
  have hH'free : ¬ H'.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q, hQ4, hQsub⟩
    let emb := Q.orderEmbOfFin hQ4
    let a := emb 0; let b := emb 1; let c := emb 2; let d := emb 3
    have hab : a.val < b.val := emb.strictMono (by decide : (0 : Fin 4) < 1)
    have hbc : b.val < c.val := emb.strictMono (by decide : (1 : Fin 4) < 2)
    have hcd : c.val < d.val := emb.strictMono (by decide : (2 : Fin 4) < 3)
    have hQmem : ∀ i : Fin 4, emb i ∈ Q := fun i ↦ orderEmbOfFin_mem Q hQ4 i
    have hchk := checkHit11_ok
    simp only [checkHit11, List.all_eq_true, List.mem_range] at hchk
    have h := hchk a.val a.isLt b.val b.isLt
    simp only [hab, ↓reduceIte, List.all_eq_true, List.mem_range] at h
    have h := h c.val c.isLt
    simp only [hbc, ↓reduceIte, List.all_eq_true, List.mem_range] at h
    have h := h d.val d.isLt
    simp only [hcd, ↓reduceIte, Bool.or_eq_true] at h
    have hcontra {x y z : Fin 11} (hxQ : x ∈ Q) (hyQ : y ∈ Q) (hzQ : z ∈ Q)
        (hxy : x.val < y.val) (hyz : y.val < z.val)
        (hbit : (miss11Tab x.val y.val).testBit z.val = true) : False := by
      have hcard3 : ({x, y, z} : Finset (Fin 11)).card = 3 := by
        have h1 : x ≠ y := fun heq ↦ by rw [heq] at hxy; omega
        have h2 : x ≠ z := fun heq ↦ by rw [heq] at hxy; omega
        have h3 : y ≠ z := fun heq ↦ by rw [heq] at hyz; omega
        rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
      have hsubQ : ({x, y, z} : Finset (Fin 11)) ⊆ Q := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hH' : ({x, y, z} : Finset (Fin 11)) ∈ H' := hQsub (mem_powersetCard.mpr ⟨hsubQ, hcard3⟩)
      exact (mem_sdiff.mp hH').2 (hmem_M hxy hyz hbit)
    rcases h with ((h1 | h2) | h3) | h4
    · exact hcontra (hQmem 0) (hQmem 1) (hQmem 2) hab hbc h1
    · exact hcontra (hQmem 0) (hQmem 1) (hQmem 3) hab (by omega) h2
    · exact hcontra (hQmem 0) (hQmem 2) (hQmem 3) (by omega) hcd h3
    · exact hcontra (hQmem 1) (hQmem 2) (hQmem 3) hbc hcd h4
  have hcard : 102 ≤ H'.card := by
    have hMle : M.card ≤ 63 := by
      calc M.card ≤ (miss11List.map (maskFin 11)).length := List.toFinset_card_le _
        _ = miss11List.length := List.length_map _
        _ = 63 := miss11List_len
    have hdiff := card_sdiff_add_card_inter ((univ : Finset (Fin 11)).powersetCard 3) M
    have hi : ((univ : Finset (Fin 11)).powersetCard 3 ∩ M).card ≤ M.card :=
      card_le_card inter_subset_right
    have hp : ((univ : Finset (Fin 11)).powersetCard 3).card = 165 := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; rfl
    change 102 ≤ ((univ : Finset (Fin 11)).powersetCard 3 \ M).card
    omega
  exact hcard.trans (card_le_cliqueExtremalNumber hH'u hH'free)

/-- Pure-kernel algebraic Turán lower bound `136 ≤ ex_3(12, K_4^3)` (`C(12, 9, 8) ≤ 84`),
via the `3 × 4` cyclic partition of `Fin 12` (zero lookup tables!). -/
theorem cliqueExtremalNumber_12_3_4_ge_136 :
    136 ≤ Hypergraph.cliqueExtremalNumber 12 3 4 := by
  let grp (x : Fin 12) : ℕ := x.val / 4
  let isTuran (e : Finset (Fin 12)) : Prop :=
    let c0 := (e.filter fun x ↦ grp x = 0).card
    let c1 := (e.filter fun x ↦ grp x = 1).card
    let c2 := (e.filter fun x ↦ grp x = 2).card
    (c0 = 1 ∧ c1 = 1 ∧ c2 = 1) ∨
    (c0 = 2 ∧ c1 = 1 ∧ c2 = 0) ∨
    (c0 = 0 ∧ c1 = 2 ∧ c2 = 1) ∨
    (c0 = 1 ∧ c1 = 0 ∧ c2 = 2)
  let HT : Finset (Finset (Fin 12)) := ((univ : Finset (Fin 12)).powersetCard 3).filter isTuran
  have hHTu : HT.IsUniform 3 := fun e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hHTfree : ¬ HT.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨Q, hQ4, hQsub⟩
    let Q0 := Q.filter fun x ↦ grp x = 0
    let Q1 := Q.filter fun x ↦ grp x = 1
    let Q2 := Q.filter fun x ↦ grp x = 2
    have hpart : Q0.card + Q1.card + Q2.card = 4 := by
      have hdisj01 : Disjoint Q0 Q1 := by
        rw [disjoint_left]; intro x h0 h1; simp only [Q0, Q1, mem_filter] at h0 h1; omega
      have hdisj012 : Disjoint (Q0 ∪ Q1) Q2 := by
        rw [disjoint_left]; intro x h01 h2
        simp only [Q0, Q1, Q2, mem_union, mem_filter] at h01 h2; omega
      have hunion : (Q0 ∪ Q1) ∪ Q2 = Q := by
        ext x; simp only [Q0, Q1, Q2, mem_union, mem_filter, grp]
        have hx := x.isLt
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases show x.val / 4 = 0 ∨ x.val / 4 = 1 ∨ x.val / 4 = 2 by omega with h0 | h1 | h2
          · exact Or.inl (Or.inl ⟨h, h0⟩)
          · exact Or.inl (Or.inr ⟨h, h1⟩)
          · exact Or.inr ⟨h, h2⟩
      rw [← card_union_of_disjoint hdisj01, ← card_union_of_disjoint hdisj012, hunion, hQ4]
    -- Helper: if `e ⊆ Q` has card 3 with counts `(a0, a1, a2)`, it must satisfy `isTuran e`.
    have hbad (a0 a1 a2 : ℕ) (ha0 : a0 ≤ Q0.card) (ha1 : a1 ≤ Q1.card) (ha2 : a2 ≤ Q2.card)
        (hsum : a0 + a1 + a2 = 3)
        (hnot : ¬ ((a0 = 1 ∧ a1 = 1 ∧ a2 = 1) ∨ (a0 = 2 ∧ a1 = 1 ∧ a2 = 0) ∨
                   (a0 = 0 ∧ a1 = 2 ∧ a2 = 1) ∨ (a0 = 1 ∧ a1 = 0 ∧ a2 = 2))) : False := by
      obtain ⟨S0, hS0sub, hS0c⟩ := exists_subset_card_eq ha0
      obtain ⟨S1, hS1sub, hS1c⟩ := exists_subset_card_eq ha1
      obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq ha2
      have hd01 : Disjoint S0 S1 := by
        rw [disjoint_left]; intro x h0 h1
        have := (mem_filter.mp (hS0sub h0)).2; have := (mem_filter.mp (hS1sub h1)).2; omega
      have hd012 : Disjoint (S0 ∪ S1) S2 := by
        rw [disjoint_left]; intro x h01 h2
        have h2g := (mem_filter.mp (hS2sub h2)).2
        rcases mem_union.mp h01 with h0 | h1
        · have := (mem_filter.mp (hS0sub h0)).2; omega
        · have := (mem_filter.mp (hS1sub h1)).2; omega
      let e := (S0 ∪ S1) ∪ S2
      have he3 : e.card = 3 := by
        unfold e; rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01, hS0c, hS1c, hS2c, hsum]
      have heQ : e ⊆ Q := by
        intro x hx
        rcases mem_union.mp hx with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact (mem_filter.mp (hS0sub h0)).1
          · exact (mem_filter.mp (hS1sub h1)).1
        · exact (mem_filter.mp (hS2sub h2)).1
      have heHT : e ∈ HT := hQsub (mem_powersetCard.mpr ⟨heQ, he3⟩)
      have htur := (mem_filter.mp heHT).2
      have hf0 : e.filter (fun x ↦ grp x = 0) = S0 := by
        ext x; simp only [e, mem_filter, mem_union]
        constructor
        · rintro ⟨(h0 | h1) | h2, hg⟩
          · exact h0
          · have := (mem_filter.mp (hS1sub h1)).2; omega
          · have := (mem_filter.mp (hS2sub h2)).2; omega
        · intro h0; exact ⟨Or.inl (Or.inl h0), (mem_filter.mp (hS0sub h0)).2⟩
      have hf1 : e.filter (fun x ↦ grp x = 1) = S1 := by
        ext x; simp only [e, mem_filter, mem_union]
        constructor
        · rintro ⟨(h0 | h1) | h2, hg⟩
          · have := (mem_filter.mp (hS0sub h0)).2; omega
          · exact h1
          · have := (mem_filter.mp (hS2sub h2)).2; omega
        · intro h1; exact ⟨Or.inl (Or.inr h1), (mem_filter.mp (hS1sub h1)).2⟩
      have hf2 : e.filter (fun x ↦ grp x = 2) = S2 := by
        ext x; simp only [e, mem_filter, mem_union]
        constructor
        · rintro ⟨(h0 | h1) | h2, hg⟩
          · have := (mem_filter.mp (hS0sub h0)).2; omega
          · have := (mem_filter.mp (hS1sub h1)).2; omega
          · exact h2
        · intro h2; exact ⟨Or.inr h2, (mem_filter.mp (hS2sub h2)).2⟩
      dsimp only [isTuran] at htur
      rw [hf0, hf1, hf2, hS0c, hS1c, hS2c] at htur
      exact hnot htur
    -- Case split on all partitions of `4 = Q0.card + Q1.card + Q2.card`.
    by_cases h03 : 3 ≤ Q0.card
    · exact hbad 3 0 0 h03 (Nat.zero_le _) (Nat.zero_le _) rfl (by omega)
    by_cases h13 : 3 ≤ Q1.card
    · exact hbad 0 3 0 (Nat.zero_le _) h13 (Nat.zero_le _) rfl (by omega)
    by_cases h23 : 3 ≤ Q2.card
    · exact hbad 0 0 3 (Nat.zero_le _) (Nat.zero_le _) h23 rfl (by omega)
    by_cases h02 : Q0.card = 2 ∧ Q2.card ≥ 1
    · exact hbad 2 0 1 (by omega) (Nat.zero_le _) h02.2 rfl (by omega)
    by_cases h12 : Q1.card = 2 ∧ Q0.card ≥ 1
    · exact hbad 1 2 0 h12.2 (by omega) (Nat.zero_le _) rfl (by omega)
    exact hbad 0 1 2 (Nat.zero_le _) (by omega) (by omega) rfl (by omega)
  have hHTcard : 136 ≤ HT.card := by
    -- Build the 4 disjoint cyclic classes of sizes `64, 24, 24, 24` explicitly inside `HT`.
    let G0 : Finset (Fin 12) := univ.filter fun x ↦ grp x = 0
    let G1 : Finset (Fin 12) := univ.filter fun x ↦ grp x = 1
    let G2 : Finset (Fin 12) := univ.filter fun x ↦ grp x = 2
    have hG0c : G0.card = 4 := by decide
    have hG1c : G1.card = 4 := by decide
    have hG2c : G2.card = 4 := by decide
    -- Helper: two elements in distinct groups are distinct.
    have hne_grp {x y : Fin 12} (h : grp x ≠ grp y) : x ≠ y := fun e ↦ h (congrArg grp e)
    -- Class 1: `{a, b, c}` with `a ∈ G0, b ∈ G1, c ∈ G2` (size 64).
    let T012 : Finset (Finset (Fin 12)) := ((G0 ×ˢ G1) ×ˢ G2).image fun t ↦ {t.1.1, t.1.2, t.2}
    -- Class 2: `insert b p` with `p ∈ G0.powersetCard 2, b ∈ G1` (size 24).
    let T001 : Finset (Finset (Fin 12)) := (G0.powersetCard 2 ×ˢ G1).image fun t ↦ insert t.2 t.1
    -- Class 3: `insert c p` with `p ∈ G1.powersetCard 2, c ∈ G2` (size 24).
    let T112 : Finset (Finset (Fin 12)) := (G1.powersetCard 2 ×ˢ G2).image fun t ↦ insert t.2 t.1
    -- Class 4: `insert a p` with `p ∈ G2.powersetCard 2, a ∈ G0` (size 24).
    let T220 : Finset (Finset (Fin 12)) := (G2.powersetCard 2 ×ˢ G0).image fun t ↦ insert t.2 t.1
    have hT012_info : ∀ e ∈ T012, e.card = 3 ∧
        (e.filter fun x ↦ grp x = 0).card = 1 ∧
        (e.filter fun x ↦ grp x = 1).card = 1 ∧
        (e.filter fun x ↦ grp x = 2).card = 1 := by
      intro e he
      obtain ⟨⟨⟨a, b⟩, c⟩, ht, rfl⟩ := mem_image.mp he
      have ha : grp a = 0 := (mem_filter.mp (mem_product.mp (mem_product.mp ht).1).1).2
      have hb : grp b = 1 := (mem_filter.mp (mem_product.mp (mem_product.mp ht).1).2).2
      have hc : grp c = 2 := (mem_filter.mp (mem_product.mp ht).2).2
      have hab : a ≠ b := hne_grp (by omega)
      have hac : a ≠ c := hne_grp (by omega)
      have hbc : b ≠ c := hne_grp (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem (by simp [hab, hac]), card_insert_of_notMem (by simp [hbc]), card_singleton]
      · have : ({a, b, c} : Finset (Fin 12)).filter (fun x ↦ grp x = 0) = {a} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl | rfl, hg⟩ <;> [rfl; omega; omega]
          · rintro rfl; exact ⟨Or.inl rfl, ha⟩
        rw [this, card_singleton]
      · have : ({a, b, c} : Finset (Fin 12)).filter (fun x ↦ grp x = 1) = {b} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl | rfl, hg⟩ <;> [omega; rfl; omega]
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
        rw [this, card_singleton]
      · have : ({a, b, c} : Finset (Fin 12)).filter (fun x ↦ grp x = 2) = {c} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | rfl | rfl, hg⟩ <;> [omega; omega; rfl]
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩
        rw [this, card_singleton]
    have hTpair_info (i j k_rem : ℕ) (hij : i ≠ j) (hik : i ≠ k_rem) (hjk : j ≠ k_rem)
        (Gi Gj : Finset (Fin 12)) (hGi : ∀ x ∈ Gi, grp x = i) (hGj : ∀ x ∈ Gj, grp x = j)
        (e : Finset (Fin 12)) (he : e ∈ (Gi.powersetCard 2 ×ˢ Gj).image fun t ↦ insert t.2 t.1) :
        e.card = 3 ∧
        (e.filter fun x ↦ grp x = i).card = 2 ∧
        (e.filter fun x ↦ grp x = j).card = 1 ∧
        (e.filter fun x ↦ grp x = k_rem).card = 0 := by
      obtain ⟨⟨p, b⟩, ht, rfl⟩ := mem_image.mp he
      obtain ⟨hp, hb⟩ := mem_product.mp ht
      obtain ⟨hpGi, hp2⟩ := mem_powersetCard.mp hp
      have hbg : grp b = j := hGj b hb
      have hbn : b ∉ p := fun h ↦ hij ((hGi b (hpGi h)).symm.trans hbg)
      refine ⟨by rw [card_insert_of_notMem hbn, hp2], ?_, ?_, ?_⟩
      · have : (insert b p).filter (fun x ↦ grp x = i) = p := by
          ext x; simp only [mem_filter, mem_insert]; constructor
          · rintro ⟨rfl | hxp, hg⟩
            · exact False.elim (hij (hg.symm.trans hbg))
            · exact hxp
          · intro hxp; exact ⟨Or.inr hxp, hGi x (hpGi hxp)⟩
        rw [this, hp2]
      · have : (insert b p).filter (fun x ↦ grp x = j) = {b} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]; constructor
          · rintro ⟨rfl | hxp, hg⟩
            · rfl
            · exact False.elim (hij ((hGi x (hpGi hxp)).symm.trans hg))
          · rintro rfl; exact ⟨Or.inl rfl, hbg⟩
        rw [this, card_singleton]
      · have : (insert b p).filter (fun x ↦ grp x = k_rem) = ∅ := by
          rw [filter_eq_empty_iff]; intro x hx hg
          rcases mem_insert.mp hx with rfl | hxp
          · exact hjk (hbg.symm.trans hg)
          · exact hik ((hGi x (hpGi hxp)).symm.trans hg)
        rw [this, card_empty]
    have hT012_card : T012.card = 64 := by
      have hinj : Set.InjOn (fun t : (Fin 12 × Fin 12) × Fin 12 ↦ ({t.1.1, t.1.2, t.2} : Finset (Fin 12)))
          ↑((G0 ×ˢ G1) ×ˢ G2) := by
        intro ⟨⟨a₁, b₁⟩, c₁⟩ h1 ⟨⟨a₂, b₂⟩, c₂⟩ h2 heq
        rw [mem_coe] at h1 h2
        dsimp only at heq
        have ha1 : grp a₁ = 0 := (mem_filter.mp (mem_product.mp (mem_product.mp h1).1).1).2
        have hb1 : grp b₁ = 1 := (mem_filter.mp (mem_product.mp (mem_product.mp h1).1).2).2
        have hc1 : grp c₁ = 2 := (mem_filter.mp (mem_product.mp h1).2).2
        have ha2 : grp a₂ = 0 := (mem_filter.mp (mem_product.mp (mem_product.mp h2).1).1).2
        have hb2 : grp b₂ = 1 := (mem_filter.mp (mem_product.mp (mem_product.mp h2).1).2).2
        have hc2 : grp c₂ = 2 := (mem_filter.mp (mem_product.mp h2).2).2
        have ea : a₁ = a₂ := by
          have : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 12)) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> [rfl; omega; omega]
        have eb : b₁ = b₂ := by
          have : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 12)) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> [omega; rfl; omega]
        have ec : c₁ = c₂ := by
          have : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin 12)) := heq ▸ by simp
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> [omega; omega; rfl]
        rw [ea, eb, ec]
      rw [card_image_of_injOn hinj, card_product, card_product, hG0c, hG1c, hG2c]
    have hTpair_card (i j : ℕ) (hij : i ≠ j)
        (Gi Gj : Finset (Fin 12)) (hGi : ∀ x ∈ Gi, grp x = i) (hGj : ∀ x ∈ Gj, grp x = j)
        (hGic : Gi.card = 4) (hGjc : Gj.card = 4) :
        ((Gi.powersetCard 2 ×ˢ Gj).image fun t ↦ insert t.2 t.1).card = 24 := by
      have hinj : Set.InjOn (fun t : Finset (Fin 12) × Fin 12 ↦ insert t.2 t.1)
          ↑(Gi.powersetCard 2 ×ˢ Gj) := by
        intro ⟨p₁, b₁⟩ h1 ⟨p₂, b₂⟩ h2 heq
        rw [mem_coe] at h1 h2
        dsimp only at heq
        have hp1 := (mem_powersetCard.mp (mem_product.mp h1).1).1
        have hp2 := (mem_powersetCard.mp (mem_product.mp h2).1).1
        have hb1 := hGj b₁ (mem_product.mp h1).2
        have hb2 := hGj b₂ (mem_product.mp h2).2
        have eb : b₁ = b₂ := by
          have : b₁ ∈ insert b₂ p₂ := heq ▸ mem_insert_self b₁ p₁
          rcases mem_insert.mp this with rfl | hmem
          · rfl
          · exact False.elim (hij ((hGi b₁ (hp2 hmem)).symm.trans hb1))
        subst eb
        have hbn1 : b₁ ∉ p₁ := fun h ↦ hij ((hGi b₁ (hp1 h)).symm.trans hb1)
        have hbn2 : b₁ ∉ p₂ := fun h ↦ hij ((hGi b₁ (hp2 h)).symm.trans hb1)
        have ep : p₁ = p₂ := by
          have := congrArg (fun S ↦ S.erase b₁) heq
          rwa [erase_insert hbn1, erase_insert hbn2] at this
        rw [ep]
      rw [card_image_of_injOn hinj, card_product, card_powersetCard, hGic, hGjc]
      rfl
    have hT001_card : T001.card = 24 := hTpair_card 0 1 (by omega) G0 G1
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2) hG0c hG1c
    have hT112_card : T112.card = 24 := hTpair_card 1 2 (by omega) G1 G2
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2) hG1c hG2c
    have hT220_card : T220.card = 24 := hTpair_card 2 0 (by omega) G2 G0
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2) hG2c hG0c
    have hT001_i := hTpair_info 0 1 2 (by omega) (by omega) (by omega) G0 G1
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2)
    have hT112_i := hTpair_info 1 2 0 (by omega) (by omega) (by omega) G1 G2
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2)
    have hT220_i := hTpair_info 2 0 1 (by omega) (by omega) (by omega) G2 G0
      (fun x hx ↦ (mem_filter.mp hx).2) (fun x hx ↦ (mem_filter.mp hx).2)
    have hsub : T012 ∪ (T001 ∪ (T112 ∪ T220)) ⊆ HT := by
      intro e he
      rcases mem_union.mp he with h1 | h2
      · obtain ⟨hc, h0, h1', h2'⟩ := hT012_info e h1
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, Or.inl ⟨h0, h1', h2'⟩⟩
      rcases mem_union.mp h2 with h2 | h3
      · obtain ⟨hc, h0, h1', h2'⟩ := hT001_i e h2
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, Or.inr (Or.inl ⟨h0, h1', h2'⟩)⟩
      rcases mem_union.mp h3 with h3 | h4
      · obtain ⟨hc, h1', h2', h0⟩ := hT112_i e h3
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, Or.inr (Or.inr (Or.inl ⟨h0, h1', h2'⟩))⟩
      · obtain ⟨hc, h2', h0, h1'⟩ := hT220_i e h4
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, Or.inr (Or.inr (Or.inr ⟨h0, h1', h2'⟩))⟩
    have hd3 : Disjoint T112 T220 := by
      rw [disjoint_left]; intro e h1 h2
      have := (hT112_i e h1).2.2.2; have := (hT220_i e h2).2.2.1; omega
    have hd2 : Disjoint T001 (T112 ∪ T220) := by
      rw [disjoint_left]; intro e h1 h2
      rcases mem_union.mp h2 with h2 | h2
      · have := (hT001_i e h1).2.1; have := (hT112_i e h2).2.2.2; omega
      · have := (hT001_i e h1).2.1; have := (hT220_i e h2).2.2.1; omega
    have hd1 : Disjoint T012 (T001 ∪ (T112 ∪ T220)) := by
      rw [disjoint_left]; intro e h1 h2
      have h0 := (hT012_info e h1).2.1; have h1' := (hT012_info e h1).2.2.1
      rcases mem_union.mp h2 with h2 | h2
      · have := (hT001_i e h2).2.1; omega
      rcases mem_union.mp h2 with h2 | h2
      · have := (hT112_i e h2).2.2.2; omega
      · have := (hT220_i e h2).2.2.2; omega
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_union_of_disjoint hd3,
      hT012_card, hT001_card, hT112_card, hT220_card] at hle
    exact hle
  exact hHTcard.trans (card_le_cliqueExtremalNumber hHTu hHTfree)

/-- `(r = 3, n = 9)` density bound `g ≤ 7 * t` from `18`-word weight-5 complement of `code9Masks`. -/
theorem density_r3_n9 {t : ℕ} {G : Finset (Finset (Fin 9))}
    (hG : ∀ A ∈ G, A.card = 5) (ht : PackingBound 6 G t) :
    G.card ≤ 7 * t := by
  have hchk : Erdos719.Ext.checkListCode 9 5 Erdos719.Ext.code9Masks = true := by decide
  obtain ⟨D, hDc, hDu, hDp⟩ :=
    Erdos719.Ext.packing_of_checkListCode (n := 9) (k := 5) (by omega) Erdos719.Ext.code9Masks hchk
  obtain ⟨h1, h2, h3⟩ := packing_compl (n := 9) (w := 4) (by omega) hDu hDp
  have hg := permutation_averaging hG ht h2 h3
  rw [h1, hDc, show Erdos719.Ext.code9Masks.length = 18 by rfl, show Nat.choose 9 5 = 126 by rfl] at hg
  omega

/-- `(r = 3, n = 10)` density bound `g ≤ 7 * t` from `30`-word weight-6 complement of `S(3, 4, 10)`. -/
theorem density_r3_n10 {t : ℕ} {G : Finset (Finset (Fin 10))}
    (hG : ∀ A ∈ G, A.card = 6) (ht : PackingBound 7 G t) :
    G.card ≤ 7 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_of_checkCode12 (n := 10) (w := 4) (by omega) code30Fin10 code30_ok
  obtain ⟨h1, h2, h3⟩ := packing_compl (n := 10) (w := 4) (by omega) hDu hDp
  have hg := permutation_averaging hG ht h2 h3
  rw [h1, hDc, show code30Fin10.length = 30 by rfl, show Nat.choose 10 6 = 210 by rfl] at hg
  omega

/-- Parametric `(3, 9)` closure: any `30`-block cover (`54 ≤ ex_3(9, K_4^3)`) closes Erdős #719 at
`(r = 3, n = 9)` by ruling out `t ≥ 4` via `quadratic_excess_r3` and closing `t ≤ 3` via the
Small-Packing Lemma. -/
theorem erdos_719_r3_n9_of_cover30 (hex : 54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4)
    (H : Finset (Finset (Fin 9))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 9)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 9 3 4 := by
  have hex' : Nat.choose (3 + 6) 3 - 30 ≤ Hypergraph.cliqueExtremalNumber (3 + 6) 3 4 := by
    simpa [show Nat.choose 9 3 = 84 by rfl] using hex
  rcases excess_r3_or_decomp (k := 6) (c := 30) (by omega) hH hex' with hdone | ⟨P, _, _, hPmax, hm, hq⟩
  · exact hdone
  · have hg := density_r3_n9 (uncovered_isUniform (r := 3) (k := 6) H) hPmax
    rw [show Nat.choose 9 4 = 126 by rfl, show Nat.choose 9 2 = 36 by rfl] at hq
    have hP3 : P.card ≤ 3 := by omega
    exact Erdos719.ExtSmall.erdos_719_of_packing_le_three (r := 3) (k := 6) (by omega) (by omega) hH
      fun Q hQG hQp ↦ (hPmax Q hQG hQp).trans hP3

/-- **Unconditional Pure-Kernel Closure of Erdős #719 at `(r = 3, n = 9)`!** -/
theorem erdos_719_r3_n9 (H : Finset (Finset (Fin 9))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 9)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 9 3 4 :=
  erdos_719_r3_n9_of_cover30 cliqueExtremalNumber_9_3_4_ge_54 H hH

/-- Parametric `(3, 10)` large-packing closure: given `75 ≤ ex_3(10, K_4^3)` (`C ≤ 45`), every
`3`-uniform `H` on `Fin 10` with a packing of size `≥ 6` satisfies Erdős #719. -/
theorem erdos_719_r3_n10_of_cover45_and_t_ge_6
    (hex : 75 ≤ Hypergraph.cliqueExtremalNumber 10 3 4)
    (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3)
    (ht6 : ¬ PackingBound 7 (uncovered 3 7 H) 5) :
    ∃ D : Finset (Finset (Fin 10)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 := by
  have hex' : Nat.choose (3 + 7) 3 - 45 ≤ Hypergraph.cliqueExtremalNumber (3 + 7) 3 4 := by
    simpa [show Nat.choose 10 3 = 120 by rfl] using hex
  rcases excess_r3_or_decomp (k := 7) (c := 45) (by omega) hH hex' with hdone | ⟨P, _, _, hPmax, hm, hq⟩
  · exact hdone
  · exfalso
    have hg := density_r3_n10 (uncovered_isUniform (r := 3) (k := 7) H) hPmax
    rw [show Nat.choose 10 4 = 210 by rfl, show Nat.choose 10 2 = 45 by rfl] at hq
    have hP5 : P.card ≤ 5 := by omega
    exact ht6 fun Q hQG hQp ↦ (hPmax Q hQG hQp).trans hP5

/-- Unconditional `(3, 10)` reduction leaving ONLY `t ∈ {4, 5}`: closes both `t ≤ 3` (Small-Packing
Lemma) and `t ≥ 6` (`cover3_10` + `S(3, 4, 10)` + quadratic excess). -/
theorem erdos_719_r3_n10_of_t_not_4_5 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 3)
    (ht : PackingBound 7 (uncovered 3 7 H) 3 ∨ ¬ PackingBound 7 (uncovered 3 7 H) 5) :
    ∃ D : Finset (Finset (Fin 10)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 10 3 4 := by
  rcases ht with ht3 | ht6
  · exact Erdos719.ExtSmall.erdos_719_of_packing_le_three (r := 3) (k := 7) (by omega) (by omega) hH ht3
  · exact erdos_719_r3_n10_of_cover45_and_t_ge_6 cliqueExtremalNumber_10_3_4_ge_75 H hH ht6

/-- `(3, 11)` quadratic excess reduction: given `102 ≤ ex_3(11, K_4^3)` (`C ≤ 63`) and the
`35`-word code density `7 * g ≤ 66 * t`, every `H` with packing number `t ≥ 10` (in particular
`t ≥ 11`) satisfies Erdős #719. -/
theorem erdos_719_r3_n11_of_cover63_and_t_ge_10
    (hex : 102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4)
    (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 8 (uncovered 3 8 H) t → 7 * (uncovered 3 8 H).card ≤ 66 * t)
    (ht10 : ¬ PackingBound 8 (uncovered 3 8 H) 9) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 := by
  have hex' : Nat.choose (3 + 8) 3 - 63 ≤ Hypergraph.cliqueExtremalNumber (3 + 8) 3 4 := by
    simpa [show Nat.choose 11 3 = 165 by rfl] using hex
  rcases excess_r3_or_decomp (k := 8) (c := 63) (by omega) hH hex' with hdone | ⟨P, _, _, hPmax, hm, hq⟩
  · exact hdone
  · exfalso
    have hg := hdens P.card hPmax
    rw [show Nat.choose 11 4 = 330 by rfl, show Nat.choose 11 2 = 55 by rfl] at hq
    have hP9 : P.card ≤ 9 := by omega
    exact ht10 fun Q hQG hQp ↦ (hPmax Q hQG hQp).trans hP9

theorem erdos_719_r3_n11_of_cover63_and_t_ge_11
    (hex : 102 ≤ Hypergraph.cliqueExtremalNumber 11 3 4)
    (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 8 (uncovered 3 8 H) t → 7 * (uncovered 3 8 H).card ≤ 66 * t)
    (ht11 : ¬ PackingBound 8 (uncovered 3 8 H) 10) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 :=
  erdos_719_r3_n11_of_cover63_and_t_ge_10 hex H hH hdens
    fun h9 ↦ ht11 fun Q hQG hQp ↦ (h9 Q hQG hQp).trans (by omega)

/-- Cover-free `(3, 11)` large-packing closure (`t ≥ 10`) using pure-kernel
`cliqueExtremalNumber_11_3_4_ge_102`. -/
theorem erdos_719_r3_n11_of_density_and_t_ge_10
    (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 8 (uncovered 3 8 H) t → 7 * (uncovered 3 8 H).card ≤ 66 * t)
    (ht10 : ¬ PackingBound 8 (uncovered 3 8 H) 9) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 :=
  erdos_719_r3_n11_of_cover63_and_t_ge_10 cliqueExtremalNumber_11_3_4_ge_102 H hH hdens ht10

/-- Cover-free `(3, 11)` reduction leaving ONLY `t ∈ {4..9}`: closes `t ≤ 3` via the Small-Packing
Lemma and `t ≥ 10` via `cliqueExtremalNumber_11_3_4_ge_102` + `quadratic_excess_r3`. -/
theorem erdos_719_r3_n11_of_density_and_t_not_4_to_9
    (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 8 (uncovered 3 8 H) t → 7 * (uncovered 3 8 H).card ≤ 66 * t)
    (ht : PackingBound 8 (uncovered 3 8 H) 3 ∨ ¬ PackingBound 8 (uncovered 3 8 H) 9) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 := by
  rcases ht with ht3 | ht10
  · exact Erdos719.ExtSmall.erdos_719_of_packing_le_three (r := 3) (k := 8) (by omega) (by omega) hH ht3
  · exact erdos_719_r3_n11_of_density_and_t_ge_10 H hH hdens ht10

/-- `(3, 12)` quadratic excess reduction: using the pure-kernel algebraic Turán lower bound
`136 ≤ ex_3(12, K_4^3)` (`C ≤ 84`) and the `51`-word code density `17 * g ≤ 165 * t`, every `H`
with packing number `t ≥ 13` (in particular `t ≥ 14`) satisfies Erdős #719. -/
theorem erdos_719_r3_n12_of_density_and_t_ge_13
    (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 9 (uncovered 3 9 H) t → 17 * (uncovered 3 9 H).card ≤ 165 * t)
    (ht13 : ¬ PackingBound 9 (uncovered 3 9 H) 12) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 := by
  have hex' : Nat.choose (3 + 9) 3 - 84 ≤ Hypergraph.cliqueExtremalNumber (3 + 9) 3 4 := by
    simpa [show Nat.choose 12 3 = 220 by rfl] using cliqueExtremalNumber_12_3_4_ge_136
  rcases excess_r3_or_decomp (k := 9) (c := 84) (by omega) hH hex' with hdone | ⟨P, _, _, hPmax, hm, hq⟩
  · exact hdone
  · exfalso
    have hg := hdens P.card hPmax
    rw [show Nat.choose 12 4 = 495 by rfl, show Nat.choose 12 2 = 66 by rfl] at hq
    have hP12 : P.card ≤ 12 := by omega
    exact ht13 fun Q hQG hQp ↦ (hPmax Q hQG hQp).trans hP12

theorem erdos_719_r3_n12_of_density_and_t_ge_14
    (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 9 (uncovered 3 9 H) t → 17 * (uncovered 3 9 H).card ≤ 165 * t)
    (ht14 : ¬ PackingBound 9 (uncovered 3 9 H) 13) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 :=
  erdos_719_r3_n12_of_density_and_t_ge_13 H hH hdens
    fun h12 ↦ ht14 fun Q hQG hQp ↦ (h12 Q hQG hQp).trans (by omega)

/-- Cover-free `(3, 12)` reduction leaving ONLY `t ∈ {4..12}`: closes `t ≤ 3` via the Small-Packing
Lemma and `t ≥ 13` via `cliqueExtremalNumber_12_3_4_ge_136` + `quadratic_excess_r3`. -/
theorem erdos_719_r3_n12_of_density_and_t_not_4_to_12
    (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 3)
    (hdens : ∀ t, PackingBound 9 (uncovered 3 9 H) t → 17 * (uncovered 3 9 H).card ≤ 165 * t)
    (ht : PackingBound 9 (uncovered 3 9 H) 3 ∨ ¬ PackingBound 9 (uncovered 3 9 H) 12) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 := by
  rcases ht with ht3 | ht13
  · exact Erdos719.ExtSmall.erdos_719_of_packing_le_three (r := 3) (k := 9) (by omega) (by omega) hH ht3
  · exact erdos_719_r3_n12_of_density_and_t_ge_13 H hH hdens ht13


/-- Composed cover-free and density-free `(3, 11)` reduction leaving ONLY `t ∈ {4..9}`:
combines `Erdos719.QuadFinite.density_r3_n11`, `cliqueExtremalNumber_11_3_4_ge_102`,
`quadratic_excess_r3`, and the Small-Packing Lemma. -/
theorem erdos_719_r3_n11_of_t_not_4_to_9
    (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 3)
    (ht : PackingBound 8 (uncovered 3 8 H) 3 ∨ ¬ PackingBound 8 (uncovered 3 8 H) 9) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 3 4 :=
  erdos_719_r3_n11_of_density_and_t_not_4_to_9 H hH
    (fun _ ht' ↦ Erdos719.QuadFinite.density_r3_n11 (uncovered_isUniform (r := 3) (k := 8) H) ht') ht

/-- Composed cover-free and density-free `(3, 12)` reduction leaving ONLY `t ∈ {4..12}`:
combines `Erdos719.QuadFinite.density_r3_n12`, `cliqueExtremalNumber_12_3_4_ge_136`,
`quadratic_excess_r3`, and the Small-Packing Lemma. -/
theorem erdos_719_r3_n12_of_t_not_4_to_12
    (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 3)
    (ht : PackingBound 9 (uncovered 3 9 H) 3 ∨ ¬ PackingBound 9 (uncovered 3 9 H) 12) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 3 4 :=
  erdos_719_r3_n12_of_density_and_t_not_4_to_12 H hH
    (fun _ ht' ↦ Erdos719.QuadFinite.density_r3_n12 (uncovered_isUniform (r := 3) (k := 9) H) ht') ht

end Erdos719.ExcessR3
