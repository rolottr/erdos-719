module

public import Erdos719.Definitions

/-!
# Pure-Kernel Lean 4 Formalization of Theorem E1 (`2 * n ≤ r ^ 2 - 3 * r + 10`) and
`Erdos719.erdos_719_three_r_ge_eight_stmt` (`∀ r ≥ 8, ∀ n ≤ 3 * r`)

Pure-Mathlib (`v4.37.0`) Lean 4 module importing only `Erdos719.Definitions`. It also holds the
helpers shared with `Erdos719.CubicCone` and `Erdos719.SmallThreeR`. It compiles
cleanly under
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`,
with strictly standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`).

## Main Results (`Erdos719.ThreeRGe8`)
1. **Deterministic Pure-`ℕ` Caro–Wei (`caro_wei_nat`) & Graham–Sloane (`graham_sloane_card_le`).**
2. **Non-Backtracking Cycle-Peeling Lemma (`exists_no_two_cycle_choice`):**
   If every vertex `u ∈ S` has `≥ 2` choices outside `{u}`, there is a 2-cycle-free choice map.
3. **Universal `d₀ = 3` Heavy-Private Bridge Exclusion (`universal_d0_three_exclusion`):**
   No bridge `Q ∈ Q \ P` of degree `k ≥ 2` can have every base face be a private face of a
   packing member with `≥ 3` private faces (`z_A ≠ a_A`, `z_A ≠ v_B`, plus cycle-peeling).
4. **Master Strategy H + 1-Dummy-Edge Caro–Wei Primal Theorem (`exists_three_r_ge8_hit_of_quad_cond`):**
   Proves the **primal** Erdős #719 hitting bound on `cliquesOf n r H` (not the pure covering
   inequality on abstract `(r + 1)`-sets): unifies heavy-private all-pairs (`M₂ ≥ t`) and the
   1-dummy-edge action bundle satisfying exact conservation `2 * N + D = (2 * r + 1) * t + Dum`
   and `N + M₂ ≥ r * t` for all `d ∈ {0..r+1}`.
5. **Main Cones:**
   - `erdos_719_universal_d0_three_cone`: `∀ r ≥ 4, ∀ n, 2 * n + 3 * r ≤ r ^ 2 + 10 → Erdos719`
   - `erdos_719_universal_d0_three_cone_sub`: `∀ r ≥ 4, ∀ n, 2 * n ≤ r ^ 2 - 3 * r + 10 → Erdos719`
   - `erdos_719_three_r_ge_eight`: exact proof of `Erdos719.erdos_719_three_r_ge_eight_stmt`
     (`∀ r ≥ 8, ∀ n ≤ 3 * r → Erdos719`)
   - `erdos_719_caro_wei_quadratic_via_e1`: Theorem E1 strictly subsumes the Caro–Wei quadratic
     cone (`8 * n ≤ r ^ 2 + 6 * r + 8` even `r ≥ 6`, `8 * n ≤ r ^ 2 + 4 * r + 19` odd `r ≥ 7`).
-/

@[expose] public section

namespace Erdos719.ThreeRGe8

open Finset

/-! ### Section 1: Primal Clique Packing, Hitting Bridge, and Graham–Sloane Bound -/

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

/-- Two distinct `(r + 1)`-sets share an `r`-face iff each is obtained from the other by a
single-vertex swap. -/
theorem share_face_iff_exists_swap {n r : ℕ} {A B : Finset (Fin n)}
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
theorem swap_unique {n : ℕ} {A : Finset (Fin n)} {u₁ u₂ x₁ x₂ : Fin n}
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
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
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
theorem exists_directed_cycle_ge3 {α : Type*} [DecidableEq α]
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
        obtain ⟨u₀, hu₀S⟩ := Finset.ne_empty_iff_nonempty.mp hSe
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
theorem privOf_pairwise_disjoint {n r : ℕ} (P Q : Finset (Finset (Fin n))) :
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
theorem privOf_pairwise_share_face {n r : ℕ} (P Q : Finset (Finset (Fin n)))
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
theorem privOf_classify {n r : ℕ} (hr : 1 ≤ r) (P Q : Finset (Finset (Fin n)))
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
      rw [← Finset.ne_empty_iff_nonempty]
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
      rw [← Finset.ne_empty_iff_nonempty]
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
theorem exists_disjoint_pairs {α : Type*} [DecidableEq α] :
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

/-- Unified local savings bundle for one packing clique `C ∈ P` (`r ≥ 4`), supplying:
- `V_C`: actions for Strategy C (`1`-dummy-edge Caro–Wei), with optional internal dummy edge `dumEdge`
  (`dum_C ∈ {0, 1}`): if `dumEdge = none`, a face `e₀` of `C` is permanently kept; if
  `dumEdge = some (a₁, a₂)`, `a₁ ≠ a₂ ∈ V_C`, so no independent set removes all faces of `C`!
- `H_C`: pure heavy-private pair actions for Strategy H (nonempty only when `d_C ≥ 3`, with
  `H_C.card = m2_C := if 3 ≤ d_C then min (d_C / 2) (r / 2) else 0`, keeping a face of `C` and
  only ever removing private faces of heavy Type-2 cliques!).
- Exact conservation: `d_C ≤ (privOf C).card`, `2 * V_C.card + d_C = 2 * r + 1 + dum_C`, and
  `r ≤ V_C.card + H_C.card`! -/
private lemma exists_unified_local_bundle {n r : ℕ} (hr : 4 ≤ r)
    (H : Finset (Finset (Fin n))) (P : Finset (Finset (Fin n)))
    (hP_sub : P ⊆ cliquesOf n r H) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ cliquesOf n r H, IsFaceDisjoint r P' → P'.card ≤ P.card)
    {C : Finset (Fin n)} (hCP : C ∈ P) :
    ∃ (V_C H_C : Finset (Action n)) (dumEdge : Option (Action n × Action n)) (d_C : ℕ),
      (∀ a ∈ V_C, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧
        a.rem.card = a.add.card + 1) ∧
      ((V_C : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem) ∧
      (match dumEdge with
        | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ V_C, e₀ ∉ a.rem
        | some p => p.1 ∈ V_C ∧ p.2 ∈ V_C ∧ p.1 ≠ p.2) ∧
      (∀ S ∈ privOf r P (cliquesOf n r H) C, ∀ I ⊆ V_C,
        ∃ e ∈ (C.powersetCard r \ I.biUnion Action.rem) ∪ I.biUnion Action.add,
          e ∈ S.powersetCard r) ∧
      -- Heavy-private Strategy H bundle properties
      (∀ a ∈ H_C, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧
        a.rem.card = a.add.card + 1) ∧
      ((H_C : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem) ∧
      (∃ e₀ ∈ C.powersetCard r, ∀ a ∈ H_C, e₀ ∉ a.rem) ∧
      (∀ S ∈ privOf r P (cliquesOf n r H) C,
        ∃ e ∈ (C.powersetCard r \ H_C.biUnion Action.rem) ∪ H_C.biUnion Action.add,
          e ∈ S.powersetCard r) ∧
      (∀ e ∈ H_C.biUnion Action.rem,
        ∃ x_C ∉ C, ∃ D_C ⊆ C, 3 ≤ D_C.card ∧
          privOf r P (cliquesOf n r H) C = D_C.image (fun u ↦ insert x_C (C.erase u)) ∧
          ∃ u ∈ D_C, e = C.erase u) ∧
      -- Exact counting conservation!
      d_C ≤ (privOf r P (cliquesOf n r H) C).card ∧
      2 * V_C.card + d_C = 2 * r + 1 + (if dumEdge.isSome then 1 else 0) ∧
      r ≤ V_C.card + H_C.card := by
  classical
  let Q := cliquesOf n r H
  have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hC_card : C.card = r + 1 := hQ_card C (hP_sub hCP)
  have h_erase_mem : ∀ u ∈ C, C.erase u ∈ C.powersetCard r := fun u hu ↦
    Finset.mem_powersetCard.mpr ⟨Finset.erase_subset u C, by rw [Finset.card_erase_of_mem hu, hC_card]; omega⟩
  have h_erase_inj : ∀ u₁ ∈ C, ∀ u₂ ∈ C, C.erase u₁ = C.erase u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have : u₁ ∈ C.erase u₂ := Finset.mem_erase.mpr ⟨hne, hu₁⟩
    rw [← heq] at this
    exact (Finset.mem_erase.mp this).1 rfl
  rcases privOf_classify (by omega) P Q hQ_card hP_sub hP_disj hP_max hCP with
    hempty | ⟨hpriv_ne, u₀, hu₀C, htype1⟩ | ⟨x_C, hxC, D_C, hD_sub, hD_ge2, hpriv_eq⟩
  · -- Type 0 (`d_C = 0`): all r + 1 faces as singletons, 1 dummy edge, H_C = ∅
    let mkSing : Fin n → Action n := fun u ↦ { owner := C, rem := {C.erase u}, add := ∅ }
    let V_C : Finset (Action n) := C.image mkSing
    have hV_card : V_C.card = r + 1 := by
      rw [Finset.card_image_of_injOn, hC_card]
      intro u₁ hu₁ u₂ hu₂ heq
      exact h_erase_inj u₁ hu₁ u₂ hu₂ (Finset.singleton_injective (congrArg Action.rem heq))
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < V_C.card)
    refine ⟨V_C, ∅, some (a₁, a₂), 0, ?_, ?_, ⟨ha₁, ha₂, ha12⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u hu), Finset.empty_subset H, by simp [mkSing]⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq; apply hab
      have := h_erase_inj u₁ hu₁ u₂ hu₂ heq; subst this; rfl
    · intro S hS; rw [hempty] at hS; exact False.elim (Finset.notMem_empty S hS)
    · simp
    · simp
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact ⟨C.erase u, h_erase_mem u hu, by simp⟩
    · intro S hS; rw [hempty] at hS; exact False.elim (Finset.notMem_empty S hS)
    · simp
    · simp
    · rw [hV_card]; simp; omega
    · rw [hV_card]; simp
  · -- Type 1 (`d_C = 1`): keep C.erase u₀ permanently (`dumEdge = none`), r singletons, H_C = ∅
    let mkSing : Fin n → Action n := fun u ↦ { owner := C, rem := {C.erase u}, add := ∅ }
    let V_C : Finset (Action n) := (C.erase u₀).image mkSing
    have hV_card : V_C.card = r := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem hu₀C, hC_card]; omega
      · intro u₁ hu₁ u₂ hu₂ heq
        exact h_erase_inj u₁ (Finset.mem_of_mem_erase hu₁) u₂ (Finset.mem_of_mem_erase hu₂)
          (Finset.singleton_injective (congrArg Action.rem heq))
    refine ⟨V_C, ∅, none, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u (Finset.mem_of_mem_erase hu)),
        Finset.empty_subset H, by simp [mkSing]⟩
    · intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨u₂, hu₂, rfl⟩
      rw [Finset.disjoint_singleton]
      intro heq; apply hab
      have := h_erase_inj u₁ (Finset.mem_of_mem_erase hu₁) u₂ (Finset.mem_of_mem_erase hu₂) heq
      subst this; rfl
    · refine ⟨C.erase u₀, h_erase_mem u₀ hu₀C, ?_⟩
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      simp only [mkSing, Finset.mem_singleton]
      intro heq
      exact (Finset.mem_erase.mp hu).1 (h_erase_inj u₀ hu₀C u (Finset.mem_of_mem_erase hu) heq).symm
    · intro S hS I hI
      refine ⟨C.erase u₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u₀ hu₀C, ?_⟩),
        htype1 S hS⟩
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨a, haI, hea⟩
      rcases Finset.mem_image.mp (hI haI) with ⟨u, hu, rfl⟩
      rw [Finset.mem_singleton] at hea
      exact (Finset.mem_erase.mp hu).1 (h_erase_inj u₀ hu₀C u (Finset.mem_of_mem_erase hu) hea).symm
    · simp
    · simp
    · exact ⟨C.erase u₀, h_erase_mem u₀ hu₀C, by simp⟩
    · intro S hS
      exact ⟨C.erase u₀, by simp [h_erase_mem u₀ hu₀C], htype1 S hS⟩
    · simp
    · exact Finset.card_pos.mpr hpriv_ne
    · rw [hV_card]; simp
    · rw [hV_card]; simp
  · -- Type 2 (`d_C = D_C.card ≥ 2`): pair `d_C / 2` pairs in `D_C`, plus ALL `C \ D_C` as singletons!
    let d_C : ℕ := D_C.card
    have hd_le : d_C ≤ r + 1 := by
      calc d_C = D_C.card := rfl
        _ ≤ C.card := Finset.card_le_card hD_sub
        _ = r + 1 := hC_card
    have hpriv_card : (privOf r P Q C).card = d_C := by
      rw [hpriv_eq, Finset.card_image_of_injOn]
      intro u₁ hu₁ u₂ hu₂ heq
      exact (swap_unique (hD_sub hu₁) hxC (hD_sub hu₂) hxC heq).1
    let p_C : ℕ := d_C / 2
    have h2p_le_D : 2 * p_C ≤ D_C.card := by omega
    obtain ⟨pairs, hpairs_card, hpairs_mem, hpairs_disj⟩ := exists_disjoint_pairs p_C D_C h2p_le_D
    let usedD : Finset (Fin n) := pairs.biUnion id
    have husedD_sub : usedD ⊆ D_C := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨p, hp, hup⟩
      exact (hpairs_mem p hp).2 hup
    have husedD_card : usedD.card = 2 * p_C := by
      change (pairs.biUnion fun p ↦ p).card = 2 * p_C
      rw [Finset.card_biUnion hpairs_disj]
      have hterm : ∀ p ∈ pairs, p.card = 2 := fun p hp ↦ (hpairs_mem p hp).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hpairs_card, mul_comm]
    let mkPair : Finset (Fin n) → Action n := fun p ↦
      { owner := C, rem := p.image (fun u ↦ C.erase u), add := {insert x_C (C \ p)} }
    let mkSing : Fin n → Action n := fun u ↦
      { owner := C, rem := {C.erase u}, add := ∅ }
    let V_pair : Finset (Action n) := pairs.image mkPair
    let V_sing : Finset (Action n) := (C \ D_C).image mkSing
    let V_C : Finset (Action n) := V_pair ∪ V_sing
    have hV_pair_inj : Set.InjOn mkPair pairs := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hrem : p₁.image (fun u ↦ C.erase u) = p₂.image (fun u ↦ C.erase u) :=
        congrArg Action.rem heq
      ext u
      constructor
      · intro hu
        have hmem : C.erase u ∈ p₂.image (fun v ↦ C.erase v) := hrem ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hv_eq⟩
        exact (h_erase_inj v (hD_sub ((hpairs_mem p₂ hp₂).2 hv)) u (hD_sub ((hpairs_mem p₁ hp₁).2 hu)) hv_eq) ▸ hv
      · intro hu
        have hmem : C.erase u ∈ p₁.image (fun v ↦ C.erase v) := hrem.symm ▸ Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hv_eq⟩
        exact (h_erase_inj v (hD_sub ((hpairs_mem p₁ hp₁).2 hv)) u (hD_sub ((hpairs_mem p₂ hp₂).2 hu)) hv_eq) ▸ hv
    have hV_pair_card : V_pair.card = p_C := by
      rw [Finset.card_image_of_injOn hV_pair_inj, hpairs_card]
    have hV_sing_card : V_sing.card = r + 1 - d_C := by
      rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hD_sub, hC_card]
      intro u₁ hu₁ u₂ hu₂ heq
      exact h_erase_inj u₁ (Finset.mem_sdiff.mp hu₁).1 u₂ (Finset.mem_sdiff.mp hu₂).1
        (Finset.singleton_injective (congrArg Action.rem heq))
    have hV_disj : Disjoint V_pair V_sing := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨u, _, heq⟩
      exact (Finset.singleton_nonempty _).ne_empty (congrArg Action.add heq).symm
    have hVC_card : V_C.card = p_C + (r + 1 - d_C) := by
      rw [Finset.card_union_of_disjoint hV_disj, hV_pair_card, hV_sing_card]
    have htop_hits : ∀ p ∈ pairs, ∀ u ∈ p,
        insert x_C (C \ p) ∈ (insert x_C (C.erase u)).powersetCard r := by
      intro p hp u hup
      rw [Finset.mem_powersetCard]
      have hp_sub_C : p ⊆ C := (hpairs_mem p hp).2.trans hD_sub
      constructor
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_insert_self z _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_sdiff.mp hz').2 (h ▸ hup), (Finset.mem_sdiff.mp hz').1⟩)
      · have hx_not : x_C ∉ C \ p := fun h ↦ hxC (Finset.mem_sdiff.mp h).1
        rw [Finset.card_insert_of_notMem hx_not, Finset.card_sdiff_of_subset hp_sub_C,
          hC_card, (hpairs_mem p hp).1]
        omega
    have htop_in_H : ∀ p ∈ pairs, insert x_C (C \ p) ∈ H := by
      intro p hp
      obtain ⟨u, hup⟩ := Finset.card_pos.mp (by rw [(hpairs_mem p hp).1]; omega : 0 < p.card)
      have hS_priv : insert x_C (C.erase u) ∈ privOf r P Q C := by
        rw [hpriv_eq]; exact Finset.mem_image_of_mem _ ((hpairs_mem p hp).2 hup)
      have hS_Q : insert x_C (C.erase u) ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS_priv).1).1
      exact (Finset.mem_filter.mp hS_Q).2 (htop_hits p hp u hup)
    have hVC_valid : ∀ a ∈ V_C, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧
        a.rem.card = a.add.card + 1 := by
      intro a ha
      rcases Finset.mem_union.mp ha with haP | haS
      · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
        refine ⟨rfl, ?_, Finset.singleton_subset_iff.mpr (htop_in_H p hp), ?_⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨u, hup, rfl⟩
          exact h_erase_mem u (hD_sub ((hpairs_mem p hp).2 hup))
        · rw [Finset.card_image_of_injOn, (hpairs_mem p hp).1, Finset.card_singleton]
          intro u₁ hu₁ u₂ hu₂ heq
          exact h_erase_inj u₁ (hD_sub ((hpairs_mem p hp).2 hu₁))
            u₂ (hD_sub ((hpairs_mem p hp).2 hu₂)) heq
      · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
        exact ⟨rfl, Finset.singleton_subset_iff.mpr (h_erase_mem u (Finset.mem_sdiff.mp hu).1),
          Finset.empty_subset H, by simp [mkSing]⟩
    have hVC_rem_disj : (V_C : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with haP | haS <;>
      rcases Finset.mem_union.mp hb with hbP | hbS
      · rcases Finset.mem_image.mp haP with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hbP with ⟨p₂, hp₂, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h ↦ hab (by subst h; rfl)
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨u₂, hu₂, heq⟩
        have hu_eq := h_erase_inj u₂ (hD_sub ((hpairs_mem p₂ hp₂).2 hu₂))
          u₁ (hD_sub ((hpairs_mem p₁ hp₁).2 hu₁)) heq
        exact Finset.disjoint_left.mp (hpairs_disj hp₁ hp₂ hpne) hu₁ (hu_eq ▸ hu₂)
      · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hbS with ⟨u, hu, rfl⟩
        rw [Finset.disjoint_right]
        intro e heS heP
        rw [Finset.mem_singleton] at heS; subst heS
        rcases Finset.mem_image.mp heP with ⟨v, hv, heq⟩
        have hvu := h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) u (Finset.mem_sdiff.mp hu).1 heq
        exact (Finset.mem_sdiff.mp hu).2 (hvu ▸ (hpairs_mem p hp).2 hv)
      · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hbP with ⟨p, hp, rfl⟩
        rw [Finset.disjoint_left]
        intro e heS heP
        rw [Finset.mem_singleton] at heS; subst heS
        rcases Finset.mem_image.mp heP with ⟨v, hv, heq⟩
        have hvu := h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) u (Finset.mem_sdiff.mp hu).1 heq
        exact (Finset.mem_sdiff.mp hu).2 (hvu ▸ (hpairs_mem p hp).2 hv)
      · rcases Finset.mem_image.mp haS with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hbS with ⟨u₂, hu₂, rfl⟩
        rw [Finset.disjoint_singleton]
        intro heq
        have hu_eq := h_erase_inj u₁ (Finset.mem_sdiff.mp hu₁).1 u₂ (Finset.mem_sdiff.mp hu₂).1 heq
        exact hab (by subst hu_eq; rfl)
    have hVC_priv_hit : ∀ S ∈ privOf r P Q C, ∀ I ⊆ V_C,
        ∃ e ∈ (C.powersetCard r \ I.biUnion Action.rem) ∪ I.biUnion Action.add,
          e ∈ S.powersetCard r := by
      intro S hS I hI
      rw [hpriv_eq] at hS
      rcases Finset.mem_image.mp hS with ⟨u, huD, rfl⟩
      have huC : u ∈ C := hD_sub huD
      have hface_hits : C.erase u ∈ (insert x_C (C.erase u)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, by rw [Finset.card_erase_of_mem huC, hC_card]; omega⟩
      by_cases hu_used : u ∈ usedD
      · rcases Finset.mem_biUnion.mp hu_used with ⟨p, hp, hup⟩
        by_cases hpinI : mkPair p ∈ I
        · refine ⟨insert x_C (C \ p), Finset.mem_union_right _ ?_, htop_hits p hp u hup⟩
          exact Finset.mem_biUnion.mpr ⟨mkPair p, hpinI, Finset.mem_singleton_self _⟩
        · refine ⟨C.erase u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u huC, ?_⟩), hface_hits⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
          rcases Finset.mem_union.mp (hI haI) with haP | haS
          · rcases Finset.mem_image.mp haP with ⟨p', hp', rfl⟩
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            have hvu := h_erase_inj v (hD_sub ((hpairs_mem p' hp').2 hv)) u huC heq
            have hp_eq : p' = p := by
              by_contra hpne
              exact Finset.disjoint_left.mp (hpairs_disj hp' hp hpne) (hvu ▸ hv) hup
            exact hpinI (hp_eq ▸ haI)
          · rcases Finset.mem_image.mp haS with ⟨v, hv, rfl⟩
            rw [Finset.mem_singleton] at hea
            have hvu := h_erase_inj u huC v (Finset.mem_sdiff.mp hv).1 hea
            exact (Finset.mem_sdiff.mp hv).2 (hvu ▸ huD)
      · refine ⟨C.erase u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h_erase_mem u huC, ?_⟩), hface_hits⟩
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
        rcases Finset.mem_union.mp (hI haI) with haP | haS
        · rcases Finset.mem_image.mp haP with ⟨p', hp', rfl⟩
          rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
          have hvu := h_erase_inj v (hD_sub ((hpairs_mem p' hp').2 hv)) u huC heq
          exact hu_used (Finset.mem_biUnion.mpr ⟨p', hp', hvu ▸ hv⟩)
        · rcases Finset.mem_image.mp haS with ⟨v, hv, rfl⟩
          rw [Finset.mem_singleton] at hea
          have hvu := h_erase_inj u huC v (Finset.mem_sdiff.mp hv).1 hea
          exact (Finset.mem_sdiff.mp hv).2 (hvu ▸ huD)
    -- Build heavy-private Strategy H bundle H_C!
    -- If d_C < 3 (i.e. d_C = 2): H_C = ∅.
    -- If 3 ≤ d_C: take `m2 := min p_C (r / 2)` pairs from `pairs`!
    -- Notice: if `p_C ≤ r / 2`, take `pairsH := pairs`; if `p_C > r / 2` (only when `d_C = r + 1` and `r` odd!),
    -- erase 1 arbitrary pair from `pairs` so `pairsH.card = r / 2` and `2 * pairsH.card = r - 1 < r + 1`!
    have hex_H : ∃ H_C : Finset (Action n),
        H_C ⊆ V_pair ∧
        H_C.card = (if 3 ≤ d_C then min p_C (r / 2) else 0) ∧
        (∃ e₀ ∈ C.powersetCard r, ∀ a ∈ H_C, e₀ ∉ a.rem) ∧
        (∀ e ∈ H_C.biUnion Action.rem,
          ∃ x_C' ∉ C, ∃ D_C' ⊆ C, 3 ≤ D_C'.card ∧
            privOf r P Q C = D_C'.image (fun u ↦ insert x_C' (C.erase u)) ∧
            ∃ u ∈ D_C', e = C.erase u) := by
      by_cases h3 : 3 ≤ d_C
      · by_cases hple : p_C ≤ r / 2
        · refine ⟨V_pair, Finset.Subset.refl _, by simp only [h3, ↓reduceIte, min_eq_left hple, hV_pair_card], ?_, ?_⟩
          · -- `2 * p_C ≤ r < r + 1 = C.card`, so `C \ usedD` is nonempty!
            have hne_rem : (C \ usedD).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_sdiff_of_subset (husedD_sub.trans hD_sub), hC_card, husedD_card]
              omega
            obtain ⟨uk, huk⟩ := hne_rem
            have hukC := (Finset.mem_sdiff.mp huk).1
            have hukNot := (Finset.mem_sdiff.mp huk).2
            refine ⟨C.erase uk, h_erase_mem uk hukC, ?_⟩
            intro a ha hea
            rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            have hvk := h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk hukC heq
            exact hukNot (Finset.mem_biUnion.mpr ⟨p, hp, hvk ▸ hv⟩)
          · intro e he
            rcases Finset.mem_biUnion.mp he with ⟨a, ha, hea⟩
            rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hea with ⟨u, hup, rfl⟩
            exact ⟨x_C, hxC, D_C, hD_sub, h3, hpriv_eq, u, (hpairs_mem p hp).2 hup, rfl⟩
        · -- `r / 2 < p_C`, so `p_C = r / 2 + 1` (r odd, d_C = r + 1); erase 1 pair from V_pair!
          have hp_eq : p_C = r / 2 + 1 := by omega
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [hV_pair_card]; omega : 0 < V_pair.card)
          let H_C := V_pair.erase a₀
          refine ⟨H_C, Finset.erase_subset _ _, ?_, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem ha₀, hV_pair_card, min_eq_right (by omega)]; simp only [h3, ↓reduceIte]; omega
          · rcases Finset.mem_image.mp ha₀ with ⟨p₀, hp₀, rfl⟩
            obtain ⟨uk, huk⟩ := Finset.card_pos.mp (by rw [(hpairs_mem p₀ hp₀).1]; omega : 0 < p₀.card)
            have hukC := hD_sub ((hpairs_mem p₀ hp₀).2 huk)
            refine ⟨C.erase uk, h_erase_mem uk hukC, ?_⟩
            intro a ha hea
            have ha_ne : a ≠ mkPair p₀ := (Finset.mem_erase.mp ha).1
            rcases Finset.mem_image.mp (Finset.mem_erase.mp ha).2 with ⟨p, hp, rfl⟩
            have hp_ne : p ≠ p₀ := fun h ↦ ha_ne (h ▸ rfl)
            rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
            have hvk := h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk hukC heq
            exact Finset.disjoint_left.mp (hpairs_disj hp hp₀ hp_ne) (hvk ▸ hv) huk
          · intro e he
            rcases Finset.mem_biUnion.mp he with ⟨a, ha, hea⟩
            rcases Finset.mem_image.mp (Finset.mem_erase.mp ha).2 with ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hea with ⟨u, hup, rfl⟩
            exact ⟨x_C, hxC, D_C, hD_sub, h3, hpriv_eq, u, (hpairs_mem p hp).2 hup, rfl⟩
      · refine ⟨∅, Finset.empty_subset _, by simp [h3], ?_, by simp⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        exact ⟨C.erase u, h_erase_mem u hu, by simp⟩
    obtain ⟨H_C, hHC_sub, hHC_card, hHC_keep, hHC_heavy⟩ := hex_H
    have hHC_sub_VC : H_C ⊆ V_C := hHC_sub.trans Finset.subset_union_left
    -- Choose dumEdge: none if d_C is odd (unpaired vertex in D_C \ usedD is kept!),
    -- some (a₁, a₂) if d_C is even (since V_C.card ≥ 2!).
    by_cases hodd : d_C % 2 = 1
    · refine ⟨V_C, H_C, none, d_C, hVC_valid, hVC_rem_disj, ?_, hVC_priv_hit,
        fun a ha ↦ hVC_valid a (hHC_sub_VC ha),
        hVC_rem_disj.mono (Finset.coe_subset.mpr hHC_sub_VC),
        hHC_keep, fun S hS ↦ hVC_priv_hit S hS H_C hHC_sub_VC, hHC_heavy,
        hpriv_card.ge, ?_, ?_⟩
      · -- Unpaired vertex in D_C \ usedD is permanently kept!
        have hne_u : (D_C \ usedD).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset husedD_sub, husedD_card]; omega)
        obtain ⟨uk, huk⟩ := hne_u
        have hukD := (Finset.mem_sdiff.mp huk).1
        have hukNotU := (Finset.mem_sdiff.mp huk).2
        refine ⟨C.erase uk, h_erase_mem uk (hD_sub hukD), ?_⟩
        intro a ha hea
        rcases Finset.mem_union.mp ha with haP | haS
        · rcases Finset.mem_image.mp haP with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hea with ⟨v, hv, heq⟩
          have hvk := h_erase_inj v (hD_sub ((hpairs_mem p hp).2 hv)) uk (hD_sub hukD) heq
          exact hukNotU (Finset.mem_biUnion.mpr ⟨p, hp, hvk ▸ hv⟩)
        · rcases Finset.mem_image.mp haS with ⟨u, hu, rfl⟩
          rw [Finset.mem_singleton] at hea
          have huk' := h_erase_inj uk (hD_sub hukD) u (Finset.mem_sdiff.mp hu).1 hea
          exact (Finset.mem_sdiff.mp hu).2 (huk' ▸ hukD)
      · rw [hVC_card]; simp; omega
      · rw [hVC_card, hHC_card]; split_ifs <;> omega
    · -- d_C is even -> 2 ≤ V_C.card (since r ≥ 4), add 1 internal dummy edge!
      have hV_ge2 : 1 < V_C.card := by rw [hVC_card]; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hV_ge2
      refine ⟨V_C, H_C, some (a₁, a₂), d_C, hVC_valid, hVC_rem_disj, ⟨ha₁, ha₂, ha12⟩, hVC_priv_hit,
        fun a ha ↦ hVC_valid a (hHC_sub_VC ha),
        hVC_rem_disj.mono (Finset.coe_subset.mpr hHC_sub_VC),
        hHC_keep, fun S hS ↦ hVC_priv_hit S hS H_C hHC_sub_VC, hHC_heavy,
        hpriv_card.ge, ?_, ?_⟩
      · rw [hVC_card]; simp; omega
      · rw [hVC_card, hHC_card]; split_ifs <;> omega

/-! ### Section 6: Master Theorem E1 (`2 * n ≤ r ^ 2 - 3 * r + 10`) & `n ≤ 3 * r` (`r ≥ 8`) -/

/-- **Master Primal Theorem E1 Hitting Set Bound on `cliquesOf n r H`:**
For every `r ≥ 4` and `2 * n + 3 * r ≤ r ^ 2 + 10`, every `r`-uniform hypergraph `H` on `Fin n`
and maximum face-disjoint packing `P ⊆ cliquesOf n r H` have a primal hitting set `F ⊆ H` of
`cliquesOf n r H` with `F.card ≤ r * P.card` (establishing the primal Erdős #719 decomposition
inequality, as distinct from the abstract pure covering inequality). -/
theorem exists_three_r_ge8_hit_of_quad_cond {n r : ℕ} (hr : 4 ≤ r)
    (hn : 2 * n + 3 * r ≤ r ^ 2 + 10)
    (H : Finset (Finset (Fin n)))
    (P : Finset (Finset (Fin n))) (hP_sub : P ⊆ cliquesOf n r H) (hP_disj : IsFaceDisjoint r P)
    (hP_max : ∀ P' ⊆ cliquesOf n r H, IsFaceDisjoint r P' → P'.card ≤ P.card) :
    ∃ F ⊆ H, HitsCliques r F (cliquesOf n r H) ∧ F.card ≤ r * P.card := by
  classical
  let Q := cliquesOf n r H
  by_cases hPempty : P = ∅
  · subst hPempty
    have hQempty : Q = ∅ := by
      ext S
      simp only [Finset.notMem_empty, iff_false]
      intro hSQ
      have h1 := hP_max {S} (Finset.singleton_subset_iff.mpr hSQ) (by simp [IsFaceDisjoint])
      simp at h1
    exact ⟨∅, Finset.empty_subset H, by simp [HitsCliques, Q, hQempty], by simp⟩
  · have ht_pos : 0 < P.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hPempty)
    have hQ_card : ∀ S ∈ Q, S.card = r + 1 := fun S hS ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    -- Extract unified local bundles for every C ∈ P
    let Vb (C : Finset (Fin n)) : Finset (Action n) :=
      if h : C ∈ P then Classical.choose (exists_unified_local_bundle hr H P hP_sub hP_disj hP_max h) else ∅
    let Hb (C : Finset (Fin n)) : Finset (Action n) :=
      if h : C ∈ P then
        Classical.choose (Classical.choose_spec (exists_unified_local_bundle hr H P hP_sub hP_disj hP_max h))
      else ∅
    let dumB (C : Finset (Fin n)) : Option (Action n × Action n) :=
      if h : C ∈ P then
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (exists_unified_local_bundle hr H P hP_sub hP_disj hP_max h)))
      else none
    let dB (C : Finset (Fin n)) : ℕ :=
      if h : C ∈ P then
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (exists_unified_local_bundle hr H P hP_sub hP_disj hP_max h))))
      else 0
    have hbun : ∀ C ∈ P,
        (∀ a ∈ Vb C, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧
          a.rem.card = a.add.card + 1) ∧
        ((Vb C : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem) ∧
        (match dumB C with
          | none => ∃ e₀ ∈ C.powersetCard r, ∀ a ∈ Vb C, e₀ ∉ a.rem
          | some p => p.1 ∈ Vb C ∧ p.2 ∈ Vb C ∧ p.1 ≠ p.2) ∧
        (∀ S ∈ privOf r P Q C, ∀ I ⊆ Vb C,
          ∃ e ∈ (C.powersetCard r \ I.biUnion Action.rem) ∪ I.biUnion Action.add,
            e ∈ S.powersetCard r) ∧
        (∀ a ∈ Hb C, a.owner = C ∧ a.rem ⊆ C.powersetCard r ∧ a.add ⊆ H ∧
          a.rem.card = a.add.card + 1) ∧
        ((Hb C : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem) ∧
        (∃ e₀ ∈ C.powersetCard r, ∀ a ∈ Hb C, e₀ ∉ a.rem) ∧
        (∀ S ∈ privOf r P Q C,
          ∃ e ∈ (C.powersetCard r \ (Hb C).biUnion Action.rem) ∪ (Hb C).biUnion Action.add,
            e ∈ S.powersetCard r) ∧
        (∀ e ∈ (Hb C).biUnion Action.rem,
          ∃ x_C ∉ C, ∃ D_C ⊆ C, 3 ≤ D_C.card ∧
            privOf r P Q C = D_C.image (fun u ↦ insert x_C (C.erase u)) ∧
            ∃ u ∈ D_C, e = C.erase u) ∧
        dB C ≤ (privOf r P Q C).card ∧
        2 * (Vb C).card + dB C = 2 * r + 1 + (if (dumB C).isSome then 1 else 0) ∧
        r ≤ (Vb C).card + (Hb C).card := by
      intro C hC
      simp only [Vb, Hb, dumB, dB, hC, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (exists_unified_local_bundle hr H P hP_sub hP_disj hP_max hC))))
    let T_base : Finset (Finset (Fin n)) := P.biUnion fun C ↦ C.powersetCard r
    have hTbase_sub : T_base ⊆ H := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
      exact (Finset.mem_filter.mp (hP_sub hC)).2 heC
    have hTbase_card : T_base.card = (r + 1) * P.card := by
      rw [Finset.card_biUnion hP_disj]
      have hterm : ∀ C ∈ P, (C.powersetCard r).card = r + 1 := fun C hC ↦ by
        rw [Finset.card_powersetCard, hQ_card C (hP_sub hC)]
        simp [Nat.choose_succ_self_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    let privAll : Finset (Finset (Fin n)) := P.biUnion (privOf r P Q)
    let B : Finset (Finset (Fin n)) := (Q \ P) \ privAll
    -- Every bridge S ∈ B has ≥ 2 neighbors in P
    have hB_deg : ∀ S ∈ B,
        2 ≤ (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card := by
      intro S hSB
      have hS_QP : S ∈ Q \ P := (Finset.mem_sdiff.mp hSB).1
      have hS_not_priv : S ∉ privAll := (Finset.mem_sdiff.mp hSB).2
      let nbrs := P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)
      have hnbrs_ne : nbrs.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hP'_disj : IsFaceDisjoint r (insert S P) := by
          intro X hX Y hY hne
          rcases Finset.mem_insert.mp hX with rfl | hXP <;>
          rcases Finset.mem_insert.mp hY with rfl | hYP
          · exact False.elim (hne rfl)
          · by_contra hnd
            have : Y ∈ nbrs := Finset.mem_filter.mpr ⟨hYP, hnd⟩
            rw [hempty] at this; exact Finset.notMem_empty Y this
          · by_contra hnd
            have : X ∈ nbrs := Finset.mem_filter.mpr ⟨hXP, fun h ↦ hnd h.symm⟩
            rw [hempty] at this; exact Finset.notMem_empty X this
          · exact hP_disj hXP hYP hne
        have hle := hP_max (insert S P)
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hS_QP).1, hP_sub⟩) hP'_disj
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hS_QP).2] at hle
        omega
      change 2 ≤ nbrs.card
      by_contra hlt2
      have hcard1 : nbrs.card = 1 := by
        have hpos := Finset.card_pos.mpr hnbrs_ne
        omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨C, hCeq⟩
      have hCP : C ∈ P := (Finset.mem_filter.mp (hCeq ▸ Finset.mem_singleton_self C)).1
      exact hS_not_priv (Finset.mem_biUnion.mpr ⟨C, hCP, Finset.mem_filter.mpr ⟨hS_QP, hCeq⟩⟩)
    let M₂ : ℕ := ∑ C ∈ P, (Hb C).card
    -- Split between Strategy H (`P.card ≤ M₂`) and Strategy C (`M₂ < P.card`)!
    by_cases hH_wins : P.card ≤ M₂
    · -- **STRATEGY H:** Apply all heavy-private pair actions `Hall := P.biUnion Hb`!
      let Hall : Finset (Action n) := P.biUnion Hb
      have hHb_disj : (P : Set (Finset (Fin n))).Pairwise fun C₁ C₂ ↦ Disjoint (Hb C₁) (Hb C₂) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact hne (((hbun C₁ hC₁).2.2.2.2.1 a ha1).1.symm.trans ((hbun C₂ hC₂).2.2.2.2.1 a ha2).1)
      have hHall_card : Hall.card = M₂ := Finset.card_biUnion hHb_disj
      have hHall_rem_disj : (Hall : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
        intro a ha b hb hab
        rcases Finset.mem_biUnion.mp ha with ⟨C₁, hC₁, ha1⟩
        rcases Finset.mem_biUnion.mp hb with ⟨C₂, hC₂, hb2⟩
        by_cases hCeq : C₁ = C₂
        · subst hCeq; exact (hbun C₁ hC₁).2.2.2.2.2.1 ha1 hb2 hab
        · exact (hP_disj hC₁ hC₂ hCeq).mono ((hbun C₁ hC₁).2.2.2.2.1 a ha1).2.1
            ((hbun C₂ hC₂).2.2.2.2.1 b hb2).2.1
      let remH := Hall.biUnion Action.rem
      let addH := Hall.biUnion Action.add
      let F_H := (T_base \ remH) ∪ addH
      have hremH_sub : remH ⊆ T_base := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨a, ha, hea⟩
        rcases Finset.mem_biUnion.mp ha with ⟨C, hCP, haC⟩
        exact Finset.mem_biUnion.mpr ⟨C, hCP, ((hbun C hCP).2.2.2.2.1 a haC).2.1 hea⟩
      have haddH_sub : addH ⊆ H := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨a, ha, hea⟩
        rcases Finset.mem_biUnion.mp ha with ⟨C, hCP, haC⟩
        exact ((hbun C hCP).2.2.2.2.1 a haC).2.2.1 hea
      have hremH_card : remH.card = ∑ a ∈ Hall, a.rem.card := Finset.card_biUnion hHall_rem_disj
      have haddH_card : addH.card ≤ ∑ a ∈ Hall, a.add.card := Finset.card_biUnion_le
      have hsum_remH : ∑ a ∈ Hall, a.rem.card = (∑ a ∈ Hall, a.add.card) + Hall.card := by
        have hterm : ∀ a ∈ Hall, a.rem.card = a.add.card + 1 := fun a ha ↦ by
          rcases Finset.mem_biUnion.mp ha with ⟨C, hCP, haC⟩
          exact ((hbun C hCP).2.2.2.2.1 a haC).2.2.2
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hFH_card : F_H.card ≤ r * P.card := by
        have h1 : F_H.card ≤ (T_base \ remH).card + addH.card := Finset.card_union_le _ _
        have h2 : (T_base \ remH).card = T_base.card - remH.card := Finset.card_sdiff_of_subset hremH_sub
        have h3 : remH.card ≤ T_base.card := Finset.card_le_card hremH_sub
        have hmul : (r + 1) * P.card = r * P.card + P.card := by ring
        omega
      have hFH_hit : HitsCliques r F_H Q := by
        intro S hSQ
        by_cases hSP : S ∈ P
        · obtain ⟨e₀, he₀S, he₀_not⟩ := (hbun S hSP).2.2.2.2.2.2.1
          refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
          intro hrem
          rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
          rcases Finset.mem_biUnion.mp ha with ⟨C, hCP, haC⟩
          by_cases hCS : C = S
          · subst hCS; exact he₀_not a haC hea
          · exact Finset.disjoint_left.mp (hP_disj hSP hCP (Ne.symm hCS)) he₀S
              (((hbun C hCP).2.2.2.2.1 a haC).2.1 hea)
        · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
          by_cases hS_priv : S ∈ privAll
          · rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
            obtain ⟨e, he_loc, heS⟩ := (hbun C hCP).2.2.2.2.2.2.2.1 S hSC
            refine ⟨e, ?_, heS⟩
            rcases Finset.mem_union.mp he_loc with he_keep | he_add
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
              intro hrem
              rcases Finset.mem_biUnion.mp hrem with ⟨a, ha, hea⟩
              rcases Finset.mem_biUnion.mp ha with ⟨C', hC'P, haC'⟩
              by_cases hCC' : C' = C
              · subst hCC'
                exact (Finset.mem_sdiff.mp he_keep).2 (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩)
              · exact Finset.disjoint_left.mp (hP_disj hCP hC'P (Ne.symm hCC'))
                  (Finset.mem_sdiff.mp he_keep).1 (((hbun C' hC'P).2.2.2.2.1 a haC').2.1 hea)
            · rcases Finset.mem_biUnion.mp he_add with ⟨a, haC, hea⟩
              exact Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨a, Finset.mem_biUnion.mpr ⟨C, hCP, haC⟩, hea⟩)
          · -- Bridge S ∈ B: by Universal d₀ = 3 Exclusion, NOT all base faces of S can lie in remH!
            have hSB : S ∈ B := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
            by_contra hnot_hit
            apply universal_d0_three_exclusion (by omega) P Q hQ_card hP_sub hP_disj hP_max S hS_QP (hB_deg S hSB)
            intro C hCS
            have hCP : C ∈ P := (Finset.mem_filter.mp hCS).1
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hCS).2 with ⟨e, heS, heC⟩
            have he_rem : e ∈ remH := by
              by_contra heNotRem
              exact hnot_hit ⟨e, Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨C, hCP, heC⟩, heNotRem⟩), heS⟩
            rcases Finset.mem_biUnion.mp he_rem with ⟨a, ha, hea⟩
            rcases Finset.mem_biUnion.mp ha with ⟨C', hC'P, haC'⟩
            have hCC' : C' = C := by
              by_contra hne
              exact Finset.disjoint_left.mp (hP_disj hC'P hCP hne)
                (((hbun C' hC'P).2.2.2.2.1 a haC').2.1 hea) heC
            rcases hCC' with rfl
            obtain ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq⟩ :=
              (hbun C' hC'P).2.2.2.2.2.2.2.2.1 e (Finset.mem_biUnion.mpr ⟨a, haC', hea⟩)
            exact ⟨x_C, hxC, D_C, hDC_sub, hDC_ge3, hpriv_eq, u, huD, he_eq ▸ heS⟩
      exact ⟨F_H, Finset.union_subset (Finset.sdiff_subset.trans hTbase_sub) haddH_sub, hFH_hit, hFH_card⟩
    · -- **STRATEGY C:** `M₂ < P.card`, run 1-Dummy-Edge Caro–Wei on `V := P.biUnion Vb`!
      let V : Finset (Action n) := P.biUnion Vb
      have hVb_disj : (P : Set (Finset (Fin n))).Pairwise fun C₁ C₂ ↦ Disjoint (Vb C₁) (Vb C₂) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact hne (((hbun C₁ hC₁).1 a ha1).1.symm.trans ((hbun C₂ hC₂).1 a ha2).1)
      have hV_card : V.card = ∑ C ∈ P, (Vb C).card := Finset.card_biUnion hVb_disj
      have hV_rem_disj : (V : Set (Action n)).Pairwise fun a b ↦ Disjoint a.rem b.rem := by
        intro a ha b hb hab
        rcases Finset.mem_biUnion.mp ha with ⟨C₁, hC₁, ha1⟩
        rcases Finset.mem_biUnion.mp hb with ⟨C₂, hC₂, hb2⟩
        by_cases hCeq : C₁ = C₂
        · subst hCeq; exact (hbun C₁ hC₁).2.1 ha1 hb2 hab
        · exact (hP_disj hC₁ hC₂ hCeq).mono ((hbun C₁ hC₁).1 a ha1).2.1
            ((hbun C₂ hC₂).1 b hb2).2.1
      -- Edge set of J = bridge edges (≤ |B|) + internal dummy edges (Dum := ∑_{C ∈ P} isSome(dumB C))!
      let remAll : Finset (Finset (Fin n)) := V.biUnion Action.rem
      let hasPair (S : Finset (Fin n)) : Prop :=
        ∃ p : Action n × Action n, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧
          (∃ e₁ ∈ p.1.rem, e₁ ∈ S.powersetCard r) ∧
          (∃ e₂ ∈ p.2.rem, e₂ ∈ S.powersetCard r)
      let edgeOf (S : Finset (Fin n)) : Option (Action n × Action n) :=
        if h : hasPair S then some (Classical.choose h) else none
      let adj (a b : Action n) : Prop :=
        a ≠ b ∧ (
          (∃ S ∈ B, edgeOf S = some (a, b) ∨ edgeOf S = some (b, a)) ∨
          (∃ C ∈ P, dumB C = some (a, b) ∨ dumB C = some (b, a)))
      have hadj_sym : ∀ a b, adj a b → adj b a := by
        rintro a b ⟨hne, (⟨S, hSB, h1 | h2⟩ | ⟨C, hCP, h1 | h2⟩)⟩
        · exact ⟨hne.symm, Or.inl ⟨S, hSB, Or.inr h1⟩⟩
        · exact ⟨hne.symm, Or.inl ⟨S, hSB, Or.inl h2⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨C, hCP, Or.inr h1⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨C, hCP, Or.inl h2⟩⟩
      have hadj_irr : ∀ a, ¬ adj a a := fun a h ↦ h.1 rfl
      let Dum : ℕ := ∑ C ∈ P, (if (dumB C).isSome then 1 else 0)
      -- Degree sum bound: ∑ a ∈ V, deg_J(a) ≤ 2 * (B.card + Dum)
      have hdeg_le : ∑ a ∈ V, (V.filter (adj a)).card ≤ 2 * (B.card + Dum) := by
        let dirB : Finset (Action n × Action n) :=
          B.biUnion fun S ↦ match edgeOf S with
            | none => ∅
            | some p => {p, (p.2, p.1)}
        let dirD : Finset (Action n × Action n) :=
          P.biUnion fun C ↦ match dumB C with
            | none => ∅
            | some p => {p, (p.2, p.1)}
        have hdirB_card : dirB.card ≤ 2 * B.card := by
          calc dirB.card
              ≤ ∑ S ∈ B, (match edgeOf S with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _S ∈ B, 2 := by
                refine Finset.sum_le_sum fun S _ ↦ ?_
                cases edgeOf S with
                | none => simp
                | some p => exact Finset.card_le_two
            _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hdirD_card : dirD.card ≤ 2 * Dum := by
          calc dirD.card
              ≤ ∑ C ∈ P, (match dumB C with | none => (∅ : Finset (Action n × Action n)) | some p => {p, (p.2, p.1)}).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ C ∈ P, 2 * (if (dumB C).isSome then 1 else 0) := by
                refine Finset.sum_le_sum fun C _ ↦ ?_
                cases dumB C with
                | none => simp
                | some p => simp; exact Finset.card_le_two
            _ = 2 * Dum := by rw [← Finset.mul_sum]
        let allAdj : Finset (Action n × Action n) :=
          V.biUnion fun a ↦ (V.filter (adj a)).image (Prod.mk a)
        have hall_card : allAdj.card = ∑ a ∈ V, (V.filter (adj a)).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ (Prod.mk_right_injective a)
          · intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
            exact hne (congrArg Prod.fst heq).symm
        have hall_sub : allAdj ⊆ dirB ∪ dirD := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨a, _, hp'⟩
          rcases Finset.mem_image.mp hp' with ⟨b, hb, rfl⟩
          rcases (Finset.mem_filter.mp hb).2 with ⟨_, (⟨S, hSB, h1 | h2⟩ | ⟨C, hCP, h1 | h2⟩)⟩
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hSB, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCP, by rw [h1]; exact Finset.mem_insert_self _ _⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCP, by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
        calc ∑ a ∈ V, (V.filter (adj a)).card = allAdj.card := hall_card.symm
          _ ≤ (dirB ∪ dirD).card := Finset.card_le_card hall_sub
          _ ≤ dirB.card + dirD.card := Finset.card_union_le _ _
          _ ≤ 2 * (B.card + Dum) := by omega
      -- Exact counting conservation & pure-ℕ quadratic inequality!
      let D_priv : ℕ := ∑ C ∈ P, (privOf r P Q C).card
      let D_f : ℕ := ∑ C ∈ P, dB C
      have hprivAll_card : privAll.card = D_priv := Finset.card_biUnion (privOf_pairwise_disjoint P Q)
      have hprivAll_sub : privAll ⊆ Q \ P := by
        intro S hS
        rcases Finset.mem_biUnion.mp hS with ⟨C, _, hSC⟩
        exact (Finset.mem_filter.mp hSC).1
      have hQ_split : P.card + D_priv + B.card = Q.card := by
        have hB_card : B.card = (Q \ P).card - privAll.card := Finset.card_sdiff_of_subset hprivAll_sub
        have hQP_card : (Q \ P).card = Q.card - P.card := Finset.card_sdiff_of_subset hP_sub
        have h1 : privAll.card ≤ (Q \ P).card := Finset.card_le_card hprivAll_sub
        have h2 : P.card ≤ Q.card := Finset.card_le_card hP_sub
        omega
      have hQ_le_nt : Q.card ≤ n * P.card := graham_sloane_card_le Q P hQ_card hP_max
      have hDf_le_Dpriv : D_f ≤ D_priv := Finset.sum_le_sum fun C hC ↦ (hbun C hC).2.2.2.2.2.2.2.2.2.1
      have hCons : 2 * V.card + D_f = (2 * r + 1) * P.card + Dum := by
        rw [hV_card]
        have h1 : ∑ C ∈ P, (2 * (Vb C).card + dB C) =
            ∑ C ∈ P, (2 * r + 1 + (if (dumB C).isSome then 1 else 0)) :=
          Finset.sum_congr rfl fun C hC ↦ (hbun C hC).2.2.2.2.2.2.2.2.2.2.1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_const, smul_eq_mul, mul_comm (P.card)] at h1
        exact h1
      have hV_M2_ge : r * P.card ≤ V.card + M₂ := by
        rw [hV_card]
        calc r * P.card = ∑ _C ∈ P, r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ P, ((Vb C).card + (Hb C).card) :=
              Finset.sum_le_sum fun C hC ↦ (hbun C hC).2.2.2.2.2.2.2.2.2.2.2
          _ = (∑ C ∈ P, (Vb C).card) + M₂ := Finset.sum_add_distrib
      have hV_ge_rm1 : (r - 1) * P.card ≤ V.card := by
        have hmul : (r - 1) * P.card + P.card = r * P.card := by
          have : r - 1 + 1 = r := by omega
          calc (r - 1) * P.card + P.card = (r - 1 + 1) * P.card := by ring
            _ = r * P.card := by rw [this]
        omega
      -- Pure-ℕ Caro–Wei on (V, adj)!
      obtain ⟨I, hI_sub, hI_ind, hI_cw⟩ := caro_wei_nat adj hadj_sym hadj_irr V.card V (le_refl _)
      have hV_pos : 0 < V.card := by
        have hrm1 : 3 ≤ r - 1 := by omega
        have : 3 * 1 ≤ (r - 1) * P.card := Nat.mul_le_mul hrm1 ht_pos
        omega
      -- Core 3-line algebraic inequality: P.card * (V.card + 2 * (B.card + Dum)) ≤ V.card ^ 2!
      have hQuad : P.card * (V.card + 2 * (B.card + Dum)) ≤ V.card ^ 2 := by
        have hB_bound_z : (B.card : ℤ) + (Dum : ℤ) ≤
            (n : ℤ) * (P.card : ℤ) - (P.card : ℤ) + 2 * (V.card : ℤ) - (2 * (r : ℤ) + 1) * (P.card : ℤ) := by
          have h1 : (P.card : ℤ) + (D_priv : ℤ) + (B.card : ℤ) ≤ (n : ℤ) * (P.card : ℤ) := by
            exact_mod_cast (hQ_split.symm ▸ hQ_le_nt : P.card + D_priv + B.card ≤ n * P.card)
          have h2 : (D_f : ℤ) ≤ (D_priv : ℤ) := by exact_mod_cast hDf_le_Dpriv
          have h3 : 2 * (V.card : ℤ) + (D_f : ℤ) = (2 * (r : ℤ) + 1) * (P.card : ℤ) + (Dum : ℤ) := by
            exact_mod_cast hCons
          linarith
        have hV_z : ((r : ℤ) - 1) * (P.card : ℤ) ≤ (V.card : ℤ) := by
          have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          have h2 : ((r - 1 : ℕ) : ℤ) * (P.card : ℤ) ≤ (V.card : ℤ) := by exact_mod_cast hV_ge_rm1
          rwa [h1] at h2
        have hn_z : 2 * (n : ℤ) + 3 * (r : ℤ) ≤ (r : ℤ) ^ 2 + 10 := by exact_mod_cast hn
        have hr_z : (4 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hgoal_z : (P.card : ℤ) * ((V.card : ℤ) + 2 * ((B.card : ℤ) + (Dum : ℤ))) ≤ (V.card : ℤ) ^ 2 := by
          have hshift : 0 ≤ ((V.card : ℤ) - ((r : ℤ) - 1) * (P.card : ℤ)) *
              ((V.card : ℤ) + ((r : ℤ) - 6) * (P.card : ℤ)) := by
            have ha : 0 ≤ (V.card : ℤ) - ((r : ℤ) - 1) * (P.card : ℤ) := by linarith
            have hb : 0 ≤ (V.card : ℤ) + ((r : ℤ) - 6) * (P.card : ℤ) := by nlinarith
            exact mul_nonneg ha hb
          nlinarith [sq_nonneg (P.card : ℤ)]
        exact_mod_cast hgoal_z
      have hI_ge_t : P.card ≤ I.card := by
        have h1 : P.card * (V.card + ∑ a ∈ V, (V.filter (adj a)).card) ≤
            P.card * (V.card + 2 * (B.card + Dum)) :=
          Nat.mul_le_mul_left P.card (by omega)
        have h2 : P.card * (V.card + ∑ a ∈ V, (V.filter (adj a)).card) ≤
            I.card * (V.card + ∑ a ∈ V, (V.filter (adj a)).card) :=
          (h1.trans hQuad).trans hI_cw
        exact Nat.le_of_mul_le_mul_right h2 (by omega)
      -- Construct hitting set F := (T_base \ I.biUnion rem) ∪ I.biUnion add
      let remI := I.biUnion Action.rem
      let addI := I.biUnion Action.add
      let F := (T_base \ remI) ∪ addI
      have hremI_sub : remI ⊆ T_base := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨a, haI, hea⟩
        rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C, hCP, haC⟩
        exact Finset.mem_biUnion.mpr ⟨C, hCP, ((hbun C hCP).1 a haC).2.1 hea⟩
      have haddI_sub : addI ⊆ H := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨a, haI, hea⟩
        rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C, hCP, haC⟩
        exact ((hbun C hCP).1 a haC).2.2.1 hea
      have hremI_card : remI.card = ∑ a ∈ I, a.rem.card :=
        Finset.card_biUnion (hV_rem_disj.mono (Finset.coe_subset.mpr hI_sub))
      have haddI_card : addI.card ≤ ∑ a ∈ I, a.add.card := Finset.card_biUnion_le
      have hsum_rem : ∑ a ∈ I, a.rem.card = (∑ a ∈ I, a.add.card) + I.card := by
        have hterm : ∀ a ∈ I, a.rem.card = a.add.card + 1 := fun a ha ↦ by
          rcases Finset.mem_biUnion.mp (hI_sub ha) with ⟨C, hCP, haC⟩
          exact ((hbun C hCP).1 a haC).2.2.2
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hF_card : F.card ≤ r * P.card := by
        have h1 : F.card ≤ (T_base \ remI).card + addI.card := Finset.card_union_le _ _
        have h2 : (T_base \ remI).card = T_base.card - remI.card := Finset.card_sdiff_of_subset hremI_sub
        have h3 : remI.card ≤ T_base.card := Finset.card_le_card hremI_sub
        have hmul : (r + 1) * P.card = r * P.card + P.card := by ring
        omega
      -- Helper: any action a ∈ V \ I leaves all its faces e ∈ a.rem inside F!
      have hit_from_not_I : ∀ {a : Action n} {e : Finset (Fin n)} {S : Finset (Fin n)},
          a ∈ V → a ∉ I → e ∈ a.rem → e ∈ S.powersetCard r →
          ∃ f ∈ F, f ∈ S.powersetCard r := by
        intro a e S haV haNotI hea heS
        rcases Finset.mem_biUnion.mp haV with ⟨C, hCP, haC⟩
        refine ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨C, hCP, ((hbun C hCP).1 a haC).2.1 hea⟩, ?_⟩), heS⟩
        intro hrem
        rcases Finset.mem_biUnion.mp hrem with ⟨b, hbI, heb⟩
        exact Finset.disjoint_left.mp (hV_rem_disj haV (hI_sub hbI) (fun h ↦ haNotI (h ▸ hbI))) hea heb
      have hF_hit : HitsCliques r F Q := by
        intro S hSQ
        by_cases hSP : S ∈ P
        · -- Case 1: S ∈ P -> either kept face e₀ (dumB S = none) or dummy edge (a₁, a₂) not both in I!
          have hdum := (hbun S hSP).2.2.1
          cases hd_eq : dumB S with
          | none =>
            rw [hd_eq] at hdum
            obtain ⟨e₀, he₀S, he₀_not⟩ := hdum
            refine ⟨e₀, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨S, hSP, he₀S⟩, ?_⟩), he₀S⟩
            intro hrem
            rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
            rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C, hCP, haC⟩
            by_cases hCS : C = S
            · subst hCS; exact he₀_not a haC hea
            · exact Finset.disjoint_left.mp (hP_disj hSP hCP (Ne.symm hCS)) he₀S
                (((hbun C hCP).1 a haC).2.1 hea)
          | some p =>
            rw [hd_eq] at hdum
            rcases hdum with ⟨hp1S, hp2S, hpne⟩
            have hadj_p : adj p.1 p.2 := ⟨hpne, Or.inr ⟨S, hSP, Or.inl hd_eq⟩⟩
            have hnotboth : p.1 ∉ I ∨ p.2 ∉ I := by
              by_contra hboth; push Not at hboth
              exact hI_ind p.1 hboth.1 p.2 hboth.2 hadj_p
            rcases hnotboth with h1 | h2
            · have hrem_ne : p.1.rem.Nonempty :=
                Finset.card_pos.mp (by rw [((hbun S hSP).1 p.1 hp1S).2.2.2]; omega)
              obtain ⟨e, he⟩ := hrem_ne
              exact hit_from_not_I (Finset.mem_biUnion.mpr ⟨S, hSP, hp1S⟩) h1 he
                (((hbun S hSP).1 p.1 hp1S).2.1 he)
            · have hrem_ne : p.2.rem.Nonempty :=
                Finset.card_pos.mp (by rw [((hbun S hSP).1 p.2 hp2S).2.2.2]; omega)
              obtain ⟨e, he⟩ := hrem_ne
              exact hit_from_not_I (Finset.mem_biUnion.mpr ⟨S, hSP, hp2S⟩) h2 he
                (((hbun S hSP).1 p.2 hp2S).2.1 he)
        · have hS_QP : S ∈ Q \ P := Finset.mem_sdiff.mpr ⟨hSQ, hSP⟩
          by_cases hS_priv : S ∈ privAll
          · -- Case 2: S ∈ privOf C
            rcases Finset.mem_biUnion.mp hS_priv with ⟨C, hCP, hSC⟩
            let I_C := I ∩ Vb C
            obtain ⟨e, he_loc, heS⟩ := (hbun C hCP).2.2.2.1 S hSC I_C Finset.inter_subset_right
            refine ⟨e, ?_, heS⟩
            rcases Finset.mem_union.mp he_loc with he_keep | he_add
            · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨C, hCP, (Finset.mem_sdiff.mp he_keep).1⟩, ?_⟩)
              intro hrem
              rcases Finset.mem_biUnion.mp hrem with ⟨a, haI, hea⟩
              rcases Finset.mem_biUnion.mp (hI_sub haI) with ⟨C', hC'P, haC'⟩
              by_cases hCC' : C' = C
              · subst hCC'
                exact (Finset.mem_sdiff.mp he_keep).2
                  (Finset.mem_biUnion.mpr ⟨a, Finset.mem_inter.mpr ⟨haI, haC'⟩, hea⟩)
              · exact Finset.disjoint_left.mp (hP_disj hCP hC'P (Ne.symm hCC'))
                  (Finset.mem_sdiff.mp he_keep).1 (((hbun C' hC'P).1 a haC').2.1 hea)
            · rcases Finset.mem_biUnion.mp he_add with ⟨a, haIC, hea⟩
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_inter.mp haIC).1, hea⟩)
          · -- Case 3: S ∈ B (bridge) -> hits ≥ 2 distinct cliques C₁ ≠ C₂ of P!
            have hSB : S ∈ B := Finset.mem_sdiff.mpr ⟨hS_QP, hS_priv⟩
            have hdegS : 1 < (P.filter fun C ↦ ¬ Disjoint (S.powersetCard r) (C.powersetCard r)).card := by
              have := hB_deg S hSB; omega
            obtain ⟨C₁, hC₁n, C₂, hC₂n, hne12⟩ := Finset.one_lt_card.mp hdegS
            have hC₁P : C₁ ∈ P := (Finset.mem_filter.mp hC₁n).1
            have hC₂P : C₂ ∈ P := (Finset.mem_filter.mp hC₂n).1
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC₁n).2 with ⟨e₁, he1S, he1C⟩
            rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hC₂n).2 with ⟨e₂, he2S, he2C⟩
            by_cases h1rem : e₁ ∈ remAll
            · by_cases h2rem : e₂ ∈ remAll
              · rcases Finset.mem_biUnion.mp h1rem with ⟨a₁, ha₁V, he1a⟩
                rcases Finset.mem_biUnion.mp h2rem with ⟨a₂, ha₂V, he2a⟩
                have ha12_ne : a₁ ≠ a₂ := by
                  rintro rfl
                  rcases Finset.mem_biUnion.mp ha₁V with ⟨C', hC'P, haC'⟩
                  have h1in := ((hbun C' hC'P).1 a₁ haC').2.1 he1a
                  have h2in := ((hbun C' hC'P).1 a₁ haC').2.1 he2a
                  have hC'1 : C' = C₁ := by
                    by_contra hne; exact Finset.disjoint_left.mp (hP_disj hC'P hC₁P hne) h1in he1C
                  have hC'2 : C' = C₂ := by
                    by_contra hne; exact Finset.disjoint_left.mp (hP_disj hC'P hC₂P hne) h2in he2C
                  exact hne12 (hC'1.symm.trans hC'2)
                have hhp : hasPair S := ⟨(a₁, a₂), ha₁V, ha₂V, ha12_ne, ⟨e₁, he1a, he1S⟩, ⟨e₂, he2a, he2S⟩⟩
                let p := Classical.choose hhp
                have hp_spec := Classical.choose_spec hhp
                have hedge : edgeOf S = some p := by simp [edgeOf, hhp, p]
                have hadj_p : adj p.1 p.2 := ⟨hp_spec.2.2.1, Or.inl ⟨S, hSB, Or.inl hedge⟩⟩
                have hnotboth : p.1 ∉ I ∨ p.2 ∉ I := by
                  by_contra hboth; push Not at hboth
                  exact hI_ind p.1 hboth.1 p.2 hboth.2 hadj_p
                rcases hnotboth with h1 | h2
                · rcases hp_spec.2.2.2.1 with ⟨f₁, hf1a, hf1S⟩
                  exact hit_from_not_I hp_spec.1 h1 hf1a hf1S
                · rcases hp_spec.2.2.2.2 with ⟨f₂, hf2a, hf2S⟩
                  exact hit_from_not_I hp_spec.2.1 h2 hf2a hf2S
              · refine ⟨e₂, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_biUnion.mpr ⟨C₂, hC₂P, he2C⟩,
                    fun h ↦ h2rem (Finset.biUnion_subset_biUnion_of_subset_left _ hI_sub h)⟩), he2S⟩
            · refine ⟨e₁, Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨C₁, hC₁P, he1C⟩,
                  fun h ↦ h1rem (Finset.biUnion_subset_biUnion_of_subset_left _ hI_sub h)⟩), he1S⟩
      exact ⟨F, Finset.union_subset (Finset.sdiff_subset.trans hTbase_sub) haddI_sub, hF_hit, hF_card⟩

/-- Existence of a maximum face-disjoint packing `P ⊆ cliquesOf n r H`. -/
theorem exists_max_packing (n r : ℕ) (H : Finset (Finset (Fin n))) :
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

/-- **Theorem E1 (Universal `d₀ = 3` + `1`-Dummy-Edge Quadratic Cone):**
Erdős Problem #719 holds for every `r ≥ 4` and `2 * n + 3 * r ≤ r ^ 2 + 10`
(equivalently `2 * n ≤ r ^ 2 - 3 * r + 10`). -/
theorem erdos_719_universal_d0_three_cone :
    ∀ r : ℕ, 4 ≤ r → ∀ n : ℕ, 2 * n + 3 * r ≤ r ^ 2 + 10 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  obtain ⟨P, hP_sub, hP_disj, hP_max⟩ := exists_max_packing n r H
  obtain ⟨F, hF_sub, hF_hit, hF_card⟩ :=
    exists_three_r_ge8_hit_of_quad_cond hr hn H P hP_sub hP_disj hP_max
  exact exists_decomp_of_primal_packing_and_hit H hH P hP_sub hP_disj F hF_sub hF_hit hF_card

/-- Subtraction-form corollary of Theorem E1 (`2 * n ≤ r ^ 2 - 3 * r + 10`, all `r ≥ 4`). -/
theorem erdos_719_universal_d0_three_cone_sub :
    ∀ r : ℕ, 4 ≤ r → ∀ n : ℕ, 2 * n ≤ r ^ 2 - 3 * r + 10 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  have hsq : 3 * r ≤ r ^ 2 := by nlinarith
  exact erdos_719_universal_d0_three_cone r hr n (by omega) H hH

/-- **Exact Proof of `Erdos719.erdos_719_three_r_ge_eight_stmt` (`∀ r ≥ 8, ∀ n ≤ 3 * r`):**
Follows in one line of `nlinarith` from Theorem E1 (`2 * (3 * r) + 3 * r = 9 * r ≤ r ^ 2 + 10`
for every `r ≥ 8`). -/
theorem erdos_719_three_r_ge_eight :
    ∀ r : ℕ, 8 ≤ r → ∀ n : ℕ, n ≤ 3 * r →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r hr n hn H hH
  exact erdos_719_universal_d0_three_cone r (by omega) n (by nlinarith) H hH

/-- Theorem E1 strictly subsumes the entire Caro–Wei quadratic cone (`Erdos719ThreeRDef.lean`:
`8 * n ≤ r ^ 2 + 6 * r + 8` for even `r ≥ 6`, `8 * n ≤ r ^ 2 + 4 * r + 19` for odd `r ≥ 7`). -/
theorem erdos_719_caro_wei_quadratic_via_e1 :
    (∀ r : ℕ, 6 ≤ r → Even r → ∀ n : ℕ, 8 * n ≤ r ^ 2 + 6 * r + 8 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)) ∧
    (∀ r : ℕ, 7 ≤ r → Odd r → ∀ n : ℕ, 8 * n ≤ r ^ 2 + 4 * r + 19 →
      ∀ H : Finset (Finset (Fin n)), H.IsUniform r →
        ∃ D : Finset (Finset (Fin n)),
          H.IsCompleteHypergraphDecomposition r D ∧
            D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)) := by
  refine ⟨?_, ?_⟩
  · intro r hr _ n hn H hH
    exact erdos_719_universal_d0_three_cone r (by omega) n (by nlinarith) H hH
  · intro r hr _ n hn H hH
    exact erdos_719_universal_d0_three_cone r (by omega) n (by nlinarith) H hH

end Erdos719.ThreeRGe8
