module

public import Erdos719.Definitions

/-!
# Erdős Problem #719 — Complete Graph Case (`r = 2`, All `n : ℕ`)

Pure-kernel Lean 4 proof (`v4.37.0`, strictly standard Lean foundations, zero warnings under
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`) of the
Erdős–Goodman–Pósa (1966) theorem for `Erdos719.erdos_719_two_stmt` (a classical result, first
formalised in Lean by Ying Chen, https://github.com/yingchen066/lhd-extremal-graphs-lean; this
is an independent formalisation):
every `2`-uniform hypergraph (finite simple graph) `H` on `n` vertices decomposes into at most
`⌊n² / 4⌋ ≤ Hypergraph.cliqueExtremalNumber n 2 3` edge-disjoint edges (`K_2`) and triangles (`K_3`).

## Proof Overview
1. **Turán Bipartite Lower Bound (`sq_div_four_le_cliqueExtremalNumber_two`):**
   Exhibiting the complete bipartite graph `K_{⌊n/2⌋, ⌈n/2⌉}` on `Fin n` certifies
   `n ^ 2 / 4 ≤ Hypergraph.cliqueExtremalNumber n 2 3`.
2. **Erdős–Goodman–Pósa 1-Vertex + Maximum-Matching Induction (`exists_decomp_card_le_sq_div_four`):**
   - If some `v ∈ S` has `deg(v) ≤ ⌊n / 2⌋`, remove `v`, decompose `H[S \ {v}]` by induction into
     `≤ (n - 1)² / 4` pieces, and add the `deg(v)` single edges (`(n - 1)² / 4 + ⌊n / 2⌋ = ⌊n² / 4⌋`).
   - Otherwise every vertex has `deg(u) ≥ ⌊n / 2⌋ + 1`. For any `v ∈ S` and a maximum vertex-disjoint
     matching `M` inside `N_H(v)` of size `k = |M|`, a 3-edge augmenting-path contradiction forces
     `|N_H(v)| - k ≤ ⌊n / 2⌋`. Lifting `M` to `k` triangles `{v, a, b}` and keeping the `|N_H(v)| - 2k`
     unmatched edges `{v, w}` reduces to `H[S \ {v}] \ M`, yielding at most `(n - 1)² / 4 + ⌊n / 2⌋ = ⌊n² / 4⌋` pieces.
3. **Exports:** `erdos_719_two : Erdos719.erdos_719_two_stmt`, plus explicit `erdos_719_r2_n5` and `erdos_719_r2_n6`.
-/

@[expose] public section

namespace Erdos719.GraphCaseR2

open Finset

/-! ### Part 1: Complete Bipartite Lower Bound `n ^ 2 / 4 ≤ cliqueExtremalNumber n 2 3` -/

private theorem mul_sub_half_eq_sq_div_four (n : ℕ) :
    (n / 2) * (n - n / 2) = n ^ 2 / 4 := by
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with h | h
  · set m := n / 2
    have hsub : n - m = m := by omega
    rw [hsub, h]
    have hsq : (2 * m) ^ 2 = 4 * (m * m) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by omega)]
  · set m := n / 2
    have hsub : n - m = m + 1 := by omega
    rw [hsub, h]
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [hsq]
    omega

private theorem sq_div_four_add_step (m : ℕ) :
    m ^ 2 / 4 + (m + 1) / 2 = (m + 1) ^ 2 / 4 := by
  have hpar : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
  rcases hpar with h | h
  · set q := m / 2
    have h1 : m ^ 2 = 4 * (q * q) := by rw [h]; ring
    have h2 : (m + 1) ^ 2 = 4 * (q * q + q) + 1 := by rw [h]; ring
    have h3 : (m + 1) / 2 = q := by omega
    rw [h1, h2, h3]; omega
  · set q := m / 2
    have h1 : m ^ 2 = 4 * (q * q + q) + 1 := by rw [h]; ring
    have h2 : (m + 1) ^ 2 = 4 * ((q + 1) * (q + 1)) := by rw [h]; ring
    have h3 : (m + 1) / 2 = q + 1 := by omega
    rw [h1, h2, h3]
    have h4 : (q * q + q) + (q + 1) = (q + 1) * (q + 1) := by ring
    omega

open scoped Classical in
/-- The balanced complete bipartite graph `K_{⌊n/2⌋, ⌈n/2⌉}` witnesses
`n ^ 2 / 4 ≤ Hypergraph.cliqueExtremalNumber n 2 3`. -/
theorem sq_div_four_le_cliqueExtremalNumber_two (n : ℕ) :
    n ^ 2 / 4 ≤ Hypergraph.cliqueExtremalNumber n 2 3 := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n / 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n / 2 ≤ i.val)
  let G : Finset (Finset (Fin n)) := (A ×ˢ B).image (fun p ↦ {p.1, p.2})
  have hA_card : A.card = n / 2 := by
    have hinj : Set.InjOn (fun i : Fin n ↦ i.val) (A : Set (Fin n)) :=
      fun _ _ _ _ h ↦ Fin.ext h
    have himg : A.image (fun i : Fin n ↦ i.val) = Finset.range (n / 2) := by
      ext k
      simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        have hkn : k < n := lt_of_lt_of_le hk (Nat.div_le_self n 2)
        exact ⟨⟨k, hkn⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  have hB_card : B.card = n - n / 2 := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have h1 := (Finset.mem_filter.mp hiA).2
      have h2 := (Finset.mem_filter.mp hiB).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have htot : A.card + B.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hG_inj : Set.InjOn (fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n))) ↑(A ×ˢ B) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    have h2 := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have ha1 : p₁.1.val < n / 2 := (Finset.mem_filter.mp h1.1).2
    have hb1 : n / 2 ≤ p₁.2.val := (Finset.mem_filter.mp h1.2).2
    have ha2 : p₂.1.val < n / 2 := (Finset.mem_filter.mp h2.1).2
    have hb2 : n / 2 ≤ p₂.2.val := (Finset.mem_filter.mp h2.2).2
    have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
    have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hfst : p₁.1 = p₂.1 := by
      rcases hmem1 with h | h
      · exact h
      · rw [h] at ha1; omega
    have hsnd : p₁.2 = p₂.2 := by
      rcases hmem2 with h | h
      · rw [h] at hb1; omega
      · exact h
    exact Prod.ext hfst hsnd
  have hG_card : G.card = n ^ 2 / 4 := by
    dsimp only [G]
    rw [Finset.card_image_of_injOn hG_inj, Finset.card_product, hA_card, hB_card,
      mul_sub_half_eq_sq_div_four]
  have hG_unif : G.IsUniform 2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hp' := Finset.mem_product.mp hp
    have ha : p.1.val < n / 2 := (Finset.mem_filter.mp hp'.1).2
    have hb : n / 2 ≤ p.2.val := (Finset.mem_filter.mp hp'.2).2
    have hne : p.1 ≠ p.2 := fun h ↦ by rw [h] at ha; omega
    exact Finset.card_pair hne
  have hG_free : ¬ G.ContainsCompleteHypergraph 2 3 := by
    rintro ⟨S, hScard, hSsub⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hScard
    have hsplit : ∀ u v : Fin n, ({u, v} : Finset (Fin n)) ∈ G →
        (u.val < n / 2 ∧ n / 2 ≤ v.val) ∨ (n / 2 ≤ u.val ∧ v.val < n / 2) := by
      intro u v huv
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp huv
      have hp' := Finset.mem_product.mp hp
      have ha : p.1.val < n / 2 := (Finset.mem_filter.mp hp'.1).2
      have hb : n / 2 ≤ p.2.val := (Finset.mem_filter.mp hp'.2).2
      have hu : u ∈ ({p.1, p.2} : Finset (Fin n)) := hpq.symm ▸ Finset.mem_insert_self u {v}
      have hv : v ∈ ({p.1, p.2} : Finset (Fin n)) :=
        hpq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hp1 : p.1 ∈ ({u, v} : Finset (Fin n)) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
      have hp2 : p.2 ∈ ({u, v} : Finset (Fin n)) :=
        hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hp1 hp2
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rcases hp2 with h | h <;> rw [h] at hb <;> omega
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · rcases hp1 with h | h <;> rw [h] at ha <;> omega
    have he1 : ({x, y} : Finset (Fin n)) ∈ G := hSsub (Finset.mem_powersetCard.mpr
      ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
       Finset.card_pair hxy⟩)
    have he2 : ({x, z} : Finset (Fin n)) ∈ G := hSsub (Finset.mem_powersetCard.mpr
      ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
       Finset.card_pair hxz⟩)
    have he3 : ({y, z} : Finset (Fin n)) ∈ G := hSsub (Finset.mem_powersetCard.mpr
      ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
       Finset.card_pair hyz⟩)
    rcases hsplit x y he1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rcases hsplit x z he2 with ⟨_, hz⟩ | ⟨_, hz⟩ <;>
    rcases hsplit y z he3 with ⟨hy', hz'⟩ | ⟨hy', hz'⟩ <;> omega
  have hmem : G ∈ (((Finset.univ : Finset (Fin n)).powersetCard 2).powerset.filter
      (fun H ↦ ¬ H.ContainsCompleteHypergraph 2 3)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hG_free⟩
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hG_unif e he⟩
  rw [← hG_card]
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  convert Finset.le_sup (f := Finset.card) hmem

/-! ### Part 2: Erdős–Goodman–Pósa (1966) Induction on Finite Vertex Sets -/

private theorem powersetCard_two_pair {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    ({u, v} : Finset V).powersetCard 2 = {{u, v}} := by
  have hc : ({u, v} : Finset V).card = 2 := Finset.card_pair h
  rw [← hc, Finset.powersetCard_self]

private theorem powersetCard_two_triple {V : Type*} [DecidableEq V] {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) :
    ({v, a, b} : Finset V).powersetCard 2 = {{a, b}, {v, a}, {v, b}} := by
  ext e
  simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ ({v, a, b} : Finset V) := hsub (by simp)
    have hy : y ∈ ({v, a, b} : Finset V) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact (hxy rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact Or.inl (Finset.pair_comm _ _)
    · exact (hxy rfl).elim
  · rintro (rfl | rfl | rfl)
    · exact ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
        Finset.card_pair hab⟩
    · exact ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
        Finset.card_pair hva⟩
    · exact ⟨by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto,
        Finset.card_pair hvb⟩

/-- **Erdős–Goodman–Pósa (1966) Graph Decomposition Theorem:**
Every `2`-uniform hypergraph `H` supported on a finite vertex set `S` has a complete hypergraph
decomposition `D` (edge-disjoint `K_2`s and `K_3`s) with `D.card ≤ S.card ^ 2 / 4`. -/
theorem exists_decomp_card_le_sq_div_four {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (S : Finset V) (H : Finset (Finset V)),
      S.card = k → H.IsUniform 2 → (∀ e ∈ H, e ⊆ S) →
      ∃ D : Finset (Finset V),
        H.IsCompleteHypergraphDecomposition 2 D ∧ D.card ≤ k ^ 2 / 4 := by
  intro k
  induction k with
  | zero =>
    intro S H hS hH hsub
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    have hHe : H = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc : e.card = 2 := hH e he
      have hs : e ⊆ ∅ := hSe ▸ hsub e he
      have hle : e.card ≤ 0 := by simpa using Finset.card_le_card hs
      omega
    refine ⟨∅, ⟨by simp, by simp [hHe], by simp⟩, by simp⟩
  | succ m ih =>
    intro S H hS hH hsub
    classical
    let nbrs : V → Finset V := fun u ↦ S.filter (fun w ↦ {u, w} ∈ H)
    have hnbrs_ne : ∀ u w : V, w ∈ nbrs u → u ≠ w := by
      intro u w hw hEq
      have he : ({u, w} : Finset V) ∈ H := (Finset.mem_filter.mp hw).2
      rw [hEq, Finset.pair_eq_singleton] at he
      have hc := hH {w} he
      simp at hc
    -- Helper: every edge of H containing v equals {v, w} for a unique w ∈ nbrs v
    have hedge_of_mem : ∀ v : V, ∀ e ∈ H, v ∈ e → ∃ w ∈ nbrs v, e = {v, w} := by
      intro v e he hve
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp (hH e he)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨y, Finset.mem_filter.mpr ⟨hsub _ he (by simp), he⟩, rfl⟩
      · exact ⟨x, Finset.mem_filter.mpr ⟨hsub _ he (by simp), by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩
    -- Helper: any element T of a decomposition of H' has every 2-subset in H'
    have hdecomp_sub : ∀ (S' : Finset V) (H' D' : Finset (Finset V)),
        (∀ e ∈ H', e ⊆ S') → (∀ T ∈ D', T.card = 2 ∨ T.card = 3) →
        H' = D'.biUnion (fun T ↦ T.powersetCard 2) →
        ∀ T ∈ D', ∀ e ∈ T.powersetCard 2, e ∈ H' := by
      intro _ H' D' _ _ hbi T hT e he
      rw [hbi]
      exact Finset.mem_biUnion.mpr ⟨T, hT, he⟩
    -- Case split: exists low-degree vertex (deg ≤ (m+1)/2) vs all vertices have high degree (> (m+1)/2)
    by_cases hlow : ∃ v ∈ S, (nbrs v).card ≤ (m + 1) / 2
    · obtain ⟨v, hvS, hvdeg⟩ := hlow
      let S' : Finset V := S.erase v
      let H' : Finset (Finset V) := H.filter (fun e ↦ e ⊆ S')
      have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hS]; omega
      have hH'unif : H'.IsUniform 2 := fun e he ↦ hH e (Finset.mem_filter.mp he).1
      have hH'sub : ∀ e ∈ H', e ⊆ S' := fun _ he ↦ (Finset.mem_filter.mp he).2
      obtain ⟨D', ⟨hD'card_el, hD'bi, hD'disj⟩, hD'le⟩ := ih S' H' hS'card hH'unif hH'sub
      let Ev : Finset (Finset V) := (nbrs v).image (fun w ↦ {v, w})
      let D : Finset (Finset V) := D' ∪ Ev
      have hEv_card_el : ∀ e ∈ Ev, e.card = 2 := by
        intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        exact Finset.card_pair (hnbrs_ne v w hw)
      have hEv_bi : Ev.biUnion (fun T ↦ T.powersetCard 2) = Ev := by
        ext e
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨T, hT, heT⟩
          rw [← hEv_card_el T hT, Finset.powersetCard_self, Finset.mem_singleton] at heT
          exact heT ▸ hT
        · intro he
          exact ⟨e, he, by rw [← hEv_card_el e he, Finset.powersetCard_self]; exact Finset.mem_singleton_self e⟩
      refine ⟨D, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro T hT
        rcases Finset.mem_union.mp hT with hTD | hTE
        · exact hD'card_el T hTD
        · exact Or.inl (hEv_card_el T hTE)
      · dsimp only [D]
        rw [Finset.union_biUnion, ← hD'bi, hEv_bi]
        ext e
        simp only [H', Ev, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        constructor
        · intro he
          by_cases hve : v ∈ e
          · obtain ⟨w, hw, rfl⟩ := hedge_of_mem v e he hve
            exact Or.inr ⟨w, hw, rfl⟩
          · refine Or.inl ⟨he, fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxEq ↦ hve (hxEq ▸ hx), hsub e he hx⟩⟩
        · rintro (⟨he, _⟩ | ⟨w, hw, rfl⟩)
          · exact he
          · exact (Finset.mem_filter.mp hw).2
      · intro T₁ hT₁ T₂ hT₂ hne
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hT₁) with h1 | h1 <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hT₂) with h2 | h2
        · exact hD'disj h1 h2 hne
        · rw [Finset.disjoint_left]
          intro e he1 he2
          have heH' : e ∈ H' := hdecomp_sub S' H' D' hH'sub hD'card_el hD'bi T₁ h1 e he1
          have hvnot : v ∉ e := fun hv ↦ (Finset.mem_erase.mp (hH'sub e heH' hv)).1 rfl
          rw [← hEv_card_el T₂ h2, Finset.powersetCard_self, Finset.mem_singleton] at he2
          obtain ⟨w, _, hT2eq⟩ := Finset.mem_image.mp h2
          exact hvnot (he2.symm ▸ hT2eq ▸ Finset.mem_insert_self v {w})
        · rw [Finset.disjoint_left]
          intro e he1 he2
          have heH' : e ∈ H' := hdecomp_sub S' H' D' hH'sub hD'card_el hD'bi T₂ h2 e he2
          have hvnot : v ∉ e := fun hv ↦ (Finset.mem_erase.mp (hH'sub e heH' hv)).1 rfl
          rw [← hEv_card_el T₁ h1, Finset.powersetCard_self, Finset.mem_singleton] at he1
          obtain ⟨w, _, hT1eq⟩ := Finset.mem_image.mp h1
          exact hvnot (he1.symm ▸ hT1eq ▸ Finset.mem_insert_self v {w})
        · have hpw1 : T₁.powersetCard 2 = {T₁} := by rw [← hEv_card_el T₁ h1, Finset.powersetCard_self]
          have hpw2 : T₂.powersetCard 2 = {T₂} := by rw [← hEv_card_el T₂ h2, Finset.powersetCard_self]
          rw [hpw1, hpw2, Finset.disjoint_singleton]
          exact hne
      · have hstep := sq_div_four_add_step m
        have hDle : D.card ≤ D'.card + Ev.card := Finset.card_union_le D' Ev
        have hEvle : Ev.card ≤ (nbrs v).card := Finset.card_image_le
        omega
    · -- Case 2: Every vertex u ∈ S has deg(u) ≥ (m + 1)/2 + 1!
      push Not at hlow
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS⟩ := hSne
      let N : Finset V := nbrs v
      let S' : Finset V := S.erase v
      have hN_sub_S' : N ⊆ S' := fun w hw ↦
        Finset.mem_erase.mpr ⟨(hnbrs_ne v w hw).symm, (Finset.mem_filter.mp hw).1⟩
      have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hS]; omega
      have hN_le_m : N.card ≤ m := (Finset.card_le_card hN_sub_S').trans_eq hS'card
      have hv_notN : v ∉ N := fun h ↦ hnbrs_ne v v h rfl
      -- Maximum matching M of vertex-disjoint edges of H inside N
      let IsMatch : Finset (Finset V) → Prop :=
        fun M ↦ M ⊆ H ∧ (∀ e ∈ M, e ⊆ N) ∧ (M : Set (Finset V)).Pairwise Disjoint
      let allM : Finset (Finset (Finset V)) := H.powerset.filter IsMatch
      have hempty_M : (∅ : Finset (Finset V)) ∈ allM :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
          Finset.empty_subset _, by simp, by simp⟩
      obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image allM Finset.card ⟨∅, hempty_M⟩
      obtain ⟨hM_H, hM_N, hM_disj⟩ := (Finset.mem_filter.mp hMmem).2
      let VM : Finset V := M.biUnion id
      let I : Finset V := N \ VM
      have hVM_sub_N : VM ⊆ N := Finset.biUnion_subset.mpr fun e he ↦ hM_N e he
      have hVM_card : VM.card = 2 * M.card := by
        dsimp only [VM]
        rw [Finset.card_biUnion (t := id) (fun e₁ he₁ e₂ he₂ hne ↦ hM_disj he₁ he₂ hne)]
        have h2 : ∀ e ∈ M, (id e).card = 2 := fun e he ↦ hH e (hM_H he)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      have hI_card : I.card + 2 * M.card = N.card := by
        rw [← hVM_card]
        exact Finset.card_sdiff_add_card_eq_card hVM_sub_N
      -- Key Augmenting-Path Claim: N.card - M.card ≤ (m + 1) / 2!
      have hclaim : N.card ≤ M.card + (m + 1) / 2 := by
        by_contra hgt
        have hI_ge2 : 2 ≤ I.card := by omega
        obtain ⟨I2, hI2sub, hI2card⟩ := Finset.exists_subset_card_eq hI_ge2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hI2card
        have hxI : x ∈ I := hI2sub (Finset.mem_insert_self x {y})
        have hyI : y ∈ I := hI2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hxN : x ∈ N := (Finset.mem_sdiff.mp hxI).1
        have hyN : y ∈ N := (Finset.mem_sdiff.mp hyI).1
        have hxNotVM : x ∉ VM := (Finset.mem_sdiff.mp hxI).2
        have hyNotVM : y ∉ VM := (Finset.mem_sdiff.mp hyI).2
        have hxS : x ∈ S := (Finset.mem_filter.mp hxN).1
        have hyS : y ∈ S := (Finset.mem_filter.mp hyN).1
        -- Every neighbor in N of an unmatched vertex u ∈ I must lie in VM!
        have hnbr_in_VM : ∀ u ∈ I, nbrs u ∩ N ⊆ VM := by
          intro u hu w hw
          rcases Finset.mem_inter.mp hw with ⟨hwu, hwN⟩
          by_contra hwNotVM
          have huN : u ∈ N := (Finset.mem_sdiff.mp hu).1
          have huNotVM : u ∉ VM := (Finset.mem_sdiff.mp hu).2
          have huwH : ({u, w} : Finset V) ∈ H := (Finset.mem_filter.mp hwu).2
          have huw_disj : ∀ e ∈ M, Disjoint ({u, w} : Finset V) e := by
            intro e he
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hz1 with rfl | rfl
            · exact huNotVM (Finset.mem_biUnion.mpr ⟨e, he, hz2⟩)
            · exact hwNotVM (Finset.mem_biUnion.mpr ⟨e, he, hz2⟩)
          have huw_notM : ({u, w} : Finset V) ∉ M := by
            intro hmem
            have hne := hnbrs_ne u w hwu
            exact Finset.disjoint_left.mp (huw_disj _ hmem) (Finset.mem_insert_self u {w})
              (Finset.mem_insert_self u {w})
          let M' : Finset (Finset V) := insert {u, w} M
          have hM'_in : M' ∈ allM := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
            · exact Finset.insert_subset huwH hM_H
            · exact Finset.insert_subset huwH hM_H
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | heM
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              · exact hM_N e heM
            · intro e₁ he₁ e₂ he₂ hne
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | h1 <;>
              rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | h2
              · exact (hne rfl).elim
              · exact huw_disj e₂ h2
              · exact (huw_disj e₁ h1).symm
              · exact hM_disj h1 h2 hne
          have hle := hMmax M' hM'_in
          rw [Finset.card_insert_of_notMem huw_notM] at hle
          omega
        -- Augmenting 3-path check on each e ∈ M: (nbrs x ∩ e).card + (nbrs y ∩ e).card ≤ 2!
        have hper_e : ∀ e ∈ M, (nbrs x ∩ e).card + (nbrs y ∩ e).card ≤ 2 := by
          intro e he
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hH e (hM_H he))
          have haN : a ∈ N := hM_N {a, b} he (by simp)
          have hbN : b ∈ N := hM_N {a, b} he (by simp)
          have hno_cross : ∀ p q : V, p ∈ ({a, b} : Finset V) → q ∈ ({a, b} : Finset V) → p ≠ q →
              ¬ (p ∈ nbrs x ∧ q ∈ nbrs y) := by
            rintro p q hp hq hpq ⟨hpx, hqy⟩
            have hpN : p ∈ N := hM_N {a, b} he hp
            have hqN : q ∈ N := hM_N {a, b} he hq
            have hxpH : ({x, p} : Finset V) ∈ H := (Finset.mem_filter.mp hpx).2
            have hyqH : ({y, q} : Finset V) ∈ H := (Finset.mem_filter.mp hqy).2
            have hx_ne_p : x ≠ p := hnbrs_ne x p hpx
            have hy_ne_q : y ≠ q := hnbrs_ne y q hqy
            have hx_ne_q : x ≠ q := fun h ↦ hxNotVM (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he, hq⟩)
            have hy_ne_p : y ≠ p := fun h ↦ hyNotVM (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he, hp⟩)
            have hdisj_xy : Disjoint ({x, p} : Finset V) {y, q} := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
              · exact hxy h
              · exact hx_ne_q h
              · exact hy_ne_p h.symm
              · exact hpq h
            have hdisj_rem : ∀ f ∈ M.erase {a, b},
                Disjoint ({x, p} : Finset V) f ∧ Disjoint ({y, q} : Finset V) f := by
              intro f hf
              obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
              have hef := hM_disj he hfM (Ne.symm hfne)
              constructor <;> rw [Finset.disjoint_left] <;> intro z hz1 hz2
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
                rcases hz1 with rfl | rfl
                · exact hxNotVM (Finset.mem_biUnion.mpr ⟨f, hfM, hz2⟩)
                · exact Finset.disjoint_left.mp hef hp hz2
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
                rcases hz1 with rfl | rfl
                · exact hyNotVM (Finset.mem_biUnion.mpr ⟨f, hfM, hz2⟩)
                · exact Finset.disjoint_left.mp hef hq hz2
            let M' : Finset (Finset V) := insert {x, p} (insert {y, q} (M.erase {a, b}))
            have hxp_not : ({x, p} : Finset V) ∉ insert {y, q} (M.erase {a, b}) := by
              intro hm
              rcases Finset.mem_insert.mp hm with heq | hf
              · exact Finset.disjoint_left.mp hdisj_xy (Finset.mem_insert_self x {p})
                  (heq ▸ Finset.mem_insert_self x {p})
              · exact Finset.disjoint_left.mp (hdisj_rem _ hf).1 (Finset.mem_insert_self x {p})
                  (Finset.mem_insert_self x {p})
            have hyq_not : ({y, q} : Finset V) ∉ M.erase {a, b} := by
              intro hf
              exact Finset.disjoint_left.mp (hdisj_rem _ hf).2 (Finset.mem_insert_self y {q})
                (Finset.mem_insert_self y {q})
            have hM'_in : M' ∈ allM := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
              · exact Finset.insert_subset hxpH (Finset.insert_subset hyqH
                  ((Finset.erase_subset _ _).trans hM_H))
              · exact Finset.insert_subset hxpH (Finset.insert_subset hyqH
                  ((Finset.erase_subset _ _).trans hM_H))
              · intro f hf
                rcases Finset.mem_insert.mp hf with rfl | hf1
                · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                · rcases Finset.mem_insert.mp hf1 with rfl | hf2
                  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption
                  · exact hM_N f (Finset.mem_erase.mp hf2).2
              · intro f₁ hf₁ f₂ hf₂ hne
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf₁) with rfl | h1 <;>
                rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf₂) with rfl | h2
                · exact (hne rfl).elim
                · rcases Finset.mem_insert.mp h2 with rfl | h2'
                  · exact hdisj_xy
                  · exact (hdisj_rem f₂ h2').1
                · rcases Finset.mem_insert.mp h1 with rfl | h1'
                  · exact hdisj_xy.symm
                  · exact (hdisj_rem f₁ h1').1.symm
                · rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
                  rcases Finset.mem_insert.mp h2 with rfl | h2'
                  · exact (hne rfl).elim
                  · exact (hdisj_rem f₂ h2').2
                  · exact (hdisj_rem f₁ h1').2.symm
                  · exact hM_disj (Finset.mem_erase.mp h1').2 (Finset.mem_erase.mp h2').2 hne
            have hle := hMmax M' hM'_in
            rw [Finset.card_insert_of_notMem hxp_not, Finset.card_insert_of_notMem hyq_not,
              Finset.card_erase_of_mem he] at hle
            have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{a, b}, he⟩
            omega
          have h1 := hno_cross a b (by simp) (by simp) hab
          have h2 := hno_cross b a (by simp) (by simp) hab.symm
          have hcard_u : ∀ u : V, (nbrs u ∩ {a, b}).card =
              (if a ∈ nbrs u then 1 else 0) + (if b ∈ nbrs u then 1 else 0) := by
            intro u
            have hfeq : nbrs u ∩ {a, b} = ({a, b} : Finset V).filter (fun z ↦ z ∈ nbrs u) := by
              ext z; simp [and_comm]
            rw [hfeq, Finset.card_filter, Finset.sum_pair hab]
          rw [hcard_u x, hcard_u y]
          split_ifs
          all_goals first | omega | exact (h1 ⟨by assumption, by assumption⟩).elim | exact (h2 ⟨by assumption, by assumption⟩).elim
        -- Sum over e ∈ M to bound (nbrs x ∩ N).card + (nbrs y ∩ N).card ≤ 2 * M.card
        have hsum_u : ∀ u ∈ I, (nbrs u ∩ N).card = ∑ e ∈ M, (nbrs u ∩ e).card := by
          intro u hu
          have heq : nbrs u ∩ N = M.biUnion (fun e ↦ nbrs u ∩ e) := by
            ext w
            simp only [Finset.mem_inter, Finset.mem_biUnion]
            constructor
            · intro hw
              obtain ⟨e, heM, hwe⟩ := Finset.mem_biUnion.mp (hnbr_in_VM u hu (Finset.mem_inter.mpr hw))
              exact ⟨e, heM, hw.1, hwe⟩
            · rintro ⟨e, heM, hwu, hwe⟩
              exact ⟨hwu, hM_N e heM hwe⟩
          rw [heq, Finset.card_biUnion]
          intro e₁ he₁ e₂ he₂ hne
          exact (hM_disj he₁ he₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum_le : (nbrs x ∩ N).card + (nbrs y ∩ N).card ≤ 2 * M.card := by
          rw [hsum_u x hxI, hsum_u y hyI, ← Finset.sum_add_distrib]
          calc
            ∑ e ∈ M, ((nbrs x ∩ e).card + (nbrs y ∩ e).card)
                ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum hper_e
            _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        -- Lower bound (nbrs u ∩ N).card from (nbrs u).card > (m + 1) / 2
        have hdeg_lb : ∀ u ∈ S, (m + 1) / 2 + 1 + N.card ≤ (nbrs u ∩ N).card + (m + 1) := by
          intro u huS
          have hdu : (m + 1) / 2 < (nbrs u).card := hlow u huS
          have hsplit := Finset.card_sdiff_add_card_inter (nbrs u) N
          have hsub_SN : nbrs u \ N ⊆ S \ N := fun w hw ↦
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1, (Finset.mem_sdiff.mp hw).2⟩
          have hle_SN : (nbrs u \ N).card ≤ (S \ N).card := Finset.card_le_card hsub_SN
          have hSN_add : (S \ N).card + N.card = m + 1 := by
            have hNsub : N ⊆ S := Finset.filter_subset _ _
            rw [Finset.card_sdiff_add_card_eq_card hNsub, hS]
          omega
        have hlbx := hdeg_lb x hxS
        have hlby := hdeg_lb y hyS
        omega
      -- Apply IH to H'' := H[S'] \ M on S' (card m)!
      let H'' : Finset (Finset V) := H.filter (fun e ↦ e ⊆ S') \ M
      have hH''unif : H''.IsUniform 2 := fun e he ↦ hH e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
      have hH''sub : ∀ e ∈ H'', e ⊆ S' := fun _ he ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
      obtain ⟨D'', ⟨hD''card_el, hD''bi, hD''disj⟩, hD''le⟩ := ih S' H'' hS'card hH''unif hH''sub
      let TM : Finset (Finset V) := M.image (insert v)
      let EI : Finset (Finset V) := I.image (fun w ↦ {v, w})
      let D : Finset (Finset V) := (D'' ∪ TM) ∪ EI
      have hTM_card_el : ∀ T ∈ TM, T.card = 3 := by
        intro T hT
        obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hT
        have hvnot : v ∉ e := fun hv ↦ hv_notN (hM_N e heM hv)
        rw [Finset.card_insert_of_notMem hvnot, hH e (hM_H heM)]
      have hEI_card_el : ∀ T ∈ EI, T.card = 2 := by
        intro T hT
        obtain ⟨w, hwI, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.card_pair (hnbrs_ne v w (Finset.mem_sdiff.mp hwI).1)
      have hTM_pw : ∀ e ∈ M, (insert v e).powersetCard 2 =
          insert e (e.image (fun w ↦ {v, w})) := by
        intro e heM
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hH e (hM_H heM))
        have hva : v ≠ a := fun h ↦ hv_notN (h ▸ hM_N {a, b} heM (by simp))
        have hvb : v ≠ b := fun h ↦ hv_notN (h ▸ hM_N {a, b} heM (by simp))
        rw [powersetCard_two_triple hva hvb hab]
        ext f; simp
      have hTM_bi : TM.biUnion (fun T ↦ T.powersetCard 2) = M ∪ VM.image (fun w ↦ {v, w}) := by
        ext f
        simp only [TM, VM, Finset.mem_biUnion, Finset.mem_image, Finset.mem_union]
        constructor
        · rintro ⟨T, ⟨e, heM, rfl⟩, hf⟩
          rw [hTM_pw e heM] at hf
          rcases Finset.mem_insert.mp hf with rfl | hfimg
          · exact Or.inl heM
          · obtain ⟨w, hwe, rfl⟩ := Finset.mem_image.mp hfimg
            exact Or.inr ⟨w, ⟨e, heM, hwe⟩, rfl⟩
        · rintro (hfM | ⟨w, ⟨e, heM, hwe⟩, rfl⟩)
          · exact ⟨insert v f, ⟨f, hfM, rfl⟩, by rw [hTM_pw f hfM]; exact Finset.mem_insert_self _ _⟩
          · exact ⟨insert v e, ⟨e, heM, rfl⟩, by
              rw [hTM_pw e heM]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hwe, rfl⟩)⟩
      have hEI_bi : EI.biUnion (fun T ↦ T.powersetCard 2) = EI := by
        ext f
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨T, hT, hfT⟩
          rw [← hEI_card_el T hT, Finset.powersetCard_self, Finset.mem_singleton] at hfT
          exact hfT ▸ hT
        · intro hf
          exact ⟨f, hf, by rw [← hEI_card_el f hf, Finset.powersetCard_self]; exact Finset.mem_singleton_self f⟩
      refine ⟨D, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro T hT
        rcases Finset.mem_union.mp hT with h1 | hE
        · rcases Finset.mem_union.mp h1 with hD'' | hTM
          · exact hD''card_el T hD''
          · exact Or.inr (hTM_card_el T hTM)
        · exact Or.inl (hEI_card_el T hE)
      · dsimp only [D]
        rw [Finset.union_biUnion, Finset.union_biUnion, ← hD''bi, hTM_bi, hEI_bi]
        ext f
        simp only [H'', EI, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image]
        constructor
        · intro hf
          by_cases hvf : v ∈ f
          · obtain ⟨w, hwN, rfl⟩ := hedge_of_mem v f hf hvf
            by_cases hwVM : w ∈ VM
            · exact Or.inl (Or.inr (Or.inr ⟨w, hwVM, rfl⟩))
            · exact Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwN, hwVM⟩, rfl⟩
          · by_cases hfM : f ∈ M
            · exact Or.inl (Or.inr (Or.inl hfM))
            · exact Or.inl (Or.inl ⟨⟨hf, fun x hx ↦
                Finset.mem_erase.mpr ⟨fun hEq ↦ hvf (hEq ▸ hx), hsub f hf hx⟩⟩, hfM⟩)
        · rintro ((⟨⟨hf, _⟩, _⟩ | (hfM | ⟨w, hwVM, rfl⟩)) | ⟨w, hwI, rfl⟩)
          · exact hf
          · exact hM_H hfM
          · exact (Finset.mem_filter.mp (hVM_sub_N hwVM)).2
          · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwI).1).2
      · -- Pairwise disjointness across D = (D'' ∪ TM) ∪ EI
        have hTM_disj_D'' : ∀ T₁ ∈ D'', ∀ T₂ ∈ TM, Disjoint (T₁.powersetCard 2) (T₂.powersetCard 2) := by
          intro T₁ hT₁ T₂ hT₂
          obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hT₂
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          have hfH'' : f ∈ H'' := hdecomp_sub S' H'' D'' hH''sub hD''card_el hD''bi T₁ hT₁ f hf1
          have hf_notv : v ∉ f := fun hv ↦ (Finset.mem_erase.mp (hH''sub f hfH'' hv)).1 rfl
          have hf_notM : f ∉ M := (Finset.mem_sdiff.mp hfH'').2
          rw [hTM_pw e heM] at hf2
          rcases Finset.mem_insert.mp hf2 with rfl | hfimg
          · exact hf_notM heM
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hfimg
            exact hf_notv (Finset.mem_insert_self v {w})
        have hEI_disj_D'' : ∀ T₁ ∈ D'', ∀ T₂ ∈ EI, Disjoint (T₁.powersetCard 2) (T₂.powersetCard 2) := by
          intro T₁ hT₁ T₂ hT₂
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hT₂
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          have hfH'' : f ∈ H'' := hdecomp_sub S' H'' D'' hH''sub hD''card_el hD''bi T₁ hT₁ f hf1
          have hf_notv : v ∉ f := fun hv ↦ (Finset.mem_erase.mp (hH''sub f hfH'' hv)).1 rfl
          have hfeq : f = {v, w} := by
            rw [← hEI_card_el {v, w} hT₂, Finset.powersetCard_self, Finset.mem_singleton] at hf2
            exact hf2
          exact hf_notv (hfeq ▸ Finset.mem_insert_self v {w})
        have hTM_disj_EI : ∀ T₁ ∈ TM, ∀ T₂ ∈ EI, Disjoint (T₁.powersetCard 2) (T₂.powersetCard 2) := by
          intro T₁ hT₁ T₂ hT₂
          obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hT₁
          obtain ⟨w, hwI, rfl⟩ := Finset.mem_image.mp hT₂
          have hw_notVM : w ∉ VM := (Finset.mem_sdiff.mp hwI).2
          have hvw_ne : v ≠ w := hnbrs_ne v w (Finset.mem_sdiff.mp hwI).1
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          rw [powersetCard_two_pair hvw_ne, Finset.mem_singleton] at hf2
          subst hf2
          rw [hTM_pw e heM] at hf1
          rcases Finset.mem_insert.mp hf1 with heq | hfimg
          · exact hv_notN (hM_N e heM (heq ▸ Finset.mem_insert_self v {w}))
          · obtain ⟨u, hue, huq⟩ := Finset.mem_image.mp hfimg
            have hw_in : w ∈ ({v, u} : Finset V) := huq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with hEq | rfl
            · exact hvw_ne hEq.symm
            · exact hw_notVM (Finset.mem_biUnion.mpr ⟨e, heM, hue⟩)
        intro T₁ hT₁ T₂ hT₂ hne
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hT₁) with h1 | h1E <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hT₂) with h2 | h2E
        · rcases Finset.mem_union.mp h1 with h1D | h1T <;>
          rcases Finset.mem_union.mp h2 with h2D | h2T
          · exact hD''disj h1D h2D hne
          · exact hTM_disj_D'' T₁ h1D T₂ h2T
          · exact (hTM_disj_D'' T₂ h2D T₁ h1T).symm
          · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h1T
            obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h2T
            have he12 : e₁ ≠ e₂ := fun h ↦ hne (congrArg (insert v) h)
            have hdisj_e := hM_disj he₁ he₂ he12
            rw [Finset.disjoint_left]
            intro f hf1 hf2
            have hfcard : f.card = 2 := (Finset.mem_powersetCard.mp hf1).2
            have hfsub : f ⊆ {v} := by
              intro z hz
              have hz1 := (Finset.mem_powersetCard.mp hf1).1 hz
              have hz2 := (Finset.mem_powersetCard.mp hf2).1 hz
              rcases Finset.mem_insert.mp hz1 with hz1 | h1'
              · rw [hz1]; exact Finset.mem_singleton_self v
              · rcases Finset.mem_insert.mp hz2 with hz2 | h2'
                · rw [hz2]; exact Finset.mem_singleton_self v
                · exact (Finset.disjoint_left.mp hdisj_e h1' h2').elim
            have := (Finset.card_le_card hfsub).trans_eq (Finset.card_singleton v)
            omega
        · rcases Finset.mem_union.mp h1 with h1D | h1T
          · exact hEI_disj_D'' T₁ h1D T₂ h2E
          · exact hTM_disj_EI T₁ h1T T₂ h2E
        · rcases Finset.mem_union.mp h2 with h2D | h2T
          · exact (hEI_disj_D'' T₂ h2D T₁ h1E).symm
          · exact (hTM_disj_EI T₂ h2T T₁ h1E).symm
        · have hpw1 : T₁.powersetCard 2 = {T₁} := by rw [← hEI_card_el T₁ h1E, Finset.powersetCard_self]
          have hpw2 : T₂.powersetCard 2 = {T₂} := by rw [← hEI_card_el T₂ h2E, Finset.powersetCard_self]
          rw [hpw1, hpw2, Finset.disjoint_singleton]
          exact hne
      · -- Cardinality bound: D.card ≤ D''.card + M.card + I.card ≤ m^2/4 + (m+1)/2 = (m+1)^2/4!
        have hstep := sq_div_four_add_step m
        have hDle : D.card ≤ D''.card + TM.card + EI.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hTMle : TM.card ≤ M.card := Finset.card_image_le
        have hEIle : EI.card ≤ I.card := Finset.card_image_le
        omega

/-! ### Part 3: Main Graph-Case Exports (`r = 2`, All `n : ℕ`) -/

/-- **Full Erdős–Goodman–Pósa (1966) Graph Case (`Erdos719.erdos_719_two_stmt`):**
Every `2`-uniform hypergraph on `n` vertices decomposes into at most `cliqueExtremalNumber n 2 3`
edge-disjoint edges (`K_2`) and triangles (`K_3`). -/
theorem erdos_719_two : Erdos719.erdos_719_two_stmt := by
  intro n H hH
  obtain ⟨D, hD, hDle⟩ := exists_decomp_card_le_sq_div_four n (Finset.univ : Finset (Fin n)) H
    (by simp) hH (fun _ _ ↦ Finset.subset_univ _)
  exact ⟨D, hD, hDle.trans (sq_div_four_le_cliqueExtremalNumber_two n)⟩

/-- Unconditional pure-kernel closure of Erdős #719 at `(r = 2, n = 5)`. -/
theorem erdos_719_r2_n5 (H : Finset (Finset (Fin 5))) (hH : H.IsUniform 2) :
    ∃ D : Finset (Finset (Fin 5)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 5 2 3 :=
  erdos_719_two 5 H hH

/-- Unconditional pure-kernel closure of Erdős #719 at `(r = 2, n = 6)`. -/
theorem erdos_719_r2_n6 (H : Finset (Finset (Fin 6))) (hH : H.IsUniform 2) :
    ∃ D : Finset (Finset (Fin 6)),
      H.IsCompleteHypergraphDecomposition 2 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 6 2 3 :=
  erdos_719_two 6 H hH

end Erdos719.GraphCaseR2
