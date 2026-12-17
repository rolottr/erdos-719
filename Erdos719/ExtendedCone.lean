module

public import Erdos719.Definitions
public import Erdos719.Lemmas

/-!
# Erdős Problem #719 — Extended Linear Cones, Small-Packing Lemma, Gallai Even-`r`, and `(6, 15)`

Pure-kernel Lean 4 (`v4.37.0` / Mathlib `v4.37.0`, zero `sorry`, zero `native_decide`,
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) proving the following
results directly against `Erdos719/Definitions.lean`:

1. **Extended Linear Cones (`Erdos719.Ext`):**
   - `erdos_719_le_two_r : Erdos719.erdos_719_le_two_r_stmt` (`r ≥ 2`, `n ≤ 2r`) via Hall/König
     on paired `ℤ/nℤ` residue classes.
   - `peel_stage`, `private_neighbor_bound` (`2 * R.card ≤ (2 + i * (r + 1)) * t`),
     `grouped_L3_cover_bound`, `grouped_L7_cover_bound`, and `erdos_719_five_halves`.
   - `erdos_719_le_two_r_add_one : Erdos719.erdos_719_le_two_r_add_one_stmt` (`r ≥ 3`,
     `n ≤ 2r + 1`) via Fano at `(3, 7)`, pure-kernel bitmask-verified codes at `(4, 9)` (`18`),
     `(5, 11)` (`66`), and `(6, 13)` (`143` + `L = 3`), plus `L = 3` for all `r ≥ 7`.
   - `erdos_719_linear_127_40 : Erdos719.erdos_719_linear_127_40_stmt` (`r ≥ 5`,
     `40n ≤ 127r - 393`) via `L = 7` grouped face-packing.
2. **Small-Packing Lemma, Gallai Even-`r` Bonus, and `(r = 6, n = 15)` (`Erdos719.ExtSmall`):**
   - `small_packing_cover_bound` & `erdos_719_of_packing_le_three` (`r ≥ 3`, `t ≤ 3` → `τ ≤ rt`).
   - `gallai_factor_critical`, `even_deg_matching_bound`, `even_r_residual_cover_bound`,
     `grouped_L3_even_cover_bound` (`6 * |C| ≤ 2 * |G| + (r + 4) * t`), & `erdos_719_even_five_halves`.
   - `packing_507_fin15` (`507`-word weight-8 distance-4 code via 39 mod-13 cyclic orbits)
     & `erdos_719_r6_n15`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos719.Ext

open Finset Erdos719Prep

private lemma shared_k_sub_two {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (hne : A ≠ B)
    (h : ¬ (A ∩ B).card + 2 < k) : (A ∩ B).card = k - 2 := by
  by_contra h2
  have ea := eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)
  have eb := eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)
  exact hne (ea.symm.trans eb)

private lemma extend_subsets {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {G : Finset (Finset (Fin n))} (hG : ∀ A ∈ G, A.card = k - 1) :
    ∃ C, Covers k C G ∧ C.card ≤ G.card := by
  have extend (A : G) : ∃ Q : Finset (Fin n), A.val ⊆ Q ∧ Q.card = k := by
    obtain ⟨Q, hQ, _, hkQ⟩ := exists_subsuperset_card_eq (subset_univ A.val)
      (show A.val.card ≤ k by rw [hG _ A.property]; omega) (by simpa using hkn)
    exact ⟨Q, hQ, hkQ⟩
  choose f hf hkQ using extend
  refine ⟨G.attach.image f, ⟨?_, ?_⟩, card_image_le.trans card_attach.le⟩
  · intro Q hQ
    obtain ⟨A, _, rfl⟩ := mem_image.mp hQ
    exact hkQ A
  · intro A hA
    exact ⟨f ⟨A, hA⟩, mem_image_of_mem f (mem_attach _ _), hf ⟨A, hA⟩⟩

/-! ## Section 1: Hall/König Bipartite-Pair Cover Bound (`n ≤ 2r`, `r ≥ 2`) -/

/-- König covering bound on the union of two disjoint `k`-packings `L` and `R`, deduced directly
from Mathlib's Hall marriage theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`). -/
theorem bipartite_pair_cover_bound {n k t : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {L R : Finset (Finset (Fin n))}
    (hL : ∀ A ∈ L, A.card = k - 1) (hR : ∀ B ∈ R, B.card = k - 1)
    (hLP : Packing k L) (hRP : Packing k R) (hdisj : Disjoint L R)
    (ht : PackingBound k (L ∪ R) t) :
    ∃ C, Covers k C (L ∪ R) ∧ C.card ≤ t := by
  have hRt : R.card ≤ t := ht R subset_union_right hRP
  let N : Finset (Fin n) → Finset (Finset (Fin n)) :=
    fun A ↦ R.filter fun B ↦ ¬ (A ∩ B).card + 2 < k
  let D : Finset (Finset (Fin n) ⊕ Fin (t - R.card)) :=
    (univ : Finset (Fin (t - R.card))).image Sum.inr
  let F : L → Finset (Finset (Fin n) ⊕ Fin (t - R.card)) :=
    fun x ↦ (N x.val).image Sum.inl ∪ D
  have hhall : ∀ s : Finset L, s.card ≤ (s.biUnion F).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    let S : Finset (Finset (Fin n)) := s.image Subtype.val
    let NS : Finset (Finset (Fin n)) := S.biUnion N
    have hSL : S ⊆ L := by
      intro A hA
      obtain ⟨x, _, rfl⟩ := mem_image.mp hA
      exact x.property
    have hNSR : NS ⊆ R := by
      intro B hB
      obtain ⟨A, _, hBN⟩ := mem_biUnion.mp hB
      exact (mem_filter.mp hBN).1
    have hScard : S.card = s.card := card_image_of_injective s Subtype.val_injective
    have hbiEq : s.biUnion F = NS.image Sum.inl ∪ D := by
      ext z
      simp only [mem_biUnion, mem_union, F, NS, S, mem_image]
      constructor
      · rintro ⟨x, hxs, hxz⟩
        rcases hxz with ⟨B, hBN, rfl⟩ | hzD
        · exact Or.inl ⟨B, ⟨x.val, ⟨x, hxs, rfl⟩, hBN⟩, rfl⟩
        · exact Or.inr hzD
      · rintro (⟨B, ⟨A, ⟨x, hxs, rfl⟩, hBN⟩, rfl⟩ | hzD)
        · exact ⟨x, hxs, Or.inl ⟨B, hBN, rfl⟩⟩
        · obtain ⟨x0, hx0⟩ := hsne
          exact ⟨x0, hx0, Or.inr hzD⟩
    have hdisjID : Disjoint (NS.image Sum.inl) D := by
      rw [disjoint_left]
      intro z h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, _, h⟩ := mem_image.mp h2
      exact Sum.inr_ne_inl h
    have hFcard : (s.biUnion F).card = NS.card + (t - R.card) := by
      rw [hbiEq, card_union_of_disjoint hdisjID,
        card_image_of_injective _ Sum.inl_injective,
        card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    let I : Finset (Finset (Fin n)) := S ∪ (R \ NS)
    have hIsub : I ⊆ L ∪ R := union_subset_union hSL sdiff_subset
    have hIpack : Packing k I := by
      intro A hA B hB hne
      rcases mem_union.mp hA with hAS | hAR <;> rcases mem_union.mp hB with hBS | hBR
      · exact hLP A (hSL hAS) B (hSL hBS) hne
      · obtain ⟨hBR', hBnotNS⟩ := mem_sdiff.mp hBR
        by_contra hnot
        exact hBnotNS (mem_biUnion.mpr ⟨A, hAS, mem_filter.mpr ⟨hBR', hnot⟩⟩)
      · obtain ⟨hAR', hAnotNS⟩ := mem_sdiff.mp hAR
        by_contra hnot
        have hnot' : ¬ (B ∩ A).card + 2 < k := by rwa [inter_comm]
        exact hAnotNS (mem_biUnion.mpr ⟨B, hBS, mem_filter.mpr ⟨hAR', hnot'⟩⟩)
      · exact hRP A (mem_sdiff.mp hAR).1 B (mem_sdiff.mp hBR).1 hne
    have hIt : I.card ≤ t := ht I hIsub hIpack
    have hdisjSR : Disjoint S (R \ NS) := hdisj.mono hSL sdiff_subset
    have hIcard : I.card = S.card + (R \ NS).card := card_union_of_disjoint hdisjSR
    have hRcard : (R \ NS).card + NS.card = R.card := card_sdiff_add_card_eq_card hNSR
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective F).mp hhall
  have extendL (x : L) : ∃ Q : Finset (Fin n), x.val ⊆ Q ∧ Q.card = k := by
    obtain ⟨Q, hQ, _, hkQ⟩ := exists_subsuperset_card_eq (subset_univ x.val)
      (show x.val.card ≤ k by rw [hL _ x.property]; omega) (by simpa using hkn)
    exact ⟨Q, hQ, hkQ⟩
  choose extL hextL_sub hextL_card using extendL
  let g : L → Finset (Fin n) := fun x ↦
    match f x with
    | Sum.inl B => x.val ∪ B
    | Sum.inr _ => extL x
  let C_L : Finset (Finset (Fin n)) := (univ : Finset L).image g
  have hCL_card : C_L.card ≤ L.card := by
    calc C_L.card ≤ (univ : Finset L).card := card_image_le
      _ = L.card := by simp
  have hCL_unif : ∀ Q ∈ C_L, Q.card = k := by
    intro Q hQ
    obtain ⟨x, _, rfl⟩ := mem_image.mp hQ
    dsimp only [g]
    cases hfx : f x with
    | inl B =>
      have hmem := hfmem x
      rw [hfx, mem_union] at hmem
      rcases hmem with hBinl | hBinr
      · obtain ⟨B', hB'N, hBB'⟩ := mem_image.mp hBinl
        have hBeq : B' = B := Sum.inl.inj hBB'
        subst hBeq
        obtain ⟨hBR, hnot⟩ := mem_filter.mp hB'N
        have hne : x.val ≠ B' := fun h ↦ disjoint_left.mp hdisj x.property (h ▸ hBR)
        have hi := shared_k_sub_two hk (hL x.val x.property) (hR B' hBR) hne hnot
        have hu := card_union_add_card_inter x.val B'
        rw [hL x.val x.property, hR B' hBR, hi] at hu
        dsimp only
        omega
      · obtain ⟨_, _, h⟩ := mem_image.mp hBinr
        exact False.elim (Sum.inr_ne_inl h)
    | inr _ => exact hextL_card x
  have hCL_covL : ∀ A ∈ L, ∃ Q ∈ C_L, A ⊆ Q := by
    intro A hA
    refine ⟨g ⟨A, hA⟩, mem_image_of_mem g (mem_univ _), ?_⟩
    dsimp only [g]
    cases f ⟨A, hA⟩ with
    | inl B => exact subset_union_left
    | inr _ => exact hextL_sub ⟨A, hA⟩
  let L_real : Finset L := (univ : Finset L).filter fun x ↦ (f x).isLeft
  let L_dum : Finset L := (univ : Finset L).filter fun x ↦ ¬ (f x).isLeft
  have hLpart : L_real.card + L_dum.card = L.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset L)) (p := fun x ↦ (f x).isLeft)
    simpa [L_real, L_dum] using this
  have hLdum_le : L_dum.card ≤ t - R.card := by
    have hsub : L_dum.image f ⊆ D := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      have hnotL : ¬ (f x).isLeft := (mem_filter.mp hx).2
      rcases mem_union.mp (hfmem x) with h1 | h2
      · obtain ⟨B, _, hB⟩ := mem_image.mp h1
        rw [← hB] at hnotL
        simp at hnotL
      · exact h2
    have hc1 := card_le_card hsub
    rw [card_image_of_injective L_dum hfinj,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at hc1
    exact hc1
  let R_matched : Finset (Finset (Fin n)) :=
    R.filter fun B ↦ ∃ x : L, f x = Sum.inl B
  have hRmatch_sub : R_matched ⊆ R := filter_subset _ _
  have hRmatch_card : R_matched.card = L_real.card := by
    refine card_bij (fun B hB ↦ Classical.choose (mem_filter.mp hB).2) ?_ ?_ ?_
    · intro B hB
      have hspec := Classical.choose_spec (mem_filter.mp hB).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hspec]; simp⟩
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 := Classical.choose_spec (mem_filter.mp hB₁).2
      have h2 := Classical.choose_spec (mem_filter.mp hB₂).2
      rw [heq] at h1
      exact Sum.inl.inj (h1.symm.trans h2)
    · intro x hx
      have hleft : (f x).isLeft := (mem_filter.mp hx).2
      cases hfx : f x with
      | inr _ => rw [hfx] at hleft; simp at hleft
      | inl B =>
        have hBR : B ∈ R := by
          rcases mem_union.mp (hfmem x) with h1 | h2
          · obtain ⟨B', hB'N, hBB'⟩ := mem_image.mp h1
            have hBeq : B' = B := Sum.inl.inj (hBB'.trans hfx)
            exact hBeq ▸ (mem_filter.mp hB'N).1
          · obtain ⟨_, _, h⟩ := mem_image.mp h2
            exact False.elim (Sum.inr_ne_inl (h.trans hfx))
        have hBm : B ∈ R_matched := mem_filter.mpr ⟨hBR, ⟨x, hfx⟩⟩
        refine ⟨B, hBm, ?_⟩
        exact hfinj ((Classical.choose_spec (mem_filter.mp hBm).2).trans hfx.symm)
  have hCL_covRm : ∀ B ∈ R_matched, ∃ Q ∈ C_L, B ⊆ Q := by
    intro B hBm
    obtain ⟨x, hfx⟩ := (mem_filter.mp hBm).2
    refine ⟨g x, mem_image_of_mem g (mem_univ x), ?_⟩
    dsimp only [g]
    rw [hfx]
    exact subset_union_right
  let R_rem : Finset (Finset (Fin n)) := R \ R_matched
  have hRrem_unif : ∀ B ∈ R_rem, B.card = k - 1 := fun B hB ↦ hR B (mem_sdiff.mp hB).1
  obtain ⟨C_R, ⟨hCR_unif, hCR_cov⟩, hCR_card⟩ := extend_subsets hk hkn hRrem_unif
  have hRsplit : R_rem.card + R_matched.card = R.card := card_sdiff_add_card_eq_card hRmatch_sub
  refine ⟨C_L ∪ C_R, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases mem_union.mp hQ with h1 | h2
    · exact hCL_unif Q h1
    · exact hCR_unif Q h2
  · intro A hA
    rcases mem_union.mp hA with hAL | hAR
    · obtain ⟨Q, hQ, hsub⟩ := hCL_covL A hAL
      exact ⟨Q, mem_union_left C_R hQ, hsub⟩
    · by_cases hAm : A ∈ R_matched
      · obtain ⟨Q, hQ, hsub⟩ := hCL_covRm A hAm
        exact ⟨Q, mem_union_left C_R hQ, hsub⟩
      · obtain ⟨Q, hQ, hsub⟩ := hCR_cov A (mem_sdiff.mpr ⟨hAR, hAm⟩)
        exact ⟨Q, mem_union_right C_L hQ, hsub⟩
  · have hcu := card_union_le C_L C_R
    omega

/-- Cover bound for `2 ≤ k ≤ r` (`r + 2 ≤ n ≤ 2r`): pair the `n ≤ 2r` residue classes modulo `n`
into `r` bipartite pairs and cover each pair with at most `t` sets of size `k`. -/
theorem two_r_cover_bound {r k t : ℕ} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ C.card ≤ r * t := by
  let cls (s : ℕ) : Finset (Finset (Fin (r + k))) := G.filter fun A ↦ residue A = s
  have hpair (i : ℕ) : ∃ Ci, Covers k Ci (cls (2 * i) ∪ cls (2 * i + 1)) ∧ Ci.card ≤ t := by
    refine bipartite_pair_cover_bound hk2 (by omega)
      (fun A hA ↦ hG A (mem_filter.mp hA).1)
      (fun B hB ↦ hG B (mem_filter.mp hB).1)
      (residue_class_packing hk2 hG (2 * i))
      (residue_class_packing hk2 hG (2 * i + 1))
      ?_
      (fun P hP hPp ↦ ht P (hP.trans (union_subset (filter_subset _ _) (filter_subset _ _))) hPp)
    rw [disjoint_left]
    intro A h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  choose cf hcf_cov hcf_card using hpair
  refine ⟨(range r).biUnion cf, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨i, _, hQi⟩ := mem_biUnion.mp hQ
    exact (hcf_cov i).1 Q hQi
  · intro A hA
    have hres : residue A < r + k := Nat.mod_lt _ (by omega)
    let i := residue A / 2
    have hir : i ∈ range r := mem_range.mpr (by omega)
    have hAm : A ∈ cls (2 * i) ∪ cls (2 * i + 1) := by
      rcases Nat.even_or_odd (residue A) with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine mem_union_left _ (mem_filter.mpr ⟨hA, ?_⟩); omega
      · refine mem_union_right _ (mem_filter.mpr ⟨hA, ?_⟩); omega
    obtain ⟨Q, hQi, hAQ⟩ := (hcf_cov i).2 A hAm
    exact ⟨Q, mem_biUnion.mpr ⟨i, hir, hQi⟩, hAQ⟩
  · calc ((range r).biUnion cf).card ≤ ∑ i ∈ range r, (cf i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range r, t := sum_le_sum fun i _ ↦ hcf_card i
      _ = r * t := by simp

/-- **Extended Linear Cone (`r ≥ 2`, `n ≤ 2r`):** proves `Erdos719.erdos_719_le_two_r_stmt`. -/
theorem erdos_719_le_two_r : Erdos719.erdos_719_le_two_r_stmt := by
  intro r hr n hn H hH
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    exact two_r_cover_bound (by omega) (by omega) (uncovered_isUniform H) ht

/-! ## Section 2: `L`-Stage Greedy Face-Packing & Private-Neighbor Inequality -/

/-- Greedy peeling of `j`-groups sharing a `k`-set: leaves a residual subfamily `R ⊆ G` where every
`k`-set contains `< j` members of `R`, together with a `k`-set cover `C` of `G \ R` satisfying
`j * C.card + R.card ≤ G.card`. -/
theorem peel_stage {n k : ℕ} (j : ℕ) (hj : 1 ≤ j) (G : Finset (Finset (Fin n))) :
    ∃ R C : Finset (Finset (Fin n)),
      R ⊆ G ∧
      (∀ Q : Finset (Fin n), Q.card = k → (R.filter fun A ↦ A ⊆ Q).card < j) ∧
      Covers k C (G \ R) ∧
      j * C.card + R.card ≤ G.card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : ∀ Q : Finset (Fin n), Q.card = k → (G.filter fun A ↦ A ⊆ Q).card < j
    · refine ⟨G, ∅, Subset.refl _, h, ⟨fun _ hQ ↦ by simp at hQ, fun _ hA ↦ by simp at hA⟩, by simp⟩
    push Not at h
    obtain ⟨Q, hQk, hQj⟩ := h
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hQj
    have hSG : S ⊆ G := hSsub.trans (filter_subset _ _)
    have hSpos : 0 < S.card := by omega
    have hG'ssub : G \ S ⊂ G := sdiff_ssubset hSG (card_pos.mp hSpos)
    have hG'card : (G \ S).card + j = G.card := by
      rw [← hScard]
      exact card_sdiff_add_card_eq_card hSG
    obtain ⟨R, C', hRsub, hRmult, ⟨hC'unif, hC'cov⟩, hC'cost⟩ := ih (G \ S) hG'ssub
    have hRG : R ⊆ G := hRsub.trans sdiff_subset
    refine ⟨R, insert Q C', hRG, hRmult, ⟨?_, ?_⟩, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB'
      · exact hQk
      · exact hC'unif B hB'
    · intro A hA
      obtain ⟨hAG, hAnR⟩ := mem_sdiff.mp hA
      by_cases hAS : A ∈ S
      · exact ⟨Q, mem_insert_self _ _, (mem_filter.mp (hSsub hAS)).2⟩
      · obtain ⟨B, hBC', hAB⟩ := hC'cov A (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hAG, hAS⟩, hAnR⟩)
        exact ⟨B, mem_insert_of_mem hBC', hAB⟩
    · have hci := card_insert_le Q C'
      have hmul : j * (insert Q C').card ≤ j * C'.card + j := by
        calc j * (insert Q C').card ≤ j * (C'.card + 1) := Nat.mul_le_mul_left j hci
          _ = j * C'.card + j := by ring
      omega

/-- Any nonempty family of pairs where every two share a coordinate has a common first or second coordinate. -/
private lemma pair_star_or_col {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (hne : S.Nonempty) (h : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2) :
    (∃ a, ∀ p ∈ S, p.1 = a) ∨ (∃ b, ∀ p ∈ S, p.2 = b) := by
  by_cases h1 : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1
  · obtain ⟨p0, hp0⟩ := hne
    exact Or.inl ⟨p0.1, fun q hq ↦ h1 q hq p0 hp0⟩
  · push Not at h1
    obtain ⟨p, hp, q, hq, hne1⟩ := h1
    have hpq2 : p.2 = q.2 := (h p hp q hq).resolve_left hne1
    refine Or.inr ⟨p.2, fun u hu ↦ ?_⟩
    by_contra hu2
    have hup1 : u.1 = p.1 := (h u hu p hp).resolve_right hu2
    have huq1 : u.1 = q.1 := (h u hu q hq).resolve_right (hpq2 ▸ hu2)
    exact hne1 (hup1.symm.trans huq1)

/-- **Private-Neighbor Residual Degree Bound (`2 * R.card ≤ (2 + i * (r + 1)) * t`):**
In any residual `(k - 1)`-uniform family `R` on `Fin (r + k)` (`2 ≤ k`) whose `k`-set multiplicity
is at most `i` (`1 ≤ i ≤ r + 2`), around a maximum `k`-packing `P ⊆ R`:
1. Every `A ∈ P` has at most `(r + 1) * (i - 1)` conflicting neighbors in `R`.
2. The private neighbors of `A ∈ P` form a clique in the conflict graph, hence all share either
   their added vertex `x ∉ A` (`≤ i - 1` of them) or their deleted vertex `a ∈ A` (`≤ r + 1` of them),
   giving `≤ max (i - 1) (r + 1) = r + 1` private neighbors.
Double-counting incidences between `P` and `R \ P` yields `2 * R.card ≤ (2 + i * (r + 1)) * t`. -/
theorem private_neighbor_bound {r k i t : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hir : i ≤ r + 2)
    {R : Finset (Finset (Fin (r + k)))}
    (hR : ∀ A ∈ R, A.card = k - 1)
    (ht : PackingBound k R t)
    (hmult : ∀ Q : Finset (Fin (r + k)), Q.card = k → (R.filter fun A ↦ A ⊆ Q).card ≤ i) :
    2 * R.card ≤ (2 + i * (r + 1)) * t := by
  obtain ⟨P, hPR, hPpack, hPmax⟩ := exists_max_packing k R
  have hPt : P.card ≤ t := ht P hPR hPpack
  let conflict (A B : Finset (Fin (r + k))) : Prop := A ≠ B ∧ ¬ (A ∩ B).card + 2 < k
  have hconf_symm {A B : Finset (Fin (r + k))} (h : conflict A B) : conflict B A :=
    ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
  let nbrs (A : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
    R.filter fun B ↦ conflict A B
  let priv (A : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
    (R \ P).filter fun B ↦ conflict A B ∧ ∀ A' ∈ P, A' ≠ A → ¬ conflict A' B
  -- Helper: if `A, B ∈ R` conflict, then `A \ B = {a}`, `B \ A = {x}` with `a ∈ A`, `x ∉ A`, `B = insert x (A.erase a)`.
  have hrep {A B : Finset (Fin (r + k))} (hAR : A ∈ R) (hBR : B ∈ R) (hc : conflict A B) :
      ∃ a ∈ A, ∃ x, x ∉ A ∧ A \ B = {a} ∧ B \ A = {x} ∧ B = insert x (A.erase a) := by
    have hi := shared_k_sub_two hk (hR A hAR) (hR B hBR) hc.1 hc.2
    have hAB_card : (A \ B).card = 1 := by
      have h1 : A \ B = A \ (A ∩ B) := by ext y; simp
      rw [h1, card_sdiff_of_subset inter_subset_left, hR A hAR, hi]; omega
    have hBA_card : (B \ A).card = 1 := by
      have h1 : B \ A = B \ (A ∩ B) := by ext y; simp
      rw [h1, card_sdiff_of_subset inter_subset_right, hR B hBR, hi]; omega
    obtain ⟨a, ha⟩ := card_eq_one.mp hAB_card
    obtain ⟨x, hx⟩ := card_eq_one.mp hBA_card
    have haA : a ∈ A := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
    have hxB : x ∈ B := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    have hxnA : x ∉ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
    have hanB : a ∉ B := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).2
    refine ⟨a, haA, x, hxnA, ha, hx, ?_⟩
    ext y
    simp only [mem_insert, mem_erase]
    constructor
    · intro hyB
      by_cases hyA : y ∈ A
      · refine Or.inr ⟨?_, hyA⟩
        intro hya; subst hya; exact hanB hyB
      · left
        have : y ∈ B \ A := mem_sdiff.mpr ⟨hyB, hyA⟩
        rw [hx, mem_singleton] at this
        exact this
    · rintro (rfl | ⟨hya, hyA⟩)
      · exact hxB
      · by_contra hynB
        have : y ∈ A \ B := mem_sdiff.mpr ⟨hyA, hynB⟩
        rw [ha, mem_singleton] at this
        exact hya this
  -- 1. Degree bound: `(nbrs A).card ≤ (r + 1) * (i - 1)` for every `A ∈ P`.
  have hdeg : ∀ A ∈ P, (nbrs A).card ≤ (r + 1) * (i - 1) := by
    intro A hAP
    have hAR : A ∈ R := hPR hAP
    have hsub : nbrs A ⊆ (complSet A).biUnion fun x ↦ (R.filter fun B ↦ B ⊆ insert x A).erase A := by
      intro B hB
      obtain ⟨hBR, hconf⟩ := mem_filter.mp hB
      obtain ⟨a, _, x, hxnA, _, _, hBeq⟩ := hrep hAR hBR hconf
      refine mem_biUnion.mpr ⟨x, mem_complSet.mpr hxnA, mem_erase.mpr ⟨hconf.1.symm, ?_⟩⟩
      refine mem_filter.mpr ⟨hBR, ?_⟩
      rw [hBeq]
      exact insert_subset_insert x (erase_subset a A)
    have hcard_cA : (complSet A).card = r + 1 := by
      rw [complSet_card, hR A hAR]; omega
    calc (nbrs A).card
        ≤ ((complSet A).biUnion fun x ↦ (R.filter fun B ↦ B ⊆ insert x A).erase A).card :=
          card_le_card hsub
      _ ≤ ∑ x ∈ complSet A, ((R.filter fun B ↦ B ⊆ insert x A).erase A).card := card_biUnion_le
      _ ≤ ∑ _x ∈ complSet A, (i - 1) := by
          refine sum_le_sum fun x hx ↦ ?_
          have hxnA : x ∉ A := mem_complSet.mp hx
          have hQk : (insert x A).card = k := by
            rw [card_insert_of_notMem hxnA, hR A hAR]; omega
          have hA_in : A ∈ R.filter fun B ↦ B ⊆ insert x A :=
            mem_filter.mpr ⟨hAR, subset_insert x A⟩
          have hm := hmult (insert x A) hQk
          have he := card_erase_add_one hA_in
          omega
      _ = (r + 1) * (i - 1) := by rw [sum_const, smul_eq_mul, hcard_cA]
  -- 2. Private-neighbor bound: `(priv A).card ≤ r + 1` for every `A ∈ P`.
  have hpriv_le : ∀ A ∈ P, (priv A).card ≤ r + 1 := by
    intro A hAP
    have hAR : A ∈ R := hPR hAP
    -- Any two distinct `B₁, B₂ ∈ priv A` must conflict.
    have hpriv_clique : ∀ B₁ ∈ priv A, ∀ B₂ ∈ priv A, B₁ ≠ B₂ → conflict B₁ B₂ := by
      intro B₁ hB₁ B₂ hB₂ hne
      by_contra hnc
      have hB₁_lt : (B₁ ∩ B₂).card + 2 < k := by
        unfold conflict at hnc
        push Not at hnc
        exact hnc hne
      obtain ⟨hB₁RP, _, hB₁only⟩ := mem_filter.mp hB₁
      obtain ⟨hB₂RP, _, hB₂only⟩ := mem_filter.mp hB₂
      obtain ⟨hB₁R, hB₁nP⟩ := mem_sdiff.mp hB₁RP
      obtain ⟨hB₂R, hB₂nP⟩ := mem_sdiff.mp hB₂RP
      let P' : Finset (Finset (Fin (r + k))) := insert B₁ (insert B₂ (P.erase A))
      have hP'R : P' ⊆ R := by
        intro X hX
        rcases mem_insert.mp hX with rfl | hX1
        · exact hB₁R
        · rcases mem_insert.mp hX1 with rfl | hX2
          · exact hB₂R
          · exact hPR (mem_erase.mp hX2).2
      have hP'pack : Packing k P' := by
        intro X hX Y hY hXY
        rcases mem_insert.mp hX with rfl | hX1 <;> rcases mem_insert.mp hY with rfl | hY1
        · exact False.elim (hXY rfl)
        · rcases mem_insert.mp hY1 with rfl | hY2
          · exact hB₁_lt
          · obtain ⟨hYA, hYP⟩ := mem_erase.mp hY2
            have hnc' := hB₁only Y hYP hYA
            unfold conflict at hnc'
            push Not at hnc'
            rw [inter_comm]
            exact hnc' (fun h ↦ hB₁nP (h ▸ hYP))
        · rcases mem_insert.mp hX1 with rfl | hX2
          · rw [inter_comm]; exact hB₁_lt
          · obtain ⟨hXA, hXP⟩ := mem_erase.mp hX2
            have hnc' := hB₁only X hXP hXA
            unfold conflict at hnc'
            push Not at hnc'
            exact hnc' (fun h ↦ hB₁nP (h ▸ hXP))
        · rcases mem_insert.mp hX1 with rfl | hX2 <;> rcases mem_insert.mp hY1 with rfl | hY2
          · exact False.elim (hXY rfl)
          · obtain ⟨hYA, hYP⟩ := mem_erase.mp hY2
            have hnc' := hB₂only Y hYP hYA
            unfold conflict at hnc'
            push Not at hnc'
            rw [inter_comm]
            exact hnc' (fun h ↦ hB₂nP (h ▸ hYP))
          · obtain ⟨hXA, hXP⟩ := mem_erase.mp hX2
            have hnc' := hB₂only X hXP hXA
            unfold conflict at hnc'
            push Not at hnc'
            exact hnc' (fun h ↦ hB₂nP (h ▸ hXP))
          · exact hPpack X (mem_erase.mp hX2).2 Y (mem_erase.mp hY2).2 hXY
      have hB₂nE : B₂ ∉ P.erase A := fun h ↦ hB₂nP (mem_erase.mp h).2
      have hB₁nE : B₁ ∉ insert B₂ (P.erase A) := by
        intro h
        rcases mem_insert.mp h with h1 | h2
        · exact hne h1
        · exact hB₁nP (mem_erase.mp h2).2
      have hP'card : P'.card = P.card + 1 := by
        unfold P'
        rw [card_insert_of_notMem hB₁nE, card_insert_of_notMem hB₂nE]
        have := card_erase_add_one hAP
        omega
      have := hPmax P' hP'R hP'pack
      omega
    -- Map each `B ∈ priv A` to `(a_B, x_B) ∈ A × complSet A`.
    have hexist (B : priv A) :
        ∃ p : Fin (r + k) × Fin (r + k),
          p.1 ∈ A ∧ p.2 ∉ A ∧ B.val = insert p.2 (A.erase p.1) := by
      have hB := mem_filter.mp B.property
      obtain ⟨a, haA, x, hxnA, _, _, hBeq⟩ := hrep hAR (mem_sdiff.mp hB.1).1 hB.2.1
      exact ⟨(a, x), haA, hxnA, hBeq⟩
    choose φ hφ1 hφ2 hφeq using hexist
    have hφ_inj : Function.Injective φ := by
      intro B₁ B₂ heq
      apply Subtype.ext
      rw [hφeq B₁, hφeq B₂, heq]
    let S : Finset (Fin (r + k) × Fin (r + k)) := (univ : Finset (priv A)).image φ
    have hScard : S.card = (priv A).card := by
      rw [card_image_of_injective _ hφ_inj, card_univ, Fintype.card_coe]
    have hSstar : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2 := by
      intro p hp q hq
      obtain ⟨B₁, _, rfl⟩ := mem_image.mp hp
      obtain ⟨B₂, _, rfl⟩ := mem_image.mp hq
      by_cases hB : B₁ = B₂
      · left; rw [hB]
      · by_contra hboth
        push Not at hboth
        obtain ⟨hne1, hne2⟩ := hboth
        have hconf := hpriv_clique B₁.val B₁.property B₂.val B₂.property (fun h ↦ hB (Subtype.ext h))
        -- Show `insert (φ B₁).2 (insert (φ B₂).2 A) ⊆ B₁.val ∪ B₂.val`, giving `card ≥ k + 1`.
        have hsubU : insert (φ B₁).2 (insert (φ B₂).2 A) ⊆ B₁.val ∪ B₂.val := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy1
          · exact mem_union_left _ (by rw [hφeq B₁]; exact mem_insert_self _ _)
          · rcases mem_insert.mp hy1 with rfl | hyA
            · exact mem_union_right _ (by rw [hφeq B₂]; exact mem_insert_self _ _)
            · by_cases hya : y = (φ B₁).1
              · refine mem_union_right _ ?_
                rw [hφeq B₂]
                exact mem_insert_of_mem (mem_erase.mpr ⟨hya ▸ hne1, hyA⟩)
              · refine mem_union_left _ ?_
                rw [hφeq B₁]
                exact mem_insert_of_mem (mem_erase.mpr ⟨hya, hyA⟩)
        have hUcard_ge : k + 1 ≤ (B₁.val ∪ B₂.val).card := by
          have h1 : (φ B₁).2 ∉ insert (φ B₂).2 A := by
            intro h
            rcases mem_insert.mp h with h1 | h2
            · exact hne2 h1
            · exact hφ2 B₁ h2
          have hc := card_le_card hsubU
          rw [card_insert_of_notMem h1, card_insert_of_notMem (hφ2 B₂), hR A hAR] at hc
          omega
        have hB₁R := (mem_sdiff.mp (mem_filter.mp B₁.property).1).1
        have hB₂R := (mem_sdiff.mp (mem_filter.mp B₂.property).1).1
        have hi := shared_k_sub_two hk (hR B₁.val hB₁R) (hR B₂.val hB₂R) hconf.1 hconf.2
        have hu := card_union_add_card_inter B₁.val B₂.val
        rw [hR B₁.val hB₁R, hR B₂.val hB₂R, hi] at hu
        omega
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · rw [hS0, card_empty] at hScard; omega
    rcases pair_star_or_col S hSne hSstar with ⟨a0, ha0⟩ | ⟨x0, hx0⟩
    · -- All private neighbors have the same deleted `a0`; their added vertices lie in `complSet A` (size `r + 1`).
      have hsub : S.image Prod.snd ⊆ complSet A := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨B, _, rfl⟩ := mem_image.mp hp
        exact mem_complSet.mpr (hφ2 B)
      have hinj : Set.InjOn Prod.snd (S : Set (Fin (r + k) × Fin (r + k))) := by
        intro p hp q hq heq2
        exact Prod.ext ((ha0 p hp).trans (ha0 q hq).symm) heq2
      have hle := card_le_card hsub
      rw [card_image_of_injOn hinj, hScard, complSet_card, hR A hAR] at hle
      omega
    · -- All private neighbors have the same added `x0 ∉ A`; all lie inside `insert x0 A` (multiplicity `≤ i`).
      rcases (priv A).eq_empty_or_nonempty with h0 | ⟨B0, hB0⟩
      · rw [h0, card_empty]; omega
      have hx0eq : (φ ⟨B0, hB0⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
      have hx0nA : x0 ∉ A := hx0eq ▸ hφ2 ⟨B0, hB0⟩
      have hQk : (insert x0 A).card = k := by
        rw [card_insert_of_notMem hx0nA, hR A hAR]; omega
      have hsub : priv A ⊆ (R.filter fun B ↦ B ⊆ insert x0 A).erase A := by
        intro B hB
        have hBR : B ∈ R := (mem_sdiff.mp (mem_filter.mp hB).1).1
        have hBnA : B ≠ A := fun h ↦ (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hAP)
        refine mem_erase.mpr ⟨hBnA, mem_filter.mpr ⟨hBR, ?_⟩⟩
        have hxBeq : (φ ⟨B, hB⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
        have hBeq : B = insert (φ ⟨B, hB⟩).2 (A.erase (φ ⟨B, hB⟩).1) := hφeq ⟨B, hB⟩
        rw [hBeq, hxBeq]
        exact insert_subset_insert x0 (erase_subset _ A)
      have hA_in : A ∈ R.filter fun B ↦ B ⊆ insert x0 A :=
        mem_filter.mpr ⟨hAR, subset_insert x0 A⟩
      have hm := hmult (insert x0 A) hQk
      have he := card_erase_add_one hA_in
      have hle := card_le_card hsub
      omega
  -- 3. Double-count incidences between `P` and `R \ P`.
  have hpointwise : ∀ B ∈ R \ P,
      2 ≤ (P.filter fun A ↦ conflict A B).card + (P.filter fun A ↦ B ∈ priv A).card := by
    intro B hBRP
    obtain ⟨hBR, hBnP⟩ := mem_sdiff.mp hBRP
    have hnonempty : (P.filter fun A ↦ conflict A B).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hP'pack : Packing k (insert B P) := by
        intro X hX Y hY hXY
        rcases mem_insert.mp hX with hXB | hXP <;> rcases mem_insert.mp hY with hYB | hYP
        · exact False.elim (hXY (hXB.trans hYB.symm))
        · subst hXB
          have hnot : Y ∉ P.filter fun A ↦ conflict A X := by rw [hempty]; simp
          have hnc : ¬ conflict Y X := fun hc ↦ hnot (mem_filter.mpr ⟨hYP, hc⟩)
          unfold conflict at hnc; push Not at hnc
          rw [inter_comm]; exact hnc hXY.symm
        · subst hYB
          have hnot : X ∉ P.filter fun A ↦ conflict A Y := by rw [hempty]; simp
          have hnc : ¬ conflict X Y := fun hc ↦ hnot (mem_filter.mpr ⟨hXP, hc⟩)
          unfold conflict at hnc; push Not at hnc
          exact hnc hXY
        · exact hPpack X hXP Y hYP hXY
      have hP'sub : insert B P ⊆ R := insert_subset hBR hPR
      have hle := hPmax (insert B P) hP'sub hP'pack
      rw [card_insert_of_notMem hBnP] at hle
      omega
    have hpos : 1 ≤ (P.filter fun A ↦ conflict A B).card := card_pos.mpr hnonempty
    rcases show (P.filter fun A ↦ conflict A B).card = 1 ∨
        2 ≤ (P.filter fun A ↦ conflict A B).card by omega with h1 | h2
    · obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
      have hAmem : A ∈ P.filter fun A' ↦ conflict A' B := hAeq ▸ mem_singleton_self A
      obtain ⟨hAP, hconfAB⟩ := mem_filter.mp hAmem
      have hBpriv : B ∈ priv A := by
        refine mem_filter.mpr ⟨hBRP, hconfAB, fun A' hA'P hne hconfA'B ↦ ?_⟩
        have hmem' : A' ∈ P.filter fun X ↦ conflict X B := mem_filter.mpr ⟨hA'P, hconfA'B⟩
        rw [hAeq, mem_singleton] at hmem'
        exact hne hmem'
      have h1p : 1 ≤ (P.filter fun A' ↦ B ∈ priv A').card :=
        card_pos.mpr ⟨A, mem_filter.mpr ⟨hAP, hBpriv⟩⟩
      omega
    · omega
  have hsum_ge : 2 * (R \ P).card ≤
      (∑ B ∈ R \ P, (P.filter fun A ↦ conflict A B).card) +
      (∑ B ∈ R \ P, (P.filter fun A ↦ B ∈ priv A).card) := by
    rw [← sum_add_distrib]
    calc 2 * (R \ P).card = ∑ _B ∈ R \ P, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hpointwise
  have hswap1 : ∑ B ∈ R \ P, (P.filter fun A ↦ conflict A B).card ≤ ∑ A ∈ P, (nbrs A).card := by
    calc ∑ B ∈ R \ P, (P.filter fun A ↦ conflict A B).card
        = ∑ B ∈ R \ P, ∑ A ∈ P, if conflict A B then 1 else 0 := by
          refine sum_congr rfl fun B _ ↦ ?_; rw [card_filter]
      _ = ∑ A ∈ P, ∑ B ∈ R \ P, if conflict A B then 1 else 0 := sum_comm
      _ = ∑ A ∈ P, ((R \ P).filter fun B ↦ conflict A B).card := by
          refine sum_congr rfl fun A _ ↦ ?_; rw [card_filter]
      _ ≤ ∑ A ∈ P, (nbrs A).card := by
          refine sum_le_sum fun A _ ↦ card_le_card ?_
          intro B hB
          obtain ⟨hBRP, hc⟩ := mem_filter.mp hB
          exact mem_filter.mpr ⟨(mem_sdiff.mp hBRP).1, hc⟩
  have hswap2 : ∑ B ∈ R \ P, (P.filter fun A ↦ B ∈ priv A).card = ∑ A ∈ P, (priv A).card := by
    calc ∑ B ∈ R \ P, (P.filter fun A ↦ B ∈ priv A).card
        = ∑ B ∈ R \ P, ∑ A ∈ P, if B ∈ priv A then 1 else 0 := by
          refine sum_congr rfl fun B _ ↦ ?_; rw [card_filter]
      _ = ∑ A ∈ P, ∑ B ∈ R \ P, if B ∈ priv A then 1 else 0 := sum_comm
      _ = ∑ A ∈ P, ((R \ P).filter fun B ↦ B ∈ priv A).card := by
          refine sum_congr rfl fun A _ ↦ ?_; rw [card_filter]
      _ = ∑ A ∈ P, (priv A).card := by
          refine sum_congr rfl fun A _ ↦ congrArg card ?_
          ext B; simp only [mem_filter, and_iff_right_iff_imp]
          intro hB; exact (mem_filter.mp hB).1
  have hsum_deg : ∑ A ∈ P, (nbrs A).card ≤ P.card * ((r + 1) * (i - 1)) := by
    calc ∑ A ∈ P, (nbrs A).card ≤ ∑ _A ∈ P, (r + 1) * (i - 1) := sum_le_sum hdeg
      _ = P.card * ((r + 1) * (i - 1)) := by rw [sum_const, smul_eq_mul]
  have hsum_priv : ∑ A ∈ P, (priv A).card ≤ P.card * (r + 1) := by
    calc ∑ A ∈ P, (priv A).card ≤ ∑ _A ∈ P, (r + 1) := sum_le_sum hpriv_le
      _ = P.card * (r + 1) := by rw [sum_const, smul_eq_mul]
  have hRsplit : (R \ P).card + P.card = R.card := card_sdiff_add_card_eq_card hPR
  have hcomb : 2 * (R \ P).card ≤ P.card * (i * (r + 1)) := by
    have hmul : P.card * ((r + 1) * (i - 1)) + P.card * (r + 1) = P.card * (i * (r + 1)) := by
      have hi_eq : (i - 1) + 1 = i := by omega
      calc P.card * ((r + 1) * (i - 1)) + P.card * (r + 1)
          = P.card * (((i - 1) + 1) * (r + 1)) := by ring
        _ = P.card * (i * (r + 1)) := by rw [hi_eq]
    omega
  have hPbound : (2 + i * (r + 1)) * P.card ≤ (2 + i * (r + 1)) * t :=
    Nat.mul_le_mul_left _ hPt
  have h2R : 2 * R.card ≤ (2 + i * (r + 1)) * P.card := by
    have : (2 + i * (r + 1)) * P.card = 2 * P.card + P.card * (i * (r + 1)) := by ring
    omega
  exact h2R.trans hPbound

/-- **`L = 3` Grouped Face-Packing Cover Bound (`6 * C.card ≤ 2 * G.card + (r + 5) * t`):**
Peel `3`-groups (`C₃`), match pairs on residual `R₂` (`C₂`), and bound `R₂` via
`private_neighbor_bound` (`i = 2`). -/
theorem grouped_L3_cover_bound {r k t : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ 6 * C.card ≤ 2 * G.card + (r + 5) * t := by
  obtain ⟨R, C3, hRG, hRmult, ⟨hC3u, hC3cov⟩, hC3cost⟩ := peel_stage (k := k) 3 (by omega) G
  have hRu : ∀ A ∈ R, A.card = k - 1 := fun A hA ↦ hG A (hRG hA)
  have hRt : PackingBound k R t := fun P hPR ↦ ht P (hPR.trans hRG)
  have hRle : 2 * R.card ≤ (2 + 2 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) hRu hRt fun Q hQk ↦ by
      have := hRmult Q hQk; omega
  obtain ⟨C2, ⟨hC2u, hC2cov⟩, hC2cost⟩ := matching_cover_bound hk (by omega) hRu hRt
  refine ⟨C3 ∪ C2, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    rcases mem_union.mp hQ with h1 | h2
    · exact hC3u Q h1
    · exact hC2u Q h2
  · intro A hA
    by_cases hAR : A ∈ R
    · obtain ⟨Q, hQ, hsub⟩ := hC2cov A hAR
      exact ⟨Q, mem_union_right C3 hQ, hsub⟩
    · obtain ⟨Q, hQ, hsub⟩ := hC3cov A (mem_sdiff.mpr ⟨hA, hAR⟩)
      exact ⟨Q, mem_union_left C2 hQ, hsub⟩
  · have hcu := card_union_le C3 C2
    have hRlin : R.card ≤ (r + 2) * t := by
      have : (2 + 2 * (r + 1)) * t = 2 * ((r + 2) * t) := by ring
      omega
    have h5 : (r + 5) * t = (r + 2) * t + 3 * t := by ring
    omega

/-- **`L = 7` Grouped Face-Packing Cover Bound (`840 * C.card ≤ 120 * G.card + (459 * r + 1179) * t`):**
Applies `peel_stage` for `j = 7, 6, 5, 4, 3`, `matching_cover_bound` on `R₂`, and
`private_neighbor_bound` on `R₂, …, R₆` (valid for `r ≥ 4`). -/
theorem grouped_L7_cover_bound {r k t : ℕ} (hr : 4 ≤ r) (hk : 2 ≤ k)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ 840 * C.card ≤ 120 * G.card + (459 * r + 1179) * t := by
  obtain ⟨R6, C7, h6G, hm6, hC7, hc7⟩ := peel_stage (k := k) 7 (by omega) G
  obtain ⟨R5, C6, h56, hm5, hC6, hc6⟩ := peel_stage (k := k) 6 (by omega) R6
  obtain ⟨R4, C5, h45, hm4, hC5, hc5⟩ := peel_stage (k := k) 5 (by omega) R5
  obtain ⟨R3, C4, h34, hm3, hC4, hc4⟩ := peel_stage (k := k) 4 (by omega) R4
  obtain ⟨R2, C3, h23, hm2, hC3, hc3⟩ := peel_stage (k := k) 3 (by omega) R3
  have h5G : R5 ⊆ G := h56.trans h6G
  have h4G : R4 ⊆ G := h45.trans h5G
  have h3G : R3 ⊆ G := h34.trans h4G
  have h2G : R2 ⊆ G := h23.trans h3G
  have hb6 : 2 * R6.card ≤ (2 + 6 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) (fun A h ↦ hG A (h6G h))
      (fun P h ↦ ht P (h.trans h6G)) (fun Q hQ ↦ by have := hm6 Q hQ; omega)
  have hb5 : 2 * R5.card ≤ (2 + 5 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) (fun A h ↦ hG A (h5G h))
      (fun P h ↦ ht P (h.trans h5G)) (fun Q hQ ↦ by have := hm5 Q hQ; omega)
  have hb4 : 2 * R4.card ≤ (2 + 4 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) (fun A h ↦ hG A (h4G h))
      (fun P h ↦ ht P (h.trans h4G)) (fun Q hQ ↦ by have := hm4 Q hQ; omega)
  have hb3 : 2 * R3.card ≤ (2 + 3 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) (fun A h ↦ hG A (h3G h))
      (fun P h ↦ ht P (h.trans h3G)) (fun Q hQ ↦ by have := hm3 Q hQ; omega)
  have hb2 : 2 * R2.card ≤ (2 + 2 * (r + 1)) * t :=
    private_neighbor_bound hk (by omega) (by omega) (fun A h ↦ hG A (h2G h))
      (fun P h ↦ ht P (h.trans h2G)) (fun Q hQ ↦ by have := hm2 Q hQ; omega)
  obtain ⟨C2, hC2, hc2⟩ := matching_cover_bound hk (by omega) (fun A h ↦ hG A (h2G h))
    (fun P h ↦ ht P (h.trans h2G))
  let C := C7 ∪ (C6 ∪ (C5 ∪ (C4 ∪ (C3 ∪ C2))))
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    simp only [C, mem_union] at hQ
    rcases hQ with h | h | h | h | h | h
    · exact hC7.1 Q h
    · exact hC6.1 Q h
    · exact hC5.1 Q h
    · exact hC4.1 Q h
    · exact hC3.1 Q h
    · exact hC2.1 Q h
  · intro A hA
    by_cases h2 : A ∈ R2
    · obtain ⟨Q, hQ, hs⟩ := hC2.2 A h2
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hQ)))), hs⟩
    by_cases h3 : A ∈ R3
    · obtain ⟨Q, hQ, hs⟩ := hC3.2 A (mem_sdiff.mpr ⟨h3, h2⟩)
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hQ)))), hs⟩
    by_cases h4 : A ∈ R4
    · obtain ⟨Q, hQ, hs⟩ := hC4.2 A (mem_sdiff.mpr ⟨h4, h3⟩)
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inr (Or.inr (Or.inr (Or.inl hQ))), hs⟩
    by_cases h5 : A ∈ R5
    · obtain ⟨Q, hQ, hs⟩ := hC5.2 A (mem_sdiff.mpr ⟨h5, h4⟩)
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inr (Or.inr (Or.inl hQ)), hs⟩
    by_cases h6 : A ∈ R6
    · obtain ⟨Q, hQ, hs⟩ := hC6.2 A (mem_sdiff.mpr ⟨h6, h5⟩)
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inr (Or.inl hQ), hs⟩
    · obtain ⟨Q, hQ, hs⟩ := hC7.2 A (mem_sdiff.mpr ⟨hA, h6⟩)
      exact ⟨Q, by simp only [C, mem_union]; exact Or.inl hQ, hs⟩
  · have hcu : C.card ≤ C7.card + C6.card + C5.card + C4.card + C3.card + C2.card := by
      dsimp only [C]
      have u1 := card_union_le C7 (C6 ∪ (C5 ∪ (C4 ∪ (C3 ∪ C2))))
      have u2 := card_union_le C6 (C5 ∪ (C4 ∪ (C3 ∪ C2)))
      have u3 := card_union_le C5 (C4 ∪ (C3 ∪ C2))
      have u4 := card_union_le C4 (C3 ∪ C2)
      have u5 := card_union_le C3 C2
      omega
    have h420 : 420 * C.card ≤
        60 * G.card + 10 * R6.card + 14 * R5.card + 21 * R4.card +
        35 * R3.card + 70 * R2.card + 210 * t := by omega
    have h840 : 840 * C.card ≤
        120 * G.card + 20 * R6.card + 28 * R5.card + 42 * R4.card +
        70 * R3.card + 140 * R2.card + 420 * t := by omega
    have hcoeff :
        10 * ((2 + 6 * (r + 1)) * t) +
        14 * ((2 + 5 * (r + 1)) * t) +
        21 * ((2 + 4 * (r + 1)) * t) +
        35 * ((2 + 3 * (r + 1)) * t) +
        70 * ((2 + 2 * (r + 1)) * t) +
        420 * t = (459 * r + 1179) * t := by ring
    omega

/-- **`L = 3` Modular Sufficiency (`2 * n ≤ 5 * r - 5`, `r ≥ 3`):** covers `n ≤ 2r + 1` for all `r ≥ 7`. -/
theorem erdos_719_five_halves (r n : ℕ) (hr : 3 ≤ r) (hn : 2 * n + 5 ≤ 5 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    have hG := uncovered_isUniform (r := r) (k := k) H
    have hg := residue_card_bound (by omega) (by omega) hG ht
    obtain ⟨C, hC, hC6⟩ := grouped_L3_cover_bound (by omega) (by omega) hG ht
    have hbound : 2 * ((r + k) * t) + (r + 5) * t ≤ 6 * (r * t) := by
      have h1 : (2 * (r + k) + (r + 5)) * t ≤ (6 * r) * t :=
        Nat.mul_le_mul_right t (by omega)
      have h2 : 2 * ((r + k) * t) + (r + 5) * t = (2 * (r + k) + (r + 5)) * t := by ring
      have h3 : (6 * r) * t = 6 * (r * t) := by ring
      omega
    exact ⟨C, hC, by omega⟩

/-- **Super-`2r` Linear Cone (`r ≥ 5`, `40n ≤ 127r - 393`):** proves `Erdos719.erdos_719_linear_127_40_stmt`. -/
theorem erdos_719_linear_127_40 : Erdos719.erdos_719_linear_127_40_stmt := by
  intro r hr n hn H hH
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    have hG := uncovered_isUniform (r := r) (k := k) H
    have hg := residue_card_bound (by omega) (by omega) hG ht
    obtain ⟨C, hC, hC840⟩ := grouped_L7_cover_bound (by omega) (by omega) hG ht
    have hlin : 40 * (r + k) + 393 ≤ 127 * r := by omega
    have h120 : 120 * (uncovered r k H).card ≤ 120 * ((r + k) * t) := Nat.mul_le_mul_left 120 hg
    have hbound : 120 * ((r + k) * t) + (459 * r + 1179) * t ≤ 840 * (r * t) := by
      have h1 : (120 * (r + k) + (459 * r + 1179)) * t ≤ (840 * r) * t :=
        Nat.mul_le_mul_right t (by linarith [hlin])
      have h2 : 120 * ((r + k) * t) + (459 * r + 1179) * t =
          (120 * (r + k) + (459 * r + 1179)) * t := by ring
      have h3 : (840 * r) * t = 840 * (r * t) := by ring
      linarith
    have h840le : 840 * C.card ≤ 840 * (r * t) :=
      hC840.trans ((Nat.add_le_add_right h120 _).trans hbound)
    exact ⟨C, hC, Nat.le_of_mul_le_mul_left h840le (by omega)⟩

/-! ## Section 3: Pure-Kernel Bitmask Code Verifier & Full `n ≤ 2r + 1` (`r ≥ 3`) -/

/-- Count `i < m` satisfying `p i = true`. -/
def countBitsAux (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countBitsAux p k + if p k then 1 else 0

private lemma countBitsAux_eq_card (p : ℕ → Bool) (m : ℕ) :
    countBitsAux p m = ((range m).filter fun i ↦ p i = true).card := by
  induction m with
  | zero => simp [countBitsAux]
  | succ k ih =>
    rw [countBitsAux, ih, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl

private lemma card_fin_filter_eq_countBitsAux {n : ℕ} (p : ℕ → Bool) :
    ((univ : Finset (Fin n)).filter fun x ↦ p x.val = true).card = countBitsAux p n := by
  rw [countBitsAux_eq_card]
  refine card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · exact mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩
  · intro i hi
    obtain ⟨hir, hp⟩ := mem_filter.mp hi
    exact ⟨⟨i, mem_range.mp hir⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

/-- Decode a `Nat` bitmask into `Finset (Fin n)`. -/
def maskToFinset (n m : ℕ) : Finset (Fin n) :=
  (univ : Finset (Fin n)).filter fun x ↦ m.testBit x.val = true

private lemma card_maskToFinset (n m : ℕ) :
    (maskToFinset n m).card = countBitsAux (fun i ↦ m.testBit i) n :=
  card_fin_filter_eq_countBitsAux (fun i ↦ m.testBit i)

private lemma card_inter_shift_maskToFinset {n : ℕ} [NeZero n] (m1 m2 : ℕ) (b : Fin n) :
    (maskToFinset n m1 ∩ (maskToFinset n m2).image fun x ↦ x - b).card =
      countBitsAux (fun i ↦ m1.testBit i && m2.testBit ((i + b.val) % n)) n := by
  rw [← card_fin_filter_eq_countBitsAux (fun i ↦ m1.testBit i && m2.testBit ((i + b.val) % n))]
  refine congrArg card ?_
  ext x
  simp only [mem_inter, maskToFinset, mem_filter, mem_univ, true_and, mem_image, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, y, hy2, hsub⟩
    refine ⟨h1, ?_⟩
    have hy : y = x + b := by rw [← hsub]; exact (sub_add_cancel y b).symm
    have hval : y.val = (x.val + b.val) % n := by rw [hy]; exact Fin.val_add x b
    rwa [← hval]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, x + b, ?_, add_sub_cancel_right x b⟩
    have hval : (x + b).val = (x.val + b.val) % n := Fin.val_add x b
    rwa [hval]

/-- Check an explicit list of `Nat` bitmasks on `Fin n` is a `(k - 1)`-uniform `k`-packing. -/
def checkListCode (n k : ℕ) (masks : List ℕ) : Bool :=
  masks.all (fun m ↦ countBitsAux (fun i ↦ m.testBit i) n == k - 1) &&
  (List.range masks.length).all fun i ↦
    (List.range masks.length).all fun j ↦
      if i == j then true
      else countBitsAux (fun x ↦ masks[i]!.testBit x && masks[j]!.testBit x) n + 2 < k

/-- Check a list of cyclic starter `Nat` bitmasks modulo `n` generates a `k`-packing of size
`starters.length * n`. -/
def checkCyclicCode (n k : ℕ) (starters : List ℕ) : Bool :=
  starters.all (fun m ↦ countBitsAux (fun i ↦ m.testBit i) n == k - 1) &&
  (List.range starters.length).all fun i ↦
    (List.range starters.length).all fun j ↦
      (List.range n).all fun b ↦
        if i == j && b == 0 then true
        else countBitsAux (fun x ↦ starters[i]!.testBit x && starters[j]!.testBit ((x + b) % n)) n + 2 < k

/-- Any list of masks passing `checkListCode` yields an explicit `k`-packing of size `masks.length`. -/
theorem packing_of_checkListCode {n k : ℕ} (hk : 2 ≤ k) (masks : List ℕ)
    (hchk : checkListCode n k masks = true) :
    ∃ D : Finset (Finset (Fin n)),
      D.card = masks.length ∧ (∀ A ∈ D, A.card = k - 1) ∧ Packing k D := by
  simp only [checkListCode, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  obtain ⟨hw, hpair⟩ := hchk
  let f : Fin masks.length → Finset (Fin n) := fun i ↦ maskToFinset n masks[i.val]
  have hfcard (i : Fin masks.length) : (f i).card = k - 1 := by
    dsimp only [f]
    rw [card_maskToFinset]
    exact hw masks[i.val] (List.getElem_mem i.isLt)
  have hfinter {i j : Fin masks.length} (hne : i ≠ j) : (f i ∩ f j).card + 2 < k := by
    have h := hpair i.val i.isLt j.val j.isLt
    have hne' : i.val ≠ j.val := fun e ↦ hne (Fin.ext e)
    simp only [hne', ↓reduceIte, decide_eq_true_eq] at h
    have heq : f i ∩ f j = (univ : Finset (Fin n)).filter
        fun x ↦ (masks[i.val].testBit x.val && masks[j.val].testBit x.val) = true := by
      ext x; simp [f, maskToFinset, Bool.and_eq_true]
    rw [heq, card_fin_filter_eq_countBitsAux (fun x ↦ masks[i.val].testBit x && masks[j.val].testBit x)]
    simpa [List.getElem!_eq_getElem?_getD, i.isLt, j.isLt] using h
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hlt := hfinter hne
    rw [heq, inter_self, hfcard j] at hlt
    omega
  refine ⟨(univ : Finset (Fin masks.length)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact hfcard i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun e ↦ hne (congrArg f e))

/-- Any list of cyclic starters passing `checkCyclicCode` yields an explicit `k`-packing on `Fin n`
of size `starters.length * n`. -/
theorem packing_of_checkCyclicCode {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (starters : List ℕ)
    (hchk : checkCyclicCode n k starters = true) :
    ∃ D : Finset (Finset (Fin n)),
      D.card = starters.length * n ∧ (∀ A ∈ D, A.card = k - 1) ∧ Packing k D := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  simp only [checkCyclicCode, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hchk
  obtain ⟨hw, hpair⟩ := hchk
  let f : Fin starters.length × Fin n → Finset (Fin n) :=
    fun p ↦ (maskToFinset n starters[p.1.val]).image fun x ↦ x - p.2
  have hsub_inj (b : Fin n) : Function.Injective (fun x : Fin n ↦ x - b) :=
    sub_left_injective
  have hfcard (p : Fin starters.length × Fin n) : (f p).card = k - 1 := by
    dsimp only [f]
    rw [card_image_of_injective _ (hsub_inj p.2), card_maskToFinset]
    exact hw starters[p.1.val] (List.getElem_mem p.1.isLt)
  have hfinter {p q : Fin starters.length × Fin n} (hne : p ≠ q) :
      (f p ∩ f q).card + 2 < k := by
    have hshift : ((f p ∩ f q).image fun x ↦ x + p.2) =
        maskToFinset n starters[p.1.val] ∩
          (maskToFinset n starters[q.1.val]).image fun x ↦ x - (q.2 - p.2) := by
      ext y
      simp only [mem_image, mem_inter, f]
      constructor
      · rintro ⟨x, ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩, rfl⟩
        refine ⟨?_, v, hv, ?_⟩
        · have : u = x + p.2 := by rw [← hux]; exact (sub_add_cancel u p.2).symm
          rwa [← this]
        · rw [← hvx]; abel
      · rintro ⟨hy1, v, hv, hvy⟩
        refine ⟨y - p.2, ⟨⟨y, hy1, rfl⟩, ⟨v, hv, ?_⟩⟩, sub_add_cancel y p.2⟩
        rw [← hvy]; abel
    have hcard_eq : (f p ∩ f q).card =
        (maskToFinset n starters[p.1.val] ∩
          (maskToFinset n starters[q.1.val]).image fun x ↦ x - (q.2 - p.2)).card := by
      rw [← hshift, card_image_of_injective _ (add_left_injective p.2)]
    rw [hcard_eq, card_inter_shift_maskToFinset]
    have h := hpair p.1.val p.1.isLt q.1.val q.1.isLt (q.2 - p.2).val (q.2 - p.2).isLt
    have hcond : ¬ (p.1.val = q.1.val ∧ (q.2 - p.2).val = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      have hpq1 : p.1 = q.1 := Fin.ext h1
      have hpq2 : p.2 = q.2 := by
        have h0 : q.2 - p.2 = 0 := Fin.ext h2
        exact (sub_eq_zero.mp h0).symm
      exact Prod.ext hpq1 hpq2
    have hif : ¬ (p.1.val = q.1.val ∧ (q.2 - p.2).val = 0) := hcond
    simp only [hif, ↓reduceIte, decide_eq_true_eq] at h
    simpa [List.getElem!_eq_getElem?_getD, p.1.isLt, q.1.isLt] using h
  have hfinj : Function.Injective f := by
    intro p q heq
    by_contra hne
    have hlt := hfinter hne
    rw [heq, inter_self, hfcard q] at hlt
    omega
  refine ⟨(univ : Finset (Fin starters.length × Fin n)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  · intro A hA
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    exact hfcard p
  · intro A hA B hB hne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    obtain ⟨q, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun e ↦ hne (congrArg f e))

/-- Helper to convert a vertex list to a `Nat` bitmask. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun acc x ↦ acc ||| (1 <<< x)) 0

/-- Explicit 18-word weight-4 distance-4 code on `Fin 9` (`ρ = 126 / 18 = 7`). -/
def code9Masks : List ℕ :=
  ([[0, 1, 2, 4], [0, 1, 5, 8], [0, 1, 6, 7], [0, 2, 3, 6], [0, 2, 5, 7], [0, 3, 4, 5],
    [0, 3, 7, 8], [0, 4, 6, 8], [1, 2, 3, 7], [1, 2, 6, 8], [1, 3, 4, 8], [1, 3, 5, 6],
    [1, 4, 5, 7], [2, 3, 5, 8], [2, 4, 5, 6], [2, 4, 7, 8], [3, 4, 6, 7], [5, 6, 7, 8]]).map maskOf

/-- 6 cyclic starters mod 11 generating a 66-word weight-5 distance-4 code on `Fin 11` (`ρ = 462 / 66 = 7`). -/
def starters11Masks : List ℕ :=
  ([[0, 1, 2, 3, 5], [0, 1, 2, 6, 9], [0, 1, 2, 7, 8],
    [0, 1, 3, 4, 7], [0, 1, 3, 6, 8], [0, 1, 5, 7, 9]]).map maskOf

/-- 11 cyclic starters mod 13 generating a 143-word weight-6 distance-4 code on `Fin 13` (`ρ = 1716 / 143 = 12`). -/
def starters13Masks : List ℕ :=
  ([[0, 1, 4, 5, 9, 11], [0, 1, 2, 5, 8, 11], [0, 1, 2, 3, 5, 9], [0, 1, 3, 5, 6, 8],
    [0, 1, 3, 4, 6, 7], [0, 1, 2, 4, 5, 6], [0, 1, 2, 3, 8, 10], [0, 1, 4, 5, 8, 10],
    [0, 1, 2, 6, 7, 10], [0, 1, 2, 6, 8, 9], [0, 1, 2, 4, 7, 11]]).map maskOf

private theorem code9_ok : checkListCode 9 5 code9Masks = true := by decide
private theorem starters11_ok : checkCyclicCode 11 6 starters11Masks = true := by decide
private theorem starters13_ok : checkCyclicCode 13 7 starters13Masks = true := by decide

theorem codim_r4_n9_cover_bound {t : ℕ} {G : Finset (Finset (Fin 9))}
    (hG : ∀ A ∈ G, A.card = 4) (ht : PackingBound 5 G t) :
    ∃ C, Covers 5 C G ∧ C.card ≤ 4 * t := by
  obtain ⟨D, hDcard, hDu, hDp⟩ := packing_of_checkListCode (n := 9) (k := 5) (by omega) code9Masks code9_ok
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDcard, show code9Masks.length = 18 by rfl, show Nat.choose 9 4 = 126 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 5) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem codim_r5_n11_cover_bound {t : ℕ} {G : Finset (Finset (Fin 11))}
    (hG : ∀ A ∈ G, A.card = 5) (ht : PackingBound 6 G t) :
    ∃ C, Covers 6 C G ∧ C.card ≤ 5 * t := by
  obtain ⟨D, hDcard, hDu, hDp⟩ :=
    packing_of_checkCyclicCode (n := 11) (k := 6) (by omega) (by omega) starters11Masks starters11_ok
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDcard, show starters11Masks.length * 11 = 66 by rfl, show Nat.choose 11 5 = 462 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 6) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem codim_r6_n13_cover_bound {t : ℕ} {G : Finset (Finset (Fin 13))}
    (hG : ∀ A ∈ G, A.card = 6) (ht : PackingBound 7 G t) :
    ∃ C, Covers 7 C G ∧ C.card ≤ 6 * t := by
  obtain ⟨D, hDcard, hDu, hDp⟩ :=
    packing_of_checkCyclicCode (n := 13) (k := 7) (by omega) (by omega) starters13Masks starters13_ok
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDcard, show starters13Masks.length * 13 = 143 by rfl, show Nat.choose 13 6 = 1716 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := grouped_L3_cover_bound (r := 6) (k := 7) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

/-- **Extended Linear Cone (`r ≥ 3`, `n ≤ 2r + 1`):** proves `Erdos719.erdos_719_le_two_r_add_one_stmt`.
Combines `erdos_719_le_two_r` (`n ≤ 2r`), Fano at `(3, 7)`, explicit codes at `(4, 9)`, `(5, 11)`,
`(6, 13)` (+ `L = 3`), and `L = 3` modular grouping (`erdos_719_five_halves`) for all `r ≥ 7`. -/
theorem erdos_719_le_two_r_add_one : Erdos719.erdos_719_le_two_r_add_one_stmt := by
  intro r hr n hn H hH
  rcases show n ≤ 2 * r ∨ n = 2 * r + 1 by omega with h2r | rfl
  · exact erdos_719_le_two_r r (by omega) n h2r H hH
  rcases show r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ 7 ≤ r by omega with rfl | rfl | rfl | rfl | hr7
  · refine exists_decomp_of_cover_bound (r := 3) (k := 4) (by omega) hH fun t ht ↦ ?_
    exact codim4_cover_bound (r := 3) (by omega) (uncovered_isUniform (r := 3) (k := 4) H) ht
  · refine exists_decomp_of_cover_bound (r := 4) (k := 5) (by omega) hH fun t ht ↦ ?_
    exact codim_r4_n9_cover_bound (uncovered_isUniform (r := 4) (k := 5) H) ht
  · refine exists_decomp_of_cover_bound (r := 5) (k := 6) (by omega) hH fun t ht ↦ ?_
    exact codim_r5_n11_cover_bound (uncovered_isUniform (r := 5) (k := 6) H) ht
  · refine exists_decomp_of_cover_bound (r := 6) (k := 7) (by omega) hH fun t ht ↦ ?_
    exact codim_r6_n13_cover_bound (uncovered_isUniform (r := 6) (k := 7) H) ht
  · exact erdos_719_five_halves r (2 * r + 1) (by omega) (by omega) H hH

end Erdos719.Ext

namespace Erdos719.ExtSmall

open Finset Erdos719Prep

private lemma shared_k_sub_two {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (hne : A ≠ B)
    (h : ¬ (A ∩ B).card + 2 < k) : (A ∩ B).card = k - 2 := by
  by_contra h2
  have ea := eq_of_subset_of_card_le inter_subset_left (by omega : A.card ≤ (A ∩ B).card)
  have eb := eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)
  exact hne (ea.symm.trans eb)

private lemma pair_star_or_col {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (hne : S.Nonempty) (h : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2) :
    (∃ a, ∀ p ∈ S, p.1 = a) ∨ (∃ b, ∀ p ∈ S, p.2 = b) := by
  by_cases h1 : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1
  · obtain ⟨p0, hp0⟩ := hne
    exact Or.inl ⟨p0.1, fun q hq ↦ h1 q hq p0 hp0⟩
  · push Not at h1
    obtain ⟨p, hp, q, hq, hne1⟩ := h1
    have hpq2 : p.2 = q.2 := (h p hp q hq).resolve_left hne1
    refine Or.inr ⟨p.2, fun u hu ↦ ?_⟩
    by_contra hu2
    have hup1 : u.1 = p.1 := (h u hu p hp).resolve_right hu2
    have huq1 : u.1 = q.1 := (h u hu q hq).resolve_right (hpq2 ▸ hu2)
    exact hne1 (hup1.symm.trans huq1)

private lemma conflict_rep {n k : ℕ} (hk : 2 ≤ k) {A B : Finset (Fin n)}
    (ha : A.card = k - 1) (hb : B.card = k - 1) (hne : A ≠ B)
    (hconf : ¬ (A ∩ B).card + 2 < k) :
    ∃ a ∈ A, ∃ x, x ∉ A ∧ A \ B = {a} ∧ B \ A = {x} ∧ B = insert x (A.erase a) := by
  have hi := shared_k_sub_two hk ha hb hne hconf
  have hAB_card : (A \ B).card = 1 := by
    have h1 : A \ B = A \ (A ∩ B) := by ext y; simp
    rw [h1, card_sdiff_of_subset inter_subset_left, ha, hi]; omega
  have hBA_card : (B \ A).card = 1 := by
    have h1 : B \ A = B \ (A ∩ B) := by ext y; simp
    rw [h1, card_sdiff_of_subset inter_subset_right, hb, hi]; omega
  obtain ⟨a, ha1⟩ := card_eq_one.mp hAB_card
  obtain ⟨x, hx1⟩ := card_eq_one.mp hBA_card
  have haA : a ∈ A := (mem_sdiff.mp (ha1 ▸ mem_singleton_self a)).1
  have hxB : x ∈ B := (mem_sdiff.mp (hx1 ▸ mem_singleton_self x)).1
  have hxnA : x ∉ A := (mem_sdiff.mp (hx1 ▸ mem_singleton_self x)).2
  have hanB : a ∉ B := (mem_sdiff.mp (ha1 ▸ mem_singleton_self a)).2
  refine ⟨a, haA, x, hxnA, ha1, hx1, ?_⟩
  ext y
  simp only [mem_insert, mem_erase]
  constructor
  · intro hyB
    by_cases hyA : y ∈ A
    · refine Or.inr ⟨fun hya ↦ hanB (hya ▸ hyB), hyA⟩
    · left
      have : y ∈ B \ A := mem_sdiff.mpr ⟨hyB, hyA⟩
      rw [hx1, mem_singleton] at this
      exact this
  · rintro (rfl | ⟨hya, hyA⟩)
    · exact hxB
    · by_contra hynB
      have : y ∈ A \ B := mem_sdiff.mpr ⟨hyA, hynB⟩
      rw [ha1, mem_singleton] at this
      exact hya this

/-! ## Section 1: Small-Packing Lemma (`r ≥ 3`, `t ≤ 3` → `τ ≤ r * t`) -/

/-- Pairing tips in `S ⊆ complSet A` covers `{insert x (A.erase a0) | x ∈ S}` using `k`-sets
of total count `C.card` with `2 * C.card ≤ S.card + 1`. -/
private lemma cover_erase_star {n k : ℕ} (hk : 2 ≤ k) {A : Finset (Fin n)} (hA : A.card = k - 1)
    {a0 : Fin n} (ha0 : a0 ∈ A) (S : Finset (Fin n)) (hS : S ⊆ complSet A) :
    ∃ C : Finset (Finset (Fin n)),
      (∀ Q ∈ C, Q.card = k) ∧
      (∀ x ∈ S, ∃ Q ∈ C, insert x (A.erase a0) ⊆ Q) ∧
      2 * C.card ≤ S.card + 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩
    rcases (S.erase x).eq_empty_or_nonempty with h1 | ⟨y, hy⟩
    · have hxnA : x ∉ A := mem_complSet.mp (hS hx)
      refine ⟨{insert x A}, ?_, ?_, ?_⟩
      · intro Q hQ
        rw [mem_singleton.mp hQ, card_insert_of_notMem hxnA, hA]; omega
      · intro z hz
        have hzx : z = x := by
          by_contra hne
          have : z ∈ S.erase x := mem_erase.mpr ⟨hne, hz⟩
          rw [h1] at this; simp at this
        rw [hzx]
        exact ⟨insert x A, mem_singleton_self _, insert_subset_insert x (erase_subset a0 A)⟩
      · rw [card_singleton]
        have : 1 ≤ S.card := card_pos.mpr ⟨x, hx⟩
        omega
    · have hxy : y ≠ x := (mem_erase.mp hy).1
      have hyS : y ∈ S := (mem_erase.mp hy).2
      have hxnA : x ∉ A := mem_complSet.mp (hS hx)
      have hynA : y ∉ A := mem_complSet.mp (hS hyS)
      let S' := (S.erase x).erase y
      have hS'sub : S' ⊂ S := (erase_ssubset hy).trans (erase_ssubset hx)
      have hS'card : S'.card + 2 = S.card := by
        unfold S'
        rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hy, card_erase_add_one hx]
      obtain ⟨C', hC'u, hC'cov, hC'sz⟩ := ih S' hS'sub (hS'sub.1.trans hS)
      let Qxy : Finset (Fin n) := insert x (insert y (A.erase a0))
      have hQxy : Qxy.card = k := by
        have h1 : x ∉ insert y (A.erase a0) := by
          intro h; rcases mem_insert.mp h with h' | h'
          · exact hxy h'.symm
          · exact hxnA (mem_erase.mp h').2
        have h2 : y ∉ A.erase a0 := fun h ↦ hynA (mem_erase.mp h).2
        unfold Qxy
        rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_erase_of_mem ha0, hA]
        omega
      refine ⟨insert Qxy C', ?_, ?_, ?_⟩
      · intro Q hQ
        rcases mem_insert.mp hQ with rfl | hQ'
        · exact hQxy
        · exact hC'u Q hQ'
      · intro z hz
        by_cases hzx : z = x
        · rw [hzx]
          refine ⟨Qxy, mem_insert_self _ _, ?_⟩
          exact insert_subset_insert x (subset_insert y (A.erase a0))
        by_cases hzy : z = y
        · rw [hzy]
          refine ⟨Qxy, mem_insert_self _ _, ?_⟩
          exact subset_insert x (insert y (A.erase a0))
        obtain ⟨Q, hQ, hsub⟩ := hC'cov z (mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hz⟩⟩)
        exact ⟨Q, mem_insert_of_mem hQ, hsub⟩
      · have := card_insert_le Qxy C'
        omega

/-- Any common conflicting neighbor `X` of two distinct packing members `A, B` forces
`(B \ A).card = 2` and `X ⊆ insert x A` for some `x ∈ B \ A`. -/
private lemma common_neighbor_in_sdiff {n k : ℕ} (hk : 2 ≤ k) {A B X : Finset (Fin n)}
    (hA : A.card = k - 1) (hB : B.card = k - 1) (hX : X.card = k - 1)
    (_hAB : A ≠ B) (hpack : (A ∩ B).card + 2 < k)
    (hXA : X ≠ A) (hcA : ¬ (A ∩ X).card + 2 < k)
    (hXB : X ≠ B) (hcB : ¬ (B ∩ X).card + 2 < k) :
    (B \ A).card = 2 ∧ ∃ x ∈ B \ A, X ⊆ insert x A := by
  have hiA := shared_k_sub_two hk hA hX hXA.symm hcA
  have hiB := shared_k_sub_two hk hB hX hXB.symm hcB
  have hsubU : (A ∩ X) ∪ (B ∩ X) ⊆ X := union_subset inter_subset_right inter_subset_right
  have hsubI : (A ∩ X) ∩ (B ∩ X) ⊆ A ∩ B := by
    intro y hy
    obtain ⟨h1, h2⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩
  have hu := card_union_add_card_inter (A ∩ X) (B ∩ X)
  have hleU := card_le_card hsubU
  have hleI := card_le_card hsubI
  have hABi : (A ∩ B).card = k - 3 := by omega
  have hBsd : (B \ A).card = 2 := by
    have h1 : B \ A = B \ (A ∩ B) := by ext y; simp
    rw [h1, card_sdiff_of_subset inter_subset_right, hB, hABi]; omega
  obtain ⟨a, _, x, hxnA, _, _, hXeq⟩ := conflict_rep hk hA hX hXA.symm hcA
  have hxB : x ∈ B := by
    by_contra hxnB
    have hXBsub : B ∩ X ⊆ A ∩ B := by
      intro y hy
      obtain ⟨hyB, hyX⟩ := mem_inter.mp hy
      rw [hXeq, mem_insert] at hyX
      rcases hyX with rfl | hyA
      · exact False.elim (hxnB hyB)
      · exact mem_inter.mpr ⟨(mem_erase.mp hyA).2, hyB⟩
    have := card_le_card hXBsub
    omega
  refine ⟨hBsd, x, mem_sdiff.mpr ⟨hxB, hxnA⟩, ?_⟩
  rw [hXeq]
  exact insert_subset_insert x (erase_subset a A)

/-- For any `P` with `P.card ≤ 3`, every unordered pair in `P` can be assigned to one of its
endpoints so each member of `P` receives at most one partner. -/
private lemma directed_partner_assignment {α : Type*} [DecidableEq α] (P : Finset α)
    (hP : P.card ≤ 3) :
    ∃ partner : α → Option α,
      (∀ A ∈ P, ∀ B, partner A = some B → B ∈ P ∧ B ≠ A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → partner A = some B ∨ partner B = some A) := by
  rcases show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 by omega with
      h0 | h1 | h2 | h3
  · refine ⟨fun _ ↦ none, fun _ _ _ h ↦ by simp at h, fun A hA ↦ ?_⟩
    rw [card_eq_zero.mp h0] at hA; simp at hA
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    refine ⟨fun _ ↦ none, fun _ _ _ h ↦ by simp at h, fun A hA B hB hne ↦ ?_⟩
    exact False.elim (hne ((mem_singleton.mp hA).trans (mem_singleton.mp hB).symm))
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    refine ⟨fun x ↦ if x = a then some b else none, ?_, ?_⟩
    · intro A _ B h
      dsimp only at h
      split_ifs at h with hAa
      subst hAa; injection h with hBb; subst hBb; exact ⟨by simp, hab.symm⟩
    · intro A hA B hB hne
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact False.elim (hne rfl)
      · left; simp
      · right; simp
      · exact False.elim (hne rfl)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h3
    refine ⟨fun x ↦ if x = a then some b else if x = b then some c else some a, ?_, ?_⟩
    · intro A hA B h
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by simp, hab.symm⟩
      · simp only [hab.symm, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by simp, hbc.symm⟩
      · simp only [hac.symm, hbc.symm, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨by simp, hac⟩
    · intro A hA B hB hne
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · left; simp
      · right; simp [hac.symm, hbc.symm]
      · right; simp
      · exact False.elim (hne rfl)
      · left; simp [hab.symm]
      · left; simp [hac.symm, hbc.symm]
      · right; simp [hab.symm]
      · exact False.elim (hne rfl)

/-- **Small-Packing Lemma (`r ≥ 3`, `t ≤ 3` → `∃ C, Covers k C G ∧ C.card ≤ r * t`):**
For any `r ≥ 3`, `k ≥ 2`, and `(k - 1)`-uniform family `G` on `Fin (r + k)` with packing bound
`t ≤ 3`, every `A` in a maximum packing `P` gets a local cover of size at most
`max 3 (2 + r / 2) ≤ r`, covering `A`, all private neighbors of `A`, and all common neighbors of
`A` and its assigned partner. -/
theorem small_packing_cover_bound {r k t : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (ht3 : t ≤ 3)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ C.card ≤ r * t := by
  obtain ⟨P, hPG, hPpack, hPmax⟩ := exists_max_packing k G
  have hPt : P.card ≤ t := ht P hPG hPpack
  obtain ⟨partner, hpart_mem, hpart_cov⟩ := directed_partner_assignment P (by omega)
  let conflict (A B : Finset (Fin (r + k))) : Prop := A ≠ B ∧ ¬ (A ∩ B).card + 2 < k
  let priv (A : Finset (Fin (r + k))) : Finset (Finset (Fin (r + k))) :=
    (G \ P).filter fun X ↦ conflict A X ∧ ∀ A' ∈ P, A' ≠ A → ¬ conflict A' X
  -- Construct a local cover `C_A` of size `≤ r` for each `A ∈ P`.
  have hlocal (A : P) :
      ∃ CA : Finset (Finset (Fin (r + k))),
        (∀ Q ∈ CA, Q.card = k) ∧
        CA.card ≤ r ∧
        (∃ Q ∈ CA, A.val ⊆ Q) ∧
        (∀ X ∈ priv A.val, ∃ Q ∈ CA, X ⊆ Q) ∧
        (∀ B, partner A.val = some B → ∀ X ∈ G, conflict A.val X → conflict B X →
          ∃ Q ∈ CA, X ⊆ Q) := by
    have hAG : A.val ∈ G := hPG A.property
    have hAc : A.val.card = k - 1 := hG A.val hAG
    have hcAc : (complSet A.val).card = r + 1 := by rw [complSet_card, hAc]; omega
    -- Choose a 2-element subset `U ⊆ complSet A.val` (`B \ A.val` if partner `B` has `|B \ A| = 2`).
    have hUex : ∃ U : Finset (Fin (r + k)), U ⊆ complSet A.val ∧ U.card = 2 ∧
        (∀ B, partner A.val = some B → (B \ A.val).card = 2 → U = B \ A.val) := by
      cases hp : partner A.val with
      | none =>
        obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (show 2 ≤ (complSet A.val).card by omega)
        exact ⟨U, hUs, hUc, fun _ h ↦ by simp at h⟩
      | some B =>
        by_cases h2 : (B \ A.val).card = 2
        · refine ⟨B \ A.val, ?_, h2, fun B' h' _ ↦ by injection h' with e; rw [e]⟩
          intro x hx; exact mem_complSet.mpr (mem_sdiff.mp hx).2
        · obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (show 2 ≤ (complSet A.val).card by omega)
          exact ⟨U, hUs, hUc, fun B' h' h2' ↦ by injection h' with e; subst e; exact False.elim (h2 h2')⟩
    obtain ⟨U, hUsub, hUcard, hUpart⟩ := hUex
    let Csh : Finset (Finset (Fin (r + k))) := U.image fun x ↦ insert x A.val
    have hCsh_card : Csh.card ≤ 2 := card_image_le.trans (by omega)
    have hCsh_unif : ∀ Q ∈ Csh, Q.card = k := by
      intro Q hQ
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp hQ
      rw [card_insert_of_notMem (mem_complSet.mp (hUsub hxU)), hAc]; omega
    have hCsh_covA : ∃ Q ∈ Csh, A.val ⊆ Q := by
      obtain ⟨x, hxU⟩ := card_pos.mp (show 0 < U.card by omega)
      exact ⟨insert x A.val, mem_image_of_mem _ hxU, subset_insert x A.val⟩
    have hCsh_covPart : ∀ B, partner A.val = some B → ∀ X ∈ G, conflict A.val X → conflict B X →
        ∃ Q ∈ Csh, X ⊆ Q := by
      intro B hpartB X hXG hcA hcB
      obtain ⟨hBP, hBneA⟩ := hpart_mem A.val A.property B hpartB
      have hABpack : (A.val ∩ B).card + 2 < k := hPpack A.val A.property B hBP hBneA.symm
      obtain ⟨hB2, x, hxBA, hXsub⟩ := common_neighbor_in_sdiff hk hAc (hG B (hPG hBP)) (hG X hXG)
        hBneA.symm hABpack hcA.1.symm hcA.2 hcB.1.symm hcB.2
      have hxU : x ∈ U := by rw [hUpart B hpartB hB2]; exact hxBA
      exact ⟨insert x A.val, mem_image_of_mem _ hxU, hXsub⟩
    -- Now cover `priv A.val` at additional cost at most `r - 2`.
    rcases (priv A.val).eq_empty_or_nonempty with hpriv0 | hpriv_ne
    · refine ⟨Csh, hCsh_unif, by omega, hCsh_covA, fun X hX ↦ by rw [hpriv0] at hX; simp at hX,
        hCsh_covPart⟩
    -- Every two distinct members of `priv A.val` conflict (else 2-for-1 improves `P`).
    have hpriv_clique : ∀ X₁ ∈ priv A.val, ∀ X₂ ∈ priv A.val, X₁ ≠ X₂ → conflict X₁ X₂ := by
      intro X₁ hX₁ X₂ hX₂ hne
      by_contra hnc
      have hX₁_lt : (X₁ ∩ X₂).card + 2 < k := by unfold conflict at hnc; push Not at hnc; exact hnc hne
      obtain ⟨hX₁GP, _, hX₁only⟩ := mem_filter.mp hX₁
      obtain ⟨hX₂GP, _, hX₂only⟩ := mem_filter.mp hX₂
      obtain ⟨hX₁G, hX₁nP⟩ := mem_sdiff.mp hX₁GP
      obtain ⟨hX₂G, hX₂nP⟩ := mem_sdiff.mp hX₂GP
      let P' := insert X₁ (insert X₂ (P.erase A.val))
      have hP'G : P' ⊆ G := by
        intro Y hY
        rcases mem_insert.mp hY with rfl | hY1
        · exact hX₁G
        · rcases mem_insert.mp hY1 with rfl | hY2
          · exact hX₂G
          · exact hPG (mem_erase.mp hY2).2
      have hP'pack : Packing k P' := by
        intro Y hY Z hZ hYZ
        rcases mem_insert.mp hY with rfl | hY1 <;> rcases mem_insert.mp hZ with rfl | hZ1
        · exact False.elim (hYZ rfl)
        · rcases mem_insert.mp hZ1 with rfl | hZ2
          · exact hX₁_lt
          · obtain ⟨hZA, hZP⟩ := mem_erase.mp hZ2
            have hnc' := hX₁only Z hZP hZA; unfold conflict at hnc'; push Not at hnc'
            rw [inter_comm]; exact hnc' (fun h ↦ hX₁nP (h ▸ hZP))
        · rcases mem_insert.mp hY1 with rfl | hY2
          · rw [inter_comm]; exact hX₁_lt
          · obtain ⟨hYA, hYP⟩ := mem_erase.mp hY2
            have hnc' := hX₁only Y hYP hYA; unfold conflict at hnc'; push Not at hnc'
            exact hnc' (fun h ↦ hX₁nP (h ▸ hYP))
        · rcases mem_insert.mp hY1 with rfl | hY2 <;> rcases mem_insert.mp hZ1 with rfl | hZ2
          · exact False.elim (hYZ rfl)
          · obtain ⟨hZA, hZP⟩ := mem_erase.mp hZ2
            have hnc' := hX₂only Z hZP hZA; unfold conflict at hnc'; push Not at hnc'
            rw [inter_comm]; exact hnc' (fun h ↦ hX₂nP (h ▸ hZP))
          · obtain ⟨hYA, hYP⟩ := mem_erase.mp hY2
            have hnc' := hX₂only Y hYP hYA; unfold conflict at hnc'; push Not at hnc'
            exact hnc' (fun h ↦ hX₂nP (h ▸ hYP))
          · exact hPpack Y (mem_erase.mp hY2).2 Z (mem_erase.mp hZ2).2 hYZ
      have hX₂nE : X₂ ∉ P.erase A.val := fun h ↦ hX₂nP (mem_erase.mp h).2
      have hX₁nE : X₁ ∉ insert X₂ (P.erase A.val) := by
        intro h; rcases mem_insert.mp h with h1 | h2
        · exact hne h1
        · exact hX₁nP (mem_erase.mp h2).2
      have hP'card : P'.card = P.card + 1 := by
        unfold P'; rw [card_insert_of_notMem hX₁nE, card_insert_of_notMem hX₂nE]
        have := card_erase_add_one A.property; omega
      have := hPmax P' hP'G hP'pack; omega
    -- Represent each `X ∈ priv A.val` as `(a_X, x_X) ∈ A.val × complSet A.val`.
    have hexist (X : priv A.val) :
        ∃ p : Fin (r + k) × Fin (r + k),
          p.1 ∈ A.val ∧ p.2 ∉ A.val ∧ X.val = insert p.2 (A.val.erase p.1) := by
      have hX := mem_filter.mp X.property
      obtain ⟨a, haA, x, hxnA, _, _, hXeq⟩ := conflict_rep hk hAc (hG X.val (mem_sdiff.mp hX.1).1)
        hX.2.1.1 hX.2.1.2
      exact ⟨(a, x), haA, hxnA, hXeq⟩
    choose φ hφ1 hφ2 hφeq using hexist
    let S : Finset (Fin (r + k) × Fin (r + k)) := (univ : Finset (priv A.val)).image φ
    have hSne : S.Nonempty := by
      obtain ⟨X0, hX0⟩ := hpriv_ne
      exact ⟨φ ⟨X0, hX0⟩, mem_image_of_mem φ (mem_univ _)⟩
    have hSstar : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 ∨ p.2 = q.2 := by
      intro p hp q hq
      obtain ⟨X₁, _, rfl⟩ := mem_image.mp hp
      obtain ⟨X₂, _, rfl⟩ := mem_image.mp hq
      by_cases hX : X₁ = X₂
      · left; rw [hX]
      · by_contra hboth; push Not at hboth; obtain ⟨hne1, hne2⟩ := hboth
        have hconf := hpriv_clique X₁.val X₁.property X₂.val X₂.property (fun h ↦ hX (Subtype.ext h))
        have hsubU : insert (φ X₁).2 (insert (φ X₂).2 A.val) ⊆ X₁.val ∪ X₂.val := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy1
          · exact mem_union_left _ (by rw [hφeq X₁]; exact mem_insert_self _ _)
          · rcases mem_insert.mp hy1 with rfl | hyA
            · exact mem_union_right _ (by rw [hφeq X₂]; exact mem_insert_self _ _)
            · by_cases hya : y = (φ X₁).1
              · refine mem_union_right _ ?_
                rw [hφeq X₂]; exact mem_insert_of_mem (mem_erase.mpr ⟨hya ▸ hne1, hyA⟩)
              · refine mem_union_left _ ?_
                rw [hφeq X₁]; exact mem_insert_of_mem (mem_erase.mpr ⟨hya, hyA⟩)
        have h1 : (φ X₁).2 ∉ insert (φ X₂).2 A.val := by
          intro h; rcases mem_insert.mp h with h1 | h2
          · exact hne2 h1
          · exact hφ2 X₁ h2
        have hc := card_le_card hsubU
        rw [card_insert_of_notMem h1, card_insert_of_notMem (hφ2 X₂), hAc] at hc
        have hX₁G := (mem_sdiff.mp (mem_filter.mp X₁.property).1).1
        have hX₂G := (mem_sdiff.mp (mem_filter.mp X₂.property).1).1
        have hi := shared_k_sub_two hk (hG X₁.val hX₁G) (hG X₂.val hX₂G) hconf.1 hconf.2
        have hu := card_union_add_card_inter X₁.val X₂.val
        rw [hG X₁.val hX₁G, hG X₂.val hX₂G, hi] at hu
        omega
    rcases pair_star_or_col S hSne hSstar with ⟨a0, ha0⟩ | ⟨x0, hx0⟩
    · -- Common deleted vertex `a0 ∈ A.val`: tips in `U` are already covered by `Csh`; pair `complSet A.val \ U`.
      obtain ⟨X0, hX0⟩ := hpriv_ne
      have ha0A : a0 ∈ A.val := by
        have : (φ ⟨X0, hX0⟩).1 = a0 := ha0 _ (mem_image_of_mem φ (mem_univ _))
        exact this ▸ hφ1 ⟨X0, hX0⟩
      obtain ⟨Cpr, hCpr_u, hCpr_cov, hCpr_sz⟩ :=
        cover_erase_star hk hAc ha0A (complSet A.val \ U) sdiff_subset
      have hrem_card : (complSet A.val \ U).card = r - 1 := by
        rw [card_sdiff_of_subset hUsub, hcAc, hUcard]; omega
      refine ⟨Csh ∪ Cpr, ?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ; rcases mem_union.mp hQ with h1 | h2
        · exact hCsh_unif Q h1
        · exact hCpr_u Q h2
      · have hcu := card_union_le Csh Cpr
        omega
      · obtain ⟨Q, hQ, hs⟩ := hCsh_covA; exact ⟨Q, mem_union_left Cpr hQ, hs⟩
      · intro X hX
        have haX : (φ ⟨X, hX⟩).1 = a0 := ha0 _ (mem_image_of_mem φ (mem_univ _))
        have hXeq : X = insert (φ ⟨X, hX⟩).2 (A.val.erase a0) := by
          have := hφeq ⟨X, hX⟩; rwa [haX] at this
        by_cases hxU : (φ ⟨X, hX⟩).2 ∈ U
        · refine ⟨insert (φ ⟨X, hX⟩).2 A.val, mem_union_left Cpr (mem_image_of_mem _ hxU), ?_⟩
          conv_lhs => rw [hXeq]
          exact insert_subset_insert _ (erase_subset a0 A.val)
        · have hxrem : (φ ⟨X, hX⟩).2 ∈ complSet A.val \ U :=
            mem_sdiff.mpr ⟨mem_complSet.mpr (hφ2 ⟨X, hX⟩), hxU⟩
          obtain ⟨Q, hQ, hs⟩ := hCpr_cov _ hxrem
          exact ⟨Q, mem_union_right Csh hQ, hXeq ▸ hs⟩
      · intro B hpartB X hXG hcA hcB
        obtain ⟨Q, hQ, hs⟩ := hCsh_covPart B hpartB X hXG hcA hcB
        exact ⟨Q, mem_union_left Cpr hQ, hs⟩
    · -- Common added vertex `x0 ∉ A.val`: one `k`-set `insert x0 A.val` covers all of `priv A.val`.
      obtain ⟨X0, hX0⟩ := hpriv_ne
      have hx0nA : x0 ∉ A.val := by
        have : (φ ⟨X0, hX0⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
        exact this ▸ hφ2 ⟨X0, hX0⟩
      have hQx0 : (insert x0 A.val).card = k := by rw [card_insert_of_notMem hx0nA, hAc]; omega
      refine ⟨insert (insert x0 A.val) Csh, ?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ; rcases mem_insert.mp hQ with rfl | hQ'
        · exact hQx0
        · exact hCsh_unif Q hQ'
      · have := card_insert_le (insert x0 A.val) Csh; omega
      · obtain ⟨Q, hQ, hs⟩ := hCsh_covA; exact ⟨Q, mem_insert_of_mem hQ, hs⟩
      · intro X hX
        have hxX : (φ ⟨X, hX⟩).2 = x0 := hx0 _ (mem_image_of_mem φ (mem_univ _))
        have hXeq : X = insert x0 (A.val.erase (φ ⟨X, hX⟩).1) := by
          have := hφeq ⟨X, hX⟩; rwa [hxX] at this
        refine ⟨insert x0 A.val, mem_insert_self _ _, ?_⟩
        rw [hXeq]; exact insert_subset_insert x0 (erase_subset _ A.val)
      · intro B hpartB X hXG hcA hcB
        obtain ⟨Q, hQ, hs⟩ := hCsh_covPart B hpartB X hXG hcA hcB
        exact ⟨Q, mem_insert_of_mem hQ, hs⟩
  choose fC hfCu hfCcard hfCcovA hfCcovPriv hfCcovPart using hlocal
  refine ⟨(univ : Finset P).biUnion fC, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨A, _, hQA⟩ := mem_biUnion.mp hQ
    exact hfCu A Q hQA
  · intro X hXG
    by_cases hXP : X ∈ P
    · obtain ⟨Q, hQ, hs⟩ := hfCcovA ⟨X, hXP⟩
      exact ⟨Q, mem_biUnion.mpr ⟨⟨X, hXP⟩, mem_univ _, hQ⟩, hs⟩
    · -- `X ∈ G \ P` must conflict with at least one member of `P`.
      have hne : (P.filter fun A ↦ conflict A X).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hP'pack : Packing k (insert X P) := by
          intro Y hY Z hZ hYZ
          rcases mem_insert.mp hY with hYX | hYP <;> rcases mem_insert.mp hZ with hZX | hZP
          · exact False.elim (hYZ (hYX.trans hZX.symm))
          · subst hYX
            have hnot : Z ∉ P.filter fun A ↦ conflict A Y := by rw [hempty]; simp
            have hnc : ¬ conflict Z Y := fun hc ↦ hnot (mem_filter.mpr ⟨hZP, hc⟩)
            unfold conflict at hnc; push Not at hnc; rw [inter_comm]; exact hnc hYZ.symm
          · subst hZX
            have hnot : Y ∉ P.filter fun A ↦ conflict A Z := by rw [hempty]; simp
            have hnc : ¬ conflict Y Z := fun hc ↦ hnot (mem_filter.mpr ⟨hYP, hc⟩)
            unfold conflict at hnc; push Not at hnc; exact hnc hYZ
          · exact hPpack Y hYP Z hZP hYZ
        have hle := hPmax (insert X P) (insert_subset hXG hPG) hP'pack
        rw [card_insert_of_notMem hXP] at hle; omega
      rcases show (P.filter fun A ↦ conflict A X).card = 1 ∨
          2 ≤ (P.filter fun A ↦ conflict A X).card by
            have := card_pos.mpr hne; omega with h1 | h2
      · obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
        obtain ⟨hAP, hcAX⟩ := mem_filter.mp (hAeq ▸ mem_singleton_self A)
        have hXpriv : X ∈ priv A := by
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hXG, hXP⟩, hcAX, fun A' hA'P hneA hcA'X ↦ ?_⟩
          have : A' ∈ P.filter fun Y ↦ conflict Y X := mem_filter.mpr ⟨hA'P, hcA'X⟩
          rw [hAeq, mem_singleton] at this; exact hneA this
        obtain ⟨Q, hQ, hs⟩ := hfCcovPriv ⟨A, hAP⟩ X hXpriv
        exact ⟨Q, mem_biUnion.mpr ⟨⟨A, hAP⟩, mem_univ _, hQ⟩, hs⟩
      · obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < (P.filter fun A ↦ conflict A X).card)
        obtain ⟨hAP, hcAX⟩ := mem_filter.mp hA
        obtain ⟨hBP, hcBX⟩ := mem_filter.mp hB
        rcases hpart_cov A hAP B hBP hAB with hABp | hBAp
        · obtain ⟨Q, hQ, hs⟩ := hfCcovPart ⟨A, hAP⟩ B hABp X hXG hcAX hcBX
          exact ⟨Q, mem_biUnion.mpr ⟨⟨A, hAP⟩, mem_univ _, hQ⟩, hs⟩
        · obtain ⟨Q, hQ, hs⟩ := hfCcovPart ⟨B, hBP⟩ A hBAp X hXG hcBX hcAX
          exact ⟨Q, mem_biUnion.mpr ⟨⟨B, hBP⟩, mem_univ _, hQ⟩, hs⟩
  · calc ((univ : Finset P).biUnion fC).card
        ≤ ∑ A : P, (fC A).card := card_biUnion_le
      _ ≤ ∑ _A : P, r := sum_le_sum fun A _ ↦ hfCcard A
      _ = P.card * r := by simp
      _ ≤ t * r := Nat.mul_le_mul_right r hPt
      _ = r * t := Nat.mul_comm t r

/-- Erdős #719 holds whenever `r ≥ 3`, `k ≥ 1`, and the clique-packing number is at most `3`. -/
theorem erdos_719_of_packing_le_three {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    {H : Finset (Finset (Fin (r + k)))} (hH : H.IsUniform r)
    (ht3 : PackingBound k (uncovered r k H) 3) :
    ∃ D : Finset (Finset (Fin (r + k))),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber (r + k) r (r + 1) := by
  rcases show k = 1 ∨ 2 ≤ k by omega with rfl | hk2
  · exact erdos_719_codim_one r (by omega) H hH
  · refine exists_decomp_of_cover_bound hk hH fun t ht ↦ ?_
    have hmin : PackingBound k (uncovered r k H) (min t 3) :=
      fun P hP hPp ↦ le_min (ht P hP hPp) (ht3 P hP hPp)
    obtain ⟨C, hC, hc⟩ := small_packing_cover_bound hr hk2 (min_le_right t 3)
      (uncovered_isUniform H) hmin
    have : r * min t 3 ≤ r * t := Nat.mul_le_mul_left r (min_le_left t 3)
    exact ⟨C, hC, hc.trans this⟩

/-! ## Section 2: Gallai Factor-Critical Lemma & Even-`r` Matching `+ L/6` Bonus -/

section MatchingGallai

variable {V : Type*} [DecidableEq V]

/-- `ReachableIn adj d u v` means `v` is reachable from `u` in `d` `adj`-steps. -/
inductive ReachableIn (adj : V → V → Prop) : ℕ → V → V → Prop
  | refl (u : V) : ReachableIn adj 0 u u
  | step {d : ℕ} {u z v : V} : adj u z → ReachableIn adj d z v → ReachableIn adj (d + 1) u v

omit [DecidableEq V] in
private lemma reachableIn_trans {adj : V → V → Prop} {d₁ d₂ : ℕ} {u v w : V}
    (h1 : ReachableIn adj d₁ u v) (h2 : ReachableIn adj d₂ v w) :
    ReachableIn adj (d₁ + d₂) u w := by
  induction h1 with
  | refl _ => simpa using h2
  | step hadj _ ih =>
    rw [Nat.succ_add]
    exact ReachableIn.step hadj (ih h2)

omit [DecidableEq V] in
private lemma reachableIn_symm {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u)
    {d : ℕ} {u v : V} (h : ReachableIn adj d u v) : ReachableIn adj d v u := by
  induction h with
  | refl _ => exact ReachableIn.refl _
  | step hadj _ ih =>
    have h1 : ReachableIn adj 1 _ _ := ReachableIn.step (hsym _ _ hadj) (ReachableIn.refl _)
    exact reachableIn_trans ih h1

/-- A matching on a finite vertex set `S` represented as a partial involution `f : V → V`
supported on `S` (`f v = v` means unmatched; `f v ≠ v` pairs `v` with an adjacent `f v ∈ S`). -/
def IsMatchingOn (S : Finset V) (adj : V → V → Prop) (f : V → V) : Prop :=
  (∀ v, f (f v) = v) ∧
  (∀ v, v ∉ S → f v = v) ∧
  (∀ v, f v ≠ v → v ∈ S ∧ f v ∈ S ∧ adj v (f v))

/-- The set of vertices in `S` matched by `f`. -/
def matchedOn (S : Finset V) (f : V → V) : Finset V :=
  S.filter fun v ↦ f v ≠ v

/-- `f` is a maximum matching on `(S, adj)`. -/
def IsMaxMatchingOn (S : Finset V) (adj : V → V → Prop) (f : V → V) : Prop :=
  IsMatchingOn S adj f ∧
    ∀ g, IsMatchingOn S adj g → (matchedOn S g).card ≤ (matchedOn S f).card

private lemma matchedOn_even (S : Finset V) {adj : V → V → Prop} {f : V → V}
    (hf : IsMatchingOn S adj f) : Even (matchedOn S f).card := by
  have hinvol : ∀ v ∈ matchedOn S f, f v ∈ matchedOn S f ∧ f v ≠ v ∧ f (f v) = v := by
    intro v hv
    have hne : f v ≠ v := (mem_filter.mp hv).2
    have hfvS : f v ∈ S := (hf.2.2 v hne).2.1
    refine ⟨mem_filter.mpr ⟨hfvS, fun h ↦ hne (by rw [hf.1 v] at h; exact h.symm)⟩, hne, hf.1 v⟩
  -- Strong induction on subsets `T ⊆ matchedOn S f` closed under `f`.
  suffices ∀ T : Finset V, T ⊆ matchedOn S f → (∀ v ∈ T, f v ∈ T) → Even T.card by
    exact this (matchedOn S f) (Subset.refl _) (fun v hv ↦ (hinvol v hv).1)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hTsub hTclosed
    rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨0, rfl⟩
    have hfv : f v ∈ T := hTclosed v hv
    have hne : f v ≠ v := (hinvol v (hTsub hv)).2.1
    have hfv' : f v ∈ T.erase v := mem_erase.mpr ⟨hne, hfv⟩
    let T' := (T.erase v).erase (f v)
    have hT'sub : T' ⊂ T := (erase_ssubset hfv').trans (erase_ssubset hv)
    have hT'card : T'.card + 2 = T.card := by
      unfold T'
      rw [show 2 = 1 + 1 from rfl, ← Nat.add_assoc, card_erase_add_one hfv', card_erase_add_one hv]
    have hT'closed : ∀ u ∈ T', f u ∈ T' := by
      intro u hu
      have hu2 := mem_erase.mp hu
      have hu1 := mem_erase.mp hu2.2
      have hfuT : f u ∈ T := hTclosed u hu1.2
      refine mem_erase.mpr ⟨fun h ↦ hu1.1 (by have := congrArg f h; rwa [hf.1, hf.1] at this),
        mem_erase.mpr ⟨fun h ↦ hu2.1 (by have := congrArg f h; rwa [hf.1] at this), hfuT⟩⟩
    obtain ⟨m, hm⟩ := ih T' hT'sub (hT'sub.1.trans hTsub) hT'closed
    exact ⟨m + 1, by omega⟩

private lemma exists_max_matching (S : Finset V) (adj : V → V → Prop) :
    ∃ f, IsMaxMatchingOn S adj f := by
  classical
  let K := (range (S.card + 1)).filter fun m ↦ ∃ f, IsMatchingOn S adj f ∧ (matchedOn S f).card = m
  have h0 : 0 ∈ K := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), id, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ h ↦ False.elim (h rfl)⟩, ?_⟩
    simp [matchedOn]
  obtain ⟨m, hmK, hmax⟩ := exists_max_image K id ⟨0, h0⟩
  obtain ⟨_, f, hf, hfm⟩ := mem_filter.mp hmK
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  have hgK : (matchedOn S g).card ∈ K :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le S _)), g, hg, rfl⟩
  rw [hfm]
  exact hmax _ hgK

/-- Pairing two adjacent unmatched vertices `x, y ∈ S` enlarges a matching by 2. -/
private lemma augment_adjacent {S : Finset V} {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) {f : V → V} (hf : IsMatchingOn S adj f)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y) (hadj : adj x y)
    (hfx : f x = x) (hfy : f y = y) :
    ∃ f', IsMatchingOn S adj f' ∧ (matchedOn S f').card = (matchedOn S f).card + 2 := by
  let f' : V → V := fun v ↦ if v = x then y else if v = y then x else f v
  have hf'_m : IsMatchingOn S adj f' := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      dsimp only [f']
      by_cases hvx : v = x
      · subst hvx; simp [hxy.symm]
      by_cases hvy : v = y
      · subst hvy; simp
      have hfv_x : f v ≠ x := fun h ↦ hvx (by rw [← hfx, ← h, hf.1])
      have hfv_y : f v ≠ y := fun h ↦ hvy (by rw [← hfy, ← h, hf.1])
      simp [hvx, hvy, hfv_x, hfv_y, hf.1 v]
    · intro v hvnS
      have hvx : v ≠ x := fun h ↦ hvnS (h ▸ hxS)
      have hvy : v ≠ y := fun h ↦ hvnS (h ▸ hyS)
      simp [f', hvx, hvy, hf.2.1 v hvnS]
    · intro v hvne
      dsimp only [f'] at hvne ⊢
      by_cases hvx : v = x
      · subst hvx; simp [hxS, hyS, hadj]
      by_cases hvy : v = y
      · rw [hvy]; simp [hxy.symm, hxS, hyS, hsym x y hadj]
      simp only [hvx, hvy, ↓reduceIte] at hvne ⊢
      exact hf.2.2 v hvne
  have hmatch_eq : matchedOn S f' = insert x (insert y (matchedOn S f)) := by
    ext v
    simp only [matchedOn, mem_filter, mem_insert, f']
    constructor
    · rintro ⟨hvS, hvne⟩
      by_cases hvx : v = x
      · exact Or.inl hvx
      by_cases hvy : v = y
      · exact Or.inr (Or.inl hvy)
      simp only [hvx, hvy, ↓reduceIte] at hvne
      exact Or.inr (Or.inr ⟨hvS, hvne⟩)
    · rintro (rfl | rfl | ⟨hvS, hvne⟩)
      · exact ⟨hxS, by simp [hxy.symm]⟩
      · exact ⟨hyS, by simp [hxy.symm, hxy]⟩
      · have hvx : v ≠ x := fun h ↦ hvne (h ▸ hfx)
        have hvy : v ≠ y := fun h ↦ hvne (h ▸ hfy)
        exact ⟨hvS, by simp [hvx, hvy, hvne]⟩
  have hyn : y ∉ matchedOn S f := by simp [matchedOn, hfy]
  have hxn : x ∉ insert y (matchedOn S f) := by simp [matchedOn, hxy, hfx]
  refine ⟨f', hf'_m, ?_⟩
  rw [hmatch_eq, card_insert_of_notMem hxn, card_insert_of_notMem hyn]

omit [DecidableEq V] in
private def altWalk (f₁ f₂ : V → V) (z : V) : ℕ → V
  | 0 => z
  | k + 1 => if k % 2 = 0 then f₁ (altWalk f₁ f₂ z k) else f₂ (altWalk f₁ f₂ z k)

/-- **Alternating-Path Switch Lemma:** Given two maximum matchings `f₁, f₂` on `(S, adj)` where
`f₁ z ≠ z` and `f₂ z = z`, switching `f₁` with `f₂` along the maximal alternating path from `z`
produces a maximum matching `f₁'` that leaves `z` unmatched, matches one previously `f₁`-unmatched
vertex `w ≠ z`, and leaves every other `f₁`-unmatched vertex still unmatched. -/
private lemma switch_expose_vertex {S : Finset V} {adj : V → V → Prop}
    {f₁ f₂ : V → V} (hf₁ : IsMaxMatchingOn S adj f₁) (hf₂ : IsMaxMatchingOn S adj f₂)
    {z : V} (hzS : z ∈ S) (h1z : f₁ z ≠ z) (h2z : f₂ z = z) :
    ∃ f₁' w, IsMaxMatchingOn S adj f₁' ∧ f₁' z = z ∧
      w ≠ z ∧ f₁ w = w ∧ (∀ u, u ≠ w → f₁ u = u → f₁' u = u) := by
  classical
  -- Alternating sequence: `w 0 = z`, `w (2k+1) = f₁ (w (2k))`, `w (2k+2) = f₂ (w (2k+1))`.
  let w : ℕ → V := altWalk f₁ f₂ z
  have hw0 : w 0 = z := rfl
  have hweven (k : ℕ) (hk : Even k) : w (k + 1) = f₁ (w k) := by
    show (if k % 2 = 0 then f₁ (w k) else f₂ (w k)) = f₁ (w k)
    simp [Nat.even_iff.mp hk]
  have hwodd (k : ℕ) (hk : ¬ Even k) : w (k + 1) = f₂ (w k) := by
    show (if k % 2 = 0 then f₁ (w k) else f₂ (w k)) = f₂ (w k)
    have hne : k % 2 ≠ 0 := fun h ↦ hk (Nat.even_iff.mpr h)
    simp [hne]
  -- Prove by contradiction that `w` cannot avoid stopping forever: if `∀ k, w (k + 1) ≠ w k`,
  -- then `w` is injective (impossible since all `w k ∈ S`).
  have hmemS : ∀ k, w k ∈ S := by
    intro k
    induction k with
    | zero => exact hzS
    | succ k ih =>
      by_cases hk : Even k
      · rw [hweven k hk]
        by_cases hne : f₁ (w k) = w k
        · rwa [hne]
        · exact (hf₁.1.2.2 (w k) hne).2.1
      · rw [hwodd k hk]
        by_cases hne : f₂ (w k) = w k
        · rwa [hne]
        · exact (hf₂.1.2.2 (w k) hne).2.1
  -- Show: if `w` never fixes before `m`, then `w` is injective on `0..m`.
  have hprefix_inj : ∀ m, (∀ k < m, w (k + 1) ≠ w k) → ∀ i ≤ m, ∀ j ≤ m, w i = w j → i = j := by
    intro m hnostop
    -- Induct on `j`, proving `∀ i < j, w i ≠ w j`.
    suffices ∀ j ≤ m, ∀ i < j, w i ≠ w j by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (this j hj i hlt hij)
      · rfl
      · exact False.elim (this i hi j hgt hij.symm)
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hjm i hij heq
      have hjm' : j < m := by omega
      have hne_step : w (j + 1) ≠ w j := hnostop j hjm'
      rcases i with _ | i
      · -- `w 0 = w (j + 1)`, i.e. `z = w (j + 1)`.
        rw [hw0] at heq
        by_cases hj : Even j
        · rw [hweven j hj] at heq
          rcases j with _ | j
          · exact h1z (by rw [← hw0]; exact heq.symm)
          · have h1 := congrArg f₁ heq
            rw [hf₁.1.1, ← hw0, ← hweven 0 ⟨0, rfl⟩] at h1
            have : j + 1 ≠ 1 := by
              intro h; rw [h] at hj; exact absurd hj (by decide)
            rcases lt_or_gt_of_ne this with hlt | hgt
            · omega
            · exact ih (by omega) 1 hgt h1
        · rw [hwodd j hj] at heq
          have hj0 : 0 < j := by
            rcases j with _ | j
            · exact False.elim (hj ⟨0, rfl⟩)
            · omega
          have h2 := congrArg f₂ heq
          rw [h2z, hf₂.1.1, ← hw0] at h2
          exact ih (by omega) 0 hj0 h2
      · -- `w (i + 1) = w (j + 1)` with `i < j`.
        by_cases hi : Even i <;> by_cases hj : Even j
        · rw [hweven i hi, hweven j hj] at heq
          have := congrArg f₁ heq; rw [hf₁.1.1, hf₁.1.1] at this
          exact ih (by omega) i (by omega) this
        · -- `i` even, `j` odd: `f₁ (w i) = f₂ (w j)` -> apply `f₂`: `w (i + 2) = w j`!
          have hi1 : ¬ Even (i + 1) := by rcases hi with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
          have h2 := congrArg f₂ heq
          rw [← hwodd (i + 1) hi1, hwodd j hj, hf₂.1.1] at h2
          rcases lt_trichotomy (i + 2) j with hlt | heq2 | hgt
          · exact ih (by omega) (i + 2) hlt h2
          · -- `j = i + 2` contradicts `i` even and `j` odd!
            rcases hi with ⟨t, rfl⟩; exact hj ⟨t + 1, by omega⟩
          · -- `i + 2 > j` with `i < j` means `j = i + 1`, so `w (i + 1) = w (i + 2)` contradicts `hnostop`!
            have hji : j = i + 1 := by omega
            subst hji
            exact hnostop (i + 1) hjm' heq.symm
        · -- `i` odd, `j` even: `f₂ (w i) = f₁ (w j)` -> apply `f₁`: `w (i + 2) = w j`!
          have hi1 : Even (i + 1) := by
            rcases Nat.even_or_odd i with he | ⟨t, rfl⟩
            · exact False.elim (hi he)
            · exact ⟨t + 1, by omega⟩
          have h1 := congrArg f₁ heq
          rw [← hweven (i + 1) hi1, hweven j hj, hf₁.1.1] at h1
          rcases lt_trichotomy (i + 2) j with hlt | heq2 | hgt
          · exact ih (by omega) (i + 2) hlt h1
          · rcases Nat.even_or_odd i with he | ⟨t, rfl⟩
            · exact False.elim (hi he)
            · rcases hj with ⟨s, hs⟩; omega
          · have hji : j = i + 1 := by omega
            subst hji
            exact hnostop (i + 1) hjm' heq.symm
        · rw [hwodd i hi, hwodd j hj] at heq
          have := congrArg f₂ heq; rw [hf₂.1.1, hf₂.1.1] at this
          exact ih (by omega) i (by omega) this
  -- Hence there exists a stopping index `m` with `w (m + 1) = w m`.
  have hex_stop : ∃ m, w (m + 1) = w m := by
    by_contra hall
    push Not at hall
    have hinj := hprefix_inj S.card (fun k _ ↦ hall k)
    have hsub : (range (S.card + 1)).image w ⊆ S := by
      intro v hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv; exact hmemS k
    have hinjOn : Set.InjOn w (range (S.card + 1) : Set ℕ) := by
      intro i hi j hj heq
      exact hinj i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j (Nat.lt_succ_iff.mp (mem_range.mp hj)) heq
    have hle := card_le_card hsub
    rw [card_image_of_injOn hinjOn, card_range] at hle
    omega
  let m := Nat.find hex_stop
  have hm_stop : w (m + 1) = w m := Nat.find_spec hex_stop
  have hm_min : ∀ k < m, w (k + 1) ≠ w k := fun k hk ↦ Nat.find_min hex_stop hk
  have hm_inj := hprefix_inj m hm_min
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, hweven 0 ⟨0, rfl⟩, hw0] at hm_stop
    exact h1z hm_stop
  let P : Finset V := (range (m + 1)).image w
  have hPsub : P ⊆ S := by
    intro v hv; obtain ⟨k, _, rfl⟩ := mem_image.mp hv; exact hmemS k
  have hPcard : P.card = m + 1 := by
    have hinjOn : Set.InjOn w (range (m + 1) : Set ℕ) := by
      intro i hi j hj heq
      exact hm_inj i (Nat.lt_succ_iff.mp (mem_range.mp hi)) j (Nat.lt_succ_iff.mp (mem_range.mp hj)) heq
    rw [card_image_of_injOn hinjOn, card_range]
  -- Both `f₁` and `f₂` map `P` into `P`.
  have hf₁P : ∀ v ∈ P, f₁ v ∈ P := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    by_cases hke : Even k
    · by_cases hkm' : k = m
      · rw [hkm']
        rw [← hweven m (hkm' ▸ hke), hm_stop]
        exact mem_image_of_mem w (mem_range.mpr (by omega))
      · rw [← hweven k hke]
        exact mem_image_of_mem w (mem_range.mpr (by omega))
    · rcases k with _ | k
      · exact False.elim (hke ⟨0, rfl⟩)
      · have hk' : Even k := by
          rcases Nat.even_or_odd k with he | ⟨t, rfl⟩
          · exact he
          · exact False.elim (hke ⟨t + 1, by omega⟩)
        rw [hweven k hk', hf₁.1.1]
        exact mem_image_of_mem w (mem_range.mpr (by omega))
  have hf₂P : ∀ v ∈ P, f₂ v ∈ P := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases k with _ | k
    · rw [hw0, h2z, ← hw0]; exact mem_image_of_mem w (mem_range.mpr (by omega))
    · by_cases hke : Even (k + 1)
      · have hk' : ¬ Even k := by rcases hke with ⟨t, ht⟩; intro ⟨s, hs⟩; omega
        rw [hwodd k hk', hf₂.1.1]
        exact mem_image_of_mem w (mem_range.mpr (by omega))
      · by_cases hkm' : k + 1 = m
        · rw [← hwodd (k + 1) hke, hkm', hm_stop]
          exact mem_image_of_mem w (mem_range.mpr (by omega))
        · rw [← hwodd (k + 1) hke]
          exact mem_image_of_mem w (mem_range.mpr (by omega))
  -- Helper: swapping `g` onto `P` and `h` outside `P` gives a valid matching whenever both preserve `P`.
  have hswap_match (g h : V → V) (hg : IsMatchingOn S adj g) (hh : IsMatchingOn S adj h)
      (hgP : ∀ v ∈ P, g v ∈ P) (hhP : ∀ v ∈ P, h v ∈ P) :
      IsMatchingOn S adj (fun v ↦ if v ∈ P then g v else h v) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ P
      · simp [hv, hgP v hv, hg.1 v]
      · have hhv : h v ∉ P := fun hm ↦ hv (by rw [← hh.1 v]; exact hhP (h v) hm)
        simp [hv, hhv, hh.1 v]
    · intro v hvnS
      have hvnP : v ∉ P := fun hm ↦ hvnS (hPsub hm)
      simp [hvnP, hh.2.1 v hvnS]
    · intro v hvne
      by_cases hv : v ∈ P
      · simp only [hv, ↓reduceIte] at hvne ⊢; exact hg.2.2 v hvne
      · simp only [hv, ↓reduceIte] at hvne ⊢; exact hh.2.2 v hvne
  -- Count `matchedOn S` split into `P` and `S \ P`.
  have hsplit_card (g : V → V) :
      (matchedOn S g).card = (P.filter fun v ↦ g v ≠ v).card + ((S \ P).filter fun v ↦ g v ≠ v).card := by
    have h1 : matchedOn S g = (P.filter fun v ↦ g v ≠ v) ∪ ((S \ P).filter fun v ↦ g v ≠ v) := by
      ext v; simp only [matchedOn, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hvS, hne⟩
        by_cases hvP : v ∈ P
        · exact Or.inl ⟨hvP, hne⟩
        · exact Or.inr ⟨⟨hvS, hvP⟩, hne⟩
      · rintro (⟨hvP, hne⟩ | ⟨⟨hvS, _⟩, hne⟩)
        · exact ⟨hPsub hvP, hne⟩
        · exact ⟨hvS, hne⟩
    rw [h1, card_union_of_disjoint]
    rw [disjoint_left]; intro v h1 h2
    exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
  -- Show `m` must be even (if `m` were odd, putting `f₁` on `P` improves `f₂` by `+2`!).
  have hm_even : Even m := by
    by_contra hodd
    let f₂' : V → V := fun v ↦ if v ∈ P then f₁ v else f₂ v
    have hf₂' : IsMatchingOn S adj f₂' := hswap_match f₁ f₂ hf₁.1 hf₂.1 hf₁P hf₂P
    -- Every `v ∈ P` is matched by `f₁` (since `m` is odd!).
    have hall1 : P.filter (fun v ↦ f₁ v ≠ v) = P := by
      ext v; simp only [mem_filter, and_iff_left_iff_imp]
      intro hv
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases hke : Even k
      · have hkm' : k < m := by
          rcases lt_or_eq_of_le hkm with hlt | rfl
          · exact hlt
          · exact False.elim (hodd hke)
        rw [← hweven k hke]; exact hm_min k hkm'
      · rcases k with _ | k
        · exact False.elim (hke ⟨0, rfl⟩)
        · have hk' : Even k := by
            rcases Nat.even_or_odd k with he | ⟨t, rfl⟩
            · exact he
            · exact False.elim (hke ⟨t + 1, by omega⟩)
          intro heq
          have hstep := hm_min k (by omega)
          rw [hweven k hk'] at hstep heq
          rw [hf₁.1.1] at heq
          exact hstep heq.symm
    -- Under `f₂`, at least `w 0 = z` and `w m` (`0 ≠ m`) are unmatched in `P`.
    have h2wm : f₂ (w m) = w m := by rw [← hwodd m hodd, hm_stop]
    have h2sub : P.filter (fun v ↦ f₂ v ≠ v) ⊆ (P.erase z).erase (w m) := by
      intro v hv
      obtain ⟨hvP, hne⟩ := mem_filter.mp hv
      refine mem_erase.mpr ⟨fun h ↦ hne (h ▸ h2wm), mem_erase.mpr ⟨fun h ↦ hne (h ▸ h2z), hvP⟩⟩
    have hzP : z ∈ P := by rw [← hw0]; exact mem_image_of_mem w (mem_range.mpr (by omega))
    have hwmP : w m ∈ P.erase z := mem_erase.mpr ⟨fun h ↦ by
      have := hm_inj m le_rfl 0 (by omega) (h.trans hw0.symm); omega,
      mem_image_of_mem w (mem_range.mpr (by omega))⟩
    have h2le : (P.filter fun v ↦ f₂ v ≠ v).card + 2 ≤ P.card := by
      have := card_le_card h2sub
      have e1 := card_erase_add_one hwmP
      have e2 := card_erase_add_one hzP
      omega
    have hmatch2' : (P.filter fun v ↦ f₂' v ≠ v) = P.filter fun v ↦ f₁ v ≠ v := by
      ext v; simp only [mem_filter, f₂']; constructor <;> rintro ⟨hv, h⟩ <;> simpa [hv] using h
    have hout2' : ((S \ P).filter fun v ↦ f₂' v ≠ v) = ((S \ P).filter fun v ↦ f₂ v ≠ v) := by
      ext v; simp only [mem_filter, mem_sdiff, f₂']
      constructor <;> rintro ⟨⟨hvS, hvnP⟩, h⟩ <;> simpa [hvS, hvnP] using h
    have hmax2 := hf₂.2 f₂' hf₂'
    rw [hsplit_card f₂', hsplit_card f₂, hmatch2', hout2', hall1] at hmax2
    omega
  -- Now `m` is even! Set `f₁' := if v ∈ P then f₂ v else f₁ v`.
  let f₁' : V → V := fun v ↦ if v ∈ P then f₂ v else f₁ v
  have hf₁'_m : IsMatchingOn S adj f₁' := hswap_match f₂ f₁ hf₂.1 hf₁.1 hf₂P hf₁P
  have h1wm : f₁ (w m) = w m := by rw [← hweven m hm_even, hm_stop]
  have hzP : z ∈ P := by rw [← hw0]; exact mem_image_of_mem w (mem_range.mpr (by omega))
  have hwmP : w m ∈ P := mem_image_of_mem w (mem_range.mpr (by omega))
  have hwm_ne_z : w m ≠ z := fun h ↦ by
    have := hm_inj m le_rfl 0 (by omega) (h.trans hw0.symm); omega
  -- On `P`, `f₁` leaves ONLY `w m` unmatched, and `f₂` leaves ONLY `z` unmatched!
  have h1P_eq : P.filter (fun v ↦ f₁ v ≠ v) = P.erase (w m) := by
    ext v; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hvP, hne⟩; exact ⟨fun h ↦ hne (h ▸ h1wm), hvP⟩
    · rintro ⟨hnev, hvP⟩
      refine ⟨hvP, ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hvP
      have hkm : k < m := by
        have hle := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact hlt
        · exact False.elim (hnev rfl)
      by_cases hke : Even k
      · rw [← hweven k hke]; exact hm_min k hkm
      · rcases k with _ | k
        · exact False.elim (hke ⟨0, rfl⟩)
        · have hk' : Even k := by
            rcases Nat.even_or_odd k with he | ⟨t, rfl⟩
            · exact he
            · exact False.elim (hke ⟨t + 1, by omega⟩)
          intro heq
          have hstep := hm_min k (by omega)
          rw [hweven k hk'] at hstep heq
          rw [hf₁.1.1] at heq
          exact hstep heq.symm
  have h2P_eq : P.filter (fun v ↦ f₂ v ≠ v) = P.erase z := by
    ext v; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hvP, hne⟩; exact ⟨fun h ↦ hne (h ▸ h2z), hvP⟩
    · rintro ⟨hnev, hvP⟩
      refine ⟨hvP, ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hvP
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rcases k with _ | k
      · exact False.elim (hnev hw0)
      · by_cases hke : Even (k + 1)
        · have hk' : ¬ Even k := by rcases hke with ⟨t, ht⟩; intro ⟨s, hs⟩; omega
          intro heq
          have hstep := hm_min k (by omega)
          rw [hwodd k hk'] at hstep heq
          rw [hf₂.1.1] at heq
          exact hstep heq.symm
        · have hkm' : k + 1 < m := by
            rcases lt_or_eq_of_le hkm with hlt | heq
            · exact hlt
            · rw [heq] at hke; exact False.elim (hke hm_even)
          rw [← hwodd (k + 1) hke]; exact hm_min (k + 1) hkm'
  have hcard_eq : (matchedOn S f₁').card = (matchedOn S f₁).card := by
    have hmatch1' : P.filter (fun v ↦ f₁' v ≠ v) = P.filter fun v ↦ f₂ v ≠ v := by
      ext v; simp only [mem_filter, f₁']; constructor <;> rintro ⟨hv, h⟩ <;> simpa [hv] using h
    have hout1' : (S \ P).filter (fun v ↦ f₁' v ≠ v) = (S \ P).filter fun v ↦ f₁ v ≠ v := by
      ext v; simp only [mem_filter, mem_sdiff, f₁']
      constructor <;> rintro ⟨⟨hvS, hvnP⟩, h⟩ <;> simpa [hvS, hvnP] using h
    rw [hsplit_card f₁', hsplit_card f₁, hmatch1', hout1', h2P_eq, h1P_eq,
      card_erase_of_mem hzP, card_erase_of_mem hwmP]
  refine ⟨f₁', w m, ⟨hf₁'_m, fun g hg ↦ hcard_eq.symm ▸ hf₁.2 g hg⟩, ?_, hwm_ne_z, h1wm, ?_⟩
  · simp [f₁', hzP, h2z]
  · intro u hunw hu1
    have hunP : u ∉ P := by
      intro huP
      have : u ∈ P.filter fun v ↦ f₁ v ≠ v := by rw [h1P_eq]; exact mem_erase.mpr ⟨hunw, huP⟩
      exact (mem_filter.mp this).2 hu1
    simp [f₁', hunP, hu1]

/-- **Gallai's Factor-Critical Lemma:** If `(S, adj)` is connected and every vertex `v ∈ S` can
be left unmatched by some maximum matching, then every maximum matching misses at most `1` vertex
of `S` (i.e. `(matchedOn S f).card + 1 ≥ S.card`). -/
theorem gallai_factor_critical (S : Finset V) (adj : V → V → Prop)
    (hsym : ∀ u v, adj u v → adj v u)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, ∃ d, ReachableIn (fun a b ↦ a ∈ S ∧ b ∈ S ∧ adj a b) d u v)
    (hexpose : ∀ v ∈ S, ∃ f, IsMaxMatchingOn S adj f ∧ f v = v) :
    ∀ f, IsMaxMatchingOn S adj f → S.card ≤ (matchedOn S f).card + 1 := by
  intro f₀ hf₀
  by_contra hlt
  push Not at hlt
  -- Since `(matchedOn S f₀).card + 2 ≤ S.card`, there are two distinct unmatched vertices.
  have hunm_card : 2 ≤ (S \ matchedOn S f₀).card := by
    have := card_sdiff_add_card_eq_card (filter_subset (fun v ↦ f₀ v ≠ v) S)
    change (S \ matchedOn S f₀).card + (matchedOn S f₀).card = S.card at this
    omega
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := one_lt_card.mp (by omega : 1 < (S \ matchedOn S f₀).card)
  let adjS (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ adj a b
  have hex_pair : ∃ d, ∃ f, IsMaxMatchingOn S adj f ∧ ∃ x ∈ S, ∃ y ∈ S,
      x ≠ y ∧ f x = x ∧ f y = y ∧ ReachableIn adjS d x y := by
    have hx0S : x0 ∈ S := (mem_sdiff.mp hx0).1
    have hy0S : y0 ∈ S := (mem_sdiff.mp hy0).1
    have hfx0 : f₀ x0 = x0 := by
      have h := (mem_sdiff.mp hx0).2; simp [matchedOn, hx0S] at h; exact h
    have hfy0 : f₀ y0 = y0 := by
      have h := (mem_sdiff.mp hy0).2; simp [matchedOn, hy0S] at h; exact h
    obtain ⟨d, hd⟩ := hconn x0 hx0S y0 hy0S
    exact ⟨d, f₀, hf₀, x0, hx0S, y0, hy0S, hxy0, hfx0, hfy0, hd⟩
  classical
  generalize hd : Nat.find hex_pair = d
  have hspec := Nat.find_spec hex_pair
  rw [hd] at hspec
  obtain ⟨f₁, hf₁, x, hxS, y, hyS, hxy, h1x, h1y, hreach⟩ := hspec
  cases hreach with
  | refl _ => exact hxy rfl
  | step hadjxz hreach_zy =>
    rename_i d' z
    have hd_lt : d' < Nat.find hex_pair := by omega
    obtain ⟨_, hzS, hxz_adj⟩ := hadjxz
    -- Could `f₁ z = z`? Then `x, z` are adjacent unmatched vertices, enlarging `f₁`!
    by_cases h1z : f₁ z = z
    · have hxz_ne : x ≠ z := by
        intro heq; subst heq
        exact Nat.find_min hex_pair hd_lt ⟨f₁, hf₁, x, hxS, y, hyS, hxy, h1x, h1y, hreach_zy⟩
      obtain ⟨f', hf', hc'⟩ := augment_adjacent hsym hf₁.1 hxS hzS hxz_ne hxz_adj h1x h1z
      have := hf₁.2 f' hf'; omega
    · obtain ⟨f₂, hf₂, h2z⟩ := hexpose z hzS
      obtain ⟨f₁', w, hf₁', h1'z, hwnz, h1w, hkeep⟩ :=
        switch_expose_vertex hf₁ hf₂ hzS h1z h2z
      by_cases hwx : w = x
      · -- `y ≠ x = w`, so `y` stays unmatched in `f₁'`, and `z` is unmatched at distance `d' < d' + 1`!
        have h1'y : f₁' y = y := hkeep y (hwx ▸ hxy.symm) h1y
        have hzy_ne : z ≠ y := fun heq ↦ h1z (heq ▸ h1y)
        exact Nat.find_min hex_pair hd_lt
          ⟨f₁', hf₁', z, hzS, y, hyS, hzy_ne, h1'z, h1'y, hreach_zy⟩
      · -- `x ≠ w`, so both `x` and `z` are unmatched in `f₁'` and adjacent!
        have h1'x : f₁' x = x := hkeep x (Ne.symm hwx) h1x
        have hxz_ne : x ≠ z := fun heq ↦ h1z (heq ▸ h1x)
        obtain ⟨f', hf', hc'⟩ := augment_adjacent hsym hf₁'.1 hxS hzS hxz_ne hxz_adj h1'x h1'z
        have := hf₁'.2 f' hf'; omega

/-- **Even-`r` Matching Inequality (`4 * S.card ≤ 3 * (matchedOn S f).card + (r + 4) * t`):**
On any finite symmetric irreflexive graph `(S, adj)` of max degree `≤ r + 1` with **even** `r`
and independence number `≤ t`, a maximum matching `f` satisfies
`6 * (S.card - q) ≤ 2 * S.card + (r + 4) * t` (where `2 * q = (matchedOn S f).card`). -/
theorem even_deg_matching_bound {r : ℕ} (heven : Even r) (adj : V → V → Prop)
    [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (_hirr : ∀ v, ¬ adj v v)
    (S : Finset V) (t : ℕ)
    (hdeg : ∀ v ∈ S, (S.filter fun u ↦ adj v u).card ≤ r + 1)
    (hind : ∀ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) → I.card ≤ t) :
    ∃ f, IsMatchingOn S adj f ∧ 4 * S.card ≤ 3 * (matchedOn S f).card + (r + 4) * t := by
  classical
  let isInd (J : Finset V) : Prop := ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ adj u v
  -- Strong induction on `S` (generalizing `t`).
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · refine ⟨id, ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ False.elim (h rfl)⟩, by simp⟩
    -- 1. Check if `(S, adj)` is disconnected by taking the connected component of `u0`.
    let adjS (a b : V) : Prop := a ∈ S ∧ b ∈ S ∧ adj a b
    let C1 : Finset V := S.filter fun v ↦ ∃ d, ReachableIn adjS d u0 v
    have hC1sub : C1 ⊆ S := filter_subset _ _
    have hu0C1 : u0 ∈ C1 := mem_filter.mpr ⟨hu0, 0, ReachableIn.refl u0⟩
    by_cases hdisc : C1 ≠ S
    · let C2 : Finset V := S \ C1
      have hC2sub : C2 ⊆ S := sdiff_subset
      have hC1ssub : C1 ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hC1sub, hdisc⟩
      have hC2ne : C2.Nonempty := by
        obtain ⟨w, hwS, hwnC1⟩ := exists_of_ssubset hC1ssub
        exact ⟨w, mem_sdiff.mpr ⟨hwS, hwnC1⟩⟩
      have hC2ssub : C2 ⊂ S := sdiff_ssubset hC1sub ⟨u0, hu0C1⟩
      -- No edges between `C1` and `C2`.
      have hnoedge : ∀ a ∈ C1, ∀ b ∈ C2, ¬ adj a b := by
        intro a ha b hb hab
        obtain ⟨_, d, hd⟩ := mem_filter.mp ha
        obtain ⟨hbS, hbnC1⟩ := mem_sdiff.mp hb
        have hstep : ReachableIn adjS 1 a b :=
          ReachableIn.step ⟨hC1sub ha, hbS, hab⟩ (ReachableIn.refl b)
        exact hbnC1 (mem_filter.mpr ⟨hbS, d + 1, reachableIn_trans hd hstep⟩)
      -- Pick max independent sets on `C1` and `C2`, whose sizes `t1, t2` sum to `≤ t`!
      have hmaxI (A : Finset V) :
          ∃ I ⊆ A, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) ∧
            ∀ J ⊆ A, (∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ adj u v) → J.card ≤ I.card := by
        let F := A.powerset.filter isInd
        have h0 : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h ↦ by simp at h⟩
        obtain ⟨I, hIF, hmax⟩ := exists_max_image F card ⟨∅, h0⟩
        obtain ⟨hIA, hIind⟩ := mem_filter.mp hIF
        exact ⟨I, mem_powerset.mp hIA, hIind, fun J hJA hJind ↦
          hmax J (mem_filter.mpr ⟨mem_powerset.mpr hJA, hJind⟩)⟩
      obtain ⟨I1, hI1sub, hI1ind, hI1max⟩ := hmaxI C1
      obtain ⟨I2, hI2sub, hI2ind, hI2max⟩ := hmaxI C2
      have hI12_disj : Disjoint I1 I2 := disjoint_sdiff_self_right.mono hI1sub hI2sub
      have hI12_ind : ∀ u ∈ I1 ∪ I2, ∀ v ∈ I1 ∪ I2, u ≠ v → ¬ adj u v := by
        intro u hu v hv hne
        rcases mem_union.mp hu with h1 | h2 <;> rcases mem_union.mp hv with h3 | h4
        · exact hI1ind u h1 v h3 hne
        · exact hnoedge u (hI1sub h1) v (hI2sub h4)
        · exact fun hadj ↦ hnoedge v (hI1sub h3) u (hI2sub h2) (hsym u v hadj)
        · exact hI2ind u h2 v h4 hne
      have ht12 : I1.card + I2.card ≤ t := by
        rw [← card_union_of_disjoint hI12_disj]
        exact hind (I1 ∪ I2) (union_subset (hI1sub.trans hC1sub) (hI2sub.trans hC2sub)) hI12_ind
      obtain ⟨f1, hf1, hb1⟩ := ih C1 hC1ssub I1.card
        (fun v hv ↦ (card_le_card (filter_subset_filter _ hC1sub)).trans (hdeg v (hC1sub hv))) hI1max
      obtain ⟨f2, hf2, hb2⟩ := ih C2 hC2ssub I2.card
        (fun v hv ↦ (card_le_card (filter_subset_filter _ hC2sub)).trans (hdeg v (hC2sub hv))) hI2max
      let f : V → V := fun v ↦ if v ∈ C1 then f1 v else f2 v
      have hf : IsMatchingOn S adj f := by
        refine ⟨?_, ?_, ?_⟩
        · intro v
          by_cases hv : v ∈ C1
          · by_cases hne : f1 v = v
            · simp [f, hv, hne]
            · have hf1C1 : f1 v ∈ C1 := (hf1.2.2 v hne).2.1
              simp [f, hv, hf1C1, hf1.1 v]
          · by_cases hne : f2 v = v
            · simp [f, hv, hne]
            · have hf2nC1 : f2 v ∉ C1 := (mem_sdiff.mp (hf2.2.2 v hne).2.1).2
              simp [f, hv, hf2nC1, hf2.1 v]
        · intro v hvnS
          have hvn1 : v ∉ C1 := fun h ↦ hvnS (hC1sub h)
          have hvn2 : v ∉ C2 := fun h ↦ hvnS (hC2sub h)
          simp [f, hvn1, hf2.2.1 v hvn2]
        · intro v hvne
          dsimp only [f] at hvne ⊢
          by_cases hv : v ∈ C1
          · simp only [hv, ↓reduceIte] at hvne ⊢
            obtain ⟨h1, h2, h3⟩ := hf1.2.2 v hvne
            exact ⟨hC1sub h1, hC1sub h2, h3⟩
          · simp only [hv, ↓reduceIte] at hvne ⊢
            obtain ⟨h1, h2, h3⟩ := hf2.2.2 v hvne
            exact ⟨hC2sub h1, hC2sub h2, h3⟩
      have hmf : (matchedOn S f).card = (matchedOn C1 f1).card + (matchedOn C2 f2).card := by
        have heq : matchedOn S f = matchedOn C1 f1 ∪ matchedOn C2 f2 := by
          ext v; simp only [matchedOn, mem_union, mem_filter, C2, mem_sdiff, f]
          constructor
          · rintro ⟨hvS, hvne⟩
            by_cases hv1 : v ∈ C1
            · simp only [hv1, ↓reduceIte] at hvne; exact Or.inl ⟨hv1, hvne⟩
            · simp only [hv1, ↓reduceIte] at hvne; exact Or.inr ⟨⟨hvS, hv1⟩, hvne⟩
          · rintro (⟨hv1, hvne⟩ | ⟨⟨hvS, hvn1⟩, hvne⟩)
            · exact ⟨hC1sub hv1, by simpa [hv1] using hvne⟩
            · exact ⟨hvS, by simpa [hvn1] using hvne⟩
        rw [heq, card_union_of_disjoint]
        exact disjoint_sdiff_self_right.mono (filter_subset _ _) (filter_subset _ _)
      have hScard : C1.card + C2.card = S.card := by
        have := card_sdiff_add_card_eq_card hC1sub; change C2.card + C1.card = S.card at this; omega
      have htmul : (r + 4) * I1.card + (r + 4) * I2.card ≤ (r + 4) * t := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ ht12
      exact ⟨f, hf, by omega⟩
    -- 2. Connected case: `C1 = S`. Check if there is an essential vertex covered by every max matching.
    push Not at hdisc
    by_cases hexpose : ∀ v ∈ S, ∃ f, IsMaxMatchingOn S adj f ∧ f v = v
    · -- Factor-critical! By Gallai's lemma, any max matching misses at most 1 vertex.
      obtain ⟨f, hf⟩ := exists_max_matching S adj
      have hgallai := gallai_factor_critical S adj hsym
        (fun u hu v hv ↦ by
          have hu1 : u ∈ C1 := hdisc.symm ▸ hu
          have hv1 : v ∈ C1 := hdisc.symm ▸ hv
          obtain ⟨_, d1, hd1⟩ := mem_filter.mp hu1
          obtain ⟨_, d2, hd2⟩ := mem_filter.mp hv1
          exact ⟨d1 + d2, reachableIn_trans
            (reachableIn_symm (fun a b h ↦ ⟨h.2.1, h.1, hsym a b h.2.2⟩) hd1) hd2⟩)
        hexpose f hf
      have hmeven := matchedOn_even S hf.1
      -- Bound `S.card ≤ (r + 2) * I.card` via a max independent set `I ⊆ S`.
      let F := S.powerset.filter isInd
      have h0 : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h ↦ by simp at h⟩
      obtain ⟨I, hIF, hImax⟩ := exists_max_image F card ⟨∅, h0⟩
      obtain ⟨hISp, hIind⟩ := mem_filter.mp hIF
      have hIS : I ⊆ S := mem_powerset.mp hISp
      have hIt : I.card ≤ t := hind I hIS hIind
      have hIpos : 1 ≤ I.card := by
        have h1 : ({u0} : Finset V) ∈ F :=
          mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu0), fun u hu v hv hne ↦
            False.elim (hne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))⟩
        have := hImax {u0} h1; simpa using this
      have hS_le_deg : S.card ≤ (r + 2) * I.card := by
        have hcov : S \ I ⊆ I.biUnion fun v ↦ S.filter fun u ↦ adj v u := by
          intro w hw
          obtain ⟨hwS, hwnI⟩ := mem_sdiff.mp hw
          by_contra hnot
          have hI'ind : ∀ a ∈ insert w I, ∀ b ∈ insert w I, a ≠ b → ¬ adj a b := by
            intro a ha b hb hne hab
            rcases mem_insert.mp ha with rfl | haI <;> rcases mem_insert.mp hb with rfl | hbI
            · exact hne rfl
            · exact hnot (mem_biUnion.mpr ⟨b, hbI, mem_filter.mpr ⟨hwS, hsym a b hab⟩⟩)
            · exact hnot (mem_biUnion.mpr ⟨a, haI, mem_filter.mpr ⟨hwS, hab⟩⟩)
            · exact hIind a haI b hbI hne hab
          have hI'F : insert w I ∈ F :=
            mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hwS hIS), hI'ind⟩
          have hle := hImax (insert w I) hI'F
          rw [card_insert_of_notMem hwnI] at hle; omega
        have hsd : (S \ I).card ≤ I.card * (r + 1) := calc
          (S \ I).card ≤ (I.biUnion fun v ↦ S.filter fun u ↦ adj v u).card := card_le_card hcov
          _ ≤ ∑ v ∈ I, (S.filter fun u ↦ adj v u).card := card_biUnion_le
          _ ≤ ∑ _v ∈ I, (r + 1) := sum_le_sum fun v hv ↦ hdeg v (hIS hv)
          _ = I.card * (r + 1) := by rw [sum_const, smul_eq_mul]
        have hsp := card_sdiff_add_card_eq_card hIS
        have hmul : (r + 2) * I.card = I.card + I.card * (r + 1) := by ring
        omega
      have hS_le_t : S.card ≤ (r + 2) * t :=
        hS_le_deg.trans (Nat.mul_le_mul_left _ hIt)
      have ht_pos : 1 ≤ t := by omega
      -- Now split on parity of `S.card`!
      rcases hmeven with ⟨q, hq⟩
      have hmle : (matchedOn S f).card ≤ S.card := card_filter_le S _
      rcases show (matchedOn S f).card = S.card ∨ (matchedOn S f).card + 1 = S.card by omega with
          hperf | hnear
      · -- Even `S.card`: `4 * S = 3 * S + S ≤ 3 * matched + (r + 2) * t ≤ 3 * matched + (r + 4) * t`.
        have hrt : (r + 2) * t ≤ (r + 4) * t := Nat.mul_le_mul_right t (by omega)
        exact ⟨f, hf.1, by omega⟩
      · -- Odd `S.card`: since `r` is even, `(r + 2) * t` is even, so `S.card ≤ (r + 2) * t - 1`!
        rcases heven with ⟨r2, rfl⟩
        have hstrict : S.card + 1 ≤ (r2 + r2 + 2) * t := by
          have hev : (r2 + r2 + 2) * t = 2 * ((r2 + 1) * t) := by ring
          omega
        have h2t : (r2 + r2 + 2) * t + 2 ≤ (r2 + r2 + 4) * t := by
          have : (r2 + r2 + 4) * t = (r2 + r2 + 2) * t + 2 * t := by ring
          omega
        exact ⟨f, hf.1, by omega⟩
    · -- Essential vertex `v ∈ S`: every max matching of `S` matches `v`. Delete `v` and apply IH!
      push Not at hexpose
      obtain ⟨v, hvS, hv_ess⟩ := hexpose
      let S' := S.erase v
      have hS'ssub : S' ⊂ S := erase_ssubset hvS
      obtain ⟨f', hf', hb'⟩ := ih S' hS'ssub t
        (fun u hu ↦ (card_le_card (filter_subset_filter _ (erase_subset v S))).trans
          (hdeg u (mem_erase.mp hu).2))
        (fun I hI hIind ↦ hind I (hI.trans (erase_subset v S)) hIind)
      -- Compare `(matchedOn S' f').card` with a max matching `f` of `S`: `(matchedOn S' f').card + 2 ≤ (matchedOn S f).card`!
      obtain ⟨f, hf⟩ := exists_max_matching S adj
      have hfv_ne : f v ≠ v := hv_ess f hf
      have hf'_on_S : IsMatchingOn S adj f' :=
        ⟨hf'.1, fun u hunS ↦ hf'.2.1 u (fun h ↦ hunS (mem_erase.mp h).2),
          fun u hne ↦ let h := hf'.2.2 u hne; ⟨(mem_erase.mp h.1).2, (mem_erase.mp h.2.1).2, h.2.2⟩⟩
      have hmf'_eq : matchedOn S f' = matchedOn S' f' := by
        ext u; simp only [matchedOn, mem_filter, S', mem_erase]
        constructor
        · rintro ⟨huS, hne⟩
          exact ⟨⟨fun h ↦ hne (h ▸ hf'.2.1 v (notMem_erase v S)), huS⟩, hne⟩
        · rintro ⟨⟨_, huS⟩, hne⟩; exact ⟨huS, hne⟩
      have hlt_max : (matchedOn S f').card < (matchedOn S f).card := by
        have hle := hf.2 f' hf'_on_S
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hf'_max : IsMaxMatchingOn S adj f' :=
            ⟨hf'_on_S, fun g hg ↦ (hf.2 g hg).trans heq.symm.le⟩
          exact hv_ess f' hf'_max (hf'.2.1 v (notMem_erase v S))
      obtain ⟨q1, hq1⟩ := matchedOn_even S hf'_on_S
      obtain ⟨q2, hq2⟩ := matchedOn_even S hf.1
      have hstep2 : (matchedOn S' f').card + 2 ≤ (matchedOn S f).card := by
        rw [← hmf'_eq]; omega
      have hScard : S'.card + 1 = S.card := card_erase_add_one hvS
      exact ⟨f, hf.1, by omega⟩

end MatchingGallai

/-- **Even-`r` Residual Cover Bound (`6 * C.card ≤ 2 * R.card + (r + 4) * t`):**
For even `r`, any `(k - 1)`-uniform residual family `R` on `Fin (r + k)` (`2 ≤ k`) with max
`k`-set multiplicity `≤ 2` and `PackingBound k R t` has a `k`-set cover `C` with
`6 * C.card ≤ 2 * R.card + (r + 4) * t`. -/
theorem even_r_residual_cover_bound {r k t : ℕ} (heven : Even r) (hk : 2 ≤ k)
    {R : Finset (Finset (Fin (r + k)))}
    (hR : ∀ A ∈ R, A.card = k - 1)
    (ht : PackingBound k R t)
    (hmult : ∀ Q : Finset (Fin (r + k)), Q.card = k → (R.filter fun A ↦ A ⊆ Q).card ≤ 2) :
    ∃ C, Covers k C R ∧ 6 * C.card ≤ 2 * R.card + (r + 4) * t := by
  let adj (A B : Finset (Fin (r + k))) : Prop := A ≠ B ∧ ¬ (A ∩ B).card + 2 < k
  have hsym : ∀ A B, adj A B → adj B A := fun _ _ h ↦ ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
  have hirr : ∀ A, ¬ adj A A := fun _ h ↦ h.1 rfl
  -- Degree in `R` is at most `r + 1` (since each of the `r + 1` extensions `insert x A` contains `≤ 1` other member of `R`).
  have hdeg : ∀ A ∈ R, (R.filter fun B ↦ adj A B).card ≤ r + 1 := by
    intro A hAR
    have hsub : R.filter (fun B ↦ adj A B) ⊆
        (complSet A).biUnion fun x ↦ (R.filter fun B ↦ B ⊆ insert x A).erase A := by
      intro B hB
      obtain ⟨hBR, hconf⟩ := mem_filter.mp hB
      obtain ⟨_, _, x, hxnA, _, _, hBeq⟩ := conflict_rep hk (hR A hAR) (hR B hBR) hconf.1 hconf.2
      refine mem_biUnion.mpr ⟨x, mem_complSet.mpr hxnA, mem_erase.mpr ⟨hconf.1.symm, ?_⟩⟩
      refine mem_filter.mpr ⟨hBR, ?_⟩
      rw [hBeq]; exact insert_subset_insert x (erase_subset _ A)
    have hcA : (complSet A).card = r + 1 := by rw [complSet_card, hR A hAR]; omega
    calc (R.filter fun B ↦ adj A B).card
        ≤ ((complSet A).biUnion fun x ↦ (R.filter fun B ↦ B ⊆ insert x A).erase A).card :=
          card_le_card hsub
      _ ≤ ∑ x ∈ complSet A, ((R.filter fun B ↦ B ⊆ insert x A).erase A).card := card_biUnion_le
      _ ≤ ∑ _x ∈ complSet A, 1 := by
          refine sum_le_sum fun x hx ↦ ?_
          have hQk : (insert x A).card = k := by
            rw [card_insert_of_notMem (mem_complSet.mp hx), hR A hAR]; omega
          have hA_in : A ∈ R.filter fun B ↦ B ⊆ insert x A :=
            mem_filter.mpr ⟨hAR, subset_insert x A⟩
          have hm := hmult (insert x A) hQk
          have he := card_erase_add_one hA_in
          omega
      _ = r + 1 := by rw [sum_const, smul_eq_mul, mul_one, hcA]
  have hind : ∀ I ⊆ R, (∀ A ∈ I, ∀ B ∈ I, A ≠ B → ¬ adj A B) → I.card ≤ t := by
    intro I hIR hIind
    refine ht I hIR fun A hA B hB hne ↦ ?_
    have h := hIind A hA B hB hne
    unfold adj at h; push Not at h; exact h hne
  obtain ⟨f, hf, hbound⟩ := even_deg_matching_bound heven adj hsym hirr R t hdeg hind
  -- Convert matching `f` into a `k`-set cover of size `≤ R.card - (matchedOn R f).card / 2`:
  -- matched pairs `{A, f A}` share `A ∪ f A` (card `k`); unmatched `A ∈ R` extend arbitrarily.
  have extendR (A : R) : ∃ Q : Finset (Fin (r + k)), A.val ⊆ Q ∧ Q.card = k := by
    obtain ⟨Q, hQ, _, hkQ⟩ := exists_subsuperset_card_eq (subset_univ A.val)
      (show A.val.card ≤ k by rw [hR _ A.property]; omega)
      (show k ≤ (univ : Finset (Fin (r + k))).card by simp)
    exact ⟨Q, hQ, hkQ⟩
  choose extR hextR_sub hextR_card using extendR
  let M : Finset (Finset (Fin (r + k))) := matchedOn R f
  let CM : Finset (Finset (Fin (r + k))) := M.image fun A ↦ A ∪ f A
  have hCM_card : 2 * CM.card ≤ M.card := by
    -- Every `Q ∈ CM` has at least 2 preimages `A` and `f A` in `M`!
    have hfib : ∀ Q ∈ CM, 2 ≤ (M.filter fun A ↦ A ∪ f A = Q).card := by
      intro Q hQ
      obtain ⟨A, hAM, rfl⟩ := mem_image.mp hQ
      have hne : f A ≠ A := (mem_filter.mp hAM).2
      have hfAM : f A ∈ M := mem_filter.mpr
        ⟨(hf.2.2 A hne).2.1, fun h ↦ hne (by rw [hf.1 A] at h; exact h.symm)⟩
      have hsub2 : ({A, f A} : Finset (Finset (Fin (r + k)))) ⊆ M.filter fun B ↦ B ∪ f B = A ∪ f A := by
        intro B hB
        simp only [mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl
        · exact mem_filter.mpr ⟨hAM, rfl⟩
        · exact mem_filter.mpr ⟨hfAM, by rw [hf.1 A, union_comm]⟩
      have hc := card_le_card hsub2
      rwa [card_pair hne.symm] at hc
    have hsum := card_eq_sum_card_fiberwise (f := fun A ↦ A ∪ f A) (s := M) (t := CM)
      (fun A hA ↦ mem_image_of_mem _ hA)
    calc 2 * CM.card = ∑ _Q ∈ CM, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ Q ∈ CM, (M.filter fun A ↦ A ∪ f A = Q).card := sum_le_sum hfib
      _ = M.card := hsum.symm
  have hCM_unif : ∀ Q ∈ CM, Q.card = k := by
    intro Q hQ
    obtain ⟨A, hAM, rfl⟩ := mem_image.mp hQ
    have hAR : A ∈ R := (mem_filter.mp hAM).1
    have hne : f A ≠ A := (mem_filter.mp hAM).2
    obtain ⟨_, hfAR, hadj⟩ := hf.2.2 A hne
    have hi := shared_k_sub_two hk (hR A hAR) (hR (f A) hfAR) hadj.1 hadj.2
    have hu := card_union_add_card_inter A (f A)
    rw [hR A hAR, hR (f A) hfAR, hi] at hu
    omega
  let U : Finset (Finset (Fin (r + k))) := R \ M
  let CU : Finset (Finset (Fin (r + k))) := U.attach.image fun x ↦ extR ⟨x.val, (mem_sdiff.mp x.property).1⟩
  have hCU_card : CU.card ≤ U.card := card_image_le.trans card_attach.le
  have hCU_unif : ∀ Q ∈ CU, Q.card = k := by
    intro Q hQ
    obtain ⟨x, _, rfl⟩ := mem_image.mp hQ
    exact hextR_card ⟨x.val, (mem_sdiff.mp x.property).1⟩
  refine ⟨CM ∪ CU, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ; rcases mem_union.mp hQ with h1 | h2
    · exact hCM_unif Q h1
    · exact hCU_unif Q h2
  · intro A hAR
    by_cases hAM : A ∈ M
    · exact ⟨A ∪ f A, mem_union_left CU (mem_image_of_mem _ hAM), subset_union_left⟩
    · refine ⟨extR ⟨A, hAR⟩, mem_union_right CM ?_, hextR_sub ⟨A, hAR⟩⟩
      exact mem_image_of_mem _ (mem_attach U ⟨A, mem_sdiff.mpr ⟨hAR, hAM⟩⟩)
  · have hcu := card_union_le CM CU
    have hsplit : U.card + M.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    change 4 * R.card ≤ 3 * M.card + (r + 4) * t at hbound
    omega

/-- Greedy peeling of `j`-groups sharing a `k`-set (self-contained helper for `L = 3`). -/
private theorem peel_stage {n k : ℕ} (j : ℕ) (hj : 1 ≤ j) (G : Finset (Finset (Fin n))) :
    ∃ R C : Finset (Finset (Fin n)),
      R ⊆ G ∧
      (∀ Q : Finset (Fin n), Q.card = k → (R.filter fun A ↦ A ⊆ Q).card < j) ∧
      Covers k C (G \ R) ∧
      j * C.card + R.card ≤ G.card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases h : ∀ Q : Finset (Fin n), Q.card = k → (G.filter fun A ↦ A ⊆ Q).card < j
    · refine ⟨G, ∅, Subset.refl _, h, ⟨fun _ hQ ↦ by simp at hQ, fun _ hA ↦ by simp at hA⟩, by simp⟩
    push Not at h
    obtain ⟨Q, hQk, hQj⟩ := h
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hQj
    have hSG : S ⊆ G := hSsub.trans (filter_subset _ _)
    have hG'ssub : G \ S ⊂ G := sdiff_ssubset hSG (card_pos.mp (by omega))
    have hG'card : (G \ S).card + j = G.card := by
      rw [← hScard]; exact card_sdiff_add_card_eq_card hSG
    obtain ⟨R, C', hRsub, hRmult, ⟨hC'unif, hC'cov⟩, hC'cost⟩ := ih (G \ S) hG'ssub
    refine ⟨R, insert Q C', hRsub.trans sdiff_subset, hRmult, ⟨?_, ?_⟩, ?_⟩
    · intro B hB; rcases mem_insert.mp hB with rfl | hB'
      · exact hQk
      · exact hC'unif B hB'
    · intro A hA
      obtain ⟨hAG, hAnR⟩ := mem_sdiff.mp hA
      by_cases hAS : A ∈ S
      · exact ⟨Q, mem_insert_self _ _, (mem_filter.mp (hSsub hAS)).2⟩
      · obtain ⟨B, hBC', hAB⟩ := hC'cov A (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hAG, hAS⟩, hAnR⟩)
        exact ⟨B, mem_insert_of_mem hBC', hAB⟩
    · have hci := card_insert_le Q C'
      have hmul : j * (insert Q C').card ≤ j * C'.card + j := by
        calc j * (insert Q C').card ≤ j * (C'.card + 1) := Nat.mul_le_mul_left j hci
          _ = j * C'.card + j := by ring
      omega

/-- **Even-`r` `L = 3` Grouped Cover Bound (`6 * C.card ≤ 2 * G.card + (r + 4) * t`):**
Saves exact `t / 6` over the odd-`r` bound (`(r + 5) * t`), giving threshold `ρ ≤ (5r - 4) / 2`
(`+ 3/6 = +1/2` bonus, so `ρ ≤ 13` suffices at `r = 6`!). -/
theorem grouped_L3_even_cover_bound {r k t : ℕ} (heven : Even r) (hk : 2 ≤ k)
    {G : Finset (Finset (Fin (r + k)))} (hG : ∀ A ∈ G, A.card = k - 1)
    (ht : PackingBound k G t) :
    ∃ C, Covers k C G ∧ 6 * C.card ≤ 2 * G.card + (r + 4) * t := by
  obtain ⟨R, C3, hRG, hRmult, ⟨hC3u, hC3cov⟩, hC3cost⟩ := peel_stage (k := k) 3 (by omega) G
  have hRu : ∀ A ∈ R, A.card = k - 1 := fun A hA ↦ hG A (hRG hA)
  have hRt : PackingBound k R t := fun P hPR ↦ ht P (hPR.trans hRG)
  obtain ⟨C2, ⟨hC2u, hC2cov⟩, hC2cost⟩ := even_r_residual_cover_bound heven hk hRu hRt
    fun Q hQk ↦ by have := hRmult Q hQk; omega
  refine ⟨C3 ∪ C2, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ; rcases mem_union.mp hQ with h1 | h2
    · exact hC3u Q h1
    · exact hC2u Q h2
  · intro A hA
    by_cases hAR : A ∈ R
    · obtain ⟨Q, hQ, hs⟩ := hC2cov A hAR
      exact ⟨Q, mem_union_right C3 hQ, hs⟩
    · obtain ⟨Q, hQ, hs⟩ := hC3cov A (mem_sdiff.mpr ⟨hA, hAR⟩)
      exact ⟨Q, mem_union_left C2 hQ, hs⟩
  · have hcu := card_union_le C3 C2
    omega

/-- **Even-`r` Modular Sufficiency (`2 * n + 4 ≤ 5 * r`, `Even r`, `2 ≤ r`):**
Gives `n ≤ 2r + 1` already at `r = 6` (`n = 13`) without any finite code! -/
theorem erdos_719_even_five_halves (r n : ℕ) (hr : 2 ≤ r) (heven : Even r)
    (hn : 2 * n + 4 ≤ 5 * r)
    (H : Finset (Finset (Fin n))) (hH : H.IsUniform r) :
    ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  rcases show n ≤ r ∨ n = r + 1 ∨ r + 2 ≤ n by omega with hle | rfl | hge
  · exact erdos_719_le_r r n hle H hH
  · exact erdos_719_codim_one r (by omega) H hH
  · obtain ⟨k, rfl⟩ : ∃ k, n = r + k := ⟨n - r, by omega⟩
    refine exists_decomp_of_cover_bound (by omega) hH fun t ht ↦ ?_
    have hG := uncovered_isUniform (r := r) (k := k) H
    have hg := residue_card_bound (by omega) (by omega) hG ht
    obtain ⟨C, hC, hC6⟩ := grouped_L3_even_cover_bound heven (by omega) hG ht
    have h2g : 2 * (uncovered r k H).card ≤ 2 * ((r + k) * t) := Nat.mul_le_mul_left 2 hg
    have hbound : 2 * ((r + k) * t) + (r + 4) * t ≤ 6 * (r * t) := by
      have h1 : (2 * (r + k) + (r + 4)) * t ≤ (6 * r) * t :=
        Nat.mul_le_mul_right t (by omega)
      have h2 : 2 * ((r + k) * t) + (r + 4) * t = (2 * (r + k) + (r + 4)) * t := by ring
      have h3 : (6 * r) * t = 6 * (r * t) := by ring
      linarith
    have h6le : 6 * C.card ≤ 6 * (r * t) := hC6.trans ((Nat.add_le_add_right h2g _).trans hbound)
    exact ⟨C, hC, Nat.le_of_mul_le_mul_left h6le (by omega)⟩

/-! ## Section 3: Pure-Kernel Verification of `507`-Word Code on `Fin 15` & `(r = 6, n = 15)` -/

/-- 4-bit popcount lookup table for fast pure-kernel evaluation. -/
def pop4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

/-- Fast 15-bit popcount (`pop15 m = #{x : Fin 15 | m.testBit x}`). -/
def pop15 (m : ℕ) : ℕ :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) + pop4 ((m >>> 12) &&& 7)

/-- Cyclic right-rotation of bits `0..12` by `b < 13`, fixing bits `13` and `14`. -/
def rot13 (b m : ℕ) : ℕ :=
  let lo := m &&& 8191
  (((lo >>> b) ||| (lo <<< (13 - b))) &&& 8191) ||| (m &&& 24576)

def maskOf (l : List ℕ) : ℕ := l.foldl (fun acc x ↦ acc ||| (1 <<< x)) 0
def compl15 (m : ℕ) : ℕ := 32767 ^^^ m
def aff15 (j x : ℕ) : ℕ := if x < 13 then ((match j with | 0 => 1 | 1 => 3 | _ => 9) * x) % 13 else x
def affMask15 (j m : ℕ) : ℕ :=
  (List.range 15).foldl (fun acc x ↦ if m.testBit x then acc ||| (1 <<< aff15 j x) else acc) 0

/-- 11 full-39 affine starters and 6 size-13 starters from `orbit15.txt`, complemented to weight 8. -/
def full39_15 : List ℕ :=
  ([[0, 1, 2, 3, 4, 6, 11], [0, 1, 2, 3, 4, 7, 14], [0, 1, 2, 3, 4, 8, 9],
    [0, 1, 2, 3, 4, 10, 13], [0, 1, 2, 3, 5, 7, 13], [0, 1, 2, 3, 8, 13, 14],
    [0, 1, 2, 3, 9, 11, 14], [0, 1, 2, 4, 6, 8, 14], [0, 1, 2, 4, 11, 13, 14],
    [0, 1, 2, 6, 9, 13, 14], [0, 1, 2, 7, 8, 10, 13]]).map (fun l ↦ compl15 (maskOf l))

def small13_15 : List ℕ :=
  ([[0, 1, 2, 3, 5, 6, 9], [0, 1, 2, 3, 6, 8, 10], [0, 1, 2, 3, 7, 10, 11],
    [0, 1, 2, 4, 5, 10, 11], [0, 1, 2, 4, 6, 7, 9], [0, 1, 2, 6, 8, 9, 11]]).map (fun l ↦ compl15 (maskOf l))

/-- Expanded `39` mod-13 cyclic starters (fixing `13, 14`) generating all `507 = 39 * 13` weight-8 words. -/
def cyc39_15 : List ℕ :=
  full39_15.flatMap (fun m ↦ [m, affMask15 1 m, affMask15 2 m]) ++ small13_15

def checkPair15 (m1 m2 : ℕ) (same : Bool) : Bool :=
  (List.range 13).all fun b ↦
    if same && b == 0 then true else pop15 (m1 &&& rot13 b m2) ≤ 6

def checkRow15 (s : List ℕ) (i : ℕ) : Bool :=
  let m1 := s[i]!
  (List.range (s.length - i)).all fun dj ↦ checkPair15 m1 s[i + dj]! (dj == 0)

def checkAll15 (s : List ℕ) : Bool :=
  (s.length == 39) && s.all (fun m ↦ pop15 m == 8) && (List.range s.length).all (checkRow15 s)

private theorem cyc39_15_ok : checkAll15 cyc39_15 = true := by decide

/-- Decode a `Nat` bitmask into `Finset (Fin 15)`. -/
def mask15 (m : ℕ) : Finset (Fin 15) :=
  (univ : Finset (Fin 15)).filter fun x ↦ m.testBit x.val = true

/-- Permute `Fin 15` by shifting `0..12` by `-b (mod 13)` and fixing `13, 14`. -/
def shift15 (b : Fin 13) (x : Fin 15) : Fin 15 :=
  if h : x.val < 13 then ⟨(x.val + (13 - b.val)) % 13, by omega⟩ else x

private lemma shift15_inv (b : Fin 13) (x : Fin 15) :
    shift15 (-b) (shift15 b x) = x := by
  ext
  unfold shift15
  by_cases hx : x.val < 13
  · have hlt : (x.val + (13 - b.val)) % 13 < 13 := Nat.mod_lt _ (by decide)
    simp only [hx, hlt, ↓reduceDIte]
    have hnb : (-b).val = (13 - b.val) % 13 := by
      rcases b with ⟨bv, hbv⟩
      change (13 - bv) % 13 = (13 - bv) % 13
      rfl
    rw [hnb]
    have hbv : b.val < 13 := b.isLt
    omega
  · simp [hx]

private lemma shift15_inj (b : Fin 13) : Function.Injective (shift15 b) :=
  Function.LeftInverse.injective (shift15_inv b)

private lemma shift15_add (b₁ b₂ : Fin 13) (x : Fin 15) :
    shift15 b₁ (shift15 b₂ x) = shift15 (b₁ + b₂) x := by
  ext
  unfold shift15
  by_cases hx : x.val < 13
  · have hlt : (x.val + (13 - b₂.val)) % 13 < 13 := Nat.mod_lt _ (by decide)
    simp only [hx, hlt, ↓reduceDIte]
    have hadd : (b₁ + b₂).val = (b₁.val + b₂.val) % 13 := Fin.val_add b₁ b₂
    rw [hadd]
    have h1 := b₁.isLt; have h2 := b₂.isLt
    omega
  · simp [hx]

private lemma pop4_eq_card (x : ℕ) (hx : x < 16) :
    pop4 x = ((range 4).filter fun i ↦ x.testBit i = true).card := by
  interval_cases x <;> decide

private lemma pop15_eq_card (m : ℕ) : pop15 m = (mask15 m).card := by
  have hchunk (k : ℕ) :
      pop4 ((m >>> k) &&& 15) = ((range 4).filter fun i ↦ m.testBit (k + i) = true).card := by
    have hlt : (m >>> k) &&& 15 < 16 := by
      have := Nat.and_le_right (n := m >>> k) (m := 15); omega
    rw [pop4_eq_card _ hlt]
    refine congrArg card ?_
    ext i; simp only [mem_filter, mem_range, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hi, hm, _⟩; exact ⟨hi, hm⟩
    · rintro ⟨hi, hm⟩
      have h15 : (15 : ℕ).testBit i = true := by interval_cases i <;> decide
      exact ⟨hi, hm, h15⟩
  have hchunk3 :
      pop4 ((m >>> 12) &&& 7) = ((range 3).filter fun i ↦ m.testBit (12 + i) = true).card := by
    have hlt : (m >>> 12) &&& 7 < 16 := by
      have := Nat.and_le_right (n := m >>> 12) (m := 7); omega
    rw [pop4_eq_card _ hlt]
    refine congrArg card ?_
    ext i; simp only [mem_filter, mem_range, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · rintro ⟨hi, hm, h7⟩
      have hi3 : i < 3 := by
        interval_cases i
        · omega
        · omega
        · omega
        · exfalso; revert h7; decide
      exact ⟨hi3, hm⟩
    · rintro ⟨hi, hm⟩
      have h7 : (7 : ℕ).testBit i = true := by interval_cases i <;> decide
      exact ⟨by omega, hm, h7⟩
  have hbi (k len : ℕ) :
      ((range len).filter fun i ↦ m.testBit (k + i) = true).card =
        ((Ico k (k + len)).filter fun j ↦ m.testBit j = true).card := by
    refine card_bij (fun i _ ↦ k + i) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro i hi
      obtain ⟨hir, hm⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := mem_range.mp hir; omega⟩, hm⟩
    · intro j hj
      obtain ⟨hjr, hm⟩ := mem_filter.mp hj
      obtain ⟨h1, h2⟩ := mem_Ico.mp hjr
      exact ⟨j - k, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.add_sub_cancel' h1]⟩,
        Nat.add_sub_cancel' h1⟩
  have h15 : ((range 15).filter fun j ↦ m.testBit j = true).card = (mask15 m).card := by
    refine card_bij (fun j hj ↦ ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro x hx; exact ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩, rfl⟩
  have hunion :
      (range 15).filter (fun j ↦ m.testBit j = true) =
        ((Ico 0 4).filter fun j ↦ m.testBit j = true) ∪
        (((Ico 4 8).filter fun j ↦ m.testBit j = true) ∪
         (((Ico 8 12).filter fun j ↦ m.testBit j = true) ∪
          ((Ico 12 15).filter fun j ↦ m.testBit j = true))) := by
    ext j
    simp only [mem_union, mem_filter, mem_range, mem_Ico]
    by_cases hm : m.testBit j = true
    · simp only [hm, and_true]; omega
    · simp [hm]
  have hchunk0 :
      pop4 (m &&& 15) = ((range 4).filter fun i ↦ m.testBit (0 + i) = true).card := by
    simpa using hchunk 0
  unfold pop15
  rw [hchunk0, hchunk 4, hchunk 8, hchunk3, hbi 0 4, hbi 4 4, hbi 8 4, hbi 12 3, ← h15, hunion]
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp [Nat.add_assoc]
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_filter, mem_Ico] at h1 h2; omega
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_union, mem_filter, mem_Ico] at h1 h2; omega
  · rw [disjoint_left]; intro j h1 h2; simp only [mem_union, mem_filter, mem_Ico] at h1 h2; omega

private lemma testBit_rot13 (b : Fin 13) (m : ℕ) (x : Fin 15) :
    (rot13 b.val m).testBit x.val =
      m.testBit (if x.val < 13 then (x.val + b.val) % 13 else x.val) := by
  have hbv : b.val < 13 := b.isLt
  have hxv : x.val < 15 := x.isLt
  unfold rot13
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  by_cases hx13 : x.val < 13
  · have h8191 : (8191 : ℕ).testBit x.val = true := by interval_cases x.val <;> decide
    have h24576 : (24576 : ℕ).testBit x.val = false := by interval_cases x.val <;> decide
    simp only [hx13, ↓reduceIte, h8191, h24576, Bool.and_true, Bool.and_false, Bool.or_false]
    by_cases hxb : x.val + b.val < 13
    · have hmod : (x.val + b.val) % 13 = x.val + b.val := Nat.mod_eq_of_lt hxb
      have h8191_xb : (8191 : ℕ).testBit (x.val + b.val) = true := by
        have : x.val + b.val < 13 := hxb; interval_cases (x.val + b.val) <;> decide
      have hge : ¬ (13 - b.val ≤ x.val) := by omega
      simp only [Nat.add_comm b.val x.val, hmod, h8191_xb, hge, decide_false, Bool.false_and,
        Bool.or_false, Bool.and_true]
    · have hmod : (x.val + b.val) % 13 = x.val - (13 - b.val) := by omega
      have h8191_hi : (8191 : ℕ).testBit (x.val + b.val) = false := by
        have h1 : 13 ≤ x.val + b.val := by omega
        have h2 : x.val + b.val < 26 := by omega
        interval_cases (x.val + b.val) <;> decide
      have hge : 13 - b.val ≤ x.val := by omega
      have h8191_lo : (8191 : ℕ).testBit (x.val - (13 - b.val)) = true := by
        have : x.val - (13 - b.val) < 13 := by omega
        interval_cases (x.val - (13 - b.val)) <;> decide
      simp only [Nat.add_comm b.val x.val, hmod, h8191_hi, hge, decide_true, Bool.true_and,
        Bool.and_false, Bool.false_or, h8191_lo, Bool.and_true]
  · have h8191 : (8191 : ℕ).testBit x.val = false := by interval_cases x.val <;> decide
    have h24576 : (24576 : ℕ).testBit x.val = true := by interval_cases x.val <;> decide
    simp [hx13, h8191, h24576]

private lemma card_inter_shift15 (m1 m2 : ℕ) (b : Fin 13) :
    (mask15 m1 ∩ (mask15 m2).image (shift15 b)).card = pop15 (m1 &&& rot13 b.val m2) := by
  rw [pop15_eq_card]
  refine congrArg card ?_
  ext x
  simp only [mem_inter, mask15, mem_filter, mem_univ, true_and, mem_image, Nat.testBit_and,
    Bool.and_eq_true, testBit_rot13]
  constructor
  · rintro ⟨h1, y, hy2, hsy⟩
    refine ⟨h1, ?_⟩
    have hy : y = shift15 (-b) x := by rw [← hsy, shift15_inv]
    have hval : y.val = if x.val < 13 then (x.val + b.val) % 13 else x.val := by
      rw [hy]; unfold shift15
      by_cases hx : x.val < 13
      · simp only [hx, ↓reduceDIte, ↓reduceIte]
        have hnb : (-b).val = (13 - b.val) % 13 := rfl
        rw [hnb]; have := b.isLt; omega
      · simp [hx]
    rwa [← hval]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, shift15 (-b) x, ?_, ?_⟩
    · have hval : (shift15 (-b) x).val = if x.val < 13 then (x.val + b.val) % 13 else x.val := by
        unfold shift15
        by_cases hx : x.val < 13
        · simp only [hx, ↓reduceDIte, ↓reduceIte]
          have hnb : (-b).val = (13 - b.val) % 13 := rfl
          rw [hnb]; have := b.isLt; omega
        · simp [hx]
      rwa [hval]
    · rw [shift15_add, add_neg_cancel]; unfold shift15; ext
      by_cases hx : x.val < 13
      · simp only [hx, ↓reduceDIte, Fin.val_zero, Nat.sub_zero]; omega
      · simp [hx]

/-- **Pure-Kernel 507-Word Weight-8 Distance-4 Code on `Fin 15` (`Packing 9`, `ρ = 6435 / 507 = 165 / 13`).** -/
theorem packing_507_fin15 :
    ∃ D : Finset (Finset (Fin 15)), D.card = 507 ∧ (∀ A ∈ D, A.card = 8) ∧ Packing 9 D := by
  have hchk := cyc39_15_ok
  simp only [checkAll15, checkRow15, checkPair15, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hchk
  obtain ⟨⟨hlen, hw⟩, hpair⟩ := hchk
  let f : Fin cyc39_15.length × Fin 13 → Finset (Fin 15) :=
    fun p ↦ (mask15 cyc39_15[p.1.val]).image (shift15 p.2)
  have hfcard (p : Fin cyc39_15.length × Fin 13) : (f p).card = 8 := by
    dsimp only [f]
    rw [card_image_of_injective _ (shift15_inj p.2), ← pop15_eq_card]
    exact hw cyc39_15[p.1.val] (List.getElem_mem p.1.isLt)
  -- Helper for ordered pairs `p.1.val ≤ q.1.val`.
  have hfinter_le {p q : Fin cyc39_15.length × Fin 13} (hle : p.1.val ≤ q.1.val) (hne : p ≠ q) :
      (f p ∩ f q).card + 2 < 9 := by
    have hshift : ((f p ∩ f q).image (shift15 (-p.2))) =
        mask15 cyc39_15[p.1.val] ∩ (mask15 cyc39_15[q.1.val]).image (shift15 (q.2 - p.2)) := by
      ext y
      simp only [mem_image, mem_inter, f]
      constructor
      · rintro ⟨x, ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvx⟩⟩, rfl⟩
        refine ⟨by rwa [shift15_inv], v, hv, ?_⟩
        rw [sub_eq_add_neg, add_comm q.2 (-p.2), ← shift15_add, hvx]
      · rintro ⟨hy1, v, hv, hvy⟩
        refine ⟨shift15 p.2 y, ⟨⟨y, hy1, rfl⟩, ⟨v, hv, ?_⟩⟩, shift15_inv p.2 y⟩
        rw [← hvy, shift15_add, add_sub_cancel]
    have hcard_eq : (f p ∩ f q).card = pop15 (cyc39_15[p.1.val] &&& rot13 (q.2 - p.2).val cyc39_15[q.1.val]) := by
      rw [← card_inter_shift15, ← hshift, card_image_of_injective _ (shift15_inj (-p.2))]
    rw [hcard_eq]
    have hdj : q.1.val - p.1.val < cyc39_15.length - p.1.val := by omega
    have h := hpair p.1.val p.1.isLt (q.1.val - p.1.val) hdj (q.2 - p.2).val (q.2 - p.2).isLt
    have hadd_eq : p.1.val + (q.1.val - p.1.val) = q.1.val := by omega
    have hcond : ¬ (q.1.val - p.1.val = 0 ∧ (q.2 - p.2).val = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      have hpq1 : p.1 = q.1 := Fin.ext (by omega)
      have hpq2 : p.2 = q.2 := (sub_eq_zero.mp (Fin.ext h2)).symm
      exact Prod.ext hpq1 hpq2
    simp only [hcond, ↓reduceIte, decide_eq_true_eq] at h
    rw [hadd_eq] at h
    have hle6 : pop15 (cyc39_15[p.1.val] &&& rot13 (q.2 - p.2).val cyc39_15[q.1.val]) ≤ 6 := by
      simpa [List.getElem!_eq_getElem?_getD, p.1.isLt, q.1.isLt] using h
    omega
  have hfinter {p q : Fin cyc39_15.length × Fin 13} (hne : p ≠ q) : (f p ∩ f q).card + 2 < 9 := by
    rcases le_total p.1.val q.1.val with hle | hge
    · exact hfinter_le hle hne
    · rw [inter_comm]; exact hfinter_le hge hne.symm
  have hfinj : Function.Injective f := by
    intro p q heq
    by_contra hne
    have hlt := hfinter hne
    rw [heq, inter_self, hfcard q] at hlt
    omega
  refine ⟨(univ : Finset (Fin cyc39_15.length × Fin 13)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hlen]
  · intro A hA; obtain ⟨p, _, rfl⟩ := mem_image.mp hA; exact hfcard p
  · intro A hA B hB hne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    obtain ⟨q, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun e ↦ hne (congrArg f e))

/-- **Erdős #719 at `(r = 6, n = 15)` (`k = 9`):** combines `packing_507_fin15` (`|G| ≤ 13 * t`)
with `grouped_L3_even_cover_bound` (`6 * |C| ≤ 2 * |G| + 10 * t ≤ 36 * t ⟹ |C| ≤ 6 * t`). -/
theorem erdos_719_r6_n15 (H : Finset (Finset (Fin 15))) (hH : H.IsUniform 6) :
    ∃ D : Finset (Finset (Fin 15)),
      H.IsCompleteHypergraphDecomposition 6 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 15 6 7 := by
  refine exists_decomp_of_cover_bound (r := 6) (k := 9) (by omega) hH fun t ht ↦ ?_
  have hG := uncovered_isUniform (r := 6) (k := 9) H
  obtain ⟨D, hDcard, hDu, hDp⟩ := packing_507_fin15
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDcard, show Nat.choose 15 8 = 6435 by rfl] at hg
  have hg13 : (uncovered 6 9 H).card ≤ 13 * t := by omega
  obtain ⟨C, hC, hC6⟩ := grouped_L3_even_cover_bound (r := 6) (k := 9) ⟨3, rfl⟩ (by omega) hG ht
  exact ⟨C, hC, by omega⟩

end Erdos719.ExtSmall
