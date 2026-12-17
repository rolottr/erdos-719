module

public import Erdos719.Definitions
public import Erdos719.Lemmas
public import Erdos719.ExtendedCone

/-!
# Erdős Problem #719 — Pure-Kernel Finite Constant-Weight Codes & Sharp Pure-Ratio Bounds

Pure-kernel Lean 4 (`v4.37.0` / Mathlib `v4.37.0`, zero `sorry`, zero `native_decide`,
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) importing `Erdos719.{Definitions,Lemmas,ExtendedCone}`.

Proves the finite constant-weight packings, sharp pure covering-ratio inequalities, and Erdős #719
closures recorded in the quadratic-cone note:
1. **`packing_compl`:** Complementation preserves constant-weight distance-`≥ 4` packings.
2. **XOR `S(3, 4, 8)` (`14` words, `ρ = 5`):** `packing_14_fin8`, `codim_r3_n8_three_t` (`C.card ≤ 3 * t`),
   `erdos_719_r3_n8`.
3. **Punctured Witt `W \ {10}` (`36` words on `Fin 10`, `w = 5`, `ρ = 7`):** `packing_36_fin10`,
   `codim_r4_n10_eleven_thirds` (`3 * C.card ≤ 11 * t`), `erdos_719_r4_n10`.
4. **Witt `S(4, 5, 11)` & Complement (`66` words on `Fin 11`, `w = 5, 6`, `ρ = 7`):**
   - `(4, 11)`: `packing_66_fin11_w6`, `codim_r4_n11_eleven_thirds` (`3 * C.card ≤ 11 * t`),
     `erdos_719_r4_n11`.
   - `(5, 11)`: `packing_66_fin11_w5`, `codim_r5_n11_four_t` (`C.card ≤ 4 * t`),
     `erdos_719_r5_n11`.
5. **Extended Witt `S(5, 6, 12)` (`132` words on `Fin 12`, `w = 6`, `ρ = 7`):**
   `packing_132_fin12`, `codim_r5_n12_four_t` (`C.card ≤ 4 * t`), `erdos_719_r5_n12`.
6. **Brouwer–Östergård `80`-word code (`Fin 12`, `w = 5`, `ρ = 99/10`):**
   `packing_80_fin12`, `codim_r6_n12_149_30` (`30 * C.card ≤ 149 * t`, combining with
   `Erdos719.ExtSmall.grouped_L3_even_cover_bound`), `erdos_719_r6_n12`.
7. **Three-cycle starter codes (`Fin 11`, `35` words `ρ = 66/7`; `Fin 12`, `51` words `ρ = 165/17`):**
   `packing_35_fin11_w7`, `density_r3_n11` (`7 * G.card ≤ 66 * t`),
   `packing_51_fin12_w8`, `density_r3_n12` (`17 * G.card ≤ 165 * t`).
8. **Sharp `t = 1` lower bound (`small_clique_lower_bound`):** On `Fin (r + 2)`, any `2`-set cover
   of all `1`-sets satisfies `r + 2 ≤ 2 * C.card` (`τ ≥ ⌈(r + 2) / 2⌉`), certifying the lower
   endpoints `3` (`r = 3, 4`) and `4` (`r = 5, 6`) of the pure-ratio intervals.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos719.QuadFinite

open Finset Erdos719Prep

/-! ## Section 1: Packing Complementation and Fast 12-Bit Mask Code Verifier -/

/-- Complementation sends any constant-weight `w` `(w + 1)`-packing on `Fin n` to a
constant-weight `n - w` `(n - w + 1)`-packing of equal cardinality. -/
theorem packing_compl {n w : ℕ} (hwn : w ≤ n) {D : Finset (Finset (Fin n))}
    (hDu : ∀ A ∈ D, A.card = w) (hDp : Packing (w + 1) D) :
    (D.image complSet).card = D.card ∧
    (∀ A ∈ D.image complSet, A.card = n - w) ∧
    Packing (n - w + 1) (D.image complSet) := by
  refine ⟨card_image_of_injective D (complSet_injective n), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hAD, rfl⟩ := mem_image.mp hB
    rw [complSet_card, hDu A hAD]
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp hB₂
    have hAne : A₁ ≠ A₂ := fun h ↦ hne (congrArg complSet h)
    have hp := hDp A₁ hA₁ A₂ hA₂ hAne
    have hid := card_inter_add_complSet A₁ A₂
    rw [complSet_card, complSet_card, hDu A₁ hA₁, hDu A₂ hA₂] at hid
    omega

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

/-- Fast upper-triangle verifier for a list of `n`-bit (`n ≤ 12`) weight-`w` distance-`≥ 4` masks. -/
def checkMaskList12 (n w : ℕ) (ms : List ℕ) : Bool :=
  ms.all (fun m ↦ decide (m < 1 <<< n) && (pop12 m == w)) &&
  (List.range ms.length).all fun i ↦
    (List.range (ms.length - i - 1)).all fun d ↦
      decide (pop12 (ms[i]! &&& ms[i + 1 + d]!) + 2 ≤ w)

/-- Soundness of `checkMaskList12`: produces an explicit `Packing (w + 1)` of size `ms.length`. -/
theorem packing_of_checkMaskList12 {n w : ℕ} (hn : n ≤ 12) (_hw : 1 ≤ w) (ms : List ℕ)
    (hchk : checkMaskList12 n w ms = true) :
    ∃ D : Finset (Finset (Fin n)),
      D.card = ms.length ∧ (∀ A ∈ D, A.card = w) ∧ Packing (w + 1) D := by
  simp only [checkMaskList12, Bool.and_eq_true, List.all_eq_true, List.mem_range,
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
    rw [hinter_eq, ← pop12_eq_card hn hand_lt]
    omega
  have hfinter {i j : Fin ms.length} (hne : i ≠ j) : (f i ∩ f j).card + 2 < w + 1 := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt' | hgt'
    · exact hfinter_lt hlt'
    · rw [inter_comm]; exact hfinter_lt hgt'
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have h := hfinter hne
    rw [heq, inter_self, hfcard j] at h
    omega
  refine ⟨(univ : Finset (Fin ms.length)).image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  · intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA; exact hfcard i
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun h ↦ hne (congrArg f h))

/-! ## Section 2: Explicit Finite Constant-Weight Packings -/

/-- `14`-word zero-XOR Steiner system `S(3, 4, 8)` on `Fin 8` (`ρ = 70 / 14 = 5`). -/
def code14Masks : List ℕ :=
  [15, 51, 60, 85, 90, 102, 105, 150, 153, 165, 170, 195, 204, 240]

/-- `36`-word punctured Witt code `W \ {10}` on `Fin 10` (`w = 5`, `ρ = 252 / 36 = 7`). -/
def code36Masks : List ℕ :=
  [47, 94, 115, 155, 188, 213, 230, 233, 285, 310, 331, 357, 376, 391, 426, 433, 460, 466,
   565, 570, 583, 601, 620, 653, 662, 675, 714, 752, 782, 787, 809, 852, 866, 920, 932, 961]

/-- `35`-word three-cycle starter code on `Fin 11` (`w = 4`, complement `w = 7`, `ρ = 66 / 7`). -/
def code35Masks : List ℕ :=
  [77, 90, 99, 142, 147, 180, 232, 277, 294, 297, 368, 408, 523, 534, 549, 568, 593, 674,
   708, 780, 834, 897, 1031, 1049, 1068, 1074, 1108, 1185, 1218, 1290, 1345, 1412, 1632,
   1672, 1808]

/-- `51`-word three-cycle starter code on `Fin 12` (`w = 4`, complement `w = 8`, `ρ = 165 / 17`). -/
def code51Masks : List ℕ :=
  [27, 45, 54, 92, 177, 201, 226, 298, 337, 356, 396, 402, 526, 594, 609, 643, 660, 680,
   773, 816, 840, 1045, 1091, 1128, 1162, 1188, 1232, 1286, 1304, 1313, 1545, 1570, 1604,
   1920, 2083, 2117, 2122, 2160, 2182, 2200, 2313, 2324, 2464, 2577, 2596, 2752, 2818,
   3084, 3090, 3201, 3392]

/-- `80`-word Brouwer–Östergård constant-weight code on `Fin 12` (`w = 5`, `ρ = 99 / 10`). -/
def code80Masks : List ℕ :=
  [87, 107, 155, 61, 182, 206, 241, 271, 405, 348, 370, 440, 484, 551, 817, 602, 620, 2705,
   681, 738, 790, 810, 709, 899, 908, 976, 1054, 1075, 1101, 1126, 1144, 1194, 1219, 1236,
   1305, 1377, 3460, 1426, 1480, 1547, 1617, 1670, 1688, 1952, 2094, 2137, 2204, 2258, 2280,
   2698, 2573, 3209, 2149, 2183, 2497, 3093, 3331, 2345, 2627, 1858, 3146, 2374, 3408, 2616,
   2466, 3248, 3848, 1588, 1797, 1324, 3617, 2912, 2644, 3776, 2724, 2356, 1189, 841, 2330,
   3602]

private theorem code14_ok : checkMaskList12 8 4 code14Masks = true := by decide
private theorem code36_ok : checkMaskList12 10 5 code36Masks = true := by decide
private theorem code35_ok : checkMaskList12 11 4 code35Masks = true := by decide
private theorem code51_ok : checkMaskList12 12 4 code51Masks = true := by decide
private theorem code80_ok : checkMaskList12 12 5 code80Masks = true := by decide

theorem packing_14_fin8 :
    ∃ D : Finset (Finset (Fin 8)), D.card = 14 ∧ (∀ A ∈ D, A.card = 4) ∧ Packing 5 D := by
  simpa [code14Masks] using packing_of_checkMaskList12 (n := 8) (w := 4) (by omega) (by omega) code14Masks code14_ok

theorem packing_36_fin10 :
    ∃ D : Finset (Finset (Fin 10)), D.card = 36 ∧ (∀ A ∈ D, A.card = 5) ∧ Packing 6 D := by
  simpa [code36Masks] using packing_of_checkMaskList12 (n := 10) (w := 5) (by omega) (by omega) code36Masks code36_ok

theorem packing_35_fin11_w7 :
    ∃ D : Finset (Finset (Fin 11)), D.card = 35 ∧ (∀ A ∈ D, A.card = 7) ∧ Packing 8 D := by
  obtain ⟨D, hDc, hDu, hDp⟩ :=
    packing_of_checkMaskList12 (n := 11) (w := 4) (by omega) (by omega) code35Masks code35_ok
  obtain ⟨h1, h2, h3⟩ := packing_compl (n := 11) (w := 4) (by omega) hDu hDp
  exact ⟨D.image complSet, by rw [h1, hDc]; rfl, h2, h3⟩

theorem packing_51_fin12_w8 :
    ∃ D : Finset (Finset (Fin 12)), D.card = 51 ∧ (∀ A ∈ D, A.card = 8) ∧ Packing 9 D := by
  obtain ⟨D, hDc, hDu, hDp⟩ :=
    packing_of_checkMaskList12 (n := 12) (w := 4) (by omega) (by omega) code51Masks code51_ok
  obtain ⟨h1, h2, h3⟩ := packing_compl (n := 12) (w := 4) (by omega) hDu hDp
  exact ⟨D.image complSet, by rw [h1, hDc]; rfl, h2, h3⟩

theorem packing_80_fin12 :
    ∃ D : Finset (Finset (Fin 12)), D.card = 80 ∧ (∀ A ∈ D, A.card = 5) ∧ Packing 6 D := by
  simpa [code80Masks] using packing_of_checkMaskList12 (n := 12) (w := 5) (by omega) (by omega) code80Masks code80_ok

/-! ### Witt `S(4, 5, 11)` (`66` words, `w = 5` & `w = 6`) and Extended Witt `S(5, 6, 12)` (`132` words) -/

/-- Check that every pair of cyclic shifts of `Erdos719.Ext.starters11Masks` mod 11 is intersecting
(needed for extending `S(4, 5, 11)` to `S(5, 6, 12)` without disjoint cross-blocks). -/
def checkWitt11All : Bool :=
  Erdos719.Ext.checkCyclicCode 11 6 Erdos719.Ext.starters11Masks &&
  (List.range Erdos719.Ext.starters11Masks.length).all fun i ↦
    (List.range Erdos719.Ext.starters11Masks.length).all fun j ↦
      (List.range 11).all fun b ↦
        decide (1 ≤ Erdos719.Ext.countBitsAux
          (fun x ↦ Erdos719.Ext.starters11Masks[i]!.testBit x &&
                   Erdos719.Ext.starters11Masks[j]!.testBit ((x + b) % 11)) 11)

private theorem witt11_all_ok : checkWitt11All = true := by decide

/-- Witt `S(4, 5, 11)` (`66` weight-5 blocks on `Fin 11`) with pairwise intersection `∈ {1, 2, 3}`. -/
theorem packing_66_fin11_w5_intersecting :
    ∃ W : Finset (Finset (Fin 11)),
      W.card = 66 ∧ (∀ A ∈ W, A.card = 5) ∧ Packing 6 W ∧
      (∀ A ∈ W, ∀ B ∈ W, 1 ≤ (A ∩ B).card) := by
  have hchk := witt11_all_ok
  unfold checkWitt11All at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hcyc, hinter⟩ := hchk
  have hcyc' := hcyc
  simp only [Erdos719.Ext.checkCyclicCode, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hcyc'
  obtain ⟨hw, hpair⟩ := hcyc'
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hinter
  let st := Erdos719.Ext.starters11Masks
  let f : Fin st.length × Fin 11 → Finset (Fin 11) :=
    fun p ↦ (Erdos719.Ext.maskToFinset 11 st[p.1.val]).image fun x ↦ x - p.2
  have hfcard (p : Fin st.length × Fin 11) : (f p).card = 5 := by
    dsimp only [f]
    rw [card_image_of_injective _ (sub_left_injective (b := p.2))]
    have hcount := hw st[p.1.val] (List.getElem_mem p.1.isLt)
    -- Relate `maskToFinset` card to `countBitsAux` via `card_maskToFinset` (or inline):
    have hcm : (Erdos719.Ext.maskToFinset 11 st[p.1.val]).card =
        Erdos719.Ext.countBitsAux (fun i ↦ st[p.1.val].testBit i) 11 := by
      -- Prove directly for any predicate on `Fin 11`.
      suffices ∀ (P : ℕ → Bool) (m : ℕ),
          ((range m).filter fun i ↦ P i = true).card = Erdos719.Ext.countBitsAux P m by
        rw [← this]
        refine card_bij (fun x _ ↦ x.val) (fun x hx ↦ mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, mem_range.mp (mem_filter.mp hj).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
      intro P m
      induction m with
      | zero => simp [Erdos719.Ext.countBitsAux]
      | succ m ih =>
        rw [range_add_one, filter_insert]
        unfold Erdos719.Ext.countBitsAux
        cases hPm : P m <;> simp [ih, hPm]
    rw [hcm]; exact hcount
  have hcard_inter (p q : Fin st.length × Fin 11) :
      (f p ∩ f q).card = Erdos719.Ext.countBitsAux
        (fun x ↦ st[p.1.val].testBit x && st[q.1.val].testBit ((x + (q.2 - p.2).val) % 11)) 11 := by
    have hshift : ((f p ∩ f q).image fun x ↦ x + p.2) =
        Erdos719.Ext.maskToFinset 11 st[p.1.val] ∩
          (Erdos719.Ext.maskToFinset 11 st[q.1.val]).image fun x ↦ x - (q.2 - p.2) := by
      ext y; simp only [mem_image, mem_inter, f]
      constructor
      · rintro ⟨x, ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩, rfl⟩
        refine ⟨?_, v, hv, ?_⟩
        · have : u = x + p.2 := by rw [← hux]; exact (sub_add_cancel u p.2).symm
          rwa [← this]
        · rw [← hvx]; abel
      · rintro ⟨hy1, v, hv, hvy⟩
        refine ⟨y - p.2, ⟨⟨y, hy1, rfl⟩, ⟨v, hv, ?_⟩⟩, sub_add_cancel y p.2⟩
        rw [← hvy]; abel
    have h1 : (f p ∩ f q).card =
        (Erdos719.Ext.maskToFinset 11 st[p.1.val] ∩
          (Erdos719.Ext.maskToFinset 11 st[q.1.val]).image fun x ↦ x - (q.2 - p.2)).card := by
      rw [← hshift, card_image_of_injective _ (add_left_injective p.2)]
    rw [h1]
    have heq : Erdos719.Ext.maskToFinset 11 st[p.1.val] ∩
          (Erdos719.Ext.maskToFinset 11 st[q.1.val]).image (fun x ↦ x - (q.2 - p.2)) =
        (univ : Finset (Fin 11)).filter
          fun x ↦ (st[p.1.val].testBit x.val && st[q.1.val].testBit ((x.val + (q.2 - p.2).val) % 11)) = true := by
      ext x
      simp only [mem_inter, Erdos719.Ext.maskToFinset, mem_filter, mem_univ, true_and, mem_image,
        Bool.and_eq_true]
      constructor
      · rintro ⟨hx1, y, hy2, hyx⟩
        have hy : y = x + (q.2 - p.2) := by rw [← hyx]; exact (sub_add_cancel y _).symm
        have hyv : y.val = (x.val + (q.2 - p.2).val) % 11 := by rw [hy]; rfl
        exact ⟨hx1, hyv ▸ hy2⟩
      · rintro ⟨hx1, hx2⟩
        have hxv : (x + (q.2 - p.2)).val = (x.val + (q.2 - p.2).val) % 11 := rfl
        exact ⟨hx1, x + (q.2 - p.2), hxv.symm ▸ hx2, add_sub_cancel_right x (q.2 - p.2)⟩
    rw [heq]
    suffices ∀ (P : ℕ → Bool) (m : ℕ),
        ((range m).filter fun i ↦ P i = true).card = Erdos719.Ext.countBitsAux P m by
      rw [← this]
      refine card_bij (fun x _ ↦ x.val) (fun x hx ↦ mem_filter.mpr ⟨mem_range.mpr x.isLt, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, mem_range.mp (mem_filter.mp hj).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)
    intro P m
    induction m with
    | zero => simp [Erdos719.Ext.countBitsAux]
    | succ m ih =>
      rw [range_add_one, filter_insert]
      unfold Erdos719.Ext.countBitsAux
      cases hPm : P m <;> simp [ih, hPm]
  have hfinter {p q : Fin st.length × Fin 11} (hne : p ≠ q) : (f p ∩ f q).card + 2 < 6 := by
    rw [hcard_inter]
    have hp := hpair p.1.val p.1.isLt q.1.val q.1.isLt (q.2 - p.2).val (q.2 - p.2).isLt
    have hcond : ¬ (p.1.val = q.1.val ∧ (q.2 - p.2).val = 0) := by
      rintro ⟨h1, h2⟩
      apply hne
      exact Prod.ext (Fin.ext h1) (sub_eq_zero.mp (Fin.ext h2)).symm
    simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hp
    simpa [List.getElem!_eq_getElem?_getD, p.1.isLt, q.1.isLt, st] using hp
  have hfpos (p q : Fin st.length × Fin 11) : 1 ≤ (f p ∩ f q).card := by
    rw [hcard_inter]
    have hp := hinter p.1.val p.1.isLt q.1.val q.1.isLt (q.2 - p.2).val (q.2 - p.2).isLt
    simpa [List.getElem!_eq_getElem?_getD, p.1.isLt, q.1.isLt, st] using hp
  have hfinj : Function.Injective f := by
    intro p q heq
    by_contra hne
    have h := hfinter hne
    rw [heq, inter_self, hfcard q] at h
    omega
  refine ⟨(univ : Finset (Fin st.length × Fin 11)).image f, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  · intro A hA; obtain ⟨p, _, rfl⟩ := mem_image.mp hA; exact hfcard p
  · intro A hA B hB hne
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    obtain ⟨q, _, rfl⟩ := mem_image.mp hB
    exact hfinter (fun h ↦ hne (congrArg f h))
  · intro A hA B hB
    obtain ⟨p, _, rfl⟩ := mem_image.mp hA
    obtain ⟨q, _, rfl⟩ := mem_image.mp hB
    exact hfpos p q

theorem packing_66_fin11_w5 :
    ∃ D : Finset (Finset (Fin 11)), D.card = 66 ∧ (∀ A ∈ D, A.card = 5) ∧ Packing 6 D := by
  obtain ⟨W, hWc, hWu, hWp, _⟩ := packing_66_fin11_w5_intersecting
  exact ⟨W, hWc, hWu, hWp⟩

theorem packing_66_fin11_w6 :
    ∃ D : Finset (Finset (Fin 11)), D.card = 66 ∧ (∀ A ∈ D, A.card = 6) ∧ Packing 7 D := by
  obtain ⟨W, hWc, hWu, hWp⟩ := packing_66_fin11_w5
  obtain ⟨h1, h2, h3⟩ := packing_compl (n := 11) (w := 5) (by omega) hWu hWp
  exact ⟨W.image complSet, by rw [h1, hWc], h2, h3⟩

/-- Extended Witt Steiner system `S(5, 6, 12)` (`132` weight-6 blocks on `Fin 12`, `ρ = 7`). -/
theorem packing_132_fin12 :
    ∃ D : Finset (Finset (Fin 12)), D.card = 132 ∧ (∀ A ∈ D, A.card = 6) ∧ Packing 7 D := by
  obtain ⟨W, hWc, hWu, hWp, hWint⟩ := packing_66_fin11_w5_intersecting
  let emb : Fin 11 ↪ Fin 12 := Fin.castSuccEmb
  let last11 : Fin 12 := Fin.last 11
  have hlast_not_mem (S : Finset (Fin 11)) : last11 ∉ S.map emb := by
    intro h; obtain ⟨x, _, hx⟩ := mem_map.mp h
    have : x.val = 11 := congrArg Fin.val hx
    exact Nat.ne_of_lt x.isLt this
  let X1 : Finset (Finset (Fin 12)) := W.image fun A ↦ insert last11 (A.map emb)
  let X2 : Finset (Finset (Fin 12)) := W.image fun A ↦ (complSet A).map emb
  have hX1_inj : Function.Injective (fun A : Finset (Fin 11) ↦ insert last11 (A.map emb)) := by
    intro A B heq
    have h1 : A.map emb = B.map emb := by
      have := congrArg (fun S ↦ S.erase last11) heq
      rwa [erase_insert (hlast_not_mem A), erase_insert (hlast_not_mem B)] at this
    exact map_injective emb h1
  have hX2_inj : Function.Injective (fun A : Finset (Fin 11) ↦ (complSet A).map emb) :=
    (map_injective emb).comp (complSet_injective 11)
  have hdisj : Disjoint X1 X2 := by
    rw [disjoint_left]
    intro S hS1 hS2
    obtain ⟨A, _, rfl⟩ := mem_image.mp hS1
    obtain ⟨B, _, hB⟩ := mem_image.mp hS2
    have hmem : last11 ∈ (complSet B).map emb := hB ▸ mem_insert_self last11 _
    exact hlast_not_mem (complSet B) hmem
  have hmap_inter (A B : Finset (Fin 11)) : (A.map emb ∩ B.map emb).card = (A ∩ B).card := by
    rw [← map_inter, card_map]
  refine ⟨X1 ∪ X2, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, card_image_of_injective W hX1_inj,
      card_image_of_injective W hX2_inj, hWc]
  · intro S hS
    rcases mem_union.mp hS with h1 | h2
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h1
      rw [card_insert_of_notMem (hlast_not_mem A), card_map, hWu A hAW]
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h2
      rw [card_map, complSet_card, hWu A hAW]
  · intro S₁ hS₁ S₂ hS₂ hne
    rcases mem_union.mp hS₁ with h1 | h1 <;> rcases mem_union.mp hS₂ with h2 | h2
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h1
      obtain ⟨B, hBW, rfl⟩ := mem_image.mp h2
      have hAB : A ≠ B := fun h ↦ hne (congrArg (fun S ↦ insert last11 (S.map emb)) h)
      have heq : insert last11 (A.map emb) ∩ insert last11 (B.map emb) =
          insert last11 (A.map emb ∩ B.map emb) := by
        ext x; simp only [mem_inter, mem_insert]; tauto
      rw [heq, card_insert_of_notMem (fun h ↦ hlast_not_mem A (mem_inter.mp h).1), hmap_inter]
      have := hWp A hAW B hBW hAB
      omega
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h1
      obtain ⟨B, hBW, rfl⟩ := mem_image.mp h2
      have heq : insert last11 (A.map emb) ∩ (complSet B).map emb =
          A.map emb ∩ (complSet B).map emb := by
        ext x; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hA, hB⟩
          · exact False.elim (hlast_not_mem (complSet B) hB)
          · exact ⟨hA, hB⟩
        · rintro ⟨hA, hB⟩; exact ⟨Or.inr hA, hB⟩
      rw [heq, hmap_inter]
      have hsd : A ∩ complSet B = A \ B := by ext x; simp [mem_complSet]
      have hsd2 : A \ B = A \ (A ∩ B) := by ext x; simp
      rw [hsd, hsd2, card_sdiff_of_subset inter_subset_left, hWu A hAW]
      have := hWint A hAW B hBW
      omega
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h1
      obtain ⟨B, hBW, rfl⟩ := mem_image.mp h2
      rw [inter_comm]
      have heq : insert last11 (B.map emb) ∩ (complSet A).map emb =
          B.map emb ∩ (complSet A).map emb := by
        ext x; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hB, hA⟩
          · exact False.elim (hlast_not_mem (complSet A) hA)
          · exact ⟨hB, hA⟩
        · rintro ⟨hB, hA⟩; exact ⟨Or.inr hB, hA⟩
      rw [heq, hmap_inter]
      have hsd : B ∩ complSet A = B \ A := by ext x; simp [mem_complSet]
      have hsd2 : B \ A = B \ (B ∩ A) := by ext x; simp
      rw [hsd, hsd2, card_sdiff_of_subset inter_subset_left, hWu B hBW]
      have := hWint B hBW A hAW
      omega
    · obtain ⟨A, hAW, rfl⟩ := mem_image.mp h1
      obtain ⟨B, hBW, rfl⟩ := mem_image.mp h2
      have hAB : A ≠ B := fun h ↦ hne (congrArg (fun S ↦ (complSet S).map emb) h)
      rw [hmap_inter]
      have hid := card_inter_add_complSet A B
      rw [complSet_card, complSet_card, hWu A hAW, hWu B hBW] at hid
      have := hWp A hAW B hBW hAB
      omega

/-! ## Section 3: Sharp Pure Covering-Ratio Bounds and Finite Erdős #719 Closures -/

/-- `(r = 3, n = 8)`: `C.card ≤ 3 * t` via `14`-word XOR code (`ρ = 5`). -/
theorem codim_r3_n8_three_t {t : ℕ} {G : Finset (Finset (Fin 8))}
    (hG : ∀ A ∈ G, A.card = 4) (ht : PackingBound 5 G t) :
    ∃ C, Covers 5 C G ∧ C.card ≤ 3 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_14_fin8
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 8 4 = 70 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 5) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r3_n8 (H : Finset (Finset (Fin 8))) (hH : H.IsUniform 3) :
    ∃ D : Finset (Finset (Fin 8)),
      H.IsCompleteHypergraphDecomposition 3 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 8 3 4 :=
  exists_decomp_of_cover_bound (r := 3) (k := 5) (by omega) hH fun _ ht ↦
    codim_r3_n8_three_t (uncovered_isUniform (r := 3) (k := 5) H) ht

/-- `(r = 4, n = 10)`: `3 * C.card ≤ 11 * t` via `36`-word code (`ρ = 7`) + even-`r` `L = 3`. -/
theorem codim_r4_n10_eleven_thirds {t : ℕ} {G : Finset (Finset (Fin 10))}
    (hG : ∀ A ∈ G, A.card = 5) (ht : PackingBound 6 G t) :
    ∃ C, Covers 6 C G ∧ 3 * C.card ≤ 11 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_36_fin10
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 10 5 = 252 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := Erdos719.ExtSmall.grouped_L3_even_cover_bound (r := 4) (k := 6)
    ⟨2, rfl⟩ (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r4_n10 (H : Finset (Finset (Fin 10))) (hH : H.IsUniform 4) :
    ∃ D : Finset (Finset (Fin 10)),
      H.IsCompleteHypergraphDecomposition 4 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 10 4 5 := by
  refine exists_decomp_of_cover_bound (r := 4) (k := 6) (by omega) hH fun t ht ↦ ?_
  obtain ⟨C, hC, hc⟩ := codim_r4_n10_eleven_thirds (uncovered_isUniform (r := 4) (k := 6) H) ht
  exact ⟨C, hC, by omega⟩

/-- `(r = 4, n = 11)`: `3 * C.card ≤ 11 * t` (exact computed bound `11/3`) via complement of
Witt `S(4, 5, 11)` (`ρ = 7`) + even-`r` `L = 3`. -/
theorem codim_r4_n11_eleven_thirds {t : ℕ} {G : Finset (Finset (Fin 11))}
    (hG : ∀ A ∈ G, A.card = 6) (ht : PackingBound 7 G t) :
    ∃ C, Covers 7 C G ∧ 3 * C.card ≤ 11 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_66_fin11_w6
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 11 6 = 462 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := Erdos719.ExtSmall.grouped_L3_even_cover_bound (r := 4) (k := 7)
    ⟨2, rfl⟩ (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r4_n11 (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 4) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 4 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 4 5 := by
  refine exists_decomp_of_cover_bound (r := 4) (k := 7) (by omega) hH fun t ht ↦ ?_
  obtain ⟨C, hC, hc⟩ := codim_r4_n11_eleven_thirds (uncovered_isUniform (r := 4) (k := 7) H) ht
  exact ⟨C, hC, by omega⟩

/-- `(r = 5, n = 11)`: sharp pure bound `C.card ≤ 4 * t` (matching the computed table value `4`) via Witt
`S(4, 5, 11)` (`ρ = 7`). -/
theorem codim_r5_n11_four_t {t : ℕ} {G : Finset (Finset (Fin 11))}
    (hG : ∀ A ∈ G, A.card = 5) (ht : PackingBound 6 G t) :
    ∃ C, Covers 6 C G ∧ C.card ≤ 4 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_66_fin11_w5
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 11 5 = 462 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 6) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r5_n11 (H : Finset (Finset (Fin 11))) (hH : H.IsUniform 5) :
    ∃ D : Finset (Finset (Fin 11)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 11 5 6 := by
  refine exists_decomp_of_cover_bound (r := 5) (k := 6) (by omega) hH fun t ht ↦ ?_
  obtain ⟨C, hC, hc⟩ := codim_r5_n11_four_t (uncovered_isUniform (r := 5) (k := 6) H) ht
  exact ⟨C, hC, by omega⟩

/-- `(r = 5, n = 12)`: sharp pure bound `C.card ≤ 4 * t` (matching the computed table value `4`) via
Extended Witt `S(5, 6, 12)` (`132` words, `ρ = 7`). -/
theorem codim_r5_n12_four_t {t : ℕ} {G : Finset (Finset (Fin 12))}
    (hG : ∀ A ∈ G, A.card = 6) (ht : PackingBound 7 G t) :
    ∃ C, Covers 7 C G ∧ C.card ≤ 4 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_132_fin12
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 12 6 = 924 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := matching_cover_bound (k := 7) (by omega) (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r5_n12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 5) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 5 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 5 6 := by
  refine exists_decomp_of_cover_bound (r := 5) (k := 7) (by omega) hH fun t ht ↦ ?_
  obtain ⟨C, hC, hc⟩ := codim_r5_n12_four_t (uncovered_isUniform (r := 5) (k := 7) H) ht
  exact ⟨C, hC, by omega⟩

/-- `(r = 6, n = 12)`: `30 * C.card ≤ 149 * t` (exact computed bound `149 / 30 < 5`) via
Brouwer–Östergård `80`-word code (`ρ = 99 / 10`) + even-`r` `L = 3`. -/
theorem codim_r6_n12_149_30 {t : ℕ} {G : Finset (Finset (Fin 12))}
    (hG : ∀ A ∈ G, A.card = 5) (ht : PackingBound 6 G t) :
    ∃ C, Covers 6 C G ∧ 30 * C.card ≤ 149 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_80_fin12
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 12 5 = 792 by rfl] at hg
  obtain ⟨C, hC, hc⟩ := Erdos719.ExtSmall.grouped_L3_even_cover_bound (r := 6) (k := 6)
    ⟨3, rfl⟩ (by omega) hG ht
  exact ⟨C, hC, by omega⟩

theorem erdos_719_r6_n12 (H : Finset (Finset (Fin 12))) (hH : H.IsUniform 6) :
    ∃ D : Finset (Finset (Fin 12)),
      H.IsCompleteHypergraphDecomposition 6 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 12 6 7 := by
  refine exists_decomp_of_cover_bound (r := 6) (k := 6) (by omega) hH fun t ht ↦ ?_
  obtain ⟨C, hC, hc⟩ := codim_r6_n12_149_30 (uncovered_isUniform (r := 6) (k := 6) H) ht
  exact ⟨C, hC, by omega⟩

/-- `(r = 3, n = 11)` code density bound `7 * G.card ≤ 66 * t` (`ρ = 66 / 7`). -/
theorem density_r3_n11 {t : ℕ} {G : Finset (Finset (Fin 11))}
    (hG : ∀ A ∈ G, A.card = 7) (ht : PackingBound 8 G t) :
    7 * G.card ≤ 66 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_35_fin11_w7
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 11 7 = 330 by rfl] at hg
  omega

/-- `(r = 3, n = 12)` code density bound `17 * G.card ≤ 165 * t` (`ρ = 165 / 17`). -/
theorem density_r3_n12 {t : ℕ} {G : Finset (Finset (Fin 12))}
    (hG : ∀ A ∈ G, A.card = 8) (ht : PackingBound 9 G t) :
    17 * G.card ≤ 165 * t := by
  obtain ⟨D, hDc, hDu, hDp⟩ := packing_51_fin12_w8
  have hg := permutation_averaging hG ht hDu hDp
  rw [hDc, show Nat.choose 12 8 = 495 by rfl] at hg
  omega

/-- **Sharp `t = 1` lower bound (`τ ≥ ⌈(r + 2) / 2⌉`):**
On `Fin (r + 2)` (`k = 2`), the full `1`-set family `G` has `PackingBound 2 G 1`, and every
`2`-set cover `C` of `G` satisfies `r + 2 ≤ 2 * C.card` (establishing the lower endpoints `3` at
`r = 3, 4` and `4` at `r = 5, 6`). -/
theorem small_clique_lower_bound (r : ℕ) :
    let G : Finset (Finset (Fin (r + 2))) := (univ : Finset (Fin (r + 2))).powersetCard 1
    PackingBound 2 G 1 ∧ ∀ C, Covers 2 C G → r + 2 ≤ 2 * C.card := by
  intro G
  refine ⟨?_, ?_⟩
  · intro P _ hPpack
    by_contra hgt
    have h2 : 2 ≤ P.card := by omega
    obtain ⟨T, hTP, hT2⟩ := exists_subset_card_eq h2
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hT2
    have hlt := hPpack A (hTP (by simp)) B (hTP (by simp)) hAB
    omega
  · intro C ⟨hCu, hCcov⟩
    have hsub : (univ : Finset (Fin (r + 2))) ⊆ C.biUnion id := by
      intro x _
      have hxG : ({x} : Finset (Fin (r + 2))) ∈ G :=
        mem_powersetCard.mpr ⟨subset_univ _, card_singleton x⟩
      obtain ⟨Q, hQC, hxQ⟩ := hCcov {x} hxG
      exact mem_biUnion.mpr ⟨Q, hQC, hxQ (mem_singleton_self x)⟩
    calc r + 2 = (univ : Finset (Fin (r + 2))).card := by simp
      _ ≤ (C.biUnion id).card := card_le_card hsub
      _ ≤ ∑ Q ∈ C, Q.card := card_biUnion_le
      _ = ∑ _Q ∈ C, 2 := sum_congr rfl fun Q hQ ↦ hCu Q hQ
      _ = 2 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]


end Erdos719.QuadFinite
