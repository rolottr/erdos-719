module

public import Erdos719.R4N12

/-!
# Rank-five reduction for Erdős #719 at `n = 13, 14, 15`

This file continues `R4N12.lean` (its definitions are used through `open R4N12`). It proves the
conditional reduction `rankFiveReduction`: if every `6`-uniform family `G` of `6`-subsets of `Fin 15`
with packing bound `t` satisfies the local price estimate `PriceBound G t`, then Erdős #719 holds at
`(r, n) = (5, 5 + k)` for `2 ≤ k ≤ 10`. The estimate itself is proved in `R5N15.lean`
(`Erdos719.R5N15.priceBound_all`). The file also contains the explicit packing of `399` six-sets of
`Fin 15` (`design`), the account check used by the price estimate. Finite checks use `decide +kernel` (kernel evaluation, no
extra axiom).
-/

@[expose] public section

namespace Erdos719.R5Reduction
open Finset R4N12
/-! Rank five: the packing of `399` six-sets of `Fin 15` and the reduction to a local price
estimate. -/

def pop15 (m : ℕ) : ℕ :=
  pop4 (m &&& 15) + pop4 ((m >>> 4) &&& 15) + pop4 ((m >>> 8) &&& 15) + pop4 ((m >>> 12) &&& 7)

def mask15 (m : ℕ) : Finset (Fin 15) :=
  (univ : Finset (Fin 15)).filter fun x ↦ m.testBit x.val = true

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


def verifyWords : List ℕ → Bool
  | [] => true
  | a :: L => pop15 a == 6 && L.all (fun b => decide (pop15 (a &&& b) ≤ 4)) && verifyWords L

lemma wordsSound (L : List ℕ) (h : verifyWords L = true) :
    let D := (L.map mask15).toFinset
    D.card = L.length ∧ D.IsUniform 6 ∧ Packing 7 D := by
  induction L with
  | nil => simp [Packing]
  | cons a L ih =>
    simp only [verifyWords, Bool.and_eq_true, beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨ha,hp⟩,ht⟩ := h
    obtain ⟨hc,hu,hk⟩ := ih ht
    rw [pop15_eq_card] at ha
    have hh (X) (hX : X ∈ (L.map mask15).toFinset) : (mask15 a ∩ X).card ≤ 4 := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hX)
      have := hp b hb
      rw [pop15_eq_card,show mask15 (a &&& b) = mask15 a ∩ mask15 b by
        ext; simp [mask15,Nat.testBit_and]] at this
      exact this
    have hn : mask15 a ∉ (L.map mask15).toFinset := by
      intro hx
      have := hh _ hx
      rw [inter_self,ha] at this
      omega
    simp only [List.map_cons,List.toFinset_cons,List.length_cons,card_insert_of_notMem hn,hc,true_and]
    constructor
    · intro X hX
      rcases mem_insert.mp hX with rfl|hx
      · exact ha
      · exact hu _ hx
    · intro X hX Y hY ne
      rcases mem_insert.mp hX with rfl|hx <;> rcases mem_insert.mp hY with rfl|hy
      · exact False.elim (ne rfl)
      · have := hh _ hy; omega
      · have := hh _ hx; rw [inter_comm]; omega
      · exact hk _ hx _ hy ne
def words399 : List ℕ :=
  [159, 237, 243, 315, 343, 366, 474, 573, 591, 630, 732, 867, 918, 938, 945, 969, 996, 1071,
  1117, 1146, 1205, 1334, 1436, 1443, 1478, 1489, 1512, 1641, 1677, 1690, 1702, 1731, 1776, 1811,
  1829, 1848, 1866, 1876, 2103, 2139, 2172, 2247, 2333, 2451, 2470, 2473, 2508, 2544, 2673, 2702,
  2709, 2723, 2744, 2827, 2860, 2866, 2885, 2904, 3010, 3150, 3211, 3244, 3250, 3284, 3297, 3354,
  3377, 3401, 3426, 3461, 3591, 3609, 3626, 3666, 3684, 3784, 3984, 4158, 4203, 4213, 4344, 4397,
  4494, 4505, 4532, 4549, 4578, 4631, 4747, 4780, 4786, 4806, 4817, 4892, 4902, 4946, 4968, 5147,
  5255, 5289, 5322, 5348, 5397, 5418, 5443, 5452, 5488, 5522, 5646, 5681, 5701, 5720, 5730, 5780,
  5897, 6048, 6246, 6300, 6309, 6314, 6345, 6354, 6407, 6456, 6474, 6484, 6497, 6682, 6697, 6708,
  6723, 6732, 6880, 6929, 7044, 7181, 7190, 7203, 7249, 7272, 7460, 7560, 7809, 7938, 8286, 8295,
  8313, 8363, 8525, 8613, 8626, 8643, 8660, 8750, 8839, 8857, 8884, 8914, 8936, 8981, 8986, 9001,
  9030, 9072, 9100, 9332, 9358, 9363, 9400, 9413, 9442, 9479, 9497, 9516, 9554, 9569, 9739, 9750,
  9804, 9809, 9889, 10018, 10176, 10298, 10381, 10390, 10417, 10442, 10468, 10510, 10531, 10548,
  10577, 10600, 10648, 10771, 10780, 10789, 10825, 10850, 11137, 11285, 11302, 11305, 11331,
  11352, 11588, 11650, 11824, 11908, 12040, 12371, 12437, 12442, 12454, 12492, 12513, 12555,
  12566, 12593, 12632, 12644, 12712, 12813, 12835, 12856, 12874, 12884, 13121, 13186, 13340,
  13349, 13362, 13382, 13385, 13520, 13697, 13960, 14084, 14361, 14380, 14405, 14448, 14467,
  14784, 14854, 14992, 15136, 15370, 15520, 15632, 15936, 16551, 16570, 16590, 16601, 16628,
  16655, 16693, 16732, 16745, 16754, 16812, 16926, 16939, 16979, 16997, 17016, 17122, 17177,
  17285, 17360, 17431, 17468, 17483, 17510, 17521, 17618, 17733, 17801, 17840, 17970, 18065,
  18088, 18116, 18188, 18272, 18306, 18478, 18489, 18509, 18518, 18531, 18664, 18788, 18826,
  18836, 18881, 19018, 19081, 19090, 19108, 19206, 19233, 19493, 19590, 19608, 19715, 19752,
  19792, 19988, 20033, 20509, 20531, 20551, 20570, 20588, 20630, 20817, 20867, 20936, 21065,
  21144, 21153, 21258, 21296, 21316, 21588, 21644, 21666, 21697, 21766, 21784, 21793, 22019,
  22052, 22539, 22673, 22724, 22796, 22802, 22944, 23045, 23074, 23120, 23600, 23618, 24072,
  24603, 24621, 24630, 24661, 24682, 24732, 24888, 24966, 24977, 25056, 25137, 25226, 25281,
  25347, 25380, 25416, 25635, 25764, 25800, 25866, 25876, 26117, 26136, 26178, 26631, 26786,
  26832, 26889, 26946, 27176, 27204, 27408, 27660, 27666, 27744, 27777, 28686, 28809, 28848,
  28866, 28933, 28962, 29202, 29280, 29316, 29713, 29736, 30016, 30740, 30753, 30792]

theorem valid399 : verifyWords words399 = true := by decide +kernel

abbrev Six := Finset (Fin 15)
abbrev Layer := Finset Six
abbrev Perm15 := Equiv.Perm (Fin 15)

def selected (D : Layer) (π : Perm15) (A : Six) := A.map π.toEmbedding ∈ D

def blocked (G D : Layer) (π : Perm15) (A : Six) : Prop :=
  ∃ B ∈ G, selected D π B ∧ 5 ≤ (A ∩ B).card

open scoped Classical in
def Charge (G D : Layer) (w : Six → ℕ) (u : ℕ) : Prop :=
  ∀ A ∈ G, (∑ π : Perm15, if blocked G D π A then w A else 0) ≤
    ∑ π : Perm15, if selected D π A then u else 0

/-- A single pass pays for the weight removed on some nonempty deletion. -/
theorem packCharge {G D : Layer} (hu : G.IsUniform 6)
    (hd : D.IsUniform 6) (hne : D.Nonempty) (hp : Packing 7 D)
    {w : Six → ℕ} {u : ℕ} (hw : Charge G D w u) (S : Layer) (hs : S ⊆ G) :
    ∃ P ⊆ S, Packing 7 P ∧ ∑ A ∈ S, w A ≤ P.card*u := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨A,hA⟩
    · exact ⟨∅,Subset.rfl,by simp [Packing],by simp⟩
    let pick (π : Perm15) := S.filter (selected D π)
    let gone (π : Perm15) := S.filter (blocked G D π)
    have hsub (π) : pick π ⊆ gone π := by
      intro B hB
      obtain ⟨hbs,hsel⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hbs,B,hs hbs,hsel,by rw [inter_self,hu B (hs hbs)]; decide⟩
    have havePass : ∃ π, (gone π).Nonempty ∧ ∑ B ∈ gone π, w B ≤ (pick π).card*u := by
      by_contra! h
      have hsum : (∑ π : Perm15, ∑ B ∈ gone π, w B) ≤ ∑ π : Perm15, (pick π).card*u := by
        have hx := sum_le_sum (s := S) (fun B hB => hw B (hs hB))
        rw [sum_comm,sum_comm (s := S)] at hx
        calc
          _ = ∑ π : Perm15, ∑ B ∈ S, if blocked G D π B then w B else 0 :=
            sum_congr rfl fun π _ => by rw [← sum_filter]
          _ ≤ _ := hx
          _ = _ := sum_congr rfl fun π _ => by rw [← sum_filter,sum_const,smul_eq_mul]
      apply (not_lt_of_ge hsum)
      apply sum_lt_sum
      · intro π _
        rcases (gone π).eq_empty_or_nonempty with hz | hz
        · have he := card_le_card (hsub π)
          rw [hz,card_empty] at he
          rw [show (pick π).card = 0 by omega]
          simp
        · exact (h π hz).le
      · obtain ⟨B,hB⟩ := hne
        obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq A B ((hu A (hs hA)).trans (hd B hB).symm)
        exact ⟨π,mem_univ _,h π ⟨A,hsub π (mem_filter.mpr ⟨hA,by unfold selected; rwa [hπ]⟩)⟩⟩
    obtain ⟨π,hπ,hle⟩ := havePass
    have hg : gone π ⊆ S := filter_subset _ _
    obtain ⟨P,hP,hPack,hcard⟩ := ih _ (sdiff_ssubset hg hπ) (sdiff_subset.trans hs)
    have cross (X) (hx : X ∈ P) (Y) (hy : Y ∈ pick π) : (X ∩ Y).card + 2 < 7 := by
      obtain ⟨hX,hn⟩ := mem_sdiff.mp (hP hx)
      obtain ⟨hY,hy'⟩ := mem_filter.mp hy
      by_contra! h
      exact hn (mem_filter.mpr ⟨hX,Y,hs hY,hy',by omega⟩)
    refine ⟨P ∪ pick π,union_subset (hP.trans sdiff_subset) (filter_subset _ _),?_,?_⟩
    · intro X hX Y hY ne
      rcases mem_union.mp hX with hx|hx <;> rcases mem_union.mp hY with hy|hy
      · exact hPack X hx Y hy ne
      · exact cross X hx Y hy
      · rw [inter_comm]; exact cross Y hy X hx
      · have := hp _ (show X.map π.toEmbedding ∈ D from (mem_filter.mp hx).2)
          _ (show Y.map π.toEmbedding ∈ D from (mem_filter.mp hy).2) (fun e => ne (map_injective _ e))
        rwa [← map_inter,card_map] at this
    · have hdis : Disjoint P (pick π) :=
        disjoint_left.mpr fun _ hX hY => (mem_sdiff.mp (hP hX)).2 (hsub π hY)
      rw [card_union_of_disjoint hdis, add_mul,← sum_sdiff hg]
      exact Nat.add_le_add hcard hle

def Faces {n : ℕ} (G : Finset (Finset (Fin n))) (b : ℕ) : Prop :=
  ∃ L : Finset (Finset (Fin n)), L.card ≤ b ∧ L.IsUniform 5 ∧
    ∀ A ∈ G, ∃ E ∈ L, E ⊆ A

def design := (words399.map mask15).toFinset

def PriceBound (G : Layer) (t : ℕ) : Prop :=
  ∃ w : Six → ℕ, ∃ u : ℕ, 0 < u ∧
    Charge G design w (9*u) ∧
    ∃ b, Faces G b ∧ 2*u*b ≤ u*t + ∑ A ∈ G, w A

theorem coverOfPrices {G : Layer} {t : ℕ} (hu : G.IsUniform 6)
    (ht : PackingBound 7 G t) (h : PriceBound G t) : Faces G (5*t) := by
  have hcode : design.card = 399 ∧ design.IsUniform 6 ∧ Packing 7 design := by
    obtain ⟨hc,hu',hp⟩ := wordsSound words399 valid399
    exact ⟨hc.trans (by decide +kernel),hu',hp⟩
  obtain ⟨hD,hd,hp⟩ := hcode
  obtain ⟨w,u,hpos,hw,b,⟨L,hL,hU,hC⟩,hb⟩ := h
  obtain ⟨P,hP,hk,hc⟩ := packCharge hu hd (card_pos.mp (by omega)) hp hw G Subset.rfl
  have hh := Nat.mul_le_mul_right (9*u) (ht P hP hk)
  refine ⟨L,hL.trans (Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * u by omega)),hU,hC⟩
  nlinarith

theorem descend {n : ℕ} (hn : n ≤ 15) {G : Finset (Finset (Fin n))} (hu : G.IsUniform 6)
    {t : ℕ} (ht : PackingBound 7 G t)
    (h : ∀ F : Layer, F.IsUniform 6 → PackingBound 7 F t → Faces F (5*t)) : Faces G (5*t) := by
  let f : Fin n ↪ Fin 15 := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
  let F := G.image (fun A => A.map f)
  have he : F.IsUniform 6 := by
    intro _ ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    rw [card_map,hu A hA]
  have hb : PackingBound 7 F t := by
    intro P hP hp
    let T := G.filter (fun A => A.map f ∈ P)
    have hT : Packing 7 T := by
      intro A hA B hB hn'
      have hi := hp _ (mem_filter.mp hA).2 _ (mem_filter.mp hB).2
        (fun e => hn' (map_injective _ e))
      rwa [← map_inter,card_map] at hi
    have hs : P ⊆ T.image (fun A => A.map f) := by
      intro X hx
      obtain ⟨A,hA,rfl⟩ := mem_image.mp (hP hx)
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨hA,hx⟩,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (ht T (filter_subset _ _) hT))
  obtain ⟨L,hL,hU,hC⟩ := h F he hb
  let M := (univ : Finset (Fin n)).powersetCard 5
  let K := M.filter (fun E => E.map f ∈ L)
  have hK : K.image (fun E => E.map f) ⊆ L := by
    intro X hx
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hE).2
  have hk := card_le_card hK
  rw [card_image_of_injective _ (map_injective f)] at hk
  refine ⟨K,hk.trans hL,fun _ hE => (mem_powersetCard.mp (mem_filter.mp hE).1).2,?_⟩
  intro A hA
  obtain ⟨E,hE,hEA⟩ := hC _ (mem_image_of_mem _ hA)
  let Y := A.filter (fun v => f v ∈ E)
  have hy : Y.map f = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hv).2
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp (hEA hx)
      exact mem_map.mpr ⟨v,mem_filter.mpr ⟨hv,hx⟩,rfl⟩
  exact ⟨Y,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    by rw [← card_map (f := f), hy,hU E hE]⟩,by rwa [hy]⟩,filter_subset _ _⟩

/-- One local estimate at 15 would suffice simultaneously at 13, 14 and 15. -/
theorem rankFiveReduction {k : ℕ} (hk : 2 ≤ k) (hn : 5 + k ≤ 15)
    (price : ∀ (G : Layer) (t : ℕ), G.IsUniform 6 → PackingBound 7 G t → PriceBound G t)
    (H : Finset (Finset (Fin (5+k)))) (hH : H.IsUniform 5) :
    ∃ D, H.IsCompleteHypergraphDecomposition 5 D ∧
      D.card ≤ Hypergraph.cliqueExtremalNumber (5+k) 5 6 := by
  apply exists_decomp_of_cover_bound (k := k) (r := 5) (by omega) hH
  intro t ht
  let U := uncovered 5 k H
  have hu : U.IsUniform (k-1) := uncovered_isUniform H
  have hd : (complHypergraph U).IsUniform 6 := by
    have := (complHypergraph_isUniform_iff (r := k-1) (by omega) U).mp hu
    rwa [show 5+k-(k-1) = 6 by omega] at this
  have hb : PackingBound 7 (complHypergraph U) t := by
    intro P hP hp
    obtain ⟨he,_,hpk⟩ := packing_compl (w := 6) (n := 5+k) (D := P) (by omega)
      (fun A h => hd A (hP h)) hp
    rw [show 5+k-6+1 = k by omega] at hpk
    rw [← he]
    apply ht _ _ hpk
    intro _ hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hx
    exact mem_complHypergraph.mp (hP hA)
  obtain ⟨L,hL,hU,hC⟩ := descend hn hd hb
    (fun G hG hT => coverOfPrices hG hT (price G t hG hT))
  refine ⟨complHypergraph L,⟨?_,?_⟩,by rwa [complHypergraph_card]⟩
  · intro X hX
    have := hU _ (mem_complHypergraph.mp hX)
    rw [complSet_card] at this
    omega
  · intro X hX
    obtain ⟨Y,hY,hs⟩ := hC (complSet X) (by simpa [U])
    exact ⟨complSet Y,by simpa,by simpa using complSet_subset_iff.mp hs⟩
end Erdos719.R5Reduction

namespace Erdos719.R5Reduction
open R4N12
/-- Rows are processed in nonincreasing order of marks. The first six
entries count partial avoiding placements. The rest accumulate the
fixed charge, survival numerator and unused part of the half-unit. -/
structure Account where
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  fixed : ℕ
  alive : ℕ
  left : ℕ

def startAccount : Account := ⟨0,0,0,0,0,0,0,1,336⟩

def Account.row (a : Account) (d : ℕ) : Account :=
  let q := d-3
  let s := if d < 2 then 0 else if d = 2 then 21 else 31
  let b := if d < 2 then 0 else if d = 2 then 42 else 72
  ⟨a.r1+(9-d), a.r2+a.r1*(8-d), a.r3+a.r2*(7-d), a.r4+a.r3*(6-d),
   a.r5+a.r4*(5-d), a.r6+a.r5*(4-d),
   a.fixed+(672*q+(16-q)*b)*(2520/(d+1)), a.alive*(16-q), a.left-s⟩

def Account.cost (a : Account) := a.fixed*16^5+a.alive*a.left*2520
def Account.missed (a : Account) := 10080*a.r4 + 2100*a.r5 + 3108*a.r6
def Account.good (a : Account) : Bool :=
  decide (2*a.cost*(5005*181440-a.missed) ≤ 9*399*181440*(672*2520*16^6))

def allAccounts : ℕ → ℕ → Account → Bool
  | 0, _, a => a.good
  | k+1, m, a => (List.range (m+1)).all fun d => allAccounts k d (a.row d)

theorem accounts_checked : allAccounts 6 9 startAccount = true := by decide +kernel

lemma nextAccount {k m d : ℕ} {a : Account} (h : allAccounts (k+1) m a = true)
    (hd : d ≤ m) : allAccounts k d (a.row d) = true := by
  rw [allAccounts,List.all_eq_true] at h
  exact h d (List.mem_range.mpr (by omega))

end Erdos719.R5Reduction
