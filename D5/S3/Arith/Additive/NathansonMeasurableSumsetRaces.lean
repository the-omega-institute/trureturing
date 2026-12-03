/- GID: D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/NathansonMeasurableSumsetRaces
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Compact real sets prescribe Lebesgue measure differences of iterated sumsets. -/

/-
admission_basis: escape-witness
proof_shape: content
escape_witness: volume_prescribed inverts the surviving-gap lengths for arbitrary
real offsets. witness_difference uses measure_frame_isolation to read those
offsets in the one-copy block of the actual sumset. The tail uses
prescribed_expand_tail to identify the sumsets after all gaps close.
Direct frozen dependencies: none.
Utility is none. The array entries are arbitrary real numbers and the tail has unbounded orders.
-/

import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Nathanson's real sumset measure races

The construction removes ordered gaps from a middle interval. Adding an
interval shortens each gap by the length added, so the surviving lengths
give a triangular system for the prescribed measure profile. Flanking
intervals fill the powers with two or more copies of the middle block.
-/

set_option autoImplicit false

namespace D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces

open Set MeasureTheory
open scoped BigOperators Function Pointwise

noncomputable section

private theorem interval_powers (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    n • Icc a b = Icc ((n : ℝ) * a) ((n : ℝ) * b) := by
  induction n with
  | zero => simp [Icc_self, Set.singleton_zero]
  | succ n ih =>
    rw [succ_nsmul, ih, Icc_add_Icc (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n)) hab]
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul]

private theorem compact_powers {s : Set ℝ} (hs : IsCompact s) (n : ℕ) : IsCompact (n • s) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact isCompact_singleton
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.add hs

private theorem powers_mono {s t : Set ℝ} (hst : s ⊆ t) (n : ℕ) : n • s ⊆ n • t := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact Set.add_subset_add ih hst

private theorem interval_union {a b c d : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    Icc a b ∪ Icc c d = Icc a d := by
  have had : a ≤ d := hac.trans (hcb.trans hbd)
  simpa only [min_eq_left hac, max_eq_right hbd] using Icc_union_Icc' hcb had

private def frame (Y : Set ℝ) : Set ℝ := (Icc 0 (5 / 6) ∪ Y) ∪ Icc 2 (17 / 6)

private theorem frame_bounds {Y : Set ℝ} (hy : Y ⊆ Icc (7 / 6) (5 / 3)) :
    frame Y ⊆ Icc 0 (17 / 6) := by
  intro x hx
  rcases hx with (hx | hx) | hx
  · exact ⟨hx.1, by linarith [hx.2]⟩
  · exact ⟨by linarith [(hy hx).1], by linarith [(hy hx).2]⟩
  · exact ⟨by linarith [hx.1], hx.2⟩

private theorem frame_powers {Y : Set ℝ} (hy : Y ⊆ Icc (7 / 6) (5 / 3)) (ha : 7 / 6 ∈ Y)
    {k : ℕ} (hk : 2 ≤ k) :
    k • frame Y = Icc 0 ((k : ℝ) * (17 / 6)) := by
  have left : Icc (0 : ℝ) (5 / 6) ⊆ frame Y := fun _ hx => Or.inl (Or.inl hx)
  have right : Icc (2 : ℝ) (17 / 6) ⊆ frame Y := fun _ hx => Or.inr hx
  have anchor : ({7 / 6} : Set ℝ) ⊆ frame Y := singleton_subset_iff.mpr (Or.inl (Or.inr ha))
  have upper : ∀ n : ℕ, n • frame Y ⊆ Icc 0 ((n : ℝ) * (17 / 6)) := by
    intro n
    simpa only [interval_powers 0 (17 / 6) (by norm_num) n, mul_zero] using
      powers_mono (frame_bounds hy) n
  apply Subset.antisymm (upper k)
  induction k, hk using Nat.le_induction with
  | base =>
    have sum : (2 : ℕ) • frame Y = frame Y + frame Y := by
      rw [show (2 : ℕ) = 1 + 1 by decide, add_nsmul, one_nsmul]
    rw [sum]
    have h₁ : Icc 0 (5 / 3 : ℝ) ⊆ frame Y + frame Y := by
      have hh := Set.add_subset_add left left
      rw [Icc_add_Icc (by norm_num) (by norm_num)] at hh
      convert hh using 1
      norm_num
    have h₂ : Icc (7 / 6 : ℝ) 2 ⊆ frame Y + frame Y := by
      have hh := Set.add_subset_add anchor left
      rw [singleton_add, image_const_add_Icc] at hh
      convert hh using 1
      norm_num
    have h₃ : Icc 2 (11 / 3 : ℝ) ⊆ frame Y + frame Y := by
      have hh := Set.add_subset_add left right
      rw [Icc_add_Icc (by norm_num) (by norm_num)] at hh
      convert hh using 1
      norm_num
    have h₄ : Icc (19 / 6 : ℝ) 4 ⊆ frame Y + frame Y := by
      have hh := Set.add_subset_add anchor right
      rw [singleton_add, image_const_add_Icc] at hh
      convert hh using 1
      norm_num
    have h₅ : Icc 4 (17 / 3 : ℝ) ⊆ frame Y + frame Y := by
      have hh := Set.add_subset_add right right
      rw [Icc_add_Icc (by norm_num) (by norm_num)] at hh
      convert hh using 1
      norm_num
    have h₁₂ : Icc 0 (2 : ℝ) ⊆ frame Y + frame Y := by
      rw [← interval_union (a := 0) (b := 5 / 3) (c := 7 / 6) (d := 2)
        (by norm_num) (by norm_num) (by norm_num)]
      exact union_subset h₁ h₂
    have h₁₂₃ : Icc 0 (11 / 3 : ℝ) ⊆ frame Y + frame Y := by
      rw [← interval_union (a := 0) (b := 2) (c := 2) (d := 11 / 3)
        (by norm_num) (by norm_num) (by norm_num)]
      exact union_subset h₁₂ h₃
    have h₁₂₃₄ : Icc 0 (4 : ℝ) ⊆ frame Y + frame Y := by
      rw [← interval_union (a := 0) (b := 11 / 3) (c := 19 / 6) (d := 4)
        (by norm_num) (by norm_num) (by norm_num)]
      exact union_subset h₁₂₃ h₄
    convert union_subset h₁₂₃₄ h₅ using 1
    rw [interval_union (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  | succ n hn ih =>
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [succ_nsmul]
    have l := Set.add_subset_add ih left
    have r := Set.add_subset_add ih right
    rw [Icc_add_Icc (by linarith) (by norm_num), zero_add] at l r
    rw [← interval_union (a := 0) (b := (n : ℝ) * (17 / 6) + 5 / 6)
      (c := 2) (d := (n + 1 : ℕ) * (17 / 6 : ℝ))
      (by norm_num) (by linarith) (by push_cast; linarith)]
    apply union_subset l
    convert r using 1
    push_cast
    congr 1
    ring

/-- A point of a sum of a union splits by the number of summands from the second set. -/
private theorem mem_union_powers (s t : Set ℝ) (h : ℕ) (x : ℝ) :
    x ∈ h • (s ∪ t) ↔ ∃ k ≤ h, x ∈ (h - k) • s + k • t := by
  induction h generalizing x with
  | zero =>
    simp
  | succ h ih =>
    rw [succ_nsmul]
    constructor
    · rintro ⟨u, hu, v, hv | hv, rfl⟩
      · obtain ⟨k, hk, hu⟩ := (ih u).mp hu
        refine ⟨k, by omega, ?_⟩
        rw [show h + 1 - k = h - k + 1 by omega, succ_nsmul, add_right_comm]
        exact Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩
      · obtain ⟨k, hk, hu⟩ := (ih u).mp hu
        refine ⟨k + 1, by omega, ?_⟩
        rw [show h + 1 - (k + 1) = h - k by omega, succ_nsmul, ← add_assoc]
        exact Set.mem_add.mpr ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨k, hk, hx⟩
      by_cases hkh : k ≤ h
      · rw [show h + 1 - k = h - k + 1 by omega, succ_nsmul, add_right_comm] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
        exact Set.mem_add.mpr ⟨u, (ih u).mpr ⟨k, hkh, hu⟩, v, Or.inl hv, rfl⟩
      · have he : k = h + 1 := by omega
        subst k
        simp only [Nat.sub_self, zero_nsmul, zero_add, succ_nsmul] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hx
        refine Set.mem_add.mpr ⟨u, (ih u).mpr ⟨h, le_rfl, ?_⟩, v, Or.inr hv, rfl⟩
        simpa using hu

/-- Ordered open gaps inside a closed real interval. -/
private structure Gaps (H : ℕ) (a b : ℝ) where
  left : Fin H → ℝ
  right : Fin H → ℝ
  bounds : ∀ i, a ≤ left i ∧ left i ≤ right i ∧ right i ≤ b
  ordered : ∀ i j, i < j → right i ≤ left j

namespace Gaps

variable {H : ℕ} {a b : ℝ} (G : Gaps H a b)

/-- The gap complement after the left endpoints have advanced by `t`. -/
private def shaved (t : ℝ) : Set ℝ := Icc a (b + t) \ ⋃ i, Ioo (G.left i + t) (G.right i)

private def carrier : Set ℝ := G.shaved 0

private theorem carrier_eq : G.carrier = Icc a b \ ⋃ i, Ioo (G.left i) (G.right i) := by
  simp [carrier, shaved]

private theorem carrier_subset : G.carrier ⊆ Icc a b := by rw [G.carrier_eq]; exact sdiff_subset

private theorem anchor (hab : a ≤ b) : a ∈ G.carrier := by
  rw [G.carrier_eq]
  refine ⟨⟨le_rfl, hab⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  exact fun i hi => (not_lt_of_ge (G.bounds i).1) hi.1

private theorem right_mem (i : Fin H) : G.right i ∈ G.carrier := by
  rw [G.carrier_eq]
  refine ⟨⟨le_trans (G.bounds i).1 (G.bounds i).2.1, (G.bounds i).2.2⟩, ?_⟩
  simp only [mem_iUnion, mem_Ioo, not_exists]
  intro j hj
  rcases lt_trichotomy j i with h | rfl | h
  · have ho := G.ordered j i h
    linarith [(G.bounds i).2.1]
  · exact lt_irrefl _ hj.2
  · exact (not_lt_of_ge (G.ordered i j h)) hj.1

private theorem expand (hab : a ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    G.carrier + Icc 0 t = G.shaved t := by
  ext x
  rw [Set.mem_add]
  change (∃ y ∈ G.carrier, ∃ d ∈ Icc (0 : ℝ) t, y + d=x) ↔
    x ∈ Icc a (b + t) \ ⋃ i, Ioo (G.left i + t) (G.right i)
  simp only [mem_sdiff, mem_Icc, mem_iUnion, mem_Ioo, not_exists]
  constructor
  · rintro ⟨y, hy, d, hd, rfl⟩
    have hy' := G.carrier_subset hy
    refine ⟨⟨by linarith [hy'.1, hd.1], by linarith [hy'.2, hd.2]⟩, ?_⟩
    intro i hi
    rw [G.carrier_eq] at hy
    apply hy.2
    exact mem_iUnion.mpr ⟨i, ⟨by linarith [hi.1, hd.2], by linarith [hi.2, hd.1]⟩⟩
  · rintro ⟨⟨hax, hxb⟩, hx⟩
    let y := max a (x - t)
    have ya : a ≤ y := le_max_left _ _
    have yb : y ≤ b := max_le hab (by linarith)
    have xy : y ≤ x := max_le hax (by linarith)
    have yt : x - t ≤ y := le_max_right _ _
    by_cases hy : y ∈ G.carrier
    · exact ⟨y, hy, x - y, ⟨by linarith, by linarith⟩, by ring⟩
    · have hy' : y ∈ ⋃ i, Ioo (G.left i) (G.right i) := by
        rw [G.carrier_eq] at hy
        by_contra hn
        exact hy ⟨⟨ya, yb⟩, hn⟩
      obtain ⟨i, hi₁, hi₂⟩ := mem_iUnion.mp hy'
      have hyt : y = x - t := by
        apply max_eq_right
        by_contra! h
        have he : y = a := max_eq_left h.le
        linarith [(G.bounds i).1]
      have hix : G.right i ≤ x := by
        by_contra! h
        exact hx i ⟨by linarith, h⟩
      exact ⟨G.right i, G.right_mem i, x - G.right i, ⟨by linarith, by linarith⟩, by ring⟩

private theorem all_gaps_closed {t : ℝ} (h : ∀ i, G.right i - G.left i ≤ t) :
    G.shaved t = Icc a (b + t) := by
  have empty : (⋃ i, Ioo (G.left i + t) (G.right i)) = ∅ := by
    apply iUnion_eq_empty.mpr
    intro i
    exact Ioo_eq_empty_of_le (by linarith [h i])
  simp [shaved, empty]

private theorem volume_shaved (hab : a ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (G.shaved t) =
      b - a + t-∑ i, max (G.right i - G.left i - t) 0 := by
  let W : Fin H → Set ℝ := fun i => Ioo (G.left i + t) (G.right i)
  have hW (i : Fin H) : W i ⊆ Icc a (b + t) := by
    intro x hx
    change G.left i + t < x ∧ x < G.right i at hx
    exact ⟨by linarith [(G.bounds i).1, hx.1], by linarith [(G.bounds i).2.2, hx.2]⟩
  have hfin : volume (Icc a (b + t)) ≠ ⊤ := isCompact_Icc.measure_ne_top
  have hpair : Pairwise (Disjoint on W) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    change G.left i + t < x ∧ x < G.right i at hx
    change G.left j + t < x ∧ x < G.right j at hy
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [G.ordered i j h, hx.2, hy.1]
    · linarith [G.ordered j i h, hy.2, hx.1]
  change volume.real (Icc a (b + t) \ ⋃ i, W i) = _
  rw [measureReal_sdiff (iUnion_subset hW) (MeasurableSet.iUnion fun _ => measurableSet_Ioo) hfin,
    measureReal_iUnion_fintype hpair (fun _ => measurableSet_Ioo)
      (fun i => measure_ne_top_of_subset (hW i) hfin),
    Real.volume_real_Icc_of_le (by linarith)]
  simp only [W, Real.volume_real_Ioo]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring

private def intervalLeft (j : Fin (H + 1)) : ℝ :=
  if hj : 0 < j.val then G.right ⟨j.val - 1, by omega⟩ else a

private def intervalRight (j : Fin (H + 1)) : ℝ :=
  if hj : j.val < H then G.left ⟨j.val, hj⟩ else b

private theorem carrier_intervals :
    G.carrier = ⋃ j, Icc (G.intervalLeft j) (G.intervalRight j) := by
  classical
  rw [G.carrier_eq]
  ext x
  simp only [mem_sdiff, mem_Icc, mem_iUnion, mem_Ioo, not_exists]
  constructor
  · rintro ⟨⟨ha, hb⟩, hx⟩
    let p (j : ℕ) := H ≤ j ∨ ∃ hj : j < H, x ≤ G.left ⟨j, hj⟩
    have hex : ∃ j, p j := ⟨H, Or.inl le_rfl⟩
    let j := Nat.find hex
    have hjH : j ≤ H := Nat.find_min' hex (show p H from Or.inl le_rfl)
    have hp : p j := Nat.find_spec hex
    refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · unfold intervalLeft
      dsimp only
      split
      · rename_i hj
        have hn := Nat.find_min hex (m := j - 1) (by omega)
        have hlt : j - 1 < H := by omega
        have hl : G.left ⟨j - 1, hlt⟩ < x := lt_of_not_ge (fun h => hn (Or.inr ⟨hlt, h⟩))
        exact le_of_not_gt (fun hh => hx ⟨j - 1, hlt⟩ ⟨hl, hh⟩)
      · exact ha
    · unfold intervalRight
      dsimp only
      split
      · rename_i hj
        rcases hp with h | ⟨_, h⟩
        · omega
        · exact h
      · exact hb
  · rintro ⟨j, hjl, hjr⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply le_trans _ hjl
      unfold intervalLeft
      split
      · exact ((G.bounds _).1).trans (G.bounds _).2.1
      · exact le_rfl
    · apply hjr.trans
      unfold intervalRight
      split
      · exact ((G.bounds _).2.1).trans (G.bounds _).2.2
      · exact le_rfl
    · intro i hi
      by_cases h : i.val < j.val
      · have pos : 0 < j.val := by omega
        rw [intervalLeft, dite_eq_left pos] at hjl
        have hk : i.val ≤ j.val - 1 := by omega
        rcases lt_or_eq_of_le hk with hk | hk
        · have ho := G.ordered i ⟨j.val - 1, by omega⟩ hk
          linarith [ho, (G.bounds ⟨j.val - 1, by omega⟩).2.1, hi.2]
        · have eq : i = (⟨j.val - 1, by omega⟩ : Fin H) := Fin.ext hk
          rw [← eq] at hjl
          exact (not_lt_of_ge hjl) hi.2
      · have hj : j.val < H := by omega
        rw [intervalRight, dite_eq_left hj] at hjr
        rcases lt_or_eq_of_le (show j.val ≤ i.val by omega) with hk | hk
        · have ho := G.ordered ⟨j.val, hj⟩ i hk
          linarith [ho, (G.bounds ⟨j.val, hj⟩).2.1, hi.1]
        · have eq : (⟨j.val, hj⟩ : Fin H) = i := Fin.ext hk
          rw [eq] at hjr
          exact (not_lt_of_ge hjr) hi.1

private theorem compact_carrier : IsCompact G.carrier := by
  rw [G.carrier_intervals]
  exact isCompact_iUnion fun _ => isCompact_Icc

end Gaps

private def base (d : ℝ) (Y : Set ℝ) : Set ℝ := Icc 0 d ∪ (({4} : Set ℝ) + frame Y)

private def tail (d : ℝ) (h : ℕ) : Set ℝ :=
  ⋃ k : Fin (h + 1), ⋃ _ : 2 ≤ k.val,
    Icc (4 * (k : ℕ)) (4 * (k : ℕ) + (k : ℕ) * (17 / 6) + (h - k.val : ℕ) * d)

private theorem compact_tail (d : ℝ) (h : ℕ) : IsCompact (tail d h) := by
  exact isCompact_iUnion fun _ => isCompact_iUnion fun _ => isCompact_Icc

private theorem tail_lower {d x : ℝ} {h : ℕ} (hx : x ∈ tail d h) : 8 ≤ x := by
  simp only [tail, mem_iUnion, mem_Icc] at hx
  obtain ⟨k, hk, hx⟩ := hx
  have hkR : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
  linarith [hx.1]

private theorem compact_frame {Y : Set ℝ} (hy : IsCompact Y) : IsCompact (frame Y) :=
  (isCompact_Icc.union hy).union isCompact_Icc

private theorem compact_base {d : ℝ} {Y : Set ℝ} (hy : IsCompact Y) : IsCompact (base d Y) :=
  isCompact_Icc.union (isCompact_singleton.add (compact_frame hy))

/-- Decomposition by zero, one, or at least two summands from the translated frame. -/
private theorem base_powers {d : ℝ} (hd : 0 ≤ d) {Y : Set ℝ}
    (hy : Y ⊆ Icc (7 / 6) (5 / 3)) (ha : 7 / 6 ∈ Y) {h : ℕ} (hh : 0 < h) :
    h • base d Y =
      Icc 0 ((h : ℝ) * d) ∪
        (({4} : Set ℝ) + (frame Y + Icc 0 ((h - 1 : ℕ) * d)) ∪ tail d h) := by
  have aux (k : ℕ) : (h - k) • Icc (0 : ℝ) d = Icc 0 ((h - k : ℕ) * d) := by
    rw [interval_powers _ _ hd, mul_zero]
  have hzero : (h - 0) • Icc (0 : ℝ) d + (0 : ℕ) • (({4} : Set ℝ) + frame Y) =
      Icc 0 ((h : ℝ) * d) := by rw [aux, zero_nsmul, add_zero, Nat.sub_zero]
  have hone : (h - 1) • Icc (0 : ℝ) d + (1 : ℕ) • (({4} : Set ℝ) + frame Y) =
      ({4} : Set ℝ) + (frame Y + Icc 0 ((h - 1 : ℕ) * d)) := by
    rw [aux, one_nsmul, add_comm, add_assoc]
  have hmany (k : ℕ) (hk : 2 ≤ k) :
      (h - k) • Icc (0 : ℝ) d + k • (({4} : Set ℝ) + frame Y) =
        Icc (4 * (k : ℝ)) (4 * k + (k : ℝ) * (17 / 6) + (h - k : ℕ) * d) := by
    rw [aux, nsmul_add, Set.nsmul_singleton, frame_powers hy ha hk,
      add_comm, add_assoc, Icc_add_Icc (by positivity) (by positivity), singleton_add,
      image_const_add_Icc, nsmul_eq_mul]
    congr 1 <;> ring
  ext x
  rw [base, mem_union_powers]
  simp only [mem_union, tail, mem_iUnion]
  constructor
  · rintro ⟨k, hk, hx⟩
    by_cases hz : k = 0
    · subst k
      exact Or.inl (hzero ▸ hx)
    by_cases ho : k = 1
    · subst k
      exact Or.inr (Or.inl (hone ▸ hx))
    · have h2 : 2 ≤ k := by omega
      exact Or.inr (Or.inr ⟨⟨k, by omega⟩, h2, hmany k h2 ▸ hx⟩)
  · rintro (hx | hx | ⟨k, hk, hx⟩)
    · exact ⟨0, Nat.zero_le _, hzero.symm ▸ hx⟩
    · exact ⟨1, hh, hone.symm ▸ hx⟩
    · exact ⟨k, by omega, (hmany k hk).symm ▸ hx⟩

private theorem measure_translate (c : ℝ) (S : Set ℝ) :
    volume.real (({c} : Set ℝ) + S) = volume.real S := by
  rw [Set.singleton_add, Measure.real, Measure.real]
  congr 1
  have heq : (fun x => c + x) '' S = (fun x => -c + x) ⁻¹' S := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨-c + x, hx, by ring⟩
  rw [heq, measure_preimage_add]

private theorem measure_frame_isolation {d : ℝ} (hd : 0 ≤ d) {h : ℕ} (hh : 0 < h)
    (small : (h : ℝ) * d ≤ 1 / 32) {Y : Set ℝ} (hy : Y ⊆ Icc (7 / 6) (5 / 3))
    (ha : 7 / 6 ∈ Y) (hc : IsCompact Y) :
    ∃ C : ℝ, volume.real (h • base d Y) = C + volume.real (Y + Icc 0 ((h - 1 : ℕ) * d)) ∧
      C = volume.real ((Icc 0 ((h : ℝ) * d) ∪ tail d h) ∪
        (Icc 4 (4 + 5 / 6 + (h - 1 : ℕ) * d) ∪ Icc 6 (4 + 17 / 6 + (h - 1 : ℕ) * d))) := by
  let t : ℝ := (h - 1 : ℕ) * d
  have ht : 0 ≤ t := by positivity
  have hts : t ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h 1) hd).trans small
  let S : Set ℝ := (Icc 0 ((h : ℝ) * d) ∪ tail d h) ∪
    (Icc 4 (4 + 5 / 6 + t) ∪ Icc 6 (4 + 17 / 6 + t))
  let W : Set ℝ := ({4} : Set ℝ) + (Y + Icc 0 t)
  have eq : h • base d Y = S ∪ W := by
    rw [base_powers hd hy ha hh]
    change Icc 0 ((h : ℝ) * d) ∪ (({4} : Set ℝ) + (frame Y + Icc 0 t) ∪ tail d h) = _
    unfold frame S W
    rw [union_add, union_add, Icc_add_Icc (by norm_num) ht, Icc_add_Icc (by norm_num) ht]
    repeat rw [add_union]
    rw [Set.singleton_add (t := Icc _ _), Set.singleton_add (t := Icc (2 + 0) _),
      image_const_add_Icc, image_const_add_Icc]
    simp only [add_zero, ← add_assoc]
    norm_num
    ext x
    simp only [mem_union]
    tauto
  have hs : IsCompact S :=
    (isCompact_Icc.union (compact_tail d h)).union (isCompact_Icc.union isCompact_Icc)
  have hw : IsCompact W := isCompact_singleton.add (hc.add isCompact_Icc)
  have hwBound : W ⊆ Icc (4 + 7 / 6) (4 + 5 / 3 + t) := by
    have he := Set.add_subset_add (Subset.rfl (s := ({4} : Set ℝ)))
      (Set.add_subset_add hy (Subset.rfl (s := Icc 0 t)))
    rw [Icc_add_Icc (by norm_num) ht, Set.singleton_add (t := Icc _ _), image_const_add_Icc,
      add_zero, ← add_assoc] at he
    simpa only [W, add_assoc] using he
  have hsep : Disjoint S W := by
    apply disjoint_left.mpr
    intro x hx hxw
    have hxb := hwBound hxw
    rcases hx with (hx | hx) | (hx | hx)
    · linarith [hx.2, hxb.1]
    · linarith [tail_lower hx, hxb.2]
    · linarith [hx.2, hxb.1]
    · linarith [hx.1, hxb.2]
  exact ⟨volume.real S, by
    rw [eq, measureReal_union hsep hw.isClosed.measurableSet hs.measure_ne_top hw.measure_ne_top,
      measure_translate], rfl⟩

private theorem measure_dilation {L : ℝ} (hL : 0 < L) (S : Set ℝ) :
    volume.real ((L * ·) '' S) = L * volume.real S := by
  have heq : (L * ·) '' S = (L⁻¹ * ·) ⁻¹' S := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [← mul_assoc, inv_mul_cancel₀ hL.ne'] using hy
    · intro hx
      exact ⟨L⁻¹ * x, hx, by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]⟩
  rw [heq, Measure.real, Real.volume_preimage_mul_left (inv_ne_zero hL.ne'),
    inv_inv, abs_of_pos hL, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, Measure.real]

private theorem dilation_powers (L : ℝ) (h : ℕ) (S : Set ℝ) :
    h • ((L * ·) '' S) = (L * ·) '' (h • S) := by
  let f : ℝ →+ ℝ := ⟨⟨(L * ·), mul_zero _⟩, mul_add _⟩
  exact (Set.image_nsmul f S h).symm

private theorem dilation_Icc {L : ℝ} (hL : 0 < L) (a b : ℝ) :
    (L * ·) '' Icc a b = Icc (L * a) (L * b) := by
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left ha hL.le, mul_le_mul_of_nonneg_left hb hL.le⟩
  · rintro ⟨ha, hb⟩
    refine ⟨x / L, ⟨(le_div_iff₀ hL).2 ?_, (div_le_iff₀ hL).2 ?_⟩, ?_⟩
    · simpa [mul_comm] using ha
    · simpa [mul_comm] using hb
    · field_simp

variable {n H : ℕ}

/-- The order index is one less than the sumset order. -/
private def offset (θ : Fin (n - 1) → Fin H → ℝ) (i k : ℕ) : ℝ :=
  if hk : k < H then
    -∑ j ∈ Finset.range i, if hj : j < n - 1 then θ ⟨j, hj⟩ ⟨k, hk⟩ else 0
  else 0

private theorem offset_step (θ : Fin (n - 1) → Fin H → ℝ) (i : Fin (n - 1)) (k : Fin H) :
    offset θ i.val k.val - offset θ (i.val + 1) k.val = θ i k := by
  simp [offset, Finset.sum_range_succ]

private def jump (θ : Fin (n - 1) → Fin H → ℝ) (i r : ℕ) : ℝ :=
  offset θ i r - offset θ i (r + 1)

private theorem jump_telescope (θ : Fin (n - 1) → Fin H → ℝ) (i : ℕ) (k : Fin H) :
    ∑ r ∈ Finset.Ico k.val H, jump θ i r = offset θ i k.val := by
  have he := Finset.sum_Ico_sub (offset θ i) k.isLt.le
  have hz : offset θ i H = 0 := by simp [offset]
  simp only [hz, zero_sub] at he
  calc
    _ = -(∑ r ∈ Finset.Ico k.val H, (offset θ i (r + 1) - offset θ i r)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r _
      unfold jump
      ring
    _ = _ := by rw [he, neg_neg]

private def step (H : ℕ) : ℝ := 1 / (16 * (H : ℝ)^2)

private theorem step_pos (hH : 2 ≤ H) : 0 < step H := by
  have h : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  unfold step
  positivity

private theorem step_mul_square (hH : 2 ≤ H) : (H : ℝ)^2 * step H = 1 / 16 := by
  have h : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  unfold step
  field_simp

private theorem step_small (hH : 2 ≤ H) : (H : ℝ) * step H ≤ 1 / 32 := by
  have h : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have p := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (Nat.cast_nonneg H) (step_pos hH).le)
  nlinarith only [p, step_mul_square hH]

private def budget (θ : Fin (n - 1) → Fin H → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ r : Fin H, |jump θ i.val r.val|

private def scale (θ : Fin (n - 1) → Fin H → ℝ) : ℝ := 1 + 4 * budget θ / step H

private theorem budget_nonneg (θ : Fin (n - 1) → Fin H → ℝ) : 0 ≤ budget θ := by
  unfold budget
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem scale_pos (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) : 0 < scale θ := by
  have := step_pos hH
  have := budget_nonneg θ
  unfold scale
  positivity

private theorem jump_small (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) (r : Fin H) :
    |jump θ i.val r.val / scale θ| < step H / 4 := by
  have hb : |jump θ i.val r.val| ≤ budget θ :=
    (Finset.single_le_sum (f := fun r : Fin H => |jump θ i.val r.val|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ r)).trans
      (Finset.single_le_sum (f := fun i : Fin n => ∑ r : Fin H, |jump θ i.val r.val|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hd := step_pos hH
  have hL := scale_pos θ hH
  rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL]
  have he : (step H / 4) * scale θ = step H / 4 + budget θ := by
    unfold scale
    field_simp
  rw [he]
  linarith

private def gapSize (θ : Fin (n - 1) → Fin H → ℝ) (i : Fin n) (r : ℕ) : ℝ :=
  ((r : ℝ) + 1 / 2) * step H - jump θ i.val r / scale θ

private theorem gap_bounds (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) (r : Fin H) :
    (r.val : ℝ) * step H < gapSize θ i r.val ∧
      gapSize θ i r.val < ((r.val : ℝ) + 1) * step H := by
  have hs := abs_lt.mp (jump_small θ hH i r)
  have hd := step_pos hH
  unfold gapSize
  constructor <;> linarith only [hs.1, hs.2, hd]

private def leftEndpoint (H r : ℕ) : ℝ :=
  7 / 6 + (2 * (H : ℝ) * ((r : ℝ) + 1)) * step H

private def prescribedGaps (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) :
    Gaps H (7 / 6) (5 / 3) where
  left r := leftEndpoint H r.val
  right r := leftEndpoint H r.val + gapSize θ i r.val
  bounds r := by
    have hd := step_pos hH
    have hr : (r.val : ℝ) + 1 ≤ H := by exact_mod_cast r.isLt
    have hgap := gap_bounds θ hH i r
    have hm := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2 * (H : ℝ) * step H by positivity)
    have hwidth := mul_le_mul_of_nonneg_right hr hd.le
    have hc : (H : ℝ)^2 * step H = 1 / 16 := step_mul_square hH
    have hs := step_small hH
    have hn : 0 ≤ (r.val : ℝ) * step H := by positivity
    have hleft : 0 ≤ (2 * (H : ℝ) * ((r.val : ℝ) + 1)) * step H := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold leftEndpoint
      linarith
    · linarith
    · unfold leftEndpoint
      nlinarith only [hgap.2, hm, hwidth, hc, hs]
  ordered r s hrs := by
    have hd := step_pos hH
    have hr : (r.val : ℝ) + 1 ≤ H := by exact_mod_cast r.isLt
    have hrs' : (r.val : ℝ) + 1 ≤ s.val := by
      exact_mod_cast (show r.val + 1 ≤ s.val from hrs)
    have hm := mul_le_mul_of_nonneg_right hrs'
      (show 0 ≤ 2 * (H : ℝ) * step H by positivity)
    have hwidth := mul_le_mul_of_nonneg_right hr hd.le
    have hgap := (gap_bounds θ hH i r).2
    have hnonneg : 0 ≤ (H : ℝ) * step H := by positivity
    unfold leftEndpoint
    nlinarith only [hm, hwidth, hgap, hnonneg]

private theorem prescribed_width
    (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) (r : Fin H) :
    (prescribedGaps θ hH i).right r - (prescribedGaps θ hH i).left r = gapSize θ i r.val := by
  change leftEndpoint H r.val + gapSize θ i r.val - leftEndpoint H r.val = _
  ring

private def commonProfile (H k : ℕ) : ℝ :=
  (5 / 3 : ℝ) - 7 / 6 + (k : ℝ) * step H -
    ∑ r ∈ Finset.Ico k H, (((r : ℝ) + 1 / 2) * step H - (k : ℝ) * step H)

private theorem volume_prescribed
    (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) (k : Fin H) :
    volume.real ((prescribedGaps θ hH i).carrier + Icc 0 ((k.val : ℝ) * step H)) =
      commonProfile H k.val + offset θ i.val k.val / scale θ := by
  have hd := step_pos hH
  let G := prescribedGaps θ hH i
  let t := (k.val : ℝ) * step H
  have ht : 0 ≤ t := by dsimp [t]; positivity
  rw [G.expand (by norm_num) ht, G.volume_shaved (by norm_num) ht]
  have hs : (∑ r : Fin H, max (G.right r - G.left r - t) 0) =
      ∑ r ∈ Finset.Ico k.val H, (gapSize θ i r - t) := by
    have he (r : Fin H) : max (G.right r - G.left r - t) 0 =
        if k.val ≤ r.val then gapSize θ i r.val - t else 0 := by
      rw [prescribed_width]
      by_cases hr : k.val ≤ r.val
      · rw [ite_eq_left hr, max_eq_left]
        have h := mul_le_mul_of_nonneg_right (show (k.val : ℝ) ≤ r.val by exact_mod_cast hr) hd.le
        linarith [(gap_bounds θ hH i r).1]
      · rw [ite_eq_right hr, max_eq_right]
        have h := mul_le_mul_of_nonneg_right
          (show (r.val : ℝ) + 1 ≤ k.val by exact_mod_cast (show r.val + 1 ≤ k.val by omega)) hd.le
        linarith [(gap_bounds θ hH i r).2]
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun r => if k.val ≤ r then gapSize θ i r - t else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp [Finset.mem_Ico, and_comm]
  rw [hs]
  have hsum : (∑ r ∈ Finset.Ico k.val H, (gapSize θ i r - t)) =
      (∑ r ∈ Finset.Ico k.val H, (((r : ℝ) + 1 / 2) * step H - t)) -
      offset θ i.val k.val / scale θ := by
    calc
      _ = ∑ r ∈ Finset.Ico k.val H,
          ((((r : ℝ) + 1 / 2) * step H - t) - jump θ i.val r / scale θ) := by
        apply Finset.sum_congr rfl
        intro r _
        unfold gapSize
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, jump_telescope]
  rw [hsum]
  unfold commonProfile
  dsimp only [t]
  ring

private theorem prescribed_expand_tail (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n)
    {k : ℕ} (hk : H ≤ k) :
    (prescribedGaps θ hH i).carrier + Icc 0 ((k : ℝ) * step H) =
      Icc (7 / 6) (5 / 3 + (k : ℝ) * step H) := by
  have hd := step_pos hH
  rw [Gaps.expand _ (by norm_num) (by positivity)]
  apply Gaps.all_gaps_closed
  intro r
  rw [prescribed_width]
  have h := mul_le_mul_of_nonneg_right
    (show (r.val : ℝ) + 1 ≤ k by exact_mod_cast (show r.val + 1 ≤ k by omega)) hd.le
  linarith [(gap_bounds θ hH i r).2]

/-- A union of at most `m` closed intervals, padded with empty intervals if needed. -/
def IntervalUnion (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ a b : Fin m → ℝ, S = ⋃ j, Icc (a j) (b j)

private theorem intervalUnion_prepend {m : ℕ} {S : Set ℝ}
    (hS : IntervalUnion m S) (a b : ℝ) : IntervalUnion (m + 1) (Icc a b ∪ S) := by
  obtain ⟨l, u, rfl⟩ := hS
  refine ⟨Fin.cons a l, Fin.cons b u, ?_⟩
  rw [iUnion_fin_add_one_eq_iUnion_succ]
  simp [Function.comp_def]

private theorem intervalUnion_translate {m : ℕ} {S : Set ℝ}
    (hS : IntervalUnion m S) (c : ℝ) : IntervalUnion m (({c} : Set ℝ) + S) := by
  obtain ⟨a, b, rfl⟩ := hS
  refine ⟨fun i => c + a i, fun i => c + b i, ?_⟩
  simp only [Set.add_iUnion, Set.singleton_add, image_const_add_Icc]

private theorem intervalUnion_dilate {m : ℕ} {S : Set ℝ}
    (hS : IntervalUnion m S) {L : ℝ} (hL : 0 < L) : IntervalUnion m ((L * ·) '' S) := by
  obtain ⟨a, b, rfl⟩ := hS
  refine ⟨fun i => L * a i, fun i => L * b i, ?_⟩
  simp only [Set.image_iUnion, dilation_Icc hL]

private theorem base_intervals {H : ℕ} {Y : Set ℝ} {d : ℝ}
    (hy : IntervalUnion (H + 1) Y) : IntervalUnion (H + 4) (base d Y) := by
  have hz : IntervalUnion (H + 3) (frame Y) := by
    unfold frame
    rw [union_comm (Icc (0 : ℝ) (5 / 6) ∪ Y)]
    exact intervalUnion_prepend (intervalUnion_prepend hy 0 (5 / 6)) 2 (17 / 6)
  exact intervalUnion_prepend (intervalUnion_translate hz 4) 0 d

variable {n H : ℕ}

private def witnessSet (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) : Set ℝ :=
  (scale θ * ·) '' base (step H) (prescribedGaps θ hH i).carrier

private theorem witness_compact (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) :
    IsCompact (witnessSet θ hH i) :=
  (compact_base (prescribedGaps θ hH i).compact_carrier).image (continuous_const.mul continuous_id)

private theorem witness_intervals
    (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H) (i : Fin n) :
    IntervalUnion (H + 4) (witnessSet θ hH i) := by
  let G := prescribedGaps θ hH i
  have hy : IntervalUnion (H + 1) G.carrier :=
    ⟨G.intervalLeft, G.intervalRight, G.carrier_intervals⟩
  exact intervalUnion_dilate (base_intervals hy) (scale_pos θ hH)

private theorem witness_difference
    (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H)
    (i j : Fin n) (k : Fin H) :
    volume.real ((k.val + 1) • witnessSet θ hH i) -
      volume.real ((k.val + 1) • witnessSet θ hH j) =
      offset θ i.val k.val - offset θ j.val k.val := by
  have hd := step_pos hH
  have hL := scale_pos θ hH
  have hbound : ((k.val + 1 : ℕ) : ℝ) * step H ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) hd.le).trans (step_small hH)
  have mass (i : Fin n) :=
    measure_frame_isolation hd.le (h := k.val + 1)
      (Nat.zero_lt_succ k.val) hbound
    (prescribedGaps θ hH i).carrier_subset
    ((prescribedGaps θ hH i).anchor (by norm_num))
    (prescribedGaps θ hH i).compact_carrier
  obtain ⟨Ci, hi, hCi⟩ := mass i
  obtain ⟨Cj, hj, hCj⟩ := mass j
  have readout (j : Fin n) :
      volume.real ((prescribedGaps θ hH j).carrier + Icc 0 (((k.val + 1) - 1 : ℕ) * step H)) =
        commonProfile H k.val + offset θ j.val k.val / scale θ := by
    rw [show k.val + 1 - 1 = k.val by omega]
    exact volume_prescribed θ hH j k
  rw [readout i] at hi
  rw [readout j] at hj
  unfold witnessSet
  rw [dilation_powers, dilation_powers, measure_dilation hL, measure_dilation hL, hi, hj, hCi, hCj]
  simp only [mul_add, mul_div_cancel₀ _ hL.ne']
  ring

private theorem witness_equal_tail (θ : Fin (n - 1) → Fin H → ℝ) (hH : 2 ≤ H)
    (i j : Fin n) {h : ℕ} (hh : H + 1 ≤ h) :
    h • witnessSet θ hH i = h • witnessSet θ hH j := by
  have hd := step_pos hH
  have hp : 0 < h := by omega
  have hk : H ≤ h - 1 := by omega
  unfold witnessSet
  simp only [dilation_powers]
  congr 1
  rw [base_powers hd.le (prescribedGaps θ hH i).carrier_subset
      ((prescribedGaps θ hH i).anchor (by norm_num)) hp,
    base_powers hd.le (prescribedGaps θ hH j).carrier_subset
      ((prescribedGaps θ hH j).anchor (by norm_num)) hp]
  simp only [frame, union_add, prescribed_expand_tail θ hH _ hk]

/-- The real - line assertion of Nathanson's Problem 2, with the interval bound
and identical higher pointwise sumsets from the construction. -/
theorem nathanson_problem_two_real (n H : ℕ) (hn : 2 ≤ n) (hH : 2 ≤ H)
    (θ : Fin (n - 1) → Fin H → ℝ) :
    ∃ A : Fin n → Set ℝ,
      (∀ i, IsCompact (A i) ∧ IntervalUnion (H + 4) (A i)) ∧
      (∀ (i : Fin n) (h : ℕ), MeasurableSet (h • A i) ∧ volume (h • A i) ≠ ⊤) ∧
      (∀ (i : Fin (n - 1)) (k : Fin H),
        volume.real ((k.val + 1) • A ⟨i.val, by have := i.isLt; omega⟩) -
          volume.real ((k.val + 1) • A ⟨i.val + 1, by have := i.isLt; omega⟩) = θ i k) ∧
      (∀ (i j : Fin n) (h : ℕ), H + 1 ≤ h → h • A i = h • A j) := by
  refine ⟨witnessSet θ hH, fun i => ⟨witness_compact θ hH i, witness_intervals θ hH i⟩,
    fun i h => ?_, fun i k => ?_, fun i j h hh => witness_equal_tail θ hH i j hh⟩
  · have hc := compact_powers (witness_compact θ hH i) h
    exact ⟨hc.isClosed.measurableSet, hc.measure_ne_top⟩
  · rw [witness_difference]
    exact offset_step θ i k

end
end D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces
