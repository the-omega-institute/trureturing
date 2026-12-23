/- GID: D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Actual multiplicity boxes of three-label families have exact slice counts. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Coordinate slices of three-label multiset families

The cross-intersection threshold is a bound on coordinate gaps. Family extrema
give a containing box whose slice can be counted by disjoint cap violations.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamily.WangHouThreeLabelSlices

/-- Every member of the family has total multiplicity `k`. -/
def IsKFamily {α : Type*} (k : ℕ) (A : Finset (Multiset α)) : Prop :=
  ∀ m ∈ A, m.card = k

def CrossIntersects {α : Type*} [DecidableEq α]
    (t : ℕ) (A B : Finset (Multiset α)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, t ≤ (x ∩ y).card

abbrev M := Multiset (Fin 3)

theorem card_eq_sum (m : M) : m.card = ∑ i : Fin 3, m.count i :=
  (Multiset.sum_count_eq_card (s := Finset.univ) (fun a _ => Finset.mem_univ a)).symm

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi : i.val < 3 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem deficit_le_iff {k d : ℕ} {x y : M} (hx : x.card = k) (hy : y.card = k) :
    k - (x ∩ y).card ≤ d ↔
      ∀ i : Fin 3, x.count i ≤ y.count i + d ∧ y.count i ≤ x.count i + d := by
  rw [card_eq_sum] at hx hy ⊢
  simp only [Fin.sum_univ_three, Multiset.count_inter] at hx hy ⊢
  constructor
  · intro h i
    rcases fin3_cases i with rfl | rfl | rfl <;> constructor <;> omega
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega

/-- The absolute gap of two natural multiplicities. -/
def countGap (a b : ℕ) : ℕ := (a - b) + (b - a)

def maxGap (x y : M) : ℕ :=
  max (countGap (x.count 0) (y.count 0))
    (max (countGap (x.count 1) (y.count 1)) (countGap (x.count 2) (y.count 2)))

private theorem maxGap_le_iff {x y : M} {d : ℕ} :
    maxGap x y ≤ d ↔
      ∀ i : Fin 3, x.count i ≤ y.count i + d ∧ y.count i ≤ x.count i + d := by
  simp only [maxGap, max_le_iff, countGap]
  constructor
  · intro bound i
    rcases fin3_cases i with rfl | rfl | rfl <;> constructor <;> omega
  · intro bound
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    omega

/-- At fixed total multiplicity, the intersection deficit is the maximum
of the absolute coordinate gaps. -/
theorem deficit_eq_max_gap {k : ℕ} {x y : M} (hx : x.card = k) (hy : y.card = k) :
    k - (x ∩ y).card = maxGap x y := by
  have h (d : ℕ) : k - (x ∩ y).card ≤ d ↔ maxGap x y ≤ d :=
    (deficit_le_iff hx hy).trans maxGap_le_iff.symm
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

theorem intersection_ge_iff {k t : ℕ} (htk : t ≤ k) {x y : M}
    (hx : x.card = k) (hy : y.card = k) :
    t ≤ (x ∩ y).card ↔
      ∀ i : Fin 3, x.count i ≤ y.count i + (k - t) ∧ y.count i ≤ x.count i + (k - t) := by
  rw [← maxGap_le_iff, ← deficit_eq_max_gap hx hy]
  omega

/-- The finite universe, constructed from Mathlib's symmetric power. -/
def uniformUniverse (k : ℕ) : Finset M :=
  Finset.univ.image (fun m : Sym (Fin 3) k => (m : M))

@[simp] theorem mem_uniformUniverse {k : ℕ} {m : M} : m ∈ uniformUniverse k ↔ m.card = k := by
  constructor
  · intro hm
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
    exact x.property
  · intro hm
    exact Finset.mem_image.mpr ⟨Sym.mk m hm, Finset.mem_univ _, rfl⟩

theorem card_uniformUniverse (k : ℕ) : (uniformUniverse k).card = (k + 2).choose 2 := by
  have hinj : Function.Injective (fun m : Sym (Fin 3) k => (m : M)) :=
    Subtype.val_injective
  rw [uniformUniverse, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show 3 + k - 1 = k + 2 by omega]
  exact Nat.choose_symm_of_eq_add rfl

def boxSlice (k : ℕ) (lo hi : Fin 3 → ℕ) : Finset M :=
  (uniformUniverse k).filter fun m => ∀ i, lo i ≤ m.count i ∧ m.count i ≤ hi i

@[simp] theorem mem_boxSlice {k : ℕ} {lo hi : Fin 3 → ℕ} {m : M} :
    m ∈ boxSlice k lo hi ↔ m.card = k ∧ ∀ i, lo i ≤ m.count i ∧ m.count i ≤ hi i := by
  simp [boxSlice]

private def overCap (s : ℕ) (w : Fin 3 → ℕ) (i : Fin 3) : Finset M :=
  (uniformUniverse s).filter fun m => w i < m.count i

private theorem mem_overCap {s : ℕ} {w : Fin 3 → ℕ} {i : Fin 3} {m : M} :
    m ∈ overCap s w i ↔ m.card = s ∧ w i < m.count i := by
  simp [overCap]

private theorem card_overCap {s : ℕ} {w : Fin 3 → ℕ} (i : Fin 3) (h : w i ≤ s) :
    (overCap s w i).card = (s - w i + 1).choose 2 := by
  by_cases hlt : w i < s
  · let b := Multiset.replicate (w i + 1) i
    have hbCount : b.count i = w i + 1 := Multiset.count_replicate_self _ _
    have hbCard : b.card = w i + 1 := Multiset.card_replicate _ _
    have hble {m : M} (hm : m ∈ overCap s w i) : b ≤ m := by
      apply Multiset.le_iff_count.mpr
      intro j
      by_cases hij : i = j
      · subst j
        rw [hbCount]
        exact (mem_overCap.mp hm).2
      · change (Multiset.replicate (w i + 1) i).count j ≤ m.count j
        rw [Multiset.count_replicate, ite_eq_right hij]
        exact Nat.zero_le _
    have hCard : (uniformUniverse (s - (w i + 1))).card = (overCap s w i).card := by
      refine Finset.card_nbij' (fun n => n + b) (fun m => m - b) ?_ ?_ ?_ ?_
      · intro n hn
        have hncard := mem_uniformUniverse.mp hn
        apply mem_overCap.mpr
        rw [Multiset.card_add, Multiset.count_add, hbCard, hbCount]
        omega
      · intro m hm
        have hmcard := (mem_overCap.mp hm).1
        apply mem_uniformUniverse.mpr
        rw [Multiset.card_sub (hble hm), hmcard, hbCard]
      · intro n _
        exact add_tsub_cancel_right n b
      · intro m hm
        exact tsub_add_cancel_of_le (hble hm)
    rw [← hCard, card_uniformUniverse]
    congr 1
    omega
  · have heq : s = w i := by omega
    have hempty : overCap s w i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hmcard, hmgt⟩ := mem_overCap.mp hm
      have := Multiset.count_le_card i m
      omega
    rw [hempty, heq]
    simp

/-- In this range two different caps cannot be exceeded by the same point. -/
theorem card_zeroBasedSlice_add {s : ℕ} {w : Fin 3 → ℕ}
    (hcap : ∀ i, w i ≤ s) (hpair : ∀ i j, i ≠ j → s ≤ w i + w j) :
    (boxSlice s (fun _ => 0) w).card + ∑ i : Fin 3, (s - w i + 1).choose 2 =
      (s + 2).choose 2 := by
  classical
  let bad := Finset.univ.biUnion (overCap s w)
  have hbad : bad ⊆ uniformUniverse s := by
    intro m hm
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
    exact mem_uniformUniverse.mpr (mem_overCap.mp hi).1
  have hslice : boxSlice s (fun _ => 0) w = uniformUniverse s \ bad := by
    ext m
    by_cases h : m.card = s
    · simp [mem_boxSlice, bad, mem_overCap, h, not_lt]
    · simp [mem_boxSlice, h]
  have hdisjoint : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (overCap s w) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro m hi hj
    obtain ⟨hm, hi⟩ := mem_overCap.mp hi
    have hj := (mem_overCap.mp hj).2
    have hp := hpair i j hij
    rw [card_eq_sum, Fin.sum_univ_three] at hm
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> first | exact hij rfl | omega
  have hbadCard : bad.card = ∑ i : Fin 3, (s - w i + 1).choose 2 := by
    change (Finset.univ.biUnion (overCap s w)).card = _
    rw [Finset.card_biUnion hdisjoint]
    exact Finset.sum_congr rfl (fun i _ => card_overCap i (hcap i))
  rw [hslice, ← hbadCard, Finset.card_sdiff_add_card_eq_card hbad, card_uniformUniverse]

noncomputable def ofCounts (f : Fin 3 → ℕ) : M :=
  ((Sym.equivNatSumOfFintype (Fin 3) (∑ i, f i)).symm ⟨f, rfl⟩ : M)

@[simp] private theorem count_ofCounts (f : Fin 3 → ℕ) (i : Fin 3) :
    (ofCounts f).count i = f i := by
  simpa only [ofCounts, Sym.coe_equivNatSumOfFintype_apply_apply] using
    congrArg (fun v : {v : Fin 3 → ℕ // ∑ j, v j = ∑ j, f j} => v.val i)
      ((Sym.equivNatSumOfFintype (Fin 3) (∑ j, f j)).apply_symm_apply ⟨f, rfl⟩)

theorem card_ofCounts (f : Fin 3 → ℕ) : (ofCounts f).card = ∑ i, f i :=
  ((Sym.equivNatSumOfFintype (Fin 3) (∑ i, f i)).symm ⟨f, rfl⟩).property

theorem card_boxSlice_translate {k : ℕ} {lo hi : Fin 3 → ℕ}
    (hk : ∑ i, lo i ≤ k) (hle : ∀ i, lo i ≤ hi i) :
    (boxSlice k lo hi).card =
      (boxSlice (k - ∑ i, lo i) (fun _ => 0) (fun i => hi i - lo i)).card := by
  let b := ofCounts lo
  have hb {m : M} (hm : m ∈ boxSlice k lo hi) : b ≤ m :=
    Multiset.le_iff_count.mpr fun i => by simpa [b] using ((mem_boxSlice.mp hm).2 i).1
  symm
  refine Finset.card_nbij' (fun n => n + b) (fun m => m - b) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hncard, hncount⟩ := mem_boxSlice.mp hn
    apply mem_boxSlice.mpr
    rw [Multiset.card_add, hncard, card_ofCounts]
    refine ⟨Nat.sub_add_cancel hk, fun i => ?_⟩
    rw [Multiset.count_add, count_ofCounts]
    have hc := (hncount i).2
    have hh := hle i
    omega
  · intro m hm
    obtain ⟨hmcard, hmcount⟩ := mem_boxSlice.mp hm
    apply mem_boxSlice.mpr
    rw [Multiset.card_sub (hb hm), hmcard, card_ofCounts]
    refine ⟨rfl, fun i => ?_⟩
    rw [Multiset.count_sub, count_ofCounts]
    exact ⟨Nat.zero_le _, Nat.sub_le_sub_right (hmcount i).2 _⟩
  · intro n _
    exact add_tsub_cancel_right n b
  · intro m hm
    exact tsub_add_cancel_of_le (hb hm)

/-- Actual minima and maxima of the multiplicity of label i. -/
def lower (A : Finset M) (hA : A.Nonempty) (i : Fin 3) : ℕ :=
  (A.image (Multiset.count i)).min' (hA.image _)

def upper (A : Finset M) (hA : A.Nonempty) (i : Fin 3) : ℕ :=
  (A.image (Multiset.count i)).max' (hA.image _)

def width (A : Finset M) (hA : A.Nonempty) (i : Fin 3) : ℕ := upper A hA i - lower A hA i

def level (k : ℕ) (A : Finset M) (hA : A.Nonempty) : ℕ := k - ∑ i, lower A hA i

private theorem count_bounds {A : Finset M} (hA : A.Nonempty) {m : M} (hm : m ∈ A)
    (i : Fin 3) : lower A hA i ≤ m.count i ∧ m.count i ≤ upper A hA i := by
  have hmem := Finset.mem_image_of_mem (Multiset.count i) hm
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

private theorem lower_attained {A : Finset M} (hA : A.Nonempty) (i : Fin 3) :
    ∃ m ∈ A, m.count i = lower A hA i :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

private theorem upper_attained {A : Finset M} (hA : A.Nonempty) (i : Fin 3) :
    ∃ m ∈ A, m.count i = upper A hA i :=
  Finset.mem_image.mp (Finset.max'_mem _ _)

theorem subset_boxSlice {k : ℕ} {A : Finset M} (hA : A.Nonempty) (hk : IsKFamily k A) :
    A ⊆ boxSlice k (lower A hA) (upper A hA) :=
  fun m hm => mem_boxSlice.mpr ⟨hk m hm, count_bounds hA hm⟩

theorem width_add_lower {A : Finset M} (hA : A.Nonempty) (i : Fin 3) :
    width A hA i + lower A hA i = upper A hA i := by
  have hA' := hA
  obtain ⟨m, hm⟩ := hA'
  exact Nat.sub_add_cancel ((count_bounds hA hm i).1.trans (count_bounds hA hm i).2)

private theorem shifted_counts {k : ℕ} {A : Finset M} (hA : A.Nonempty) (hk : IsKFamily k A)
    {m : M} (hm : m ∈ A) :
    (∑ i, (m.count i - lower A hA i)) = level k A hA := by
  have hL (i : Fin 3) := (count_bounds hA hm i).1
  have hsum := hk m hm
  rw [card_eq_sum, Fin.sum_univ_three] at hsum
  simp only [level, Fin.sum_univ_three]
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  omega

/-- Attainment of the upper and lower endpoints supplies both hypotheses
of the cap count for the actual containing box. -/
theorem actual_slice_range {k : ℕ} {A : Finset M} (hA : A.Nonempty) (hk : IsKFamily k A) :
    (∀ i, width A hA i ≤ level k A hA) ∧
      ∀ i j, i ≠ j → level k A hA ≤ width A hA i + width A hA j := by
  constructor
  · intro i
    obtain ⟨m, hm, hmax⟩ := upper_attained hA i
    have hsum := shifted_counts hA hk hm
    rw [Fin.sum_univ_three] at hsum
    unfold width
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  · intro i j hij
    have pair {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        level k A hA ≤ width A hA a + width A hA b := by
      obtain ⟨m, hm, hmin⟩ := lower_attained hA c
      have hsum := shifted_counts hA hk hm
      have ha := Nat.sub_le_sub_right (count_bounds hA hm a).2 (lower A hA a)
      have hb := Nat.sub_le_sub_right (count_bounds hA hm b).2 (lower A hA b)
      simp only [Fin.sum_univ_three] at hsum
      unfold width
      rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;>
        rcases fin3_cases c with rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim | omega
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      first
      | exact (hij rfl).elim
      | exact pair (c := 0) (by decide) (by decide) (by decide)
      | exact pair (c := 1) (by decide) (by decide) (by decide)
      | exact pair (c := 2) (by decide) (by decide) (by decide)

theorem sum_lower_le {k : ℕ} {A : Finset M} (hA : A.Nonempty) (hk : IsKFamily k A) :
    ∑ i, lower A hA i ≤ k := by
  have hmem := hA
  obtain ⟨m, hm⟩ := hmem
  rw [← hk m hm, card_eq_sum]
  simp only [Fin.sum_univ_three]
  have h0 := (count_bounds hA hm 0).1
  have h1 := (count_bounds hA hm 1).1
  have h2 := (count_bounds hA hm 2).1
  omega

/-- The exact cardinality of the slice of the box formed by the family's actual extrema. -/
theorem card_actual_boxSlice {k : ℕ} {A : Finset M} (hA : A.Nonempty) (hk : IsKFamily k A) :
    let s := level k A hA
    let w := width A hA
    (boxSlice k (lower A hA) (upper A hA)).card =
      (s + 2).choose 2 - ∑ i : Fin 3, (s - w i + 1).choose 2 := by
  have hA' := hA
  obtain ⟨m, hm⟩ := hA'
  have hlo := sum_lower_le hA hk
  have hle (i : Fin 3) := (count_bounds hA hm i).1.trans (count_bounds hA hm i).2
  obtain ⟨hcap, hpair⟩ := actual_slice_range hA hk
  have hf := card_zeroBasedSlice_add hcap hpair
  change _ = _
  rw [card_boxSlice_translate hlo hle]
  change (boxSlice (level k A hA) (fun _ => 0) (width A hA)).card = _
  omega

/-- The cross condition is equivalent to the pair of actual-endpoint inequalities. -/
theorem cross_iff_actual_endpoints {k t : ℕ} (htk : t ≤ k) {A B : Finset M}
    (hA : A.Nonempty) (hB : B.Nonempty) (hkA : IsKFamily k A) (hkB : IsKFamily k B) :
    CrossIntersects t A B ↔ ∀ i,
      upper A hA i ≤ lower B hB i + (k - t) ∧
      upper B hB i ≤ lower A hA i + (k - t) := by
  constructor
  · intro h i
    obtain ⟨xa, hxa, hxaMax⟩ := upper_attained hA i
    obtain ⟨ya, hya, hyaMin⟩ := lower_attained hB i
    obtain ⟨xb, hxb, hxbMin⟩ := lower_attained hA i
    obtain ⟨yb, hyb, hybMax⟩ := upper_attained hB i
    refine ⟨?_, ?_⟩
    · rw [← hxaMax, ← hyaMin]
      exact ((intersection_ge_iff htk (hkA xa hxa) (hkB ya hya)).mp (h xa hxa ya hya) i).1
    · rw [← hybMax, ← hxbMin]
      exact ((intersection_ge_iff htk (hkA xb hxb) (hkB yb hyb)).mp (h xb hxb yb hyb) i).2
  · intro h x hx y hy
    apply (intersection_ge_iff htk (hkA x hx) (hkB y hy)).mpr
    intro i
    have hxa := count_bounds hA hx i
    have hyb := count_bounds hB hy i
    have hi := h i
    omega

theorem width_budget {k t : ℕ} (htk : t ≤ k) {A B : Finset M}
    (hA : A.Nonempty) (hB : B.Nonempty) (hkA : IsKFamily k A) (hkB : IsKFamily k B)
    (h : CrossIntersects t A B) :
    (∑ i, width A hA i) + (∑ i, width B hB i) ≤ 6 * (k - t) := by
  have hb (i : Fin 3) : width A hA i + width B hB i ≤ 2 * (k - t) := by
    have ha := width_add_lower hA i
    have hb := width_add_lower hB i
    have hi := (cross_iff_actual_endpoints htk hA hB hkA hkB).mp h i
    omega
  simp only [Fin.sum_univ_three]
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  omega

private theorem two_choose_two (n : ℕ) (hn : 0 < n) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel n.two_dvd_mul_sub_one]
  have hz : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  simpa only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using hz

/-- The sum of squared pairwise differences of the three widths. -/
def widthPenalty (w : Fin 3 → ℕ) : ℤ :=
  ((w 0 : ℤ) - w 1) ^ 2 + ((w 0 : ℤ) - w 2) ^ 2 + ((w 1 : ℤ) - w 2) ^ 2

theorem widthPenalty_nonneg (w : Fin 3 → ℕ) : 0 ≤ widthPenalty w := by
  unfold widthPenalty
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem card_zeroBasedSlice_quadratic {s : ℕ} {w : Fin 3 → ℕ}
    (hcap : ∀ i, w i ≤ s) (hpair : ∀ i j, i ≠ j → s ≤ w i + w j) :
    let W : ℤ := (∑ i, w i : ℕ)
    12 * ((boxSlice s (fun _ => 0) w).card : ℤ) =
      (W + 3) ^ 2 + 3 - 3 * (2 * (s : ℤ) - W) ^ 2 - 2 * widthPenalty w := by
  have h := card_zeroBasedSlice_add hcap hpair
  rw [Fin.sum_univ_three] at h
  have hz : (((boxSlice s (fun _ => 0) w).card : ℕ) : ℤ) +
      (((s - w 0 + 1).choose 2 : ℕ) : ℤ) + (((s - w 1 + 1).choose 2 : ℕ) : ℤ) +
      (((s - w 2 + 1).choose 2 : ℕ) : ℤ) = ((s + 2).choose 2 : ℕ) := by
    exact_mod_cast (show (boxSlice s (fun _ => 0) w).card +
      (s - w 0 + 1).choose 2 + (s - w 1 + 1).choose 2 + (s - w 2 + 1).choose 2 =
        (s + 2).choose 2 by omega)
  have hmain := two_choose_two (s + 2) (by omega)
  have h0 := two_choose_two (s - w 0 + 1) (by omega)
  have h1 := two_choose_two (s - w 1 + 1) (by omega)
  have h2 := two_choose_two (s - w 2 + 1) (by omega)
  push_cast [Nat.cast_sub (hcap 0), Nat.cast_sub (hcap 1), Nat.cast_sub (hcap 2)] at hmain h0 h1 h2
  dsimp
  simp only [Fin.sum_univ_three, Nat.cast_add, widthPenalty]
  nlinarith only [hz, hmain, h0, h1, h2]

theorem actual_card_quadratic {k : ℕ} {A : Finset M} (hA : A.Nonempty)
    (hk : IsKFamily k A) :
    let W : ℤ := (∑ i, width A hA i : ℕ)
    12 * ((boxSlice k (lower A hA) (upper A hA)).card : ℤ) =
      (W + 3) ^ 2 + 3 - 3 * (2 * (level k A hA : ℤ) - W) ^ 2 -
        2 * widthPenalty (width A hA) := by
  obtain ⟨hcap, hpair⟩ := actual_slice_range hA hk
  have h := card_zeroBasedSlice_add hcap hpair
  have heq : (boxSlice k (lower A hA) (upper A hA)).card =
      (boxSlice (level k A hA) (fun _ => 0) (width A hA)).card := by
    rw [card_actual_boxSlice hA hk]
    omega
  rw [heq]
  exact card_zeroBasedSlice_quadratic hcap hpair

end D5.S3.Combinatorics.SetFamily.WangHouThreeLabelSlices
