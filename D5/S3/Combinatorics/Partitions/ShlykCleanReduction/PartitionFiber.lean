/- GID: D5/S3/Combinatorics/Partitions/ShlykCleanReduction/PartitionFiber
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/ShlykCleanReduction/PartitionFiber
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Nat.Digits.Defs]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result; premises=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/PartitionFiber.radix_sum_eq_iff,D5/S3/Combinatorics/Partitions/ShlykCleanReduction/PartitionFiber.support_of_positive_combination
   digest: Radix aggregation and positive support restrict the partition counterexample to eleven multiplicity vectors. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.FinCases

/-! A radix encoding of nonnegative row equations with their sum as the leading digit. -/

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Partitions.ShlykCleanReduction.PartitionFiber

/-- Encode the rows in increasing order, with their sum in the leading position. -/
def radixEncode {m : ℕ} (B : ℕ) (d : Fin m → ℕ) : ℕ :=
  (∑ r, B ^ r.val * d r) + B ^ m * (∑ r, d r)

private theorem ofDigits_ofFn {m : ℕ} (B : ℕ) (d : Fin m → ℕ) :
    Nat.ofDigits B (List.ofFn d) = ∑ r, B ^ r.val * d r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

private theorem radixEncode_eq_ofDigits {m : ℕ} (B : ℕ) (d : Fin m → ℕ) :
    radixEncode B d = Nat.ofDigits B (List.ofFn d ++ [∑ r, d r]) := by
  simp [radixEncode, Nat.ofDigits_append, ofDigits_ofFn]

private theorem radixEncode_linear {C : Type*} [Fintype C] {m : ℕ}
    (B : ℕ) (A : Fin m → C → ℕ) (z : C → ℕ) :
    (∑ c, radixEncode B (fun r => A r c) * z c) =
      radixEncode B (fun r => ∑ c, A r c * z c) := by
  have hlow (c : C) :
      (∑ r, B ^ r.val * A r c) * z c = ∑ r, B ^ r.val * (A r c * z c) := by
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  have htop (c : C) :
      (B ^ m * ∑ r, A r c) * z c = B ^ m * ∑ r, A r c * z c := by
    rw [mul_assoc, Finset.sum_mul]
  unfold radixEncode
  simp only [add_mul, hlow, htop, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun c r => B ^ r.val * (A r c * z c))]
  rw [Finset.sum_comm (f := fun c r => A r c * z c)]
  simp only [Finset.mul_sum]

/-- The aggregate leading digit bounds all row entries before digit uniqueness is applied. -/
theorem radix_sum_eq_iff {C : Type*} [Fintype C] {m : ℕ}
    (B : ℕ) (hB : 1 < B) (A : Fin m → C → ℕ) (d : Fin m → ℕ)
    (hd : (∑ r, d r) < B) (z : C → ℕ) :
    (∑ c, radixEncode B (fun r => A r c) * z c) = radixEncode B d ↔
      ∀ r, (∑ c, A r c * z c) = d r := by
  rw [radixEncode_linear]
  let e : Fin m → ℕ := fun r => ∑ c, A r c * z c
  change radixEncode B e = radixEncode B d ↔ ∀ r, e r = d r
  refine ⟨fun h => ?_, fun h => congrArg (radixEncode B) (funext h)⟩
  have row_le (f : Fin m → ℕ) (r : Fin m) : f r ≤ ∑ s, f s :=
    Finset.single_le_sum (fun s _ => Nat.zero_le (f s)) (Finset.mem_univ r)
  have digits_lt (f : Fin m → ℕ) (hf : (∑ r, f r) < B) :
      ∀ a ∈ List.ofFn f, a < B := by
    intro a ha
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
    exact (row_le f r).trans_lt hf
  have low_lt : (∑ r, B ^ r.val * d r) < B ^ m := by
    rw [← ofDigits_ofFn]
    simpa only [List.length_ofFn] using
      Nat.ofDigits_lt_base_pow_length hB (digits_lt d hd)
  have target_lt : radixEncode B d < B ^ m * B := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left (B ^ m) (Nat.succ_le_of_lt hd))
    rw [radixEncode, Nat.succ_eq_add_one, mul_add, mul_one]
    simpa only [add_comm] using Nat.add_lt_add_left low_lt (B ^ m * ∑ r, d r)
  have lead_le : B ^ m * (∑ r, e r) ≤ radixEncode B e :=
    Nat.le_add_left _ _
  have he : (∑ r, e r) < B :=
    Nat.lt_of_mul_lt_mul_left (lead_le.trans_lt (h ▸ target_lt))
  have all_digits_lt (f : Fin m → ℕ) (hf : (∑ r, f r) < B) :
      ∀ a ∈ List.ofFn f ++ [∑ r, f r], a < B := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact digits_lt f hf a ha
    · simpa using (List.mem_singleton.mp ha) ▸ hf
  rw [radixEncode_eq_ofDigits, radixEncode_eq_ofDigits] at h
  have hLists := Nat.ofDigits_inj_of_len_eq hB (by simp)
    (all_digits_lt e he) (all_digits_lt d hd) h
  have hRows := (List.append_inj hLists (by simp)).1
  exact fun r => congrFun (List.ofFn_injective hRows) r

/-- Extend multiplicities on the chosen part sizes by zero. -/
noncomputable def extendByZero {C P : Type*} (e : C ↪ P) (z : C → ℕ) : P → ℕ :=
  Function.extend e z (fun _ => 0)

@[simp] theorem extendByZero_apply {C P : Type*} (e : C ↪ P) (z : C → ℕ) (c : C) :
    extendByZero e z (e c) = z c :=
  e.injective.extend_apply _ _ _

theorem extendByZero_off_range {C P : Type*} (e : C ↪ P) (z : C → ℕ) (p : P)
    (hp : p ∉ Set.range e) : extendByZero e z p = 0 :=
  Function.extend_apply' _ _ _ hp

/-- A positive combination of nonnegative multiplicities forces each summand
to vanish at every zero coordinate of the combination. -/
theorem support_of_positive_combination {J P : Type*} [Fintype J]
    (weights : J → ℝ) (vertices : J → P → ℕ) (x : P → ℕ)
    (hw : ∀ j, 0 < weights j)
    (hx : ∀ p, (x p : ℝ) = ∑ j, weights j * (vertices j p : ℝ))
    (p : P) (hp : x p = 0) (j : J) : vertices j p = 0 := by
  classical
  have h := hx p
  rw [hp, Nat.cast_zero] at h
  have hj : weights j * (vertices j p : ℝ) ≤ 0 := by
    rw [h]
    exact Finset.single_le_sum
      (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg (vertices i p)))
      (Finset.mem_univ j)
  by_contra hne
  exact (not_lt_of_ge hj) (mul_pos (hw j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)))

private theorem weightedSum_restrict {C P : Type*} [Fintype C] [Fintype P]
    (e : C ↪ P) (w : P → ℕ) (p : P → ℕ)
    (hp : ∀ i, i ∉ Set.range e → p i = 0) :
    (∑ i, w i * p i) = ∑ c, w (e c) * p (e c) := by
  classical
  rw [← Finset.sum_map (f := fun i => w i * p i) (e := e)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [hp i (fun ⟨c, hc⟩ => hi (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, hc⟩)), mul_zero]

/-- The total of the counterexample partitions. -/
def total : ℕ := 45177903802221246

/-- Part sizes in the order of the multiplicities `a,b,c,d,t,u,v,s`. -/
def partSizes : Fin 8 → ℕ :=
  ![42181175637346, 42181180227652, 42191017253410, 21090587817602,
    2151328752486726, 1328707032643872, 1328707321833150, 443109018151968]

private theorem partSizes_bounds : ∀ c, 0 < partSizes c ∧ partSizes c ≤ total := by decide

/-- Embed the eight part sizes into the original coordinates numbered by size minus one. -/
def partEmbedding : Fin 8 ↪ Fin total where
  toFun c := ⟨partSizes c - 1, by
    have := partSizes_bounds c
    omega⟩
  inj' := by
    have h : ∀ a b : Fin 8, partSizes a - 1 = partSizes b - 1 → a = b := by decide
    exact fun _ _ hab => h _ _ (congrArg Fin.val hab)

abbrev Multiplicities := Fin 8 → ℕ

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def vector : Tuple → Multiplicities
  | (a, b, c, d, t, u, v, s) => ![a, b, c, d, t, u, v, s]

private def tuples : List Tuple :=
  [(63, 0, 0, 0, 0, 13, 16, 9), (0, 63, 0, 0, 0, 14, 15, 9),
   (0, 0, 63, 0, 0, 14, 16, 6), (0, 0, 0, 63, 0, 14, 16, 9),
   (0, 0, 0, 0, 21, 0, 0, 0), (0, 0, 21, 42, 0, 14, 16, 8),
   (0, 0, 42, 21, 0, 14, 16, 7), (0, 9, 3, 24, 9, 8, 9, 5),
   (0, 9, 24, 3, 9, 8, 9, 4), (0, 27, 9, 9, 6, 10, 11, 6),
   (21, 15, 12, 12, 1, 13, 15, 8)]

/-- All multiplicity vectors of partitions supported on the eight sizes. -/
def fiber : List Multiplicities := tuples.map vector

private def matrix : Fin 4 → Fin 8 → ℕ :=
  ![![1, 1, 1, 1, 3,  0,  0,  0],
    ![1, 0, 0, 0, 42, 63, 0, 0],
    ![0, 1, 0, 0, 48, 0, 63, 0],
    ![0, 0, 1, 0, 9,  0, 0, 21]]

private def target : Fin 4 → ℕ := ![63, 882, 1008, 189]

private abbrev satisfies (z : Tuple) : Prop :=
  let (a, b, c, d, t, u, v, s) := z
  a + b + c + d + 3*t = 63 ∧ a + 42*t + 63*u = 882 ∧
  b + 48*t + 63*v = 1008 ∧ c + 9*t + 21*s = 189

private def openTuple (t j : ℕ) : Tuple :=
  let a := (21*t) % 63
  let b := (15*t) % 63
  let c := (12*t) % 21 + 21*j
  (a, b, c, 63 - (a + b + c + 3*t), t,
    (882 - (a + 42*t)) / 63, (1008 - (b + 48*t)) / 63, (189 - (c + 9*t)) / 21)

private theorem openTuple_mem : ∀ (t : Fin 21) (j : Fin 3),
    0 < t.val → satisfies (openTuple t j) → openTuple t j ∈ tuples := by
  decide

private theorem mem_tuples_of_satisfies (z : Tuple) (h : satisfies z) : z ∈ tuples := by
  rcases z with ⟨a, b, c, d, t, u, v, s⟩
  rcases h with ⟨h0, h1, h2, h3⟩
  by_cases ht0 : t = 0
  · subst t
    have ha : a = 0 ∨ a = 63 := by omega
    have hb : b = 0 ∨ b = 63 := by omega
    have hc : c = 0 ∨ c = 21 ∨ c = 42 ∨ c = 63 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      simp [tuples] <;> omega
  by_cases ht21 : t = 21
  · subst t
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    have hs : s = 0 := by omega
    simp [tuples, ha, hb, hc, hd, hu, hv, hs]
  let i : Fin 21 := ⟨t, by omega⟩
  let j : Fin 3 := ⟨c / 21, by omega⟩
  have ha : (21*t) % 63 = a := by omega
  have hb : (15*t) % 63 = b := by omega
  have hc : (12*t) % 21 + 21*(c / 21) = c := by omega
  have he : openTuple i j = (a, b, c, d, t, u, v, s) := by
    unfold openTuple
    dsimp only [i, j]
    rw [ha, hb, hc]
    congr <;> omega
  exact he ▸ openTuple_mem i j (Nat.pos_of_ne_zero ht0) (he ▸ ⟨h0, h1, h2, h3⟩)

private theorem satisfies_of_mem_tuples {z : Tuple} (hz : z ∈ tuples) : satisfies z := by
  simp only [tuples, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rows_iff_satisfies (z : Tuple) :
    (∀ r, (∑ c, matrix r c * vector z c) = target r) ↔ satisfies z := by
  rcases z with ⟨a, b, c, d, t, u, v, s⟩
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, matrix, target, satisfies, vector,
    Nat.add_assoc]

private theorem weighted_eq_iff_mem_fiber (z : Multiplicities) :
    (∑ c, partSizes c * z c) = total ↔ z ∈ fiber := by
  have hsizes : ∀ c, partSizes c = radixEncode 2143 (fun r => matrix r c) := by decide
  have htotal : total = radixEncode 2143 target := by decide
  simp_rw [hsizes, htotal]
  rw [radix_sum_eq_iff 2143 (by decide) matrix target (by decide)]
  have hz : vector (z 0, z 1, z 2, z 3, z 4, z 5, z 6, z 7) = z := by
    funext c
    fin_cases c <;> rfl
  constructor
  · intro h
    rw [← hz] at h
    exact List.mem_map.mpr ⟨_, mem_tuples_of_satisfies _ ((rows_iff_satisfies _).1 h), hz⟩
  · intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    exact (rows_iff_satisfies w).2 (satisfies_of_mem_tuples hw)

/-- In the original partition coordinates, the solutions supported on the chosen
part sizes are exactly the zero extensions of the eleven multiplicity vectors. -/
theorem supported_partition_iff (p : Fin total → ℕ)
    (hp : ∀ i, i ∉ Set.range partEmbedding → p i = 0) :
    (∑ i, (i.val + 1) * p i) = total ↔ (fun c => p (partEmbedding c)) ∈ fiber := by
  have hsize (c : Fin 8) : (partEmbedding c).val + 1 = partSizes c := by
    change partSizes c - 1 + 1 = partSizes c
    exact Nat.sub_add_cancel (partSizes_bounds c).1
  rw [weightedSum_restrict partEmbedding (fun i => i.val + 1) p hp]
  simp only [hsize]
  exact weighted_eq_iff_mem_fiber _

end D5.S3.Combinatorics.Partitions.ShlykCleanReduction.PartitionFiber
