/- GID: D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction
   mirror-E: none(waiver:no-separate-evidence-mirror)
   anchors: [mathlib/module/Mathlib.Data.Nat.Digits.Defs, mathlib/module/Mathlib.LinearAlgebra.AffineSpace.Independent]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim; result=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.result; claim=D5/S3/Combinatorics/Partitions/ShlykCleanReduction/OneStepReduction.claim
   digest: An exact-index-five integer partition refutes clean one-step replacement for type t21. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One-step clean reduction for Shlyk's type t21

An integer partition is written in multiplicity coordinates, with coordinate `i`
giving the number of parts of size `i + 1`. The relative interior of an
affinely independent simplex is specified by strictly positive barycentric
weights. Every lattice point of a simplex of partitions is itself a partition
of the same total, since its coordinates are nonnegative and its weighted sum
is the common total.
-/

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Partitions.ShlykCleanReduction.OneStepReduction

/-- Multiplicities at part sizes from `1` through `n`. -/
abbrev Multiplicities (n : ℕ) := Fin n → ℕ

def IsPartition {n : ℕ} (p : Multiplicities n) : Prop :=
  ∑ s : Fin n, (s.val + 1) * p s = n

def realVector {n : ℕ} (p : Multiplicities n) : Fin n → ℝ :=
  fun s => (p s : ℝ)

/-- Coordinate equations with real barycentric weights. -/
structure Combines {n r : ℕ} (p : Multiplicities n) (v : Fin r → Multiplicities n)
    (w : Fin r → ℝ) : Prop where
  normalized : ∑ i, w i = 1
  coordinate : ∀ s, (p s : ℝ) = ∑ i, w i * (v i s : ℝ)

structure Representation {n r : ℕ} (p : Multiplicities n) (v : Fin r → Multiplicities n)
    (w : Fin r → ℝ) : Prop where
  distinct : Function.Injective v
  partition : ∀ i, IsPartition (v i)
  other : ∀ i, v i ≠ p
  positive : ∀ i, 0 < w i
  combines : Combines p v w

/-- The least number of distinct other same-total partitions in a positive representation. -/
def ExactIndex {n : ℕ} (p : Multiplicities n) (r : ℕ) : Prop :=
  (∃ v : Fin r → Multiplicities n, ∃ w, Representation p v w) ∧
    ∀ (k : ℕ) (v : Fin k → Multiplicities n) (w : Fin k → ℝ),
      Representation p v w → r ≤ k

def InSimplex {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) ∧ Combines p v w

def InSimplexInterior {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  ∃ w : Fin 5 → ℝ, (∀ i, 0 < w i) ∧ Combines p v w

def ExtraBoundaryPoint {n : ℕ} (v : Fin 5 → Multiplicities n)
    (q : Multiplicities n) : Prop :=
  IsPartition q ∧ InSimplex v q ∧ ¬ InSimplexInterior v q ∧ q ∉ Set.range v

/-- A clean simplex has the center in its relative interior and its center and
vertices exhaust its lattice points. -/
def Clean {n : ℕ} (v : Fin 5 → Multiplicities n) (p : Multiplicities n) : Prop :=
  AffineIndependent ℝ (realVector ∘ v) ∧ InSimplexInterior v p ∧
    ∀ q : Multiplicities n, IsPartition q → InSimplex v q → q = p ∨ q ∈ Set.range v

private noncomputable def t21Weights : Fin 5 → ℝ :=
  ![7/21, 5/21, 4/21, 4/21, 1/21]

/-- The universal coefficient-type assertion, with the vertices allowed in any order. -/
def claim : Prop :=
  ∀ (n : ℕ) (p : Multiplicities n) (v : Fin 5 → Multiplicities n),
    0 < n → IsPartition p → ExactIndex p 5 →
    AffineIndependent ℝ (realVector ∘ v) →
    (∃ σ : Equiv.Perm (Fin 5), Representation p v (t21Weights ∘ σ)) →
    (∀ q : Multiplicities n, IsPartition q → InSimplexInterior v q → q = p) →
    ∃ (q : Multiplicities n) (j : Fin 5),
      ExtraBoundaryPoint v q ∧ Clean (Function.update v j q) p

-- The supported partition fiber.

/-- Encode the rows in increasing order, with their sum in the leading position. -/
private def radixEncode {m : ℕ} (B : ℕ) (d : Fin m → ℕ) : ℕ :=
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
private theorem radix_sum_eq_iff {C : Type*} [Fintype C] {m : ℕ}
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
private noncomputable def extendByZero {C P : Type*} (e : C ↪ P) (z : C → ℕ) : P → ℕ :=
  Function.extend e z (fun _ => 0)

@[local simp] private theorem extendByZero_apply {C P : Type*} (e : C ↪ P) (z : C → ℕ) (c : C) :
    extendByZero e z (e c) = z c :=
  e.injective.extend_apply _ _ _

private theorem extendByZero_off_range {C P : Type*} (e : C ↪ P) (z : C → ℕ) (p : P)
    (hp : p ∉ Set.range e) : extendByZero e z p = 0 :=
  Function.extend_apply' _ _ _ hp

/-- A positive combination of nonnegative multiplicities forces each summand
to vanish at every zero coordinate of the combination. -/
private theorem support_of_positive_combination {J P : Type*} [Fintype J]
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
private def total : ℕ := 45177903802221246

/-- Part sizes in the order of the multiplicities `a,b,c,d,t,u,v,s`. -/
private def partSizes : Fin 8 → ℕ :=
  ![42181175637346, 42181180227652, 42191017253410, 21090587817602,
    2151328752486726, 1328707032643872, 1328707321833150, 443109018151968]

private theorem partSizes_bounds : ∀ c, 0 < partSizes c ∧ partSizes c ≤ total := by decide

/-- Embed the eight part sizes into the original coordinates numbered by size minus one. -/
private def partEmbedding : Fin 8 ↪ Fin total where
  toFun c := ⟨partSizes c - 1, by
    have := partSizes_bounds c
    omega⟩
  inj' := by
    have h : ∀ a b : Fin 8, partSizes a - 1 = partSizes b - 1 → a = b := by decide
    exact fun _ _ hab => h _ _ (congrArg Fin.val hab)

private abbrev SupportedMultiplicities := Fin 8 → ℕ

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def vector : Tuple → SupportedMultiplicities
  | (a, b, c, d, t, u, v, s) => ![a, b, c, d, t, u, v, s]

private def tuples : List Tuple :=
  [(63, 0, 0, 0, 0, 13, 16, 9), (0, 63, 0, 0, 0, 14, 15, 9),
   (0, 0, 63, 0, 0, 14, 16, 6), (0, 0, 0, 63, 0, 14, 16, 9),
   (0, 0, 0, 0, 21, 0, 0, 0), (0, 0, 21, 42, 0, 14, 16, 8),
   (0, 0, 42, 21, 0, 14, 16, 7), (0, 9, 3, 24, 9, 8, 9, 5),
   (0, 9, 24, 3, 9, 8, 9, 4), (0, 27, 9, 9, 6, 10, 11, 6),
   (21, 15, 12, 12, 1, 13, 15, 8)]

/-- All multiplicity vectors of partitions supported on the eight sizes. -/
private def fiber : List SupportedMultiplicities := tuples.map vector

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

private theorem weighted_eq_iff_mem_fiber (z : SupportedMultiplicities) :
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
private theorem supported_partition_iff (p : Fin total → ℕ)
    (hp : ∀ i, i ∉ Set.range partEmbedding → p i = 0) :
    (∑ i, (i.val + 1) * p i) = total ↔ (fun c => p (partEmbedding c)) ∈ fiber := by
  have hsize (c : Fin 8) : (partEmbedding c).val + 1 = partSizes c := by
    change partSizes c - 1 + 1 = partSizes c
    exact Nat.sub_add_cancel (partSizes_bounds c).1
  rw [weightedSum_restrict partEmbedding (fun i => i.val + 1) p hp]
  simp only [hsize]
  exact weighted_eq_iff_mem_fiber _

section BarycentricCoordinates

open Finset

section Replacement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem replacementCoordinate (d : ℝ) (z w : ι → ℝ) (j k : ι) :
    (∑ i, w i * (if i = j then z k else if i = k then d else 0)) =
      w j * z k + (if k = j then 0 else d * w k) := by
  rw [← sum_erase_add _ _ (mem_univ j)]
  have hrest : (∑ i ∈ univ.erase j, w i * (if i = j then z k else if i = k then d else 0)) =
      ∑ i ∈ univ.erase j, if i = k then d * w i else 0 := by
    apply sum_congr rfl
    intro i hi
    simp only [ite_eq_right (ne_of_mem_erase hi)]
    split <;> simp [mul_comm]
  rw [hrest]
  by_cases h : k = j
  · subst k
    simp
  · simp [h, add_comm]

/-- A vertex replacement in barycentric coordinates, scaled to have coordinate sum `d`.
The replaced coordinate determines the new weight and the other weights follow by subtraction. -/
private theorem barycentric_replacement (d : ℝ) (z y w : ι → ℝ) (j : ι)
    (hd : 0 < d) (hz : ∑ i, z i = d) (hy : ∑ i, y i = d) (hj : 0 < z j) :
    ((∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k) ↔
    w = fun k => if k = j then y j / z j else (y k - (y j / z j) * z k) / d := by
  constructor
  · rintro ⟨_, h⟩
    have hwj : w j = y j / z j := by
      apply (eq_div_iff hj.ne').2
      have hcoord := h j
      rw [replacementCoordinate d z w j j] at hcoord
      simpa using hcoord
    funext k
    by_cases hk : k = j
    · simpa [hk] using hwj
    · rw [ite_eq_right hk, eq_div_iff hd.ne']
      have hi := h k
      rw [replacementCoordinate, ite_eq_right hk, hwj] at hi
      linarith only [hi]
  · intro hw
    have hwj : w j = y j / z j := by simp [hw]
    have hcoord (k : ι) :
        (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k := by
      rw [replacementCoordinate]
      by_cases hk : k = j
      · subst k
        rw [ite_eq_left rfl, add_zero, hwj, div_mul_cancel₀ _ hj.ne']
      · have hwi : w k = (y k - (y j / z j) * z k) / d := by simp [hw, hk]
        rw [ite_eq_right hk, hwj, hwi, mul_comm d, div_mul_cancel₀ _ hd.ne']
        ring
    refine ⟨?_, hcoord⟩
    have hscaled : (∑ k, (w j * z k + if k = j then 0 else d * w k)) = d :=
      (sum_congr rfl (fun k _ => (replacementCoordinate d z w j k).symm.trans (hcoord k))).trans hy
    rw [sum_add_distrib, ← mul_sum, hz] at hscaled
    have hrest : (∑ k : ι, if k = j then 0 else d * w k) = ∑ k ∈ univ.erase j, d * w k := by
      rw [← sum_erase_add _ _ (mem_univ j)]
      simp only [ite_true, add_zero]
      exact sum_congr rfl (fun k hk => ite_eq_right (ne_of_mem_erase hk))
    rw [hrest, ← mul_sum, mul_comm (w j), ← mul_add, add_comm,
      sum_erase_add _ _ (mem_univ j)] at hscaled
    exact (mul_right_inj' hd.ne').mp (hscaled.trans (mul_one d).symm)

/-- Nonnegative replacement weights are equivalent to the cross-multiplied
barycentric inequalities. -/
private theorem barycentric_replacement_iff (d : ℝ) (z y : ι → ℝ) (j : ι)
    (hd : 0 < d) (hz : ∑ i, z i = d) (hy : ∑ i, y i = d)
    (hj : 0 < z j) (hyj : 0 ≤ y j) :
    (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (if i = j then z k else if i = k then d else 0)) = y k) ↔
    ∀ i, y j * z i ≤ z j * y i := by
  have hsign (i : ι) :
      0 ≤ (y i - (y j / z j) * z i) / d ↔ y j * z i ≤ z j * y i := by
    rw [le_div_iff₀ hd, zero_mul, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hj, mul_comm (y i)]
  constructor
  · rintro ⟨w, hw, hsum, hcoord⟩ i
    by_cases hi : i = j
    · rw [hi, mul_comm]
    · apply (hsign i).1
      simpa only [(barycentric_replacement d z y w j hd hz hy hj).1 ⟨hsum, hcoord⟩, ite_eq_right hi]
        using hw i
  · intro h
    let w (i : ι) := if i = j then y j / z j else (y i - (y j / z j) * z i) / d
    refine ⟨w, ?_, (barycentric_replacement d z y w j hd hz hy hj).2 rfl⟩
    intro i
    by_cases hi : i = j
    · simpa only [w, ite_eq_left hi] using div_nonneg hyj hj.le
    · simpa only [w, ite_eq_right hi] using (hsign i).2 (h i)

end Replacement

/-- Unnormalized barycentric coordinates, with denominator 63. The five vertices
are followed by E, F, P, P′, q and the center. -/
private def point : Fin 11 → Fin 5 → ℕ :=
  ![![63, 0, 0, 0, 0],
    ![0, 63, 0, 0, 0],
    ![0, 0, 63, 0, 0],
    ![0, 0, 0, 63, 0],
    ![0, 0, 0, 0, 63],
    ![0, 0, 21, 42, 0],
    ![0, 0, 42, 21, 0],
    ![0, 9, 3, 24, 27],
    ![0, 9, 24, 3, 27],
    ![0, 27, 9, 9, 18],
    ![21, 15, 12, 12, 3]]

/-- The first five labels in the table correspond to the coordinate vertices. -/
private def vertexId (i : Fin 5) : Fin 11 := i.castLE (by decide)

@[local simp] private theorem vertexId_val (i : Fin 5) : (vertexId i).val = i.val := rfl

/-- Replace vertex `j` by the point with label `z`. -/
private def replaceVertex (z : Fin 11) (j i : Fin 5) : Fin 11 :=
  if i = j then z else vertexId i

private theorem point_injective : Function.Injective point := by
  show ∀ a b : Fin 11, point a = point b → a = b
  decide

private theorem point_sum (p : Fin 11) : ∑ i, point p i = 63 :=
  (by decide : ∀ p : Fin 11, ∑ i, point p i = 63) p

private theorem vertex_point (i j : Fin 5) : point (vertexId i) j = if i = j then 63 else 0 :=
  (by decide : ∀ i j : Fin 5, point (vertexId i) j = if i = j then 63 else 0) i j

private theorem center_point : point 10 = ![21, 15, 12, 12, 3] := rfl

/-- Exactly one point has all five barycentric coordinates positive. -/
private theorem interior_iff_center (p : Fin 11) : (∀ i, 0 < point p i) ↔ p = 10 :=
  (by decide : ∀ p : Fin 11, (∀ i, 0 < point p i) ↔ p = 10) p

private theorem point_sum_real (p : Fin 11) : ∑ i, (point p i : ℝ) = 63 := by
  exact_mod_cast point_sum p

private theorem vertexPoint_real (i j : Fin 5) :
    (point (vertexId i) j : ℝ) = if i = j then 63 else 0 := by
  rw [vertex_point]
  split <;> norm_num

private theorem sum_vertex_coordinate (w : Fin 5 → ℝ) (k : Fin 5) :
    (∑ i, w i * (point (vertexId i) k : ℝ)) = 63 * w k := by
  simp [vertexPoint_real, mul_ite, Finset.sum_ite_eq', mul_comm]

/-- The type-t21 coefficients give a strictly positive five-vertex representation. -/
private theorem center_weights :
    let w : Fin 5 → ℝ := ![7/21, 5/21, 4/21, 4/21, 1/21]
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      ∀ k, (∑ i, w i * (point (vertexId i) k : ℝ)) = (point 10 k : ℝ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rw [Fin.sum_univ_five]
    norm_num
  · intro k
    rw [sum_vertex_coordinate, center_point]
    fin_cases k <;> norm_num

private theorem vertices_affineIndependent :
    AffineIndependent ℝ (fun i : Fin 5 => fun j : Fin 5 => (point (vertexId i) j : ℝ)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum h k
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at h
  have hk : (∑ i, w i * (point (vertexId i) k : ℝ)) = 0 := by
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h k
  rw [sum_vertex_coordinate] at hk
  linarith only [hk]

private theorem first_coordinate (p : Fin 11) (h0 : p ≠ 0) (hx : p ≠ 10) :
    point p 0 = 0 :=
  (by decide : ∀ p : Fin 11, p ≠ 0 → p ≠ 10 → point p 0 = 0) p h0 hx

private theorem second_coordinate (p : Fin 11) (h1 : p ≠ 1) (hx : p ≠ 10) :
    2 * point p 1 ≤ 3 * point p 4 :=
  (by decide : ∀ p : Fin 11, p ≠ 1 → p ≠ 10 → 2 * point p 1 ≤ 3 * point p 4) p h1 hx

private theorem first_two_mem (s : Finset (Fin 11)) (w : Fin 11 → ℝ)
    (hx : (10 : Fin 11) ∉ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hcoord : ∀ i : Fin 5, ∑ p ∈ s, w p * (point p i : ℝ) = (point 10 i : ℝ)) :
    (0 : Fin 11) ∈ s ∧ (1 : Fin 11) ∈ s := by
  constructor
  · by_contra hn
    have h : (∑ p ∈ s, w p * (point p 0 : ℝ)) = 0 := by
      apply sum_eq_zero
      intro p hp
      have := first_coordinate p (ne_of_mem_of_not_mem hp hn) (ne_of_mem_of_not_mem hp hx)
      simp [this]
    have h0 := hcoord 0
    rw [h] at h0
    norm_num [center_point] at h0
  · by_contra hn
    have h : (∑ p ∈ s, 2 * (w p * (point p 1 : ℝ))) ≤ ∑ p ∈ s, 3 * (w p * (point p 4 : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hb : (2 : ℝ) * point p 1 ≤ 3 * point p 4 := by
        exact_mod_cast second_coordinate p (ne_of_mem_of_not_mem hp hn) (ne_of_mem_of_not_mem hp hx)
      calc
        _ = w p * (2 * point p 1) := by ring
        _ ≤ w p * (3 * point p 4) := mul_le_mul_of_nonneg_left hb (hw p hp)
        _ = _ := by ring
    rw [← mul_sum, ← mul_sum, hcoord, hcoord] at h
    norm_num [center_point] at h

private theorem high_coordinate (p : Fin 11) (hx : p ≠ 10) (hp : point p 4 ≠ 0) :
    point p 2 ≤ point p 4 :=
  (by decide : ∀ p : Fin 11, p ≠ 10 → point p 4 ≠ 0 → point p 2 ≤ point p 4) p hx hp

/-- The residual target after fixing the fifth coordinate has a different
third-to-fourth ratio from every eligible point whose fifth coordinate is zero. -/
private theorem mixed_determinant (a b : Fin 11)
    (hax : a ≠ 10) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbx : b ≠ 10)
    (ha : point a 4 ≠ 0) (hb : point b 4 = 0) :
    (12 * (point a 4 : ℤ) - 3 * point a 2) * point b 3 ≠
      (12 * (point a 4 : ℤ) - 3 * point a 3) * point b 2 :=
  (by decide : ∀ a b : Fin 11, a ≠ 10 → b ≠ 0 → b ≠ 1 → b ≠ 10 →
    point a 4 ≠ 0 → point b 4 = 0 →
    (12 * (point a 4 : ℤ) - 3 * point a 2) * point b 3 ≠
      (12 * (point a 4 : ℤ) - 3 * point a 3) * point b 2) a b hax hb0 hb1 hbx ha hb

private theorem no_mixed_pair (a b : Fin 11) (u v : ℝ)
    (hax : a ≠ 10) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbx : b ≠ 10)
    (ha : point a 4 ≠ 0) (hb : point b 4 = 0)
    (h2 : u * (point a 2 : ℝ) + v * (point b 2 : ℝ) = 12)
    (h3 : u * (point a 3 : ℝ) + v * (point b 3 : ℝ) = 12)
    (h4 : u * (point a 4 : ℝ) + v * (point b 4 : ℝ) = 3) : False := by
  have h4' : u * (point a 4 : ℝ) = 3 := by simpa [hb] using h4
  have hd :
      (12 * (point a 4 : ℝ) - 3 * point a 2) * point b 3 =
        (12 * (point a 4 : ℝ) - 3 * point a 3) * point b 2 := by
    linear_combination -(point a 4 : ℝ) * (point b 3 : ℝ) * h2 +
      (point a 4 : ℝ) * (point b 2 : ℝ) * h3 +
      ((point a 2 : ℝ) * (point b 3 : ℝ) - (point a 3 : ℝ) * (point b 2 : ℝ)) * h4'
  exact mixed_determinant a b hax hb0 hb1 hbx ha hb (by exact_mod_cast hd)

private theorem no_pair (a b : Fin 11) (u v : ℝ)
    (ha : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 10) (hb : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 10)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h2 : u * (point a 2 : ℝ) + v * (point b 2 : ℝ) = 12)
    (h3 : u * (point a 3 : ℝ) + v * (point b 3 : ℝ) = 12)
    (h4 : u * (point a 4 : ℝ) + v * (point b 4 : ℝ) = 3) : False := by
  by_cases ha4 : point a 4 = 0
  · by_cases hb4 : point b 4 = 0
    · norm_num [ha4, hb4] at h4
    · exact no_mixed_pair b a v u hb.2.2 ha.1 ha.2.1 ha.2.2 hb4 ha4
        (by simpa only [add_comm] using h2)
        (by simpa only [add_comm] using h3)
        (by simpa only [add_comm] using h4)
  · by_cases hb4 : point b 4 = 0
    · exact no_mixed_pair a b u v ha.2.2 hb.1 hb.2.1 hb.2.2 ha4 hb4 h2 h3 h4
    · have ha' : (point a 2 : ℝ) ≤ point a 4 := by
        exact_mod_cast high_coordinate a ha.2.2 ha4
      have hb' : (point b 2 : ℝ) ≤ point b 4 := by
        exact_mod_cast high_coordinate b hb.2.2 hb4
      have h := add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)
      rw [h2, h4] at h
      norm_num at h

/-- Any nonnegative real representation excluding the center uses at least five
distinct table points. The first two vertices are forced, and no pair of other
points can supply the last three coordinates. -/
private theorem index_five_lower_bound (s : Finset (Fin 11)) (w : Fin 11 → ℝ)
    (hx : (10 : Fin 11) ∉ s) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hcoord : ∀ i : Fin 5, ∑ p ∈ s, w p * (point p i : ℝ) = (point 10 i : ℝ)) :
    5 ≤ s.card := by
  obtain ⟨h0, h1⟩ := first_two_mem s w hx hw hcoord
  let r := (s.erase 0).erase 1
  have h1' : (1 : Fin 11) ∈ s.erase 0 := mem_erase.mpr ⟨by decide, h1⟩
  have hr (p : Fin 11) (hp : p ∈ r) : p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 10 := by
    obtain ⟨h1p, hpr⟩ := mem_erase.mp hp
    obtain ⟨h0p, hps⟩ := mem_erase.mp hpr
    exact ⟨h0p, h1p, ne_of_mem_of_not_mem hps hx⟩
  have hw' (p : Fin 11) (hp : p ∈ r) : 0 ≤ w p :=
    hw p (mem_of_mem_erase (mem_of_mem_erase hp))
  have hrest (k : Fin 5) (hk : 2 ≤ k.val) :
      (∑ p ∈ r, w p * (point p k : ℝ)) = (point 10 k : ℝ) := by
    have hzero : point 0 k = 0 ∧ point 1 k = 0 :=
      (by decide : ∀ k : Fin 5, 2 ≤ k.val → point 0 k = 0 ∧ point 1 k = 0) k hk
    have h := hcoord k
    rw [← sum_erase_add _ _ h0, ← sum_erase_add _ _ h1'] at h
    simpa [r, hzero.1, hzero.2] using h
  by_contra! hn
  have hcard : r.card ≤ 2 := by
    dsimp [r]
    rw [card_erase_of_mem h1', card_erase_of_mem h0]
    omega
  have h2 : (∑ p ∈ r, w p * (point p 2 : ℝ)) = 12 := by simpa [center_point] using hrest 2 (by decide)
  have h3 : (∑ p ∈ r, w p * (point p 3 : ℝ)) = 12 := by simpa [center_point] using hrest 3 (by decide)
  have h4 : (∑ p ∈ r, w p * (point p 4 : ℝ)) = 3 := by simpa [center_point] using hrest 4 (by decide)
  have hcases : r.card = 0 ∨ r.card = 1 ∨ r.card = 2 := by omega
  rcases hcases with hc | hc | hc
  · rw [card_eq_zero.mp hc, sum_empty] at h4
    norm_num at h4
  · obtain ⟨a, ha⟩ := card_eq_one.mp hc
    have har : a ∈ r := by simp [ha]
    exact no_pair a a (w a) 0 (hr a har) (hr a har) (hw' a har) le_rfl
      (by simpa [ha] using h2) (by simpa [ha] using h3) (by simpa [ha] using h4)
  · obtain ⟨a, b, hab, hr'⟩ := card_eq_two.mp hc
    have har : a ∈ r := by simp [hr']
    have hbr : b ∈ r := by simp [hr']
    exact no_pair a b (w a) (w b) (hr a har) (hr b hbr) (hw' a har) (hw' b hbr)
      (by simpa [hr', hab] using h2) (by simpa [hr', hab] using h3)
      (by simpa [hr', hab] using h4)

private theorem replacement_sum (z : Fin 11) (j k : Fin 5) (w : Fin 5 → ℝ) :
    (∑ i, w i * (point (replaceVertex z j i) k : ℝ)) =
      ∑ i, w i * (if i = j then (point z k : ℝ) else if i = k then 63 else 0) := by
  apply sum_congr rfl
  intro i _
  by_cases h : i = j <;> simp [replaceVertex, h, vertexPoint_real]

private theorem center_replacement_positive (z : Fin 11) (j : Fin 5) (w : Fin 5 → ℝ)
    (hx : ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) = (point 10 k : ℝ)) :
    0 < point z j := by
  by_contra! hz
  have hzero : point z j = 0 := Nat.eq_zero_of_le_zero hz
  have h := hx j
  rw [replacement_sum, replacementCoordinate 63 (fun k => (point z k : ℝ)) w j j,
    ite_eq_left rfl] at h
  simp [hzero] at h
  have hpos := (interior_iff_center 10).2 rfl j
  exact (Nat.ne_of_gt hpos) (by exact_mod_cast h.symm)

private theorem replacement_cases (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10) (hj : 0 < point z j)
    (hx : ∀ k : Fin 5, point 10 j * point z k ≤ point z j * point 10 k) :
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) :=
  (by decide : ∀ (z : Fin 11) (j : Fin 5), 5 ≤ z.val → z ≠ 10 → 0 < point z j →
    (∀ k : Fin 5, point 10 j * point z k ≤ point z j * point 10 k) →
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)) z j hz hzx hj hx

/-- Nonnegative weights for the center restrict the update to five pairs. -/
private theorem center_replacement_cases (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10) (hj : 0 < point z j)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) =
      (point 10 k : ℝ)) :
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) := by
  apply replacement_cases z j hz hzx hj
  have h := (barycentric_replacement_iff 63 (fun k => (point z k : ℝ))
    (fun k => (point 10 k : ℝ)) j (by norm_num) (point_sum_real z) (point_sum_real 10)
    (by exact_mod_cast hj) (Nat.cast_nonneg (point 10 j))).1
    ⟨w, hw, hsum, fun k => (replacement_sum z j k w).symm.trans (hx k)⟩
  intro k
  exact_mod_cast h k

private theorem replacement_extra_certificate (z : Fin 11) (j : Fin 5)
    (h : (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4)) :
    ∃ p : Fin 11, p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∀ k : Fin 5, point p j * point z k ≤ point z j * point p k := by
  refine ⟨if z = 5 then 6 else 5, ?_⟩
  exact (by decide : ∀ (z : Fin 11) (j : Fin 5),
    (z = 5 ∧ j = 3) ∨ (z = 6 ∧ j = 2) ∨ ((z = 7 ∨ z = 8 ∨ z = 9) ∧ j = 4) →
    let p : Fin 11 := if z = 5 then 6 else 5
    p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∀ k : Fin 5, point p j * point z k ≤ point z j * point p k) z j h

/-- Each extra boundary point that can replace a vertex while keeping the
center in the convex hull leaves another nonvertex point in that hull. -/
private theorem replacement_obstruction (z : Fin 11) (j : Fin 5)
    (hz : 5 ≤ z.val) (hzx : z ≠ 10)
    (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ k : Fin 5, ∑ i, w i * (point (replaceVertex z j i) k : ℝ) =
      (point 10 k : ℝ)) :
    ∃ p : Fin 11, p ≠ 10 ∧ (∀ i, p ≠ replaceVertex z j i) ∧
      ∃ u : Fin 5 → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧
        ∀ k : Fin 5, ∑ i, u i * (point (replaceVertex z j i) k : ℝ) = (point p k : ℝ) := by
  have hj := center_replacement_positive z j w hx
  have hcase := center_replacement_cases z j hz hzx hj w hw hsum hx
  let criterion (p : Fin 11) :=
    barycentric_replacement_iff 63 (fun k => (point z k : ℝ)) (fun k => (point p k : ℝ))
      j (by norm_num) (point_sum_real z) (point_sum_real p) (by exact_mod_cast hj)
      (Nat.cast_nonneg (point p j))
  obtain ⟨p, hpx, hpv, hple⟩ := replacement_extra_certificate z j hcase
  obtain ⟨u, hu, hus, huc⟩ := (criterion p).2 (fun k => by exact_mod_cast hple k)
  exact ⟨p, hpx, hpv, u, hu, hus, fun k => (replacement_sum z j k u).trans (huc k)⟩

end BarycentricCoordinates

-- Transport between numerator coordinates and the full partition carrier.

private theorem fiber_length : fiber.length = 11 := by decide

private def fiberVector (label : Fin 11) : Fin 8 → ℕ :=
  fiber.get (Fin.cast fiber_length.symm label)

private noncomputable def liftPoint (label : Fin 11) : Multiplicities total :=
  extendByZero partEmbedding (fiberVector label)

private theorem liftPoint_partition (label : Fin 11) : IsPartition (liftPoint label) := by
  apply (supported_partition_iff _ (extendByZero_off_range _ _)).2
  change (fun c => liftPoint label (partEmbedding c)) ∈ fiber
  have hrestrict : (fun c => liftPoint label (partEmbedding c)) = fiberVector label :=
    funext fun c => extendByZero_apply _ _ c
  rw [hrestrict]
  exact List.get_mem fiber (Fin.cast fiber_length.symm label)

private theorem supported_has_label (p : Multiplicities total) (hp : IsPartition p)
    (hs : ∀ s, s ∉ Set.range partEmbedding → p s = 0) :
    ∃ label, p = liftPoint label := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((supported_partition_iff p hs).1 hp)
  refine ⟨Fin.cast fiber_length i, funext fun s => ?_⟩
  by_cases h : s ∈ Set.range partEmbedding
  · obtain ⟨c, rfl⟩ := h
    rw [liftPoint, extendByZero_apply]
    exact congrFun hi.symm c
  · rw [hs s h, liftPoint, extendByZero_off_range _ _ _ h]

private def projectedColumn (i : Fin 5) : Fin 8 := Fin.castLE (by decide) i

private def projectedScale (i : Fin 5) : ℕ := if i = 4 then 3 else 1

/-- The projection reads the first five multiplicities and triples the fifth. -/
private noncomputable def project : (Fin total → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun v i := (projectedScale i : ℝ) * v (partEmbedding (projectedColumn i))
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem project_liftPoint (label : Fin 11) (i : Fin 5) :
    project (realVector (liftPoint label)) i = (point label i : ℝ) := by
  have h : ∀ (label : Fin 11) (i : Fin 5),
      projectedScale i * fiberVector label (projectedColumn i) = point label i := by decide
  change (projectedScale i : ℝ) *
    (extendByZero partEmbedding (fiberVector label) (partEmbedding (projectedColumn i)) : ℝ)
    = (point label i : ℝ)
  rw [extendByZero_apply]
  exact_mod_cast h label i

private theorem liftPoint_injective : Function.Injective liftPoint := by
  intro a b hab
  apply point_injective
  funext i
  have hb := project_liftPoint b i
  rw [← hab] at hb
  exact_mod_cast (project_liftPoint a i).symm.trans hb

private theorem project_combination {r : ℕ} {label : Fin 11} {v : Fin r → Fin 11}
    {w : Fin r → ℝ} (h : Combines (liftPoint label) (liftPoint ∘ v) w) (k : Fin 5) :
    ∑ i, w i * (point (v i) k : ℝ) = (point label k : ℝ) := by
  simp_rw [← project_liftPoint]
  change (∑ i, w i * ((projectedScale k : ℝ) *
      (liftPoint (v i) (partEmbedding (projectedColumn k)) : ℝ))) =
    (projectedScale k : ℝ) * (liftPoint label (partEmbedding (projectedColumn k)) : ℝ)
  rw [h.coordinate (partEmbedding (projectedColumn k)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (projectedScale k : ℝ) *
    (w i * (liftPoint (v i) (partEmbedding (projectedColumn k)) : ℝ))
  ring

/-- The eight multiplicities are recovered from the numerator coordinates by
the same linear formula for every listed point. -/
private theorem liftPoint_coordinates (label : Fin 11) (s : Fin total) :
    (63 : ℝ) * (liftPoint label s : ℝ) =
      ∑ i, (point label i : ℝ) * (liftPoint (vertexId i) s : ℝ) := by
  by_cases h : s ∈ Set.range partEmbedding
  · obtain ⟨c, rfl⟩ := h
    have htable : ∀ (label : Fin 11) (c : Fin 8),
        63 * fiberVector label c =
          ∑ i, point label i * fiberVector (vertexId i) c := by decide
    simp only [liftPoint, extendByZero_apply]
    exact_mod_cast htable label c
  · simp only [liftPoint, extendByZero_off_range _ _ _ h, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero]

private theorem lift_combination {r : ℕ} {label : Fin 11} {v : Fin r → Fin 11}
    {w : Fin r → ℝ} (hsum : ∑ i, w i = 1)
    (h : ∀ k : Fin 5, ∑ i, w i * (point (v i) k : ℝ) = (point label k : ℝ)) :
    Combines (liftPoint label) (liftPoint ∘ v) w := by
  refine ⟨hsum, fun s => ?_⟩
  apply mul_left_cancel₀ (show (63 : ℝ) ≠ 0 by norm_num)
  change _ = (63 : ℝ) * ∑ i, w i * (liftPoint (v i) s : ℝ)
  calc
    (63 : ℝ) * (liftPoint label s : ℝ) =
        ∑ k, (∑ i, w i * (point (v i) k : ℝ)) * (liftPoint (vertexId k) s : ℝ) := by
      simp only [h, liftPoint_coordinates]
    _ = ∑ i, w i * ∑ k, (point (v i) k : ℝ) * (liftPoint (vertexId k) s : ℝ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = (63 : ℝ) * ∑ i, w i * (liftPoint (v i) s : ℝ) := by
      simp_rw [← liftPoint_coordinates, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem label_of_combination {r : ℕ} {p : Multiplicities total}
    {v : Fin r → Fin 11} {w : Fin r → ℝ} (hp : IsPartition p)
    (h : Combines p (liftPoint ∘ v) w) : ∃ label, p = liftPoint label := by
  apply supported_has_label p hp
  intro s hs
  exact_mod_cast (show (p s : ℝ) = 0 by
    simpa only [Function.comp_apply, liftPoint, extendByZero_off_range _ _ _ hs, Nat.cast_zero,
      mul_zero, Finset.sum_const_zero] using h.coordinate s)

private theorem center_representation :
    Representation (liftPoint 10) (liftPoint ∘ vertexId) t21Weights := by
  have hweights := center_weights
  refine ⟨liftPoint_injective.comp ?_, fun i => liftPoint_partition (vertexId i),
    fun i h => ?_, hweights.1, lift_combination hweights.2.1 hweights.2.2⟩
  · intro a b h
    exact Fin.ext (by simpa only [vertexId_val] using congrArg Fin.val h)
  · have hi := congrArg Fin.val (liftPoint_injective h)
    rw [vertexId_val] at hi
    exact (show i.val ≠ (10 : Fin 11).val by omega) hi

private theorem center_exactIndex : ExactIndex (liftPoint 10) 5 := by
  refine ⟨⟨liftPoint ∘ vertexId, t21Weights, center_representation⟩, ?_⟩
  intro k v w h
  have supported (j : Fin k) : ∀ s, s ∉ Set.range partEmbedding → v j s = 0 := by
    intro s hs
    exact support_of_positive_combination w v (liftPoint 10) h.positive h.combines.coordinate s
      (extendByZero_off_range _ _ _ hs) j
  choose label hlabel using fun j => supported_has_label (v j) (h.partition j) (supported j)
  have hlift : v = liftPoint ∘ label := funext hlabel
  have hinj : Function.Injective label := by
    intro a b he
    apply h.distinct
    rw [hlabel a, hlabel b, he]
  let e : Fin k ↪ Fin 11 := ⟨label, hinj⟩
  let labels := Finset.univ.map e
  let weights := Function.extend label w (fun _ => 0)
  have hbound : 5 ≤ labels.card := by
    apply index_five_lower_bound labels weights
    · intro hx
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hx
      exact h.other j ((hlabel j).trans (congrArg liftPoint hj))
    · intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
      change 0 ≤ weights (label j)
      rw [show weights (label j) = w j from hinj.extend_apply _ _ _]
      exact (h.positive j).le
    · intro i
      rw [Finset.sum_map]
      simp only [e, Function.Embedding.coeFn_mk, weights, hinj.extend_apply]
      exact project_combination (hlift ▸ h.combines) i
  simpa only [labels, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hbound

private theorem original_affineIndependent :
    AffineIndependent ℝ (realVector ∘ (liftPoint ∘ vertexId)) := by
  apply AffineIndependent.of_comp project.toAffineMap
  have he : project.toAffineMap ∘ (realVector ∘ (liftPoint ∘ vertexId)) =
      (fun i : Fin 5 => fun j : Fin 5 => (point (vertexId i) j : ℝ)) :=
    funext fun i => funext fun j => project_liftPoint (vertexId i) j
  rw [he]
  exact vertices_affineIndependent

private theorem unique_original_interior (q : Multiplicities total) (hq : IsPartition q)
    (h : InSimplexInterior (liftPoint ∘ vertexId) q) : q = liftPoint 10 := by
  obtain ⟨w, hw, hcomb⟩ := h
  obtain ⟨label, rfl⟩ := label_of_combination hq hcomb
  have hpos (k : Fin 5) : 0 < point label k := by
    have he := project_combination hcomb k
    simp only [vertex_point, Nat.cast_ite, Nat.cast_zero, Nat.cast_ofNat, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    exact_mod_cast (show (0 : ℝ) < (point label k : ℝ) from
      he ▸ mul_pos (hw k) (by norm_num))
  rw [(interior_iff_center label).1 hpos]

/-- An exact-index-five partition with type-t21 weights for which every
one-vertex replacement containing the center still has another lattice point. -/
theorem result : ¬ claim := by
  intro universal
  obtain ⟨q, j, hboundary, hclean⟩ :=
    universal total (liftPoint 10) (liftPoint ∘ vertexId) (by decide)
      (liftPoint_partition 10) center_exactIndex original_affineIndependent
      ⟨Equiv.refl _, center_representation⟩ unique_original_interior
  obtain ⟨w, _, hcomb⟩ := hboundary.2.1
  obtain ⟨z, rfl⟩ := label_of_combination hboundary.1 hcomb
  have hz : 5 ≤ z.val := by
    by_contra! h
    let i : Fin 5 := ⟨z.val, h⟩
    have hi : vertexId i = z := Fin.ext (vertexId_val i)
    exact hboundary.2.2.2 ⟨i, congrArg liftPoint hi⟩
  have hzx : z ≠ 10 := by
    intro he
    subst z
    exact hboundary.2.2.1 ⟨t21Weights, center_representation.positive,
      center_representation.combines⟩
  have hreplace : Function.update (liftPoint ∘ vertexId) j (liftPoint z) =
      liftPoint ∘ replaceVertex z j := by
    funext i
    by_cases hi : i = j <;> simp [replaceVertex, hi]
  rw [hreplace] at hclean
  obtain ⟨u, hu, hcenter⟩ := hclean.2.1
  obtain ⟨p, hp, hnotVertex, a, ha, hasum, hcoord⟩ :=
    replacement_obstruction z j hz hzx u (fun i => (hu i).le) hcenter.normalized
      (project_combination hcenter)
  rcases hclean.2.2 (liftPoint p) (liftPoint_partition p)
    ⟨a, ha, lift_combination hasum hcoord⟩ with he | ⟨i, hi⟩
  · exact hp (liftPoint_injective he)
  · exact hnotVertex i (liftPoint_injective hi.symm)

end D5.S3.Combinatorics.Partitions.ShlykCleanReduction.OneStepReduction
