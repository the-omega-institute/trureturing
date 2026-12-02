/- GID: D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.claim; result=D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.result; claim=D5/S3/StatisticalMechanics/CellularAutomata/HoffmannAverageTimeRefutation.claim
   digest: The exact uniform mean classification times of Hoffmann's F and HA differ on seven cells. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The seven-cell counterexample to exact equality of average classification times. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.StatisticalMechanics.CellularAutomata.HoffmannAverageTimeRefutation

open Finset Filter
open scoped BigOperators ENNReal Topology

/-- One uniformly selected site prompts a simultaneous update of the two central bits.
The flag is false for F and true for HA. Fin arithmetic is cyclic. -/
def step {n : ℕ} [NeZero n] (ha : Bool) (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j =>
    if (x (i - 1) != x i) ||
        ((x (i + 1) != x (i + 2)) && (!ha || (x i == x (i + 1)))) then
      if j = i ∨ j = i + 1 then !x j else x j
    else x j

/-- The transient-state indicator, zero on both homogeneous configurations. -/
private def live {n : ℕ} [NeZero n] (x : Fin n → Bool) : ℚ :=
  if ∀ i, x i = x 0 then 0 else 1

private theorem step_homogeneous {n : ℕ} [NeZero n] (ha : Bool)
    (x : Fin n → Bool) (hx : ∀ i, x i = x 0) (i : Fin n) :
    step ha x i = x := by
  funext j
  simp [step, hx]

/-- Averaging over every site, including inactive choices. -/
private def advance {n : ℕ} [NeZero n] (ha : Bool) (f : (Fin n → Bool) → ℚ)
    (x : Fin n → Bool) : ℚ :=
  (∑ i : Fin n, f (step ha x i)) / n

/-- Conditional expectation after the indicated number of independent uniform site choices. -/
private def evolve {n : ℕ} [NeZero n] (ha : Bool) (f : (Fin n → Bool) → ℚ) :
    ℕ → (Fin n → Bool) → ℚ
  | 0 => f
  | t + 1 => advance ha (evolve ha f t)

/-- Probability of still being nonhomogeneous after t selections, starting at x.
Homogeneity is absorbing, so this is the survival probability of the first hitting time. -/
def survival {n : ℕ} [NeZero n] (ha : Bool) (t : ℕ) (x : Fin n → Bool) : ℚ :=
  evolve ha live t x

private theorem homogeneous_survival {n : ℕ} [NeZero n] (ha : Bool)
    (x : Fin n → Bool) (hx : ∀ i, x i = x 0) (t : ℕ) :
    survival ha t x = 0 := by
  induction t with
  | zero => simp [survival, evolve, live, hx]
  | succ t ih =>
    change (∑ i : Fin n, survival ha t (step ha x i)) / n = 0
    simp [step_homogeneous ha x hx, ih]

/-- Extended nonnegative expectation of the first hitting time under the uniform initial
distribution, in microsteps. The sum includes the tail at t = 0. -/
noncomputable def classificationTime (n : ℕ) [NeZero n] (ha : Bool) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal ((∑ x : Fin n → Bool, (survival ha t x : ℝ)) / (2 : ℝ)^n)

/-- The exact equality question in Hoffmann, arXiv:2610.14026v1, Section 4.1. -/
def claim : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → classificationTime n false = classificationTime n true

-- Canonicalize only for looking up a proposed value. All transition equations
-- and absorption bounds are checked on the original labelled configurations.
private def word (x : Fin 7 → Bool) : ℕ :=
  ∑ i : Fin 7, if x i then 2 ^ (6 - i.val) else 0

private def orbitKey (x : Fin 7 → Bool) : ℕ :=
  let y := if (∑ i : Fin 7, if x i then 1 else 0 : ℕ) % 2 = 1 then x else fun i => !x i
  (List.ofFn (fun k : Fin 7 => word (fun i => y (i + k)))).foldl min 127

private def witness (ha : Bool) (x : Fin 7 → Bool) : ℚ :=
  match orbitKey x with
  | 1 => 63 / 2
  | 7 => 28
  | 11 => if ha then 63 / 2 else 1979 / 64
  | 13 => if ha then 371 / 12 else 1979 / 64
  | 19 => if ha then 28 else 911 / 32
  | 21 => if ha then 154 / 5 else 9891 / 320
  | 31 => 21
  | 47 => if ha then 343 / 12 else 1841 / 64
  | 55 => if ha then 63 / 2 else 247 / 8
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem bellman : ∀ (ha : Bool) (x : Fin 7 → Bool),
    witness ha x = live x + advance ha (witness ha) x := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witness_bounds : ∀ (ha : Bool) (x : Fin 7 → Bool),
    0 ≤ witness ha x ∧ witness ha x ≤ 32 * live x := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_bound : ∀ (ha : Bool) (x : Fin 7 → Bool),
    survival ha 3 x ≤ (342 / 343 : ℚ) := by
  -- Check each rule and three-bit prefix in a separate kernel reduction.
  rw [Bool.forall_bool]
  constructor
  iterate 3
    all_goals
      rw [Fin.forall_fin_succ_pi, Bool.forall_bool]
      constructor
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem average_certificate (ha : Bool) :
    (∑ x : Fin 7 → Bool, witness ha x) / 128 =
      if ha then 9163 / 320 else 146363 / 5120 := by
  cases ha <;> decide +kernel

private theorem evolve_mono (ha : Bool) (f g : (Fin 7 → Bool) → ℚ)
    (h : ∀ x, f x ≤ g x) (t : ℕ) (x : Fin 7 → Bool) :
    evolve ha f t x ≤ evolve ha g t x := by
  induction t generalizing x with
  | zero => exact h x
  | succ t ih =>
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih (step ha x i))
      (by norm_num)

private theorem evolve_add (ha : Bool) (f g : (Fin 7 → Bool) → ℚ) (t : ℕ) :
    evolve ha (fun x => f x + g x) t = fun x => evolve ha f t x + evolve ha g t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp only [evolve, advance, ih, Finset.sum_add_distrib, add_div]

private theorem evolve_mul (ha : Bool) (c : ℚ) (f : (Fin 7 → Bool) → ℚ) (t : ℕ) :
    evolve ha (fun x => c * f x) t = fun x => c * evolve ha f t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp only [evolve, advance, ih, ← Finset.mul_sum, mul_div_assoc]

private theorem evolve_const (ha : Bool) (c : ℚ) (t : ℕ) :
    evolve ha (fun _ : Fin 7 → Bool => c) t = fun _ => c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp [evolve, advance, ih]

private theorem evolve_time (ha : Bool) (f : (Fin 7 → Bool) → ℚ) (a b : ℕ) :
    evolve ha f (a + b) = evolve ha (evolve ha f b) a := by
  induction a with
  | zero => simp [evolve]
  | succ a ih => rw [Nat.succ_add, evolve, evolve, ih]

private theorem survival_nonneg (ha : Bool) (t : ℕ) (x : Fin 7 → Bool) :
    0 ≤ survival ha t x := by
  rw [← show evolve ha (fun _ : Fin 7 → Bool => 0) t x = 0 from congrFun (evolve_const ha 0 t) x]
  exact evolve_mono ha _ _ (fun y => by unfold live; split <;> norm_num) t x

private theorem survival_blocks (ha : Bool) (k : ℕ) (x : Fin 7 → Bool) :
    survival ha (3 * k) x ≤ (342 / 343 : ℚ)^k := by
  induction k with
  | zero => simp [survival, evolve, live]; split <;> norm_num
  | succ k ih =>
    rw [Nat.mul_succ, survival, evolve_time]
    calc
      evolve ha (evolve ha live 3) (3 * k) x
          ≤ evolve ha (fun y => (342 / 343 : ℚ) * live y) (3 * k) x := by
            apply evolve_mono
            intro y
            by_cases hy : ∀ i, y i = y 0
            · rw [show evolve ha live 3 y = 0 from homogeneous_survival ha y hy 3]
              simp [live, hy]
            · simpa [live, hy, survival] using block_bound ha y
      _ = (342 / 343 : ℚ) * survival ha (3 * k) x := by rw [evolve_mul]; rfl
      _ ≤ (342 / 343 : ℚ)^(k+1) := by
        rw [pow_succ, mul_comm ((342 / 343 : ℚ)^k)]
        exact mul_le_mul_of_nonneg_left ih (by norm_num)

private theorem telescope (ha : Bool) (t : ℕ) (x : Fin 7 → Bool) :
    (∑ k ∈ Finset.range t, survival ha k x) + evolve ha (witness ha) t x = witness ha x := by
  induction t with
  | zero => simp [evolve]
  | succ t ih =>
    have hb : witness ha = fun y => live y + evolve ha (witness ha) 1 y :=
      funext (bellman ha)
    have he : evolve ha (witness ha) t x =
        survival ha t x + evolve ha (witness ha) (t + 1) x := by
      calc
        evolve ha (witness ha) t x =
            evolve ha (fun y => live y + evolve ha (witness ha) 1 y) t x :=
          congrArg (fun q => evolve ha q t x) hb
        _ = _ := by rw [evolve_add, evolve_time]; rfl
    rw [Finset.sum_range_succ]
    linarith

private theorem remaining_bounds (ha : Bool) (t : ℕ) (x : Fin 7 → Bool) :
    0 ≤ evolve ha (witness ha) t x ∧
      evolve ha (witness ha) t x ≤ 32 * survival ha t x := by
  constructor
  · rw [← congrFun (evolve_const ha 0 t) x]
    exact evolve_mono ha _ _ (fun y => (witness_bounds ha y).1) t x
  · rw [← show evolve ha (fun y => 32 * live y) t x = 32 * survival ha t x by
      rw [evolve_mul]; rfl]
    exact evolve_mono ha _ _ (fun y => (witness_bounds ha y).2) t x

private theorem hitting_hasSum (ha : Bool) (x : Fin 7 → Bool) :
    HasSum (fun t => (survival ha t x : ℝ)) (witness ha x : ℝ) := by
  have hn : ∀ t, (0 : ℝ) ≤ (survival ha t x : ℝ) :=
    fun t => by exact_mod_cast survival_nonneg ha t x
  have ht (t : ℕ) : (∑ k ∈ Finset.range t, (survival ha k x : ℝ)) +
      (evolve ha (witness ha) t x : ℝ) = (witness ha x : ℝ) := by
    exact_mod_cast telescope ha t x
  have hb (t : ℕ) : (0 : ℝ) ≤ (evolve ha (witness ha) t x : ℝ) := by
    exact_mod_cast (remaining_bounds ha t x).1
  have hs := summable_of_sum_range_le hn (fun t => by linarith [ht t, hb t])
  have hsub : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 3 * k; omega) tendsto_id
  have hpow : Tendsto (fun k : ℕ => (32 : ℝ) * (342 / 343 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (342 / 343 : ℝ))
      (by norm_num) (by norm_num)).const_mul 32
  have hr : Tendsto (fun k : ℕ => (evolve ha (witness ha) (3 * k) x : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    · exact fun k => hb (3 * k)
    · intro k
      have h₁ : (evolve ha (witness ha) (3 * k) x : ℝ) ≤ 32 * (survival ha (3 * k) x : ℝ) := by
        exact_mod_cast (remaining_bounds ha (3 * k) x).2
      have h₂ : (survival ha (3 * k) x : ℝ) ≤ (342 / 343 : ℝ)^k := by
        have hq := (Rat.cast_le (K := ℝ)).2 (survival_blocks ha k x)
        push_cast at hq
        exact hq
      linarith
  have hlim : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (3 * k), (survival ha i x : ℝ))
      atTop (𝓝 (witness ha x : ℝ)) := by
    have he : (fun k : ℕ => ∑ i ∈ Finset.range (3 * k), (survival ha i x : ℝ)) =
        fun k => (witness ha x : ℝ) - (evolve ha (witness ha) (3 * k) x : ℝ) := by
      funext k
      linarith [ht (3 * k)]
    rw [he]
    simpa using tendsto_const_nhds.sub hr
  have heq := tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.comp hsub) hlim
  exact heq ▸ hs.hasSum

private theorem exact_time (ha : Bool) :
    classificationTime 7 ha =
      ENNReal.ofReal (if ha then 9163 / 320 else 146363 / 5120) := by
  have hs : HasSum
      (fun t : ℕ => (∑ x : Fin 7 → Bool, (survival ha t x : ℝ)) / 128)
      ((∑ x : Fin 7 → Bool, (witness ha x : ℝ)) / 128) :=
    (hasSum_sum fun x _ => hitting_hasSum ha x).div_const 128
  have hc : ((∑ x : Fin 7 → Bool, (witness ha x : ℝ)) / 128) =
      if ha then 9163 / 320 else 146363 / 5120 := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (average_certificate ha)
    cases ha <;> push_cast at hq <;> simpa using hq
  unfold classificationTime
  norm_num only [Nat.reducePow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => div_nonneg (Finset.sum_nonneg
    fun x _ => by exact_mod_cast survival_nonneg ha t x) (by norm_num)) hs.summable,
    hs.tsum_eq, hc]

theorem result : ¬ claim := by
  intro h
  have he := h 7 (by decide)
  rw [exact_time false, exact_time true] at he
  norm_num at he

end D5.S3.StatisticalMechanics.CellularAutomata.HoffmannAverageTimeRefutation
