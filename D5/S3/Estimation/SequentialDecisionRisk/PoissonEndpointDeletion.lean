/- GID: D5/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion
   generality: G
   mirror-B: D5/B/S3/Estimation/SequentialDecisionRisk/PoissonEndpointDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Probability.Distributions.Poisson.Basic]
   utility: none
   digest: Poisson endpoint deletion flow, stochastic clipping and exact row L1 error. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
The endpoint-augmented Poisson deletion kernel. The endpoint base and Poisson intensity
are independent parameters. In the one-loop experiment of horizon `N`, the endpoint base
is the nonnegative `L`th root of `τ / N`, where `L` is the private return length.
-/

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

noncomputable section

namespace D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion

abbrev State (L : ℕ) := Fin L × Fin L × ℕ

/-- The normalized weight of one geometric endpoint. -/
def endpointMass (u : ℝ≥0) {L : ℕ} (r : Fin L) : ℝ :=
  (u : ℝ) ^ r.val / ∑ i : Fin L, (u : ℝ) ^ i.val

/-- Singleton mass of the two independent endpoints and independent Poisson count. -/
def jointMass (u τ : ℝ≥0) {L : ℕ} (x : State L) : ℝ :=
  endpointMass u x.1 * endpointMass u x.2.1 * (poissonMeasure τ).real {x.2.2}

private theorem endpointMass_nonneg (u : ℝ≥0) {L : ℕ} (r : Fin L) :
    0 ≤ endpointMass u r := by
  unfold endpointMass
  exact div_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem poisson_nonneg (τ : ℝ≥0) (k : ℕ) :
    0 ≤ (poissonMeasure τ).real {k} := by
  rw [poissonMeasure_real_singleton]
  positivity

/-- These singleton masses are nonnegative and sum to one on the joint state space. -/
theorem jointMass_probability (u τ : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    (∀ x : State L, 0 ≤ jointMass u τ x) ∧ HasSum (jointMass (L := L) u τ) 1 := by
  constructor
  · intro x
    exact mul_nonneg (mul_nonneg (endpointMass_nonneg u x.1)
      (endpointMass_nonneg u x.2.1)) (poisson_nonneg τ x.2.2)
  have hden : 0 < ∑ r : Fin L, (u : ℝ) ^ r.val := by
    let zero : Fin L := ⟨0, hL⟩
    have hterm : (u : ℝ) ^ zero.val ≤ ∑ r : Fin L, (u : ℝ) ^ r.val :=
      Finset.single_le_sum (f := fun r : Fin L => (u : ℝ) ^ r.val)
        (fun _ _ => by positivity) (Finset.mem_univ zero)
    have hone : (u : ℝ) ^ zero.val = 1 := pow_zero _
    rw [hone] at hterm
    exact lt_of_lt_of_le zero_lt_one hterm
  have he : HasSum (endpointMass (L := L) u) 1 := by
    have hsum : (∑ r : Fin L, endpointMass u r) = 1 := by
      simp only [endpointMass, ← Finset.sum_div]
      exact div_self (ne_of_gt hden)
    rw [← hsum]
    exact hasSum_fintype _
  have hp : HasSum (fun k : ℕ => (poissonMeasure τ).real {k}) 1 := by
    simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure τ
  have product {α β : Type} {f : α → ℝ} {g : β → ℝ}
      (hf : HasSum f 1) (hg : HasSum g 1)
      (hf₀ : ∀ a, 0 ≤ f a) (hg₀ : ∀ b, 0 ≤ g b) :
      HasSum (fun x : α × β => f x.1 * g x.2) 1 := by
    have h₀ : 0 ≤ (fun x : α × β => f x.1 * g x.2) :=
      fun x => mul_nonneg (hf₀ x.1) (hg₀ x.2)
    have hfg := (summable_prod_of_nonneg h₀).2
      ⟨fun a => hg.summable.mul_left (f a), by
        simpa only [tsum_mul_left, hg.tsum_eq, mul_one] using hf.summable⟩
    simpa only [mul_one] using hf.mul hg hfg
  change HasSum (fun x : State L =>
    endpointMass u x.1 * endpointMass u x.2.1 * (poissonMeasure τ).real {x.2.2}) 1
  simpa only [mul_assoc] using
    product he (product he hp (endpointMass_nonneg u) (poisson_nonneg τ))
      (endpointMass_nonneg u) (fun x => mul_nonneg (endpointMass_nonneg u x.1)
        (poisson_nonneg τ x.2))

private def same {L : ℕ} (r t : Fin L) : ℝ := if r = t then 1 else 0
private def shorter {L : ℕ} (r t : Fin L) : ℝ := if t < r then 1 else 0

private def deleteTwo (L k : ℕ) : ℝ := ((L : ℝ) - 1 / 2) * k * ((k : ℝ) - 1)
private def deleteOne (L k : ℕ) : ℝ := ((L : ℝ) - 1) * k

/-- The four release transitions, with count guards enforcing existence of the deleted counts. -/
def q {L : ℕ} (x y : State L) : ℝ :=
  same x.1 y.1 * same x.2.1 y.2.1 *
      (if x.2.2 = y.2.2 + 2 then deleteTwo L x.2.2 else 0)
  + same x.1 y.1 * same x.2.1 y.2.1 *
      (if x.2.2 = y.2.2 + 1 then deleteOne L x.2.2 else 0)
  + shorter x.1 y.1 * same x.2.1 y.2.1 *
      (if x.2.2 = y.2.2 + 1 then (x.2.2 : ℝ) else 0)
  + same x.1 y.1 * shorter x.2.1 y.2.1 *
      (if x.2.2 = y.2.2 + 1 then (x.2.2 : ℝ) else 0)

private theorem q_zero_of_counts {L : ℕ} {x y : State L}
    (h₁ : x.2.2 ≠ y.2.2 + 1) (h₂ : x.2.2 ≠ y.2.2 + 2) : q x y = 0 := by
  simp [q, h₁, h₂]

@[simp] private theorem q_diagonal {L : ℕ} (x : State L) : q x x = 0 :=
  q_zero_of_counts (by omega) (by omega)

private theorem q_nonneg {L : ℕ} (x y : State L) : 0 ≤ q x y := by
  have hLnat : 1 ≤ L := by have := x.1.isLt; omega
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLnat
  have hsame (r t : Fin L) : 0 ≤ same r t := by
    unfold same
    split <;> norm_num
  have hshort (r t : Fin L) : 0 ≤ shorter r t := by
    unfold shorter
    split <;> norm_num
  have htwo : 0 ≤ (if x.2.2 = y.2.2 + 2 then deleteTwo L x.2.2 else 0) := by
    split
    next h =>
      have hk : (1 : ℝ) ≤ (x.2.2 : ℝ) := by
        exact_mod_cast (show 1 ≤ x.2.2 by omega)
      unfold deleteTwo
      exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (sub_nonneg.mpr hk)
    next => exact le_rfl
  have hone : 0 ≤ (if x.2.2 = y.2.2 + 1 then deleteOne L x.2.2 else 0) := by
    split
    · unfold deleteOne
      exact mul_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg _)
    · exact le_rfl
  have htrim : 0 ≤ (if x.2.2 = y.2.2 + 1 then (x.2.2 : ℝ) else 0) := by
    split <;> positivity
  exact add_nonneg
    (add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (hsame x.1 y.1) (hsame x.2.1 y.2.1)) htwo)
        (mul_nonneg (mul_nonneg (hsame x.1 y.1) (hsame x.2.1 y.2.1)) hone))
      (mul_nonneg (mul_nonneg (hshort x.1 y.1) (hsame x.2.1 y.2.1)) htrim))
    (mul_nonneg (mul_nonneg (hsame x.1 y.1) (hshort x.2.1 y.2.1)) htrim)

/-- All endpoint pairs at a finite set of counts. -/
private def statesAtCounts (L : ℕ) (counts : Finset ℕ) : Finset (State L) :=
  Finset.univ.product (Finset.univ.product counts)

@[simp] private theorem mem_statesAtCounts {L : ℕ} {counts : Finset ℕ} {x : State L} :
    x ∈ statesAtCounts L counts ↔ x.2.2 ∈ counts := by
  simp [statesAtCounts, Finset.mem_product]

private theorem sum_statesAtCounts {L : ℕ} (counts : Finset ℕ) (f : State L → ℝ) :
    ∑ x ∈ statesAtCounts L counts, f x =
      ∑ r : Fin L, ∑ s : Fin L, ∑ k ∈ counts, f (r, s, k) := by
  calc
    _ = ∑ r : Fin L, ∑ p ∈ (Finset.univ : Finset (Fin L)).product counts, f (r, p) :=
      Finset.sum_product _ _ f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_product _ _ (fun p => f (r, p))

private theorem sum_separated {L : ℕ} (counts : Finset ℕ)
    (f g A B : Fin L → ℝ) (p C : ℕ → ℝ) :
    (∑ r : Fin L, ∑ s : Fin L, ∑ k ∈ counts, (f r * g s * p k) * (A r * B s * C k)) =
      (∑ r : Fin L, f r * A r) * (∑ s : Fin L, g s * B s) * (∑ k ∈ counts, p k * C k) := by
  calc
    _ = ∑ r : Fin L, ∑ s : Fin L, ∑ k ∈ counts,
        (f r * A r) * ((g s * B s) * (p k * C k)) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ r : Fin L, ∑ s : Fin L, ((f r * A r) * (g s * B s)) *
        (∑ k ∈ counts, p k * C k) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]

private theorem poisson_succ (τ : ℝ≥0) (k : ℕ) :
    (poissonMeasure τ).real {k + 1} * ((k + 1 : ℕ) : ℝ) =
      (poissonMeasure τ).real {k} * (τ : ℝ) := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk, hf] <;> ring

private theorem poisson_succ_succ (τ : ℝ≥0) (k : ℕ) :
    (poissonMeasure τ).real {k + 2} * ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - 1) = (poissonMeasure τ).real {k} * (τ : ℝ) ^ 2 := by
  rw [show (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) by push_cast <;> ring]
  rw [poisson_succ τ (k + 1)]
  calc
    _ = ((poissonMeasure τ).real {k + 1} * ((k + 1 : ℕ) : ℝ)) * (τ : ℝ) := by ring
    _ = _ := by rw [poisson_succ τ k]; ring

/-- The geometric factor for all endpoints strictly longer than `r`. -/
def endpointTail (u : ℝ≥0) {L : ℕ} (r : Fin L) : ℝ :=
  ∑ j ∈ Finset.range (L - 1 - r.val), (u : ℝ) ^ (j + 1)

private theorem sum_endpoint_same (u : ℝ≥0) {L : ℕ} (r : Fin L) :
    (∑ i : Fin L, endpointMass u i * same i r) = endpointMass u r := by
  simp [same, mul_ite]

private theorem sum_endpoint_longer (u : ℝ≥0) {L : ℕ} (r : Fin L) :
    (∑ i : Fin L, endpointMass u i * shorter i r) = endpointMass u r * endpointTail u r := by
  simp only [shorter, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  symm
  rw [endpointTail, Finset.mul_sum]
  let extend (j : ℕ) (hj : j ∈ Finset.range (L - 1 - r.val)) : Fin L :=
    ⟨r.val + 1 + j, by
      have hj' := Finset.mem_range.mp hj
      have hr := r.isLt
      omega⟩
  refine Finset.sum_bij extend ?_ ?_ ?_ ?_
  · intro j hj
    apply Finset.mem_Ioi.mpr
    change r.val < r.val + 1 + j
    omega
  · intro i hi j hj hij
    have hval := congrArg Fin.val hij
    change r.val + 1 + i = r.val + 1 + j at hval
    omega
  · intro i hi
    have hlt : r < i := Finset.mem_Ioi.mp hi
    change r.val < i.val at hlt
    have hit := i.isLt
    refine ⟨i.val - (r.val + 1), Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    change r.val + 1 + (i.val - (r.val + 1)) = i.val
    omega
  · intro j hj
    unfold endpointMass
    change (u : ℝ) ^ r.val / (∑ i : Fin L, (u : ℝ) ^ i.val) * (u : ℝ) ^ (j + 1) =
      (u : ℝ) ^ (r.val + 1 + j) / (∑ i : Fin L, (u : ℝ) ^ i.val)
    rw [show r.val + 1 + j = r.val + (j + 1) by omega, pow_add (u : ℝ) r.val (j + 1)]
    ring

/-- Pointwise incoming mass of the off-diagonal deletion rates.
Only counts `k+1` and `k+2` can contribute at destination `(r,s,k)`. -/
theorem incoming_mass (u τ : ℝ≥0) {L : ℕ} (r s : Fin L) (k : ℕ) :
    (∑' x : State L, jointMass u τ x * q x (r, s, k)) =
      jointMass u τ (r, s, k) *
        (((L : ℝ) - 1 / 2) * (τ : ℝ) ^ 2 + ((L : ℝ) - 1) * (τ : ℝ) +
          (τ : ℝ) * endpointTail u r + (τ : ℝ) * endpointTail u s) := by
  let counts : Finset ℕ := {k + 1, k + 2}
  have h₁ : k + 1 ∈ counts := by simp [counts]
  have h₂ : k + 2 ∈ counts := by simp [counts]
  have hfinite : (∑' x : State L, jointMass u τ x * q x (r, s, k)) =
      ∑ x ∈ statesAtCounts L counts, jointMass u τ x * q x (r, s, k) := by
    apply tsum_eq_sum
    intro x hx
    have h₁' : x.2.2 ≠ k + 1 := fun h => hx (mem_statesAtCounts.mpr (h.symm ▸ h₁))
    have h₂' : x.2.2 ≠ k + 2 := fun h => hx (mem_statesAtCounts.mpr (h.symm ▸ h₂))
    rw [q_zero_of_counts h₁' h₂', mul_zero]
  have hcount (j : ℕ) (hj : j ∈ counts) (c : ℕ → ℝ) :
      (∑ n ∈ counts, (poissonMeasure τ).real {n} * (if n = j then c n else 0)) =
        (poissonMeasure τ).real {j} * c j := by
    simp [mul_ite, hj]
  rw [hfinite, sum_statesAtCounts]
  simp only [jointMass, q, mul_add, Finset.sum_add_distrib,
    sum_separated, sum_endpoint_same, sum_endpoint_longer, hcount _ h₁, hcount _ h₂]
  have htwo : (poissonMeasure τ).real {k + 2} * deleteTwo L (k + 2) =
      ((L : ℝ) - 1 / 2) * ((poissonMeasure τ).real {k} * (τ : ℝ) ^ 2) := by
    unfold deleteTwo
    rw [← poisson_succ_succ τ k]
    ring
  have hone : (poissonMeasure τ).real {k + 1} * deleteOne L (k + 1) =
      ((L : ℝ) - 1) * ((poissonMeasure τ).real {k} * (τ : ℝ)) := by
    unfold deleteOne
    rw [← poisson_succ τ k]
    ring
  rw [htwo, hone, poisson_succ τ k]
  ring

/-- The rate leaving a source, including one unit of count rate for each shorter endpoint. -/
def outgoingRate {L : ℕ} (x : State L) : ℝ :=
  deleteTwo L x.2.2 + deleteOne L x.2.2 + (x.1.val : ℝ) * x.2.2 +
    (x.2.1.val : ℝ) * x.2.2

/-- All outgoing destinations lie below the source count. This carrier also includes the diagonal
for the full generator and one-jump rows. -/
def rowStates {L : ℕ} (x : State L) : Finset (State L) :=
  statesAtCounts L (Finset.range (x.2.2 + 1))

private theorem mem_rowStates_self {L : ℕ} (x : State L) : x ∈ rowStates x := by
  simp [rowStates]

private theorem q_outside_row {L : ℕ} {x y : State L} (hy : y ∉ rowStates x) :
    q x y = 0 := by
  have hy' : ¬ y.2.2 < x.2.2 + 1 := by simpa [rowStates] using hy
  exact q_zero_of_counts (by omega) (by omega)

private theorem sum_count_out (k d : ℕ) (a : ℝ) :
    (∑ n ∈ Finset.range (k + 1), if k = n + d then a else 0) = if d ≤ k then a else 0 := by
  by_cases hd : d ≤ k
  · have hm : k - d ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have he (n : ℕ) : (k = n + d) ↔ n = k - d := by omega
    simp [he, hm, hd]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro n _
    exact ite_eq_right (by omega)

private theorem sum_shorter {L : ℕ} (r : Fin L) :
    (∑ t : Fin L, shorter r t) = (r.val : ℝ) := by
  simp only [shorter, ← Finset.sum_filter, Finset.filter_gt_eq_Iio, Finset.sum_const,
    nsmul_eq_mul, mul_one, Fin.card_Iio]

private theorem outgoing_finset {L : ℕ} (x : State L) :
    (∑ y ∈ rowStates x, q x y) = outgoingRate x := by
  rcases x with ⟨r, s, k⟩
  have sep (A B : Fin L → ℝ) (C : ℕ → ℝ) :
      (∑ i : Fin L, ∑ j : Fin L, ∑ n ∈ Finset.range (k + 1), A i * B j * C n) =
        (∑ i : Fin L, A i) * (∑ j : Fin L, B j) * (∑ n ∈ Finset.range (k + 1), C n) := by
    simpa only [one_mul] using
      sum_separated (Finset.range (k + 1)) (fun _ => 1) (fun _ => 1) A B (fun _ => 1) C
  have hsame (i : Fin L) : (∑ j : Fin L, same i j) = 1 := by simp [same]
  simp only [rowStates, sum_statesAtCounts, q, Finset.sum_add_distrib, outgoingRate]
  rw [sep (same r) (same s) (fun n => if k = n + 2 then deleteTwo L k else 0),
    sep (same r) (same s) (fun n => if k = n + 1 then deleteOne L k else 0),
    sep (shorter r) (same s) (fun n => if k = n + 1 then (k : ℝ) else 0),
    sep (same r) (shorter s) (fun n => if k = n + 1 then (k : ℝ) else 0)]
  simp only [hsame, sum_shorter, sum_count_out, one_mul, mul_one]
  have htwo : (if 2 ≤ k then deleteTwo L k else 0) = deleteTwo L k := by
    by_cases h : 2 ≤ k
    · exact ite_eq_left h
    · have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl <;> simp [deleteTwo]
  have hone : (if 1 ≤ k then deleteOne L k else 0) = deleteOne L k := by
    by_cases h : 1 ≤ k
    · exact ite_eq_left h
    · have hk : k = 0 := by omega
      simp [hk, deleteOne]
  have htrim : (if 1 ≤ k then (k : ℝ) else 0) = (k : ℝ) := by
    by_cases h : 1 ≤ k
    · exact ite_eq_left h
    · have hk : k = 0 := by omega
      simp [hk]
  rw [htwo, hone, htrim]

/-- The total outgoing mass on the full countable state space is the source rate. -/
theorem outgoing_mass {L : ℕ} (x : State L) :
    (∑' y : State L, q x y) = outgoingRate x := by
  rw [tsum_eq_sum (s := rowStates x) (fun _ hy => q_outside_row hy), outgoing_finset]

private theorem outgoingRate_nonneg {L : ℕ} (x : State L) : 0 ≤ outgoingRate x := by
  rw [← outgoing_finset]
  exact Finset.sum_nonneg fun y _ => q_nonneg x y

/-- The generator has diagonal entry `-outgoingRate x` at source `x`. -/
def Q {L : ℕ} (x y : State L) : ℝ :=
  q x y - if y = x then outgoingRate x else 0

/-- The clipped one-jump row with a holding probability at its source. -/
def clippedRow (N : ℝ) {L : ℕ} (x y : State L) : ℝ :=
  (if y = x then 1 - outgoingRate x / max N (outgoingRate x) else 0) +
    q x y / max N (outgoingRate x)

/-- The signed Euler row associated to the full generator. -/
def signedRow (N : ℝ) {L : ℕ} (x y : State L) : ℝ :=
  (if y = x then 1 else 0) + Q x y / N

/-- A clipped row is a probability mass function on the actual destination space. -/
theorem clippedRow_probability (N : ℝ) (hN : 0 < N) {L : ℕ} (x : State L) :
    (∀ y, 0 ≤ clippedRow N x y) ∧ (∑' y, clippedRow N x y) = 1 := by
  have hM : 0 < max N (outgoingRate x) := hN.trans_le (le_max_left _ _)
  constructor
  · intro y
    unfold clippedRow
    apply add_nonneg _ (div_nonneg (q_nonneg x y) hM.le)
    split
    · exact sub_nonneg.mpr ((div_le_one hM).mpr (le_max_right _ _))
    · exact le_rfl
  have hfinite : (∑' y, clippedRow N x y) = ∑ y ∈ rowStates x, clippedRow N x y := by
    apply tsum_eq_sum
    intro y hy
    have hyx : y ≠ x := fun h => hy (h.symm ▸ mem_rowStates_self x)
    simp [clippedRow, hyx, q_outside_row hy]
  rw [hfinite]
  simp only [clippedRow, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_rowStates_self,
    ite_true, ← Finset.sum_div, outgoing_finset]
  ring

/-- The exact clipping loss at each source and the quadratic bound used in garbling. -/
theorem clipping_row_l1 (N : ℝ) (hN : 0 < N) {L : ℕ} (x : State L) :
    (∑' y, |clippedRow N x y - signedRow N x y|) =
        2 * max (outgoingRate x / N - 1) 0 ∧
      (∑' y, |clippedRow N x y - signedRow N x y|) ≤
        2 * (outgoingRate x / N) ^ 2 := by
  let a := outgoingRate x
  let M := max N a
  let d := 1 / N - 1 / M
  have ha : 0 ≤ a := outgoingRate_nonneg x
  have hNM : N ≤ M := le_max_left N a
  have hd : 0 ≤ d := sub_nonneg.mpr (one_div_le_one_div_of_le hN hNM)
  have hpoint (y : State L) :
      |clippedRow N x y - signedRow N x y| = ((if y = x then a else 0) + q x y) * d := by
    by_cases h : y = x
    · subst y
      have hw : (1 - a / M) - (1 + (-a) / N) = a * d := by
        dsimp only [d]
        simp only [div_eq_mul_inv, one_mul]
        ring
      simp only [clippedRow, signedRow, Q, q_diagonal, zero_div, add_zero, zero_sub]
      change |(1 - a / M) - (1 + (-a) / N)| = a * d
      rw [hw, abs_of_nonneg (mul_nonneg ha hd)]
    · have hw : q x y / M - q x y / N = -(q x y * d) := by
        dsimp only [d]
        simp only [div_eq_mul_inv, one_mul]
        ring
      simp only [clippedRow, signedRow, Q, ite_eq_right h, zero_add, sub_zero]
      change |q x y / M - q x y / N| = q x y * d
      rw [hw, abs_neg, abs_of_nonneg (mul_nonneg (q_nonneg x y) hd)]
  have hsum : (∑' y, |clippedRow N x y - signedRow N x y|) = (a + a) * d := by
    have hfinite : (∑' y, |clippedRow N x y - signedRow N x y|) =
        ∑ y ∈ rowStates x, |clippedRow N x y - signedRow N x y| := by
      apply tsum_eq_sum
      intro y hy
      have hyx : y ≠ x := fun h => hy (h.symm ▸ mem_rowStates_self x)
      simp [hpoint, hyx, q_outside_row hy]
    rw [hfinite]
    simp only [hpoint, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      mem_rowStates_self, ite_true, outgoing_finset]
    rfl
  have hclip : (a + a) * d = 2 * max (a / N - 1) 0 := by
    by_cases h : a ≤ N
    · have hratio : a / N ≤ 1 := (div_le_iff₀ hN).mpr (by simpa using h)
      simp [d, M, max_eq_left h, max_eq_right (sub_nonpos.mpr hratio)]
    · have hNa : N ≤ a := le_of_lt (lt_of_not_ge h)
      have ha' : 0 < a := hN.trans_le hNa
      have hratio : 1 ≤ a / N := (le_div_iff₀ hN).mpr (by simpa using hNa)
      rw [max_eq_left (sub_nonneg.mpr hratio)]
      dsimp only [d, M]
      rw [max_eq_right hNa]
      field_simp [ne_of_gt hN, ne_of_gt ha'] <;> ring
  refine ⟨hsum.trans hclip, ?_⟩
  rw [hsum, hclip]
  have hbound : max (a / N - 1) 0 ≤ (a / N) ^ 2 := by
    apply max_le
    · nlinarith [sq_nonneg (a / N - 1 / 2)]
    · exact sq_nonneg _
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
