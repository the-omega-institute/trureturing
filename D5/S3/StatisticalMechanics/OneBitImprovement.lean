/- GID: D5/S3/StatisticalMechanics/OneBitImprovement
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/OneBitImprovement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single segment rules out a uniform work improvement for every singleton memory engine. -/

import D5.S3.StatisticalMechanics.FiniteStateWorkPathBound
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The stage fold, backwards energy recursion and the singleton obstruction.

The finite-time cascade is from Neri Merhav, arXiv:2611.33984v1, §7.3.
The two folds and the entropy functional follow the Lean4Human statement
L4H-20261210-221138-8E02 at 5c63c2aca7c2. The one-segment argument is
the converse in trureturing-research issue 495. -/

namespace D5.S3.StatisticalMechanics.OneBitImprovement

open scoped BigOperators

noncomputable section

variable {State Stage : Type*} [Fintype State]

/-- The target stage update with the active-state projection absorbed into energy. -/
def refreshStageStep
    (kernel : Stage → State → State → ℝ)
    (energy : Stage → State → ℝ)
    (acc : (State → ℝ) × ℝ) (r : Stage) : (State → ℝ) × ℝ :=
  (fun y => ∑ x : State, acc.1 x * kernel r x y,
   acc.2 + ∑ x : State, ∑ y : State,
     acc.1 x * kernel r x y * (energy r y - energy r x))

/-- Expected accumulated work plus the expected continuation value. -/
def refreshValue (V : State → ℝ) (acc : (State → ℝ) × ℝ) : ℝ :=
  acc.2 + ∑ x : State, acc.1 x * V x

/-- Interchange the outgoing-state sum with the incoming-state sum,
keeping the accumulated work unchanged. -/
private theorem refreshStageStep_value
    (kernel : Stage → State → State → ℝ)
    (energy : Stage → State → ℝ)
    (acc : (State → ℝ) × ℝ) (r : Stage)
    (V : State → ℝ) :
    refreshValue V (refreshStageStep kernel energy acc r) =
      acc.2 + ∑ x : State, acc.1 x *
        (∑ y : State, kernel r x y *
          (energy r y - energy r x + V y)) := by
  unfold refreshValue refreshStageStep
  dsimp only
  have hinterchange :
      (∑ y : State, (∑ x : State, acc.1 x * kernel r x y) * V y) =
        ∑ x : State, ∑ y : State, acc.1 x * kernel r x y * V y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hinterchange, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation

/-- A continuation value on the current state just before stage r. -/
def beforeStage (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (r : Stage) (V : State → ℝ) (x : State) : ℝ :=
  ∑ y, P r x y * (E r y - E r x + V y)

/-- The accumulator used by the source proposition is dual to a backwards
recursion, for any terminal payoff, without assumptions on the incoming law. -/
theorem value_fold (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (rs : List Stage) (acc : (State → ℝ) × ℝ) (V : State → ℝ) :
    refreshValue V (rs.foldl (refreshStageStep P E) acc) =
      refreshValue (rs.foldr (beforeStage P E) V) acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, List.foldr_cons, ih]
    exact refreshStageStep_value P E acc r _

private theorem backward_exp_bound (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y)
    (hs : ∀ r x, ∑ y, P r x y = 1)
    (hb : ∀ r x y, P r x y * Real.exp (-E r x) = P r y x * Real.exp (-E r y))
    (r : Stage) (V : State → ℝ) :
    ∑ x, Real.exp (beforeStage P E r V x) ≤ ∑ y, Real.exp (V y) := by
  have hrev (x y : State) : P r x y * Real.exp (E r y - E r x + V y) =
      P r y x * Real.exp (V y) := by
    rw [Real.exp_add, ← mul_assoc, show E r y - E r x = -E r x + E r y by ring,
      Real.exp_add, ← mul_assoc, hb, mul_assoc (P r y x), ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  calc
    _ ≤ ∑ x, ∑ y, P r y x * Real.exp (V y) := by
      apply Finset.sum_le_sum
      intro x _
      have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := P r x)
        (p := fun y => E r y - E r x + V y) (fun y _ => hp r x y)
        (hs r x) (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul, beforeStage, hrev] using hj
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hs, one_mul]

private theorem list_exp_bound (P : Stage → State → State → ℝ) (E : Stage → State → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y)
    (hs : ∀ r x, ∑ y, P r x y = 1)
    (hb : ∀ r x y, P r x y * Real.exp (-E r x) = P r y x * Real.exp (-E r y))
    (rs : List Stage) :
    ∑ x, Real.exp (rs.foldr (beforeStage P E) (fun _ => 0) x) ≤
      (Fintype.card State : ℝ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldr_cons]
    exact le_trans (backward_exp_bound P E hp hs hb r _) ih

variable {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [Unique R]

def workOnce (P : Stage → B × R → B × R → ℝ) (E : Stage → B × R → ℝ)
    (rs : List Stage) (u : R → ℝ) (b : B) : ℝ :=
  (rs.foldl (refreshStageStep P E)
    ((fun z => if z.1 = b then u z.2 else 0), (0 : ℝ))).2

private theorem workOnce_eq (P : Stage → B × R → B × R → ℝ)
    (E : Stage → B × R → ℝ) (rs : List Stage) (u : R → ℝ) (hu : ∑ r, u r = 1)
    (b : B) :
    workOnce P E rs u b =
      rs.foldr (beforeStage P E) (fun _ => 0) (b, default) := by
  have hu' : u default = 1 := by simpa only [Fintype.sum_unique] using hu
  have h := value_fold P E rs ((fun z => if z.1 = b then u z.2 else 0), (0 : ℝ))
    (fun _ => 0)
  simpa [workOnce, refreshValue, Fintype.sum_prod_type, Fintype.sum_unique,
    hu', ite_mul] using h

/-- Even one segment excludes a strict improvement on every input when
the memory type is a singleton. The proof is about the forward stage fold. -/
private theorem singleton_obstruction [Nonempty B]
    (P : Stage → B × R → B × R → ℝ) (E : Stage → B × R → ℝ)
    (hp : ∀ r x y, 0 ≤ P r x y)
    (hs : ∀ r x, ∑ y, P r x y = 1)
    (hb : ∀ r x y, P r x y * Real.exp (-E r x) = P r y x * Real.exp (-E r y))
    (rs : List Stage) (u : R → ℝ) (hu : ∑ r, u r = 1)
    (π : B → ℝ) (hπ : ∀ b, 0 < π b) (hπs : ∑ b, π b = 1) :
    ∃ b, workOnce P E rs u b ≤ Real.log (Fintype.card B : ℝ) + Real.log (π b) := by
  have h := list_exp_bound P E hp hs hb rs
  have hn : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ b, Real.exp (workOnce P E rs u b) ≤ (Fintype.card B : ℝ) := by
    simpa [workOnce_eq P E rs u hu, Fintype.sum_prod_type, Fintype.sum_unique,
      Fintype.card_prod] using h
  by_contra! hbad
  have hlt (b : B) : (Fintype.card B : ℝ) * π b < Real.exp (workOnce P E rs u b) := by
    simpa only [Real.exp_add, Real.exp_log hn, Real.exp_log (hπ b)] using
      Real.exp_lt_exp.mpr (hbad b)
  have hz := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun b _ => hlt b)
  rw [← Finset.mul_sum, hπs, mul_one] at hz
  exact (not_lt_of_ge hsum) hz

end

end D5.S3.StatisticalMechanics.OneBitImprovement

/-! A one-segment converse for arbitrary finite-time singleton-memory cascades. -/

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitImprovement

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
  {L : ℕ} (s : Fin L → ℕ)

abbrev Joint := (r : Fin L) → Fin (s r)

/-- This is precisely the inactive-coordinate test of the proposed engine. -/
def liftedKernel (g : ∀ r, Generator (B × Fin (s r))) (t : Fin L → ℝ)
    (r : Fin L) (z z' : B × Joint s) : ℝ :=
  if ∀ j, j ≠ r → z.2 j = z'.2 j then
    NormedSpace.exp (t r • (g r).rates) (z.1, z.2 r) (z'.1, z'.2 r)
  else 0

def liftedEnergy (g : ∀ r, Generator (B × Fin (s r))) (r : Fin L)
    (z : B × Joint s) : ℝ :=
  (g r).energy (z.1, z.2 r)

/-- The lower bound uses all stages, in their given order, with the actual
exponential kernels at arbitrary nonnegative interaction times. -/
private theorem singleton_at_one_segment (h : ∏ r, s r = 1)
    (g : ∀ r, Generator (B × Fin (s r))) (t : Fin L → ℝ) (ht : ∀ r, 0 ≤ t r)
    (u : Joint s → ℝ) (hu : ∑ v, u v = 1)
    (π : B → ℝ) (hπ : ∀ b, 0 < π b) (hπs : ∑ b, π b = 1) :
    ∃ b, workOnce (liftedKernel s g t) (liftedEnergy s g)
      (List.ofFn (fun r : Fin L => r)) u b ≤
        Real.log (Fintype.card B : ℝ) + Real.log (π b) := by
  have hcard : Fintype.card (Joint s) = 1 := by
    simpa only [Joint, Fintype.card_pi, Fintype.card_fin] using h
  obtain ⟨uinst⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  letI : Unique (Joint s) := uinst
  have hs (r : Fin L) : s r = 1 := by
    have hpos : ∀ j ∈ Finset.univ, 1 ≤ s j := by
      intro j _
      exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (uinst.default j).isLt)
    exact (Finset.prod_eq_one_iff_of_one_le hpos).mp h r (Finset.mem_univ _)
  letI (r : Fin L) : Unique (Fin (s r)) := by rw [hs r]; infer_instance
  let e (r : Fin L) : (B × Joint s) ≃ B × Fin (s r) :=
    Equiv.prodCongr (Equiv.refl B)
      { toFun := fun v => v r
        invFun := fun _ => default
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  let C (r : Fin L) := (g r).ratchet (t r) (ht r)
  have he (r : Fin L) (x y : B × Joint s) :
      liftedKernel s g t r x y = (C r).kernel (e r x) (e r y) := by
    unfold liftedKernel
    rw [if_pos (show ∀ j, j ≠ r → x.2 j = y.2 j from fun _ _ => Subsingleton.elim _ _)]
    rfl
  refine singleton_obstruction _ _ ?_ ?_ ?_ _ u hu π hπ hπs
  · intro r x y
    rw [he]
    exact (Matrix.mem_rowStochastic_iff_sum.mp (C r).stochastic).1 _ _
  · intro r x
    simp only [he]
    exact ((e r).sum_comp ((C r).kernel (e r x))).trans
      ((Matrix.mem_rowStochastic_iff_sum.mp (C r).stochastic).2 _)
  · intro r x y
    rw [he, he]
    exact (C r).balance (e r x) (e r y)

end D5.S3.StatisticalMechanics.OneBitImprovement

end

/-! One-segment obstruction phrased directly with both engine folds. -/

noncomputable section

namespace D5.S3.StatisticalMechanics.OneBitImprovement

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix.Norms.Operator

variable {B : Type*} [Fintype B] [DecidableEq B] {L : ℕ}

private theorem memory_product_eq_one (s : Fin L → ℕ)
    (hs : ∀ r, 0 < s r) (hprod : (∏ r, s r) ≤ 1) :
    (∏ r, s r) = 1 := by
  have hpos : 0 < ∏ r, s r :=
    Finset.prod_pos fun r _ => hs r
  exact Nat.le_antisymm hprod (Nat.succ_le_of_lt hpos)

def actualMeanWork (s : Fin L → ℕ)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (initial : Joint s → ℝ)
    (J : ℕ) (input : Fin J → B) : ℝ :=
  let Memory := (r : Fin L) → Fin (s r)
  let LocalState (r : Fin L) := B × Fin (s r)
  let State := B × Memory
  let localKernel (r : Fin L) : Matrix (LocalState r) (LocalState r) ℝ :=
    NormedSpace.exp (time r • (g r).rates)
  let activeState (r : Fin L) (z : State) : LocalState r := (z.1, z.2 r)
  let kernel (r : Fin L) (z z' : State) : ℝ :=
    if ∀ j : Fin L, j ≠ r → z.2 j = z'.2 j then
      localKernel r (activeState r z) (activeState r z')
    else 0
  let stageStep (acc : (State → ℝ) × ℝ) (r : Fin L) : (State → ℝ) × ℝ :=
    (fun z' => ∑ z : State, acc.1 z * kernel r z z',
     acc.2 + ∑ z : State, ∑ z' : State, acc.1 z * kernel r z z' *
       ((g r).energy (activeState r z') - (g r).energy (activeState r z)))
  let segmentStep (acc : (Memory → ℝ) × ℝ) (b : B) : (Memory → ℝ) × ℝ :=
    let loaded : State → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
    let result := (List.ofFn (fun r : Fin L => r)).foldl stageStep (loaded, acc.2)
    (fun u => ∑ b' : B, result.1 (b', u), result.2)
  ((List.ofFn input).foldl segmentStep (initial, (0 : ℝ))).2

private theorem actualMeanWork_one (s : Fin L → ℕ)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (initial : Joint s → ℝ) (b : B) :
    actualMeanWork s g time initial 1 (fun _ => b) =
      workOnce (liftedKernel s g time) (liftedEnergy s g)
        (List.ofFn (fun r : Fin L => r)) initial b := by
  simp only [actualMeanWork, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  <;> rfl

private theorem singleton_actual_folds [Nonempty B] (s : Fin L → ℕ)
    (hs : ∀ r, 0 < s r) (hprod : (∏ r, s r) ≤ 1)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (ht : ∀ r, 0 ≤ time r)
    (initial : Joint s → ℝ) (hi : ∑ u, initial u = 1)
    (π : B → ℝ) (hπ : ∀ b, 0 < π b) (hπs : ∑ b, π b = 1) :
    ∃ b : B, actualMeanWork s g time initial 1 (fun _ => b) ≤
      Real.log (Fintype.card B : ℝ) + Real.log (π b) := by
  simp only [actualMeanWork_one]
  exact singleton_at_one_segment s (memory_product_eq_one s hs hprod)
    g time ht initial hi π hπ hπs

def oneSegmentSum (q : ℕ) (H : B → ℝ) : ℝ :=
  ∑ b : B, Real.exp (-(q : ℝ) * H b)

def oneSegmentLaw (q : ℕ) (H : B → ℝ) (b : B) : ℝ :=
  Real.exp (-(q : ℝ) * H b) / oneSegmentSum q H

private theorem oneSegmentSum_pos [Nonempty B] (q : ℕ) (H : B → ℝ) :
    0 < oneSegmentSum q H := by
  exact Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty

theorem oneSegmentLaw_pos [Nonempty B] (q : ℕ) (H : B → ℝ) (b : B) :
    0 < oneSegmentLaw q H b := by
  exact div_pos (Real.exp_pos _) (oneSegmentSum_pos q H)

theorem oneSegmentLaw_sum [Nonempty B] (q : ℕ) (H : B → ℝ) :
    ∑ b, oneSegmentLaw q H b = 1 := by
  unfold oneSegmentLaw
  rw [← Finset.sum_div]
  exact div_self (oneSegmentSum_pos q H).ne'

theorem oneSegment_log_identity [Nonempty B] (d p q : ℕ)
    (hcard : Fintype.card B = d ^ (q * p)) (H : B → ℝ) (b : B) :
    Real.log (Fintype.card B : ℝ) + Real.log (oneSegmentLaw q H b) =
      ((q * p : ℕ) : ℝ) * Real.log (d : ℝ) -
        Real.log (oneSegmentSum q H) - (q : ℝ) * H b := by
  unfold oneSegmentLaw
  rw [Real.log_div (Real.exp_pos _).ne' (oneSegmentSum_pos q H).ne',
    Real.log_exp, hcard, Nat.cast_pow, Real.log_pow]
  ring

theorem singleton_one_segment_regret [Nonempty B] (d p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hcard : Fintype.card B = d ^ (q * p))
    (H : B → ℝ) (s : Fin L → ℕ)
    (hs : ∀ r, 0 < s r) (hprod : (∏ r, s r) ≤ 1)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (ht : ∀ r, 0 ≤ time r)
    (initial : Joint s → ℝ) (hi : ∑ u, initial u = 1) :
    ∃ b : B,
      Real.log (oneSegmentSum q H) / ((q * p : ℕ) : ℝ) ≤
        Real.log (d : ℝ) - H b / (p : ℝ) -
          actualMeanWork s g time initial 1 (fun _ => b) /
            (((q * p : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) := by
  obtain ⟨b, hb⟩ := singleton_actual_folds s hs hprod g time ht initial hi
    (oneSegmentLaw q H) (oneSegmentLaw_pos q H) (oneSegmentLaw_sum q H)
  rw [oneSegment_log_identity d p q hcard H b] at hb
  refine ⟨b, ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hm : (0 : ℝ) < ((q * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_pos hq' hp'
  rw [Nat.cast_one, mul_one]
  have he :
      Real.log (d : ℝ) - H b / (p : ℝ) -
          actualMeanWork s g time initial 1 (fun _ => b) / ((q * p : ℕ) : ℝ) =
        (((q * p : ℕ) : ℝ) * Real.log (d : ℝ) - (q : ℝ) * H b -
          actualMeanWork s g time initial 1 (fun _ => b)) / ((q * p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [hp'.ne', hq'.ne']
    <;> ring
  rw [he]
  apply (div_le_div_iff_of_pos_right hm).mpr
  linarith only [hb]

theorem singleton_no_uniform_margin [Nonempty B] (d p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hcard : Fintype.card B = d ^ (q * p))
    (entropy : (J : ℕ) → (Fin J → B) → ℝ)
    (s : Fin L → ℕ) (hs : ∀ r, 0 < s r) (hprod : (∏ r, s r) ≤ 1)
    (g : ∀ r, Generator (B × Fin (s r)))
    (time : Fin L → ℝ) (ht : ∀ r, 0 ≤ time r)
    (initial : Joint s → ℝ) (hi : ∑ u, initial u = 1) :
    ¬ ∃ margin : ℝ, 0 < margin ∧
      ∀ J : ℕ, 0 < J → ∀ input : Fin J → B,
        Real.log (d : ℝ) - entropy J input / (p : ℝ) -
          actualMeanWork s g time initial J input /
            (((q * p : ℕ) : ℝ) * (J : ℝ)) ≤
          Real.log (∑ b : B, Real.exp (-(q : ℝ) * entropy 1 (fun _ => b))) /
            ((q * p : ℕ) : ℝ) - margin := by
  rintro ⟨margin, hmargin, hbound⟩
  obtain ⟨b, hb⟩ := singleton_one_segment_regret d p q hp hq hcard
    (fun b => entropy 1 (fun _ => b)) s hs hprod g time ht initial hi
  have hbad := hbound 1 Nat.zero_lt_one (fun _ => b)
  unfold oneSegmentSum at hb
  exact (not_le_of_gt (sub_lt_self _ hmargin)) (hb.trans hbad)

end D5.S3.StatisticalMechanics.OneBitImprovement

end

/-! The original quantifiers, energies, two folds and target margin with
the product of the memory sizes constrained to at most one.
Adapted from Lean4Human L4H-20261210-221138-8E02 at 5c63c2aca7c2. -/

noncomputable section
namespace D5.S3.StatisticalMechanics.OneBitImprovement

open D5.S3.StatisticalMechanics.FiniteStateWorkCapacityRefutation
open scoped BigOperators Matrix.Norms.Operator

def singletonImprovement (alphabetSize p q : ℕ) : Prop := by
  classical
  exact
      let m := q * p
      let Letter := Fin alphabetSize
      let Block := Fin m → Letter
      let PBlock := Fin p → Letter
      let readPBlock (b : Block) (i : Fin q) : PBlock := fun j =>
        b ⟨i.val * p + j.val, by
          calc
            i.val * p + j.val < i.val * p + p := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * p := (Nat.succ_mul i.val p).symm
            _ ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)⟩
      let entropy (J : ℕ) (input : Fin J → Block) : ℝ :=
        -(∑ a : PBlock,
          let mass : ℝ := (∑ i : Fin J, ∑ j : Fin q,
            if readPBlock (input i) j = a then (1 : ℝ) else 0) / ((J : ℝ) * (q : ℝ))
          mass * Real.log mass)
      let shtarkovSum : ℝ :=
        ∑ b : Block, Real.exp (-(q : ℝ) * entropy 1 (fun _ => b))
      ∃ (L : ℕ) (memorySize : Fin L → ℕ),
        0 < L ∧ (∀ r, 0 < memorySize r) ∧
        (∏ r : Fin L, memorySize r) ≤ 1 ∧
        let Memory := (r : Fin L) → Fin (memorySize r)
        let LocalState (r : Fin L) := Block × Fin (memorySize r)
        let State := Block × Memory
        ∃ (energy : (r : Fin L) → LocalState r → ℝ)
          (rates : (r : Fin L) → Matrix (LocalState r) (LocalState r) ℝ)
          (time : Fin L → ℝ) (initial : Memory → ℝ),
          (∀ (r : Fin L) (z z' : LocalState r), z ≠ z' → 0 ≤ rates r z z') ∧
          (∀ (r : Fin L) (z : LocalState r), (∑ z' : LocalState r, rates r z z') = 0) ∧
          (∀ (r : Fin L) (z z' : LocalState r), rates r z z' * Real.exp (-energy r z) =
            rates r z' z * Real.exp (-energy r z')) ∧
          (∀ r, 0 ≤ time r) ∧ (∀ u, 0 ≤ initial u) ∧ (∑ u : Memory, initial u) = 1 ∧
          let localKernel (r : Fin L) : Matrix (LocalState r) (LocalState r) ℝ :=
            NormedSpace.exp (time r • rates r)
          let activeState (r : Fin L) (z : State) : LocalState r := (z.1, z.2 r)
          let kernel (r : Fin L) (z z' : State) : ℝ :=
            if ∀ t : Fin L, t ≠ r → z.2 t = z'.2 t then
              localKernel r (activeState r z) (activeState r z')
            else 0
          let stageStep (acc : (State → ℝ) × ℝ) (r : Fin L) : (State → ℝ) × ℝ :=
            (fun z' => ∑ z : State, acc.1 z * kernel r z z',
             acc.2 + ∑ z : State, ∑ z' : State, acc.1 z * kernel r z z' *
               (energy r (activeState r z') - energy r (activeState r z)))
          let segmentStep (acc : (Memory → ℝ) × ℝ) (b : Block) : (Memory → ℝ) × ℝ :=
            let loaded : State → ℝ := fun z => if z.1 = b then acc.1 z.2 else 0
            let result := (List.ofFn (fun r : Fin L => r)).foldl stageStep (loaded, acc.2)
            (fun u => ∑ b' : Block, result.1 (b', u), result.2)
          let meanWork (J : ℕ) (input : Fin J → Block) : ℝ :=
            ((List.ofFn input).foldl segmentStep (initial, (0 : ℝ))).2
          ∃ margin : ℝ, 0 < margin ∧
            ∀ (J : ℕ), 0 < J → ∀ input : Fin J → Block,
              Real.log (alphabetSize : ℝ) - entropy J input / (p : ℝ) -
                meanWork J input / ((m : ℝ) * (J : ℝ)) ≤
              Real.log shtarkovSum / (m : ℝ) - margin

/-- For every alphabet of size at least two and all positive segment parameters,
a singleton memory cannot guarantee a uniform positive margin. -/
theorem no_singleton (d p q : ℕ) (hd : 2 ≤ d) (hp : 0 < p) (hq : 0 < q) :
    ¬ singletonImprovement d p q := by
  classical
  have hd0 : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  letI : NeZero d := ⟨hd0.ne'⟩
  unfold singletonImprovement
  intro h
  dsimp only at h
  obtain ⟨L, s, _, hs, hprod, hex⟩ := h
  let Block := Fin (q * p) → Fin d
  obtain ⟨energy, rates, time, initial, hp', hrs, hbal, ht, _, hi, hgoal⟩ := hex
  let g (r : Fin L) : Generator (Block × Fin (s r)) :=
    { rates := rates r
      energy := energy r
      offDiagonal_nonneg := hp' r
      rowSum_zero := hrs r
      balance := hbal r }
  have hc : Fintype.card Block = d ^ (q * p) := by
    simp [Block, Fintype.card_fun]
  let readPBlock : Block → Fin q → Fin p → Fin d := fun b i j =>
    b ⟨i.val * p + j.val, by
      calc
        i.val * p + j.val < i.val * p + p := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * p := (Nat.succ_mul i.val p).symm
        _ ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)⟩
  let entropy (J : ℕ) (input : Fin J → Block) : ℝ :=
    -(∑ a : Fin p → Fin d,
      let mass : ℝ := (∑ i : Fin J, ∑ j : Fin q,
        if readPBlock (input i) j = a then (1 : ℝ) else 0) / ((J : ℝ) * (q : ℝ))
      mass * Real.log mass)
  exact singleton_no_uniform_margin d p q hp hq hc entropy s hs hprod g time ht initial hi hgoal

end D5.S3.StatisticalMechanics.OneBitImprovement

end
