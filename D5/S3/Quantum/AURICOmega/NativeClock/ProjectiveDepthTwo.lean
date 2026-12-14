/- GID: D5/S3/Quantum/AURICOmega/NativeClock/ProjectiveDepthTwo
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The depth-two projective endpoint decision for independent and repeated prime clocks. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
import D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Omega original.

The depth-two law of a side allocates half the mass to the four axis classes.
The identity and the axis-I reset readouts distinguish the corresponding
part of the endpoint law. The optimum is continuous in the finite route law.
-/

open Filter Finset Set Topology
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (axisI axisJ axisK twoSided)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo

section Rotors

private instance : DecidableEq ℍ[ℚ] := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun ⟨hr,hi,hj,hk⟩ => Quaternion.ext a b hr hi hj hk, fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

def productCount (j : Fin 4 ⊕ Fin 8) : ℕ :=
  ∑ p : Fin 8 × Fin 8,
    if sameProjectiveClass (trigram p.2 * trigram p.1) (projectiveHurwitz j) then 1 else 0

/-- The two-step side law gives half its mass to the axis classes and half to the trigrams. -/
theorem productCount_eq : ∀ j : Fin 4 ⊕ Fin 8,
    productCount j = match j with | .inl _ => 8 | .inr _ => 4 := by
  decide +kernel

/-- Conjugating the axis I distinguishes axis classes from trigram classes. -/
theorem axis_test : ∀ j : Fin 4 ⊕ Fin 8,
    sameProjectiveClass (twoSided (projectiveHurwitz j) (projectiveHurwitz j) axisI) axisI =
      match j with | .inl _ => true | .inr _ => false := by
  decide +kernel

end Rotors

section Readouts

/-- The same hidden route is read on the identity preparation and on the reset axis-I preparation. -/
def resetReadouts (left right : Side) : ℍ[ℚ] × ℍ[ℚ] :=
  (twoSided (projectiveHurwitz left) (projectiveHurwitz right) 1,
    twoSided (projectiveHurwitz left) (projectiveHurwitz right) axisI)

/-- The decision uses only the two measured projective quaternion lines. -/
def detectAxisSide (reading : ℍ[ℚ] × ℍ[ℚ]) : Bool :=
  sameProjectiveClass (star reading.1 * reading.2) axisI ||
    sameProjectiveClass (reading.2 * star reading.1) axisI

private theorem representative_norm : ∀ j : Side, Quaternion.normSq (projectiveHurwitz j) = 1 := by
  decide +kernel

/-- Either side's axis class can be recognized from the two physical endpoint readings. -/
theorem detectAxisSide_resetReadouts (left right : Side) :
    detectAxisSide (resetReadouts left right) = (isAxisClass left || isAxisClass right) := by
  let a := projectiveHurwitz left
  let b := projectiveHurwitz right
  have ha : star a * a = 1 := by
    rw [Quaternion.star_mul_self, show Quaternion.normSq a = 1 from representative_norm left]
    rfl
  have hb : star b * b = 1 := by
    rw [Quaternion.star_mul_self, show Quaternion.normSq b = 1 from representative_norm right]
    rfl
  have hright : star (twoSided a b 1) * twoSided a b axisI = twoSided b b axisI := by
    simp only [twoSided, mul_one, star_mul, star_star]
    calc
      _ = b * (star a * a) * axisI * star b := by simp only [mul_assoc]
      _ = _ := by simp [ha]
  have hleft : twoSided a b axisI * star (twoSided a b 1) = twoSided a a axisI := by
    simp only [twoSided, mul_one, star_mul, star_star]
    calc
      _ = a * axisI * (star b * b) * star a := by simp only [mul_assoc]
      _ = _ := by simp [hb]
  change (sameProjectiveClass (star (twoSided a b 1) * twoSided a b axisI) axisI ||
    sameProjectiveClass (twoSided a b axisI * star (twoSided a b 1)) axisI) = _
  rw [hright, hleft, axis_test right, axis_test left, Bool.or_comm]
  rfl

end Readouts

section IdealDepthLaws

def twoStepSideLaw (j : Side) : ℝ := (productCount j : ℝ) / 64

theorem twoStepSideLaw_eq (j : Side) : twoStepSideLaw j =
    match j with | .inl _ => 1/8 | .inr _ => 1/16 := by
  cases j <;> norm_num [twoStepSideLaw, productCount_eq]

private theorem oneStepSideLaw_mass : ∑ i : Side, oneStepSideLaw i = 1 := by
  norm_num [Fintype.sum_sum_type, oneStepSideLaw, nsmul_eq_mul]

private theorem twoStepSideLaw_mass : ∑ i : Side, twoStepSideLaw i = 1 := by
  norm_num [Fintype.sum_sum_type, twoStepSideLaw_eq, nsmul_eq_mul]

private theorem independentLaw_mass {side : Side → ℝ} (h : ∑ i : Side, side i = 1) :
    ∑ i : Side × Side, independentLaw side i = 1 := by
  simp only [independentLaw, Fintype.sum_prod_type, ← Finset.mul_sum, h, mul_one]

/-- Every readout for independent uniform gate sides has success at most seven eighths.
The identity and axis-I projective readings of the same hidden route attain the bound. -/
theorem independent_depth_success {β : Type*} (observe : Side × Side → β) (decideDepth : β → Bool) :
    successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      observe decideDepth ≤ 7/8 ∧
    successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      (Function.uncurry resetReadouts) detectAxisSide = 7/8 := by
  let short := independentLaw oneStepSideLaw
  let long := independentLaw twoStepSideLaw
  let residual (p : Side × Side) := long p - (1/4) * short p
  have he (p : Side × Side) : long p = (1/4) * short p + residual p := by unfold residual; ring
  have hs0 (p : Side × Side) : 0 ≤ short p := by
    rcases p with ⟨l,r⟩
    cases l <;> cases r <;> norm_num [short, independentLaw, oneStepSideLaw]
  have hr0 (p : Side × Side) : 0 ≤ residual p := by
    rcases p with ⟨l,r⟩
    cases l <;> cases r <;> norm_num [residual, long, short, independentLaw,
      oneStepSideLaw, twoStepSideLaw_eq]
  have hsm : ∑ p : Side × Side, short p = 1 := independentLaw_mass oneStepSideLaw_mass
  have hlm : ∑ p : Side × Side, long p = 1 := independentLaw_mass twoStepSideLaw_mass
  have hrm : ∑ p : Side × Side, residual p = 1-(1/4) := by
    simp only [residual, Finset.sum_sub_distrib, ← Finset.mul_sum, hsm, hlm, mul_one]
  have hd (p : Side × Side) : detectAxisSide (Function.uncurry resetReadouts p) =
      (isAxisClass p.1 || isAxisClass p.2) := detectAxisSide_resetReadouts p.1 p.2
  have hs (p : Side × Side) (hp : detectAxisSide (Function.uncurry resetReadouts p) = true) :
      short p = 0 := by
    rw [hd] at hp
    rcases p with ⟨l,r⟩
    cases l <;> cases r <;> simp_all [isAxisClass, short, independentLaw, oneStepSideLaw]
  have hr (p : Side × Side) (hp : detectAxisSide (Function.uncurry resetReadouts p) = false) :
      residual p = 0 := by
    rw [hd] at hp
    rcases p with ⟨l,r⟩
    cases l <;> cases r <;> simp_all [isAxisClass]
    norm_num [residual, long, short, independentLaw, oneStepSideLaw, twoStepSideLaw_eq]
  change successProbability short long observe decideDepth ≤ _ ∧
    successProbability short long (Function.uncurry resetReadouts) detectAxisSide = _
  rw [show long = fun i => 1/4 * short i + residual i from funext he]
  have hu := successProbability_le_of_mixture (by norm_num : (1/4 : ℝ) ≤ 1) hs0 hr0 hsm hrm
    observe decideDepth
  have ht := (successProbability_eq_iff_zero_cost (by norm_num : (1/4 : ℝ) ≤ 1)
    hs0 hr0 hsm hrm (Function.uncurry resetReadouts) detectAxisSide).mpr (fun i => by
      cases h : detectAxisSide (Function.uncurry resetReadouts i)
      · simp [hr i h]
      · simp [hs i h])
  norm_num at hu ht ⊢
  exact ⟨hu, ht⟩

/-- Reading the same uniform clock on both sides gives optimal success three quarters. -/
theorem repeated_depth_success {β : Type*} (observe : Side → β) (decideDepth : β → Bool) :
    successProbability oneStepSideLaw twoStepSideLaw observe decideDepth ≤ 3/4 ∧
    successProbability oneStepSideLaw twoStepSideLaw (fun i => resetReadouts i i) detectAxisSide = 3/4 := by
  let residual (i : Side) := twoStepSideLaw i - (1/2) * oneStepSideLaw i
  have he (i : Side) : twoStepSideLaw i = (1/2) * oneStepSideLaw i + residual i := by
    unfold residual
    ring
  have hs0 (i : Side) : 0 ≤ oneStepSideLaw i := by cases i <;> norm_num [oneStepSideLaw]
  have hr0 (i : Side) : 0 ≤ residual i := by
    cases i <;> norm_num [residual, oneStepSideLaw, twoStepSideLaw_eq]
  have hrm : ∑ i : Side, residual i = 1-(1/2) := by
    simp only [residual, Finset.sum_sub_distrib, ← Finset.mul_sum,
      oneStepSideLaw_mass, twoStepSideLaw_mass, mul_one]
  have hd (i : Side) : detectAxisSide (resetReadouts i i) = isAxisClass i := by
    rw [detectAxisSide_resetReadouts, Bool.or_self]
  have hs (i : Side) (hi : detectAxisSide (resetReadouts i i) = true) : oneStepSideLaw i = 0 := by
    rw [hd] at hi
    cases i <;> simp_all [isAxisClass, oneStepSideLaw]
  have hr (i : Side) (hi : detectAxisSide (resetReadouts i i) = false) : residual i = 0 := by
    rw [hd] at hi
    cases i <;> simp_all [isAxisClass]
    norm_num [residual, oneStepSideLaw, twoStepSideLaw_eq]
  rw [show twoStepSideLaw = fun i => 1/2 * oneStepSideLaw i + residual i from funext he]
  have hu := successProbability_le_of_mixture (by norm_num : (1/2 : ℝ) ≤ 1) hs0 hr0
    oneStepSideLaw_mass hrm observe decideDepth
  have ht := (successProbability_eq_iff_zero_cost (by norm_num : (1/2 : ℝ) ≤ 1)
    hs0 hr0 oneStepSideLaw_mass hrm (fun i => resetReadouts i i) detectAxisSide).mpr (fun i => by
      cases h : detectAxisSide (resetReadouts i i)
      · simp [hr i h]
      · simp [hs i h])
  norm_num at hu ht ⊢
  exact ⟨hu, ht⟩

end IdealDepthLaws

section Continuity

variable {ι β : Type*} [Fintype ι]

private def discrepancy (short long short' long' : ι → ℝ) : ℝ :=
  (∑ i : ι, (|short i - short' i| + |long i - long' i|)) / 2

private theorem success_distance_le (short long short' long' : ι → ℝ)
    (observe : ι → β) (decision : β → Bool) :
    |successProbability short long observe decision - successProbability short' long' observe decision| ≤
      discrepancy short long short' long' := by
  unfold successProbability discrepancy
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases h : decision (observe i)
  · simp
  · simp

/-- Optimal success over all decisions based on the endpoint observation. -/
def optimalSuccess (short long : ι → ℝ) (observe : ι → β) : ℝ :=
  sSup (Set.range (successProbability short long observe))

private theorem successes_bdd (short long : ι → ℝ) (observe : ι → β) :
    BddAbove (Set.range (successProbability short long observe)) := by
  refine ⟨discrepancy short long 0 0, ?_⟩
  rintro _ ⟨decision,rfl⟩
  have h := (abs_le.mp (success_distance_le short long 0 0 observe decision)).2
  simpa [successProbability] using h

/-- Componentwise convergence of the two route laws gives convergence of the optimal success.
The error bound is uniform over decision rules, even when the observation space is infinite. -/
theorem optimalSuccess_tendsto {κ : Type*} {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ} {a : ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i)))
    (observe : ι → β) (decision : β → Bool)
    (hmax : ∀ d : β → Bool, successProbability short' long' observe d ≤ a)
    (hattain : successProbability short' long' observe decision = a) :
    Tendsto (fun n => optimalSuccess (short n) (long n) observe) l (𝓝 a) := by
  let e n := discrepancy (short n) (long n) short' long'
  have he : Tendsto e l (𝓝 0) := by
    have hterm (i : ι) : Tendsto (fun n => |short n i - short' i| + |long n i - long' i|) l (𝓝 0) := by
      simpa using (((hs i).sub (tendsto_const_nhds (x := short' i))).abs.add
        ((hl i).sub (tendsto_const_nhds (x := long' i))).abs)
    simpa [e, discrepancy] using (tendsto_finsetSum (s := univ)
      (fun i _ => hterm i)).div_const (2 : ℝ)
  have hub (n : κ) : optimalSuccess (short n) (long n) observe ≤ a + e n := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨d,rfl⟩
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe d)).2
    dsimp only [e]
    linarith only [h, hmax d]
  have hlb (n : κ) : a - e n ≤ optimalSuccess (short n) (long n) observe := by
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe decision)).1
    calc
      _ ≤ successProbability (short n) (long n) observe decision := by
        dsimp only [e]
        linarith only [h, hattain]
      _ ≤ _ := le_csSup (successes_bdd _ _ _) ⟨decision,rfl⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := a)).sub he)
    (by simpa using (tendsto_const_nhds (x := a)).add he) hlb hub

end Continuity

section RouteLaws

/-- Independent draws at successive steps compose the native left and right spinors. -/
private def isProduct (p : Fin 8 × Fin 8) (j : Side) : Bool :=
  sameProjectiveClass (trigram p.2 * trigram p.1) (projectiveHurwitz j)

def sideOnce (w : Fin 8 → ℝ) : Side → ℝ
  | .inl _ => 0
  | .inr b => w b

def sideTwice (w : Fin 8 → ℝ) (j : Side) : ℝ :=
  ∑ p : Fin 8 × Fin 8, if isProduct p j then w p.1 * w p.2 else 0

def pairOnce (w : Fin 8 × Fin 8 → ℝ) : Side × Side → ℝ
  | (.inr b, .inr c) => w (b,c)
  | _ => 0

def pairTwice (w : Fin 8 × Fin 8 → ℝ) (j : Side × Side) : ℝ :=
  ∑ l : Fin 8 × Fin 8, ∑ r : Fin 8 × Fin 8,
    if isProduct l j.1 && isProduct r j.2 then w (l.1,r.1) * w (l.2,r.2) else 0

private theorem sideTwice_uniform (j : Side) : sideTwice (fun _ => 1/8) j = twoStepSideLaw j := by
  unfold sideTwice twoStepSideLaw productCount
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  change (if isProduct p j then (1/8 : ℝ) * (1/8) else 0) =
    (if isProduct p j then (1 : ℝ) else 0) / 64
  cases h : isProduct p j <;> norm_num [h]

private theorem pairTwice_uniform (j : Side × Side) :
    pairTwice (fun _ => 1/64) j = independentLaw twoStepSideLaw j := by
  unfold pairTwice independentLaw
  rw [← sideTwice_uniform, ← sideTwice_uniform]
  simp only [sideTwice, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  cases h₁ : isProduct l j.1 <;> cases h₂ : isProduct r j.2 <;> norm_num [h₁,h₂]

private theorem pairOnce_uniform (j : Side × Side) :
    pairOnce (fun _ => 1/64) j = independentLaw oneStepSideLaw j := by
  rcases j with ⟨l,r⟩
  cases l <;> cases r <;> norm_num [pairOnce, independentLaw, oneStepSideLaw]

/-- For the two clocks on the same sampled occurrence, independent draws between steps
make the exact optimal endpoint success converge to seven eighths. -/
theorem distinctClock_endpoint_success {κ β : Type*} {l : Filter κ}
    {w : κ → Fin 8 × Fin 8 → ℝ}
    (h : ∀ b, Tendsto (fun n => w n b) l (𝓝 (1/64)))
    (observe : Side × Side → β) (decision : β → Bool)
    (hdecision : ∀ p, decision (observe p) = detectAxisSide (resetReadouts p.1 p.2)) :
    Tendsto (fun n => optimalSuccess (pairOnce (w n)) (pairTwice (w n)) observe) l (𝓝 (7/8)) := by
  have hattain : successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      observe decision = 7/8 := by
    calc
      _ = successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
          (Function.uncurry resetReadouts) detectAxisSide := by
        unfold successProbability
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [hdecision p]
        rfl
      _ = _ := (independent_depth_success (Function.uncurry resetReadouts) detectAxisSide).2
  refine optimalSuccess_tendsto (short' := independentLaw oneStepSideLaw)
    (long' := independentLaw twoStepSideLaw) ?_ ?_ observe decision
    (fun d => (independent_depth_success observe d).1) hattain
  · intro j
    rw [← pairOnce_uniform]
    rcases j with ⟨a,b⟩
    cases a <;> cases b <;> first | exact tendsto_const_nhds | exact h _
  · intro j
    rw [← pairTwice_uniform]
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro b _
    cases hab : (isProduct a j.1 && isProduct b j.2)
    · simpa only [hab, Bool.false_eq_true, ite_false] using
        (tendsto_const_nhds (x := (0 : ℝ)))
    · simpa only [hab, ite_true] using (h (a.1,b.1)).mul (h (a.2,b.2))

/-- If each draw is read twice with the same clock, the corresponding optimum tends to three quarters. -/
theorem repeatedClock_endpoint_success {κ β : Type*} {l : Filter κ} {w : κ → Fin 8 → ℝ}
    (h : ∀ b, Tendsto (fun n => w n b) l (𝓝 (1/8)))
    (observe : Side → β) (decision : β → Bool)
    (hdecision : ∀ p, decision (observe p) = detectAxisSide (resetReadouts p p)) :
    Tendsto (fun n => optimalSuccess (sideOnce (w n)) (sideTwice (w n)) observe) l (𝓝 (3/4)) := by
  have hattain : successProbability oneStepSideLaw twoStepSideLaw observe decision = 3/4 := by
    simpa only [successProbability, hdecision] using
      (repeated_depth_success (fun j => resetReadouts j j) detectAxisSide).2
  refine optimalSuccess_tendsto (short' := oneStepSideLaw) (long' := twoStepSideLaw)
    ?_ ?_ observe decision (fun d => (repeated_depth_success observe d).1) hattain
  · intro j
    cases j
    · exact tendsto_const_nhds
    · exact h _
  · intro j
    rw [← sideTwice_uniform]
    apply tendsto_finsetSum
    intro p _
    cases hs : isProduct p j
    · simpa only [hs, Bool.false_eq_true, ite_false] using
        (tendsto_const_nhds (x := (0 : ℝ)))
    · simpa only [hs, ite_true] using (h p.1).mul (h p.2)

end RouteLaws

end D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo
