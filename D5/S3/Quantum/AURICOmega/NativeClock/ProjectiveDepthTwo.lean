/- GID: D5/S3/Quantum/AURICOmega/NativeClock/ProjectiveDepthTwo
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The depth-two projective endpoint decision for independent and repeated prime clocks. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.Finite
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
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation (realEndpoint)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.FullEndpointOptimum

noncomputable section

namespace D5.S3.Quantum.AURICOmega.NativeClock.ProjectiveDepthTwo

section IdealDepthLaws

private abbrev twoStepSideLaw : Side → ℝ := sideLawAfterMore 1

private theorem twoStepSideLaw_eq (j : Side) :
    twoStepSideLaw j = match j with | .inl _ => 1/8 | .inr _ => 1/16 := by
  change sideLawAfterMore 1 j = _
  rw [sideLawAfterMore_by_axis]
  cases j <;> norm_num [zeroResidueMass, isAxisClass]

private theorem oneStepSideLaw_mass : ∑ i : Side, oneStepSideLaw i = 1 :=
  sideLawAfterMore_mass 0

private theorem twoStepSideLaw_mass : ∑ i : Side, twoStepSideLaw i = 1 :=
  sideLawAfterMore_mass 1

private theorem independent_depth_success {β : Type*} (observe : Side × Side → β)
    (decision : β → Bool) :
    successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      observe decision ≤ 7/8 ∧
    successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      realEndpoint decodeFullRealEndpoint = 7/8 := by
  have h := independent_general_depth_success 1 observe decision
  norm_num [zeroResidueMass] at h
  exact ⟨h.1, h.2.1⟩

/-- Reading the same uniform clock on both sides gives optimal success three quarters. -/
private theorem repeated_depth_success {β : Type*} (observe : Side → β) (decideDepth : β → Bool) :
    successProbability oneStepSideLaw twoStepSideLaw observe decideDepth ≤ 3/4 ∧
    successProbability oneStepSideLaw twoStepSideLaw (fun i => realEndpoint (i,i)) decodeFullRealEndpoint = 3/4 := by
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
  have hd (i : Side) : decodeFullRealEndpoint (realEndpoint (i,i)) = isAxisClass i := by
    rw [decodeFullRealEndpoint_eq, Bool.or_self]
  have hs (i : Side) (hi : decodeFullRealEndpoint (realEndpoint (i,i)) = true) : oneStepSideLaw i = 0 := by
    rw [hd] at hi
    cases i <;> simp_all [isAxisClass, oneStepSideLaw]
  have hr (i : Side) (hi : decodeFullRealEndpoint (realEndpoint (i,i)) = false) : residual i = 0 := by
    rw [hd] at hi
    cases i <;> simp_all [isAxisClass]
    norm_num [residual, oneStepSideLaw, twoStepSideLaw_eq]
  rw [show twoStepSideLaw = fun i => 1/2 * oneStepSideLaw i + residual i from funext he]
  have hu := successProbability_le_of_mixture (by norm_num : (1/2 : ℝ) ≤ 1) hs0 hr0
    oneStepSideLaw_mass hrm observe decideDepth
  have ht := (successProbability_eq_iff_zero_cost (by norm_num : (1/2 : ℝ) ≤ 1)
    hs0 hr0 oneStepSideLaw_mass hrm (fun i => realEndpoint (i,i)) decodeFullRealEndpoint).mpr (fun i => by
      cases h : decodeFullRealEndpoint (realEndpoint (i,i))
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

private theorem discrepancy_tendsto {κ : Type*} {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i))) :
    Tendsto (fun n => discrepancy (short n) (long n) short' long') l (𝓝 0) := by
  have hterm (i : ι) : Tendsto (fun n => |short n i - short' i| + |long n i - long' i|) l (𝓝 0) := by
    simpa using (((hs i).sub (tendsto_const_nhds (x := short' i))).abs.add
      ((hl i).sub (tendsto_const_nhds (x := long' i))).abs)
  simpa [discrepancy] using (tendsto_finsetSum (s := univ)
    (fun i _ => hterm i)).div_const (2 : ℝ)

/-- Componentwise convergence of the route laws gives convergence to the ideal optimum.
The error bound is uniform over decisions, including on an infinite observation space. -/
theorem optimalSuccess_tendsto {κ : Type*} {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i)))
    (observe : ι → β) :
    Tendsto (fun n => optimalSuccess (short n) (long n) observe)
      l (𝓝 (optimalSuccess short' long' observe)) := by
  let e n := discrepancy (short n) (long n) short' long'
  let a := optimalSuccess short' long' observe
  have he : Tendsto e l (𝓝 0) := discrepancy_tendsto hs hl
  have hub (n : κ) : optimalSuccess (short n) (long n) observe ≤ a + e n := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨d,rfl⟩
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe d)).2
    have hmax : successProbability short' long' observe d ≤ a :=
      le_csSup (successes_bdd _ _ _) ⟨d, rfl⟩
    dsimp only [e]
    linarith only [h, hmax]
  have hlb (n : κ) : a - e n ≤ optimalSuccess (short n) (long n) observe := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (range_nonempty _)
    rintro _ ⟨d,rfl⟩
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe d)).1
    have hmax : successProbability (short n) (long n) observe d ≤
        optimalSuccess (short n) (long n) observe := le_csSup (successes_bdd _ _ _) ⟨d, rfl⟩
    dsimp only [e]
    linarith only [h, hmax]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := a)).sub he)
    (by simpa using (tendsto_const_nhds (x := a)).add he) hlb hub

private theorem successProbability_tendsto {κ : Type*} {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i)))
    (observe : ι → β) (decision : β → Bool) :
    Tendsto (fun n => successProbability (short n) (long n) observe decision)
      l (𝓝 (successProbability short' long' observe decision)) := by
  let a := successProbability short' long' observe decision
  let e n := discrepancy (short n) (long n) short' long'
  have he : Tendsto e l (𝓝 0) := discrepancy_tendsto hs hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => a - e n) (h := fun n => a + e n)
  · simpa using (tendsto_const_nhds (x := a)).sub he
  · simpa using (tendsto_const_nhds (x := a)).add he
  · intro n
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe decision)).1
    dsimp only [a, e]
    linarith only [h]
  · intro n
    have h := (abs_le.mp (success_distance_le (short n) (long n) short' long' observe decision)).2
    dsimp only [a, e]
    linarith only [h]

private theorem exactOptimal_of_weakSigns {short long : ι → ℝ} (observe : ι → β)
    (decision : β → Bool)
    (h : ∀ i, if decision (observe i) then short i ≤ long i else long i ≤ short i) :
    optimalSuccess short long observe = successProbability short long observe decision := by
  have hub (d : β → Bool) :
      successProbability short long observe d ≤ successProbability short long observe decision := by
    unfold successProbability
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    have hi := h i
    cases hc : decision (observe i) <;> cases hd : d (observe i) <;> simp_all
  unfold optimalSuccess
  exact csSup_eq_of_forall_le_of_forall_lt_exists_gt
    (Set.range_nonempty _) (fun x ⟨d,hd⟩ => hd ▸ hub d)
    (fun x hx => ⟨_,⟨decision,rfl⟩,hx⟩)

private theorem eventually_optimal_of_strict_limit_signs {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i)))
    (observe : ι → β) (decision : β → Bool)
    (h : ∀ i, if decision (observe i) then short' i < long' i else long' i < short' i) :
    ∀ᶠ n in l, optimalSuccess (short n) (long n) observe =
      successProbability (short n) (long n) observe decision := by
  have signs (i : ι) :
      ∀ᶠ n in l, if decision (observe i) then short n i ≤ long n i else long n i ≤ short n i := by
    have hi := h i
    cases hd : decision (observe i)
    · simp only [hd, Bool.false_eq_true, ite_false] at hi ⊢
      exact ((hl i).eventually_lt (hs i) hi).mono fun _ h => h.le
    · simp only [hd, ite_true] at hi ⊢
      exact ((hs i).eventually_lt (hl i) hi).mono fun _ h => h.le
  exact (eventually_all.mpr signs).mono fun n hn =>
    exactOptimal_of_weakSigns observe decision hn

private theorem endpoint_success_limits {κ : Type*} {l : Filter κ}
    {short long : κ → ι → ℝ} {short' long' : ι → ℝ} {a : ℝ}
    (hs : ∀ i, Tendsto (fun n => short n i) l (𝓝 (short' i)))
    (hl : ∀ i, Tendsto (fun n => long n i) l (𝓝 (long' i)))
    (observe : ι → β) (decision : β → Bool)
    (hmax : ∀ d : β → Bool, successProbability short' long' observe d ≤ a)
    (hattain : successProbability short' long' observe decision = a)
    (hsign : ∀ i, if decision (observe i) then short' i < long' i else long' i < short' i) :
    Tendsto (fun n => optimalSuccess (short n) (long n) observe) l (𝓝 a) ∧
    Tendsto (fun n => successProbability (short n) (long n) observe decision) l (𝓝 a) ∧
    (∀ᶠ n in l, optimalSuccess (short n) (long n) observe =
      successProbability (short n) (long n) observe decision) := by
  have hopt : optimalSuccess short' long' observe = a := by
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨d, rfl⟩
      exact hmax d
    · rw [← hattain]
      exact le_csSup (successes_bdd _ _ _) ⟨decision, rfl⟩
  exact ⟨hopt ▸ optimalSuccess_tendsto hs hl observe,
    hattain ▸ successProbability_tendsto hs hl observe decision,
    eventually_optimal_of_strict_limit_signs hs hl observe decision hsign⟩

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
  change sideTwice (fun _ => 1/8) j = sideAdvance oneStepSideLaw j
  rw [sideTwice, Fintype.sum_prod_type, Finset.sum_comm, sideAdvance]
  apply Finset.sum_congr rfl
  intro a _
  let W (b : Side) : ℝ :=
    if sameProjectiveClass (trigram a * projectiveHurwitz b) (projectiveHurwitz j)
    then oneStepSideLaw b / 8 else 0
  change (∑ c : Fin 8, if isProduct (c, a) j then (1 / 8 : ℝ) * (1 / 8) else 0) =
    ∑ b : Side, W b
  rw [Fintype.sum_sum_type]
  have hzero : (∑ c : Fin 4, W (.inl c)) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    simp [W, oneStepSideLaw]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro c _
  change (if sameProjectiveClass (trigram a * trigram c) (projectiveHurwitz j)
    then (1 / 8 : ℝ) * (1 / 8) else 0) =
    if sameProjectiveClass (trigram a * trigram c) (projectiveHurwitz j)
    then (1 / 8 : ℝ) / 8 else 0
  split <;> norm_num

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

private theorem idealSide_strict_sign (j : Side) :
    if isAxisClass j then oneStepSideLaw j < twoStepSideLaw j
    else twoStepSideLaw j < oneStepSideLaw j := by
  cases j <;> norm_num [isAxisClass, oneStepSideLaw, twoStepSideLaw_eq]

private theorem idealPair_strict_sign (j : Side × Side) :
    if isAxisClass j.1 || isAxisClass j.2 then
      independentLaw oneStepSideLaw j < independentLaw twoStepSideLaw j
    else independentLaw twoStepSideLaw j < independentLaw oneStepSideLaw j := by
  rcases j with ⟨l,r⟩
  cases l <;> cases r <;> norm_num [isAxisClass, independentLaw, oneStepSideLaw, twoStepSideLaw_eq]

/-- For the two clocks on the same sampled occurrence, independent draws between steps
make the exact optimal endpoint success converge to seven eighths. -/
theorem distinctClock_endpoint_success {κ β : Type*} {l : Filter κ}
    {w : κ → Fin 8 × Fin 8 → ℝ}
    (h : ∀ b, Tendsto (fun n => w n b) l (𝓝 (1/64)))
    (observe : Side × Side → β) (decision : β → Bool)
    (hdecision : ∀ p, decision (observe p) = (isAxisClass p.1 || isAxisClass p.2)) :
    Tendsto (fun n => optimalSuccess (pairOnce (w n)) (pairTwice (w n)) observe) l (𝓝 (7/8)) ∧
    Tendsto (fun n => successProbability (pairOnce (w n)) (pairTwice (w n)) observe decision)
      l (𝓝 (7/8)) ∧
    (∀ᶠ n in l, optimalSuccess (pairOnce (w n)) (pairTwice (w n)) observe =
      successProbability (pairOnce (w n)) (pairTwice (w n)) observe decision) := by
  have hattain : successProbability (independentLaw oneStepSideLaw) (independentLaw twoStepSideLaw)
      observe decision = 7/8 := by
    have h := (independent_general_depth_success 1 observe decision).2.2 (by decide)
    have h' := h.mpr hdecision
    norm_num [zeroResidueMass] at h'
    exact h'
  refine endpoint_success_limits (short' := independentLaw oneStepSideLaw)
    (long' := independentLaw twoStepSideLaw) ?_ ?_ observe decision
    (fun d => (independent_depth_success observe d).1) hattain
    (fun i => by simpa only [hdecision] using idealPair_strict_sign i)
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
    (hdecision : ∀ p, decision (observe p) = isAxisClass p) :
    Tendsto (fun n => optimalSuccess (sideOnce (w n)) (sideTwice (w n)) observe) l (𝓝 (3/4)) ∧
    Tendsto (fun n => successProbability (sideOnce (w n)) (sideTwice (w n)) observe decision)
      l (𝓝 (3/4)) ∧
    (∀ᶠ n in l, optimalSuccess (sideOnce (w n)) (sideTwice (w n)) observe =
      successProbability (sideOnce (w n)) (sideTwice (w n)) observe decision) := by
  have hattain : successProbability oneStepSideLaw twoStepSideLaw observe decision = 3/4 := by
    have hcanonical (i : Side) : decodeFullRealEndpoint (realEndpoint (i,i)) = isAxisClass i := by
      rw [decodeFullRealEndpoint_eq, Bool.or_self]
    simpa only [successProbability, hdecision, hcanonical] using
      (repeated_depth_success (fun j => realEndpoint (j,j)) decodeFullRealEndpoint).2
  refine endpoint_success_limits (short' := oneStepSideLaw) (long' := twoStepSideLaw)
    ?_ ?_ observe decision (fun d => (repeated_depth_success observe d).1) hattain
    (fun i => by simpa only [hdecision] using idealSide_strict_sign i)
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
