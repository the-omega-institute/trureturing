/- GID: D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference
   generality: G
   mirror-B: D5/B/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Group.ForwardDiff]
   utility: none
   digest: Forward differences bound fixed-label Poisson simulation of the physical all-old atom. -/

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Positive series and finite-observation obstructions

The monomial difference at zero is a Stirling coefficient. For a nonnegative
series, convergence at the sampled nodes suffices to sum those differences.
The application compares the simulated and physical all-old atom probabilities
in the free-endpoint one-loop experiment.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

set_option autoImplicit false

namespace D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference

open D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion

private def signedChoose (q j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (q - j) * (q.choose j : ℝ)

private theorem fwdDiff_real_eq_sum (h x : ℝ) (q : ℕ) (f : ℝ → ℝ) :
    (fwdDiff h)^[q] f x =
      ∑ j ∈ range (q + 1), signedChoose q j * f (x + (j : ℝ) * h) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [signedChoose, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, nsmul_eq_mul]

private theorem fwdDiff_nat_monomial_at_zero (q d : ℕ) :
    (fwdDiff (1 : ℕ))^[q] (fun j : ℕ => (j : ℝ) ^ d) 0 =
      (q.factorial : ℝ) * (Nat.stirlingSecond d q : ℝ) := by
  have expansion : (fun j : ℕ => (j : ℝ) ^ d) =
      ∑ k ∈ range (d + 1), ((Nat.stirlingSecond d k : ℝ) * (k.factorial : ℝ)) •
        (fun j : ℕ => (j.choose k : ℝ)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h := congrArg (fun m : ℕ => (m : ℝ))
      (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j d)
    simp_rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    push_cast at h
    simpa only [mul_assoc] using h
  rw [expansion, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, fwdDiff_iter_choose_zero]
  rw [Finset.sum_eq_single q]
  · simp [mul_comm]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hq
    have hdq : d < q := by
      rw [Finset.mem_range] at hq
      omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hdq]

/-- Exact monomial signal, including order zero, degree zero, and step zero. -/
theorem fwdDiff_monomial_at_zero (q d : ℕ) (h : ℝ) :
    (fwdDiff h)^[q] (fun v : ℝ => v ^ d) 0 =
      (q.factorial : ℝ) * (Nat.stirlingSecond d q : ℝ) * h ^ d := by
  calc
    (fwdDiff h)^[q] (fun v : ℝ => v ^ d) 0 =
        (∑ j ∈ range (q + 1), signedChoose q j * (j : ℝ) ^ d) * h ^ d := by
      rw [fwdDiff_real_eq_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [zero_add, mul_pow, mul_assoc]
    _ = (fwdDiff (1 : ℕ))^[q] (fun j : ℕ => (j : ℝ) ^ d) 0 * h ^ d := by
      have hunit : (fwdDiff (1 : ℕ))^[q] (fun j : ℕ => (j : ℝ) ^ d) 0 =
          ∑ j ∈ range (q + 1), signedChoose q j * (j : ℝ) ^ d := by
        rw [fwdDiff_iter_eq_sum_shift]
        simp only [signedChoose, zero_add, nsmul_eq_mul, Nat.cast_id, mul_one,
          zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      rw [hunit]
    _ = (q.factorial : ℝ) * (Nat.stirlingSecond d q : ℝ) * h ^ d := by
      rw [fwdDiff_nat_monomial_at_zero]

/-- The series can be indexed by any type. Repeated degrees need no regrouping. -/
private theorem fwdDiff_nonneg_of_hasSum {ι : Type*} (a : ι → ℝ) (degree : ι → ℕ)
    (F : ℝ → ℝ) (q : ℕ) {h : ℝ} (hh : 0 ≤ h) (ha : ∀ i, 0 ≤ a i)
    (hseries : ∀ j ∈ range (q + 1),
      HasSum (fun i => a i * ((j : ℝ) * h) ^ degree i) (F ((j : ℝ) * h))) :
    0 ≤ (fwdDiff h)^[q] F 0 := by
  have hscaled (j : ℕ) (hj : j ∈ range (q + 1)) :
      HasSum (fun i => signedChoose q j * (a i * ((j : ℝ) * h) ^ degree i))
        (signedChoose q j * F ((j : ℝ) * h)) :=
    (hseries j hj).mul_left (signedChoose q j)
  have hdiff : HasSum (fun i => (fwdDiff h)^[q] (fun v : ℝ => a i * v ^ degree i) 0)
      ((fwdDiff h)^[q] F 0) := by
    simpa only [fwdDiff_real_eq_sum, zero_add] using hasSum_sum hscaled
  rw [← hdiff.tsum_eq]
  apply tsum_nonneg
  intro i
  have hterm : (fun v : ℝ => a i * v ^ degree i) = a i • (fun v : ℝ => v ^ degree i) := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hterm, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, fwdDiff_monomial_at_zero]
  exact mul_nonneg (ha i) (by positivity)

/-- Arbitrary perturbations at the sampled nodes with individual error budgets. -/
private theorem abs_fwdDiff_sub_le (f g : ℝ → ℝ) (q : ℕ) (h x : ℝ) (error : ℕ → ℝ)
    (herror : ∀ j ∈ range (q + 1), |f (x + (j : ℝ) * h) - g (x + (j : ℝ) * h)| ≤ error j) :
    |(fwdDiff h)^[q] f x - (fwdDiff h)^[q] g x| ≤
      ∑ j ∈ range (q + 1), (q.choose j : ℝ) * error j := by
  rw [fwdDiff_real_eq_sum h x q f, fwdDiff_real_eq_sum h x q g, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjchoose : (0 : ℝ) ≤ (q.choose j : ℝ) := Nat.cast_nonneg _
  rw [← mul_sub, abs_mul, signedChoose, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg hjchoose]
  exact mul_le_mul_of_nonneg_left (herror j hj) hjchoose

/-- Unnormalization by positive factors multiplies the observation error node by node. -/
private theorem abs_fwdDiff_weighted_sub_le (response target weight : ℝ → ℝ) (q : ℕ) (h ε : ℝ)
    (hw : ∀ j ∈ range (q + 1), 0 < weight ((j : ℝ) * h))
    (herror : ∀ j ∈ range (q + 1), |response ((j : ℝ) * h) - target ((j : ℝ) * h)| ≤ ε) :
    |(fwdDiff h)^[q] (fun v => weight v * response v) 0 -
      (fwdDiff h)^[q] (fun v => weight v * target v) 0| ≤
      (∑ j ∈ range (q + 1), (q.choose j : ℝ) * weight ((j : ℝ) * h)) * ε := by
  rw [Finset.sum_mul]
  refine (abs_fwdDiff_sub_le _ _ q h 0 (fun j => weight ((j : ℝ) * h) * ε) ?_).trans ?_
  · intro j hj
    rw [zero_add, ← mul_sub, abs_mul, abs_of_pos (hw j hj)]
    exact mul_le_mul_of_nonneg_left (herror j hj) (hw j hj).le
  · simp only [mul_assoc, le_refl]

/-- A negative difference of the unnormalized target gives a positive lower bound
for uniform observation error at the `q + 1` nodes. -/
private theorem atom_error_lower_bound {ι : Type*} (a : ι → ℝ) (degree : ι → ℕ)
    (response target weight : ℝ → ℝ) (q : ℕ) {h ε : ℝ} (hh : 0 ≤ h)
    (ha : ∀ i, 0 ≤ a i) (hw : ∀ j ∈ range (q + 1), 0 < weight ((j : ℝ) * h))
    (hseries : ∀ j ∈ range (q + 1), HasSum (fun i => a i * ((j : ℝ) * h) ^ degree i)
      (weight ((j : ℝ) * h) * response ((j : ℝ) * h)))
    (herror : ∀ j ∈ range (q + 1), |response ((j : ℝ) * h) - target ((j : ℝ) * h)| ≤ ε) :
    (-((fwdDiff h)^[q] (fun v => weight v * target v) 0)) /
      (∑ j ∈ range (q + 1), (q.choose j : ℝ) * weight ((j : ℝ) * h)) ≤ ε := by
  have hresponse :=
    fwdDiff_nonneg_of_hasSum a degree (fun v => weight v * response v) q hh ha hseries
  have hdelta := abs_fwdDiff_weighted_sub_le response target weight q h ε hw herror
  have hzero : 0 ∈ range (q + 1) := mem_range.mpr (Nat.zero_lt_succ q)
  have hbudget : 0 < ∑ j ∈ range (q + 1), (q.choose j : ℝ) * weight ((j : ℝ) * h) := by
    have hpart := Finset.single_le_sum
      (f := fun j => (q.choose j : ℝ) * weight ((j : ℝ) * h))
      (fun j hj => mul_nonneg (Nat.cast_nonneg _) (hw j hj).le) hzero
    refine (hw 0 hzero).trans_le ?_
    simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul] using hpart
  apply (div_le_iff₀ hbudget).2
  calc
    -((fwdDiff h)^[q] (fun v => weight v * target v) 0) ≤
        (fwdDiff h)^[q] (fun v => weight v * response v) 0 -
          (fwdDiff h)^[q] (fun v => weight v * target v) 0 := by linarith only [hresponse]
    _ ≤ _ := le_abs_self _
    _ ≤ _ := by simpa only [mul_comm ε] using hdelta

/-- The nonnegative physical endpoint weight at transformed intensity v. -/
private def base (L : ℕ) (N v : ℝ) : ℝ := N ^ (-(1 : ℝ) / (L : ℝ)) * v

private theorem base_nonneg {L : ℕ} {N v : ℝ} (hN : 0 ≤ N) (hv : 0 ≤ v) :
    0 ≤ base L N v :=
  mul_nonneg (Real.rpow_nonneg hN _) hv

private def endpointSum (L : ℕ) (u : ℝ) : ℝ := ∑ r : Fin L, u ^ r.val

private theorem endpointSum_pos {L : ℕ} (hL : 0 < L) {u : ℝ} (hu : 0 ≤ u) :
    0 < endpointSum L u := by
  let z : Fin L := ⟨0, hL⟩
  have hle := Finset.single_le_sum (f := fun r : Fin L => u ^ r.val)
    (fun r _ => pow_nonneg hu r.val) (Finset.mem_univ z)
  unfold endpointSum
  exact zero_lt_one.trans_le (by simpa only [z, pow_zero] using hle)

/-- The input normalizer of the two endpoint lengths and the Poisson count. -/
def poissonNormalizer (L : ℕ) (N v : ℝ) : ℝ :=
  Real.exp (v ^ L) * endpointSum L (base L N v) ^ 2

/-- The all-old output atom of one fixed stochastic column on the input experiment. -/
def augmentedPoissonAtom (L : ℕ) (N : ℝ) (K : State L → ℝ) (v : ℝ) : ℝ :=
  ∑' x, K x * jointMass (base L N v).toNNReal (v ^ L).toNNReal x

private theorem poissonNormalizer_pos {L : ℕ} {N v : ℝ} (hL : 0 < L)
    (hN : 0 ≤ N) (hv : 0 ≤ v) : 0 < poissonNormalizer L N v :=
  mul_pos (Real.exp_pos _) (pow_pos (endpointSum_pos hL (base_nonneg hN hv)) _)

private def degree {L : ℕ} (x : State L) : ℕ := x.1.val + x.2.1.val + L * x.2.2

private def coefficient {L : ℕ} (N : ℝ) (K : State L → ℝ) (x : State L) : ℝ :=
  K x * N ^ (-((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)) / (x.2.2.factorial : ℝ)

private theorem coefficient_nonneg {L : ℕ} {N : ℝ} {K : State L → ℝ} (hN : 0 ≤ N)
    (hK : ∀ x, 0 ≤ K x) (x : State L) : 0 ≤ coefficient N K x :=
  div_nonneg (mul_nonneg (hK x) (Real.rpow_nonneg hN _)) (Nat.cast_nonneg _)

/-- Unnormalizing the actual simulated singleton yields a nonnegative monomial series.
The summation uses the same product law as the Poisson deletion kernel. -/
theorem augmentedPoissonAtom_hasSum {L : ℕ} {N v : ℝ} (hL : 0 < L) (hN : 0 < N)
    (hv : 0 ≤ v) (K : State L → ℝ) (hK₀ : ∀ x, 0 ≤ K x) (hK₁ : ∀ x, K x ≤ 1) :
    HasSum (fun x : State L =>
      (K x * N ^ (-((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)) /
        (x.2.2.factorial : ℝ)) * v ^ (x.1.val + x.2.1.val + L * x.2.2))
      (poissonNormalizer L N v * augmentedPoissonAtom L N K v) := by
  let u := base L N v
  let G := endpointSum L u
  let prob := jointMass (L := L) u.toNNReal (v ^ L).toNNReal
  have hu : 0 ≤ u := base_nonneg hN.le hv
  have hG : 0 < G := endpointSum_pos hL hu
  have hprob := jointMass_probability u.toNNReal (v ^ L).toNNReal hL
  have hsum : Summable (fun x => K x * prob x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hK₀ x) (hprob.1 x))
      (fun x => mul_le_of_le_one_left (hprob.1 x) (hK₁ x)) hprob.2.summable
  have scaled := hsum.hasSum.mul_left (poissonNormalizer L N v)
  have hterm (x : State L) :
      poissonNormalizer L N v * (K x * prob x) = coefficient N K x * v ^ degree x := by
    have hpow : u ^ x.1.val * u ^ x.2.1.val =
        N ^ (-((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)) *
          v ^ (x.1.val + x.2.1.val) := by
      rw [← pow_add]
      dsimp only [u, base]
      rw [mul_pow, ← Real.rpow_mul_natCast hN.le]
      congr 2
      ring
    dsimp only [prob, jointMass, endpointMass]
    simp only [Real.coe_toNNReal _ hu, poissonMeasure_real_singleton,
      Real.coe_toNNReal _ (pow_nonneg hv _), Real.exp_neg]
    change Real.exp (v ^ L) * G ^ 2 *
      (K x * (u ^ x.1.val / G * (u ^ x.2.1.val / G) *
        ((Real.exp (v ^ L))⁻¹ * (v ^ L) ^ x.2.2 / (x.2.2.factorial : ℝ)))) =
      coefficient N K x * v ^ degree x
    calc
      _ = K x * (u ^ x.1.val * u ^ x.2.1.val) *
          ((v ^ L) ^ x.2.2 / (x.2.2.factorial : ℝ)) := by
        have hf : (x.2.2.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hG.ne', hf, Real.exp_ne_zero]
        <;> ring
      _ = _ := by
        rw [hpow]
        simp only [coefficient, degree, pow_add v (x.1.val + x.2.1.val), pow_mul]
        ring
  change HasSum (fun x => coefficient N K x * v ^ degree x)
    (poissonNormalizer L N v * ∑' x, K x * prob x)
  rw [← show (fun x => poissonNormalizer L N v * (K x * prob x)) = _ from funext hterm]
  exact scaled

private theorem endpointSum_zero {L : ℕ} (hL : 0 < L) : endpointSum L 0 = 1 := by
  let z : Fin L := ⟨0, hL⟩
  unfold endpointSum
  refine (Finset.sum_eq_single_of_mem z (Finset.mem_univ z) ?_).trans (pow_zero _)
  intro r _ hr
  exact zero_pow (fun hz => hr (Fin.ext hz))

/-- At zero intensity the input has both endpoint lengths and the count zero. -/
theorem augmentedPoissonAtom_zero {L : ℕ} {N : ℝ} (hL : 0 < L) (hN : 0 < N)
    (K : State L → ℝ) (hK₀ : ∀ x, 0 ≤ K x) (hK₁ : ∀ x, K x ≤ 1) :
    augmentedPoissonAtom L N K 0 = K (⟨0, hL⟩, ⟨0, hL⟩, 0) := by
  let z : Fin L := ⟨0, hL⟩
  have hweight : poissonNormalizer L N 0 = 1 := by
    simp [poissonNormalizer, base, endpointSum_zero hL, zero_pow (Nat.ne_of_gt hL)]
  have hsum := (augmentedPoissonAtom_hasSum hL hN (le_refl (0 : ℝ)) K hK₀ hK₁).tsum_eq
  rw [hweight, one_mul] at hsum
  rw [← hsum]
  refine (tsum_eq_single (z, z, 0) ?_).trans ?_
  · rintro ⟨r, s, k⟩ hx
    have hd : r.val + s.val + L * k ≠ 0 := by
      intro hdegree
      have hLk : L * k = 0 := by omega
      have hk : k = 0 := (Nat.mul_eq_zero.mp hLk).resolve_left (Nat.ne_of_gt hL)
      have hr : r = z := Fin.ext (show r.val = 0 by omega)
      have hs : s = z := Fin.ext (show s.val = 0 by omega)
      exact hx (by rw [hr, hs, hk])
    simp [zero_pow hd]
  · simp [z]

/-- The physical partition sums the feasible tiling fibres at horizon N. The binomial
coefficient counts the positions of the complete private returns among the old tiles. -/
def physicalPartition (L N : ℕ) (v : ℝ) : ℝ :=
  ∑ r : Fin L, ∑ s : Fin L, ∑ k ∈ range (N + 1),
    if r.val + s.val + L * k ≤ N then
      ((N - r.val - s.val - (L - 1) * k).choose k : ℝ) *
        base L (N : ℝ) v ^ (r.val + s.val + L * k)
    else 0

/-- The all-old word has unnormalized weight one. A normalized target singleton with
mass 1/Z at the fixed nodes can only be simulated within the displayed weighted error.
A single column K is used at all nodes v = j h, whose intensities are (j h)^L. -/
theorem augmentedPoisson_allOld_error_lower_bound {L N : ℕ} {h ε : ℝ}
    (hL : 0 < L) (hN : L ≤ N) (hh : 0 ≤ h) (q : ℕ)
    (K : State L → ℝ) (hK₀ : ∀ x, 0 ≤ K x) (hK₁ : ∀ x, K x ≤ 1)
    (herror : ∀ j ∈ range (q + 1),
      |augmentedPoissonAtom L (N : ℝ) K ((j : ℝ) * h) -
        1 / physicalPartition L N ((j : ℝ) * h)| ≤ ε) :
    max (-((fwdDiff h)^[q] (fun v => poissonNormalizer L (N : ℝ) v /
        physicalPartition L N v) 0)) 0 /
      (∑ j ∈ range (q + 1), (q.choose j : ℝ) * poissonNormalizer L (N : ℝ) ((j : ℝ) * h)) ≤ ε := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hL.trans_le hN)
  have hv (j : ℕ) : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh
  have hw (j : ℕ) : 0 < poissonNormalizer L (N : ℝ) ((j : ℝ) * h) :=
    poissonNormalizer_pos hL hN'.le (hv j)
  have hzero : 0 ∈ range (q + 1) := mem_range.mpr (Nat.zero_lt_succ q)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (herror 0 hzero)
  have hbound := atom_error_lower_bound (coefficient (N : ℝ) K) degree
    (augmentedPoissonAtom L (N : ℝ) K) (fun v => 1 / physicalPartition L N v)
    (poissonNormalizer L (N : ℝ)) q hh (coefficient_nonneg hN'.le hK₀)
    (fun j _ => hw j) (fun j _ => augmentedPoissonAtom_hasSum hL hN' (hv j) K hK₀ hK₁)
    herror
  by_cases hs : 0 ≤ -((fwdDiff h)^[q] (fun v => poissonNormalizer L (N : ℝ) v /
        physicalPartition L N v) 0)
  · rw [max_eq_left hs]
    simpa only [one_div, one_mul, div_eq_mul_inv] using hbound
  · rwa [max_eq_right (le_of_not_ge hs), zero_div]

end D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
