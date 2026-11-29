/- GID: D5/S3/Quantum/Semigroups/WuRealResolventDifferentiation
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuRealResolventDifferentiation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed derivatives of the real resolvent and cubic CFC trace log. -/

import D5.S3.Quantum.Semigroups.WuRealTraceLogResolvent
import D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The ordered mixed derivative of Wu's combined real resolvent kernel. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

namespace WuRealResolventDifferentiation

open WuRealTraceLogResolvent (cubicResolventKernel cubicResolventKernel_eq_factored
  cubic_trace_log_resolvent)
open D5.S3.Divergence.AudenaertBinaryHolevoBound (inverse_shift_norm_bound)
open D5.S3.Divergence.LogDerivTrace (scalarKernel_integrable)

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

section Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def resolvent (A : Mat ι) (s : ℝ) : Mat ι := (A + s • 1)⁻¹

private def traceRe : Mat ι →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap

private theorem traceRe_apply (A : Mat ι) : traceRe A = A.trace.re := rfl

private def cubicFirst (A Y : Mat ι) : Mat ι :=
  Y * A * A + A * Y * A + A * A * Y

private def cubicSecond (A Y : Mat ι) : Mat ι :=
  Y * Y * A + Y * A * Y + A * Y * Y

private def wordTwo (R Y : Mat ι) : Mat ι := R * Y * R * Y * R

/-- The three positions of the distinguished insertion among two repeated insertions. -/
def orderedThird (R K Y : Mat ι) : Mat ι :=
  R * K * R * Y * R * Y * R + R * Y * R * K * R * Y * R + R * Y * R * Y * R * K * R

private def firstMatrix (A Y : Mat ι) (s : ℝ) : Mat ι :=
  (1 + s)⁻¹ • cubicFirst A Y - (Y * A + A * Y) + s • Y -
    s ^ 3 • (resolvent A s * Y * resolvent A s)

private def secondMatrix (A Y : Mat ι) (s : ℝ) : Mat ι :=
  (1 + s)⁻¹ • (2 • cubicSecond A Y) - 2 • (Y * Y) +
    s ^ 3 • (2 • wordTwo (resolvent A s) Y)

/-- The matrix integrand for the mixed derivative. Each position of `K` occurs twice
because the two `Y` insertions can be labeled in either order. -/
def thirdMatrix (A K Y : Mat ι) (s : ℝ) : Mat ι :=
  (1 + s)⁻¹ • (2 • cubicSecond K Y) - s ^ 3 • (2 • orderedThird (resolvent A s) K Y)

private theorem hasDerivAt_resolvent {a : ℝ → Mat ι} {x s : ℝ} {X : Mat ι}
    (ha : HasDerivAt a X x) (hu : IsUnit (a x + s • 1)) :
    HasDerivAt (fun b => resolvent (a b) s) (-(resolvent (a x) s * X * resolvent (a x) s)) x := by
  obtain ⟨u, hu⟩ := hu
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  convert! hi.comp_hasDerivAt x (ha.add_const (s • 1)) using 1 <;>
    simp [resolvent, Matrix.nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.coe_units_inv, hu, Function.comp_def]

private theorem div_cubic (A : Mat ι) (s : ℝ) (h : IsUnit (A + s • 1)) :
    A ^ 3 * resolvent A s = A ^ 2 - s • A + s ^ 2 • (1 : Mat ι) - s ^ 3 • resolvent A s := by
  let R := resolvent A s
  have hinv : (A + s • (1 : Mat ι)) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have h₁ : A * R = 1 - s • R := by
    rw [add_mul, Matrix.smul_mul, one_mul] at hinv
    exact eq_sub_of_add_eq hinv
  have h₂ : A * (A * R) = A - s • (1 : Mat ι) + s ^ 2 • R := by
    calc
      A * (A * R) = A * (1 - s • R) := congrArg (A * ·) h₁
      _ = A - s • (1 - s • R) := by rw [mul_sub, mul_one, Matrix.mul_smul, h₁]
      _ = _ := by
        simp only [smul_sub, smul_smul, pow_two s]
        abel
  calc
    A ^ 3 * R = A * (A * (A * R)) := by
      simp only [pow_three, mul_assoc]
    _ = _ := by
      rw [h₂]
      simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, h₁, smul_sub, smul_smul]
      rw [← pow_two A, ← pow_succ s 2]
      abel

private theorem hasDerivAt_cubic {a : ℝ → Mat ι} {x : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) :
    HasDerivAt (fun b => a b ^ 3) (cubicFirst (a x) Y) x := by
  convert (ha.mul ha).mul ha using 1
  · funext b
    simp only [pow_three, Pi.mul_apply, mul_assoc]
  · simp only [cubicFirst, add_mul, Pi.mul_apply]

private theorem hasDerivAt_cubicFirst {a : ℝ → Mat ι} {x : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) :
    HasDerivAt (fun b => cubicFirst (a b) Y) (2 • cubicSecond (a x) Y) x := by
  refine ((((ha.const_mul Y).mul ha).add ((ha.mul_const Y).mul ha)).add
    ((ha.mul ha).mul_const Y)).congr_deriv ?_
  simp only [cubicSecond, two_nsmul, add_mul]
  abel

private theorem hasDerivAt_cubicSecond {a : ℝ → Mat ι} {x : ℝ} {K : Mat ι}
    (ha : HasDerivAt a K x) (Y : Mat ι) :
    HasDerivAt (fun b => cubicSecond (a b) Y) (cubicSecond K Y) x :=
  ((ha.const_mul (Y * Y)).add ((ha.const_mul Y).mul_const Y)).add
    ((ha.mul_const Y).mul_const Y)

private theorem hasDerivAt_wordTwo {r : ℝ → Mat ι} {x : ℝ} {K Y : Mat ι}
    (hr : HasDerivAt r (-(r x * K * r x)) x) :
    HasDerivAt (fun b => wordTwo (r b) Y) (-orderedThird (r x) K Y) x := by
  refine ((((hr.mul_const Y).mul hr).mul_const Y).mul hr).congr_deriv ?_
  simp only [orderedThird, Pi.mul_apply]
  noncomm_ring

private theorem hasDerivAt_kernel_first {a : ℝ → Mat ι} {x s : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) (hu : IsUnit (a x + s • 1)) :
    HasDerivAt (fun b => cubicResolventKernel (a b) s) (firstMatrix (a x) Y s) x := by
  have hsq : HasDerivAt (fun b => a b ^ 2) (Y * a x + a x * Y) x := by
    have hfun : (fun b => a b ^ 2) = a * a := by
      funext b
      exact pow_two (a b)
    rw [hfun]
    exact ha.mul ha
  have hr := hasDerivAt_resolvent ha hu
  have hd := ((((hasDerivAt_cubic ha).const_smul (1 + s)⁻¹).sub hsq).add
    (ha.const_smul s)).sub_const (s ^ 2 • (1 : Mat ι))
  have hd' := (hd.add (hr.const_smul (s ^ 3))).congr_deriv
    (show _ = firstMatrix (a x) Y s by simp only [firstMatrix, smul_neg, sub_eq_add_neg])
  refine hd'.congr_of_eventuallyEq ?_
  have hunit : ∀ᶠ b in 𝓝 x, IsUnit (a b + s • 1) :=
    (ha.continuousAt.add continuousAt_const).eventually_mem (Units.isOpen.mem_nhds hu)
  filter_upwards [hunit] with b hb
  change (1 + s)⁻¹ • (a b ^ 3) - a b ^ 3 * resolvent (a b) s =
    (1 + s)⁻¹ • (a b ^ 3) - a b ^ 2 + s • a b - s ^ 2 • (1 : Mat ι) +
      s ^ 3 • resolvent (a b) s
  rw [div_cubic (a b) s hb]
  abel

private theorem hasDerivAt_first_second {a : ℝ → Mat ι} {x s : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) (hu : IsUnit (a x + s • 1)) :
    HasDerivAt (fun b => firstMatrix (a b) Y s) (secondMatrix (a x) Y s) x := by
  have hr := hasDerivAt_resolvent ha hu
  have hw := (hr.mul_const Y).mul hr
  have hsum := ((hasDerivAt_cubicFirst ha).const_smul (1 + s)⁻¹).sub
    ((ha.const_mul Y).add (ha.mul_const Y))
  refine ((hsum.add_const (s • Y)).sub (hw.const_smul (s ^ 3))).congr_deriv ?_
  have hword :
      -(resolvent (a x) s * Y * resolvent (a x) s) * Y * resolvent (a x) s +
        resolvent (a x) s * Y * -(resolvent (a x) s * Y * resolvent (a x) s) =
          -(2 • wordTwo (resolvent (a x) s) Y) := by
    simp only [wordTwo, two_nsmul]
    noncomm_ring
  simp only [hword, smul_neg, sub_neg_eq_add, secondMatrix, two_nsmul]

private theorem hasDerivAt_second_third {a : ℝ → Mat ι} {x s : ℝ} {K Y : Mat ι}
    (ha : HasDerivAt a K x) (hu : IsUnit (a x + s • 1)) :
    HasDerivAt (fun b => secondMatrix (a b) Y s) (thirdMatrix (a x) K Y s) x := by
  have hp := hasDerivAt_cubicSecond ha Y
  have hw := hasDerivAt_wordTwo (Y := Y) (hasDerivAt_resolvent ha hu)
  have hd := (((hp.add hp).const_smul (1 + s)⁻¹).sub_const (Y * Y + Y * Y)).add
    ((hw.add hw).const_smul (s ^ 3))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall ?_)
  · simp only [thirdMatrix, two_nsmul, ← neg_add, smul_neg, sub_eq_add_neg]
  · intro b
    simp only [secondMatrix, two_nsmul, Pi.add_apply, Pi.smul_apply]

private theorem hasDerivAt_affine (A X : Mat ι) (x : ℝ) :
    HasDerivAt (fun b : ℝ => A + b • X) X x := by
  simpa only [one_smul, id_eq] using (((hasDerivAt_id x).smul_const X).const_add A)

private theorem eventually_isUnit_affine {A X : Mat ι} {s : ℝ}
    (h : IsUnit (A + s • 1)) :
    ∀ᶠ b : ℝ in 𝓝 0, IsUnit (A + b • X + s • 1) := by
  have hcont : ContinuousAt (fun b : ℝ => A + b • X + s • 1) 0 :=
    (hasDerivAt_affine A X 0).continuousAt.add continuousAt_const
  change ∀ᶠ b : ℝ in 𝓝 0, A + b • X + s • 1 ∈ {B : Mat ι | IsUnit B}
  apply hcont.eventually_mem (s := {B : Mat ι | IsUnit B})
  apply Units.isOpen.mem_nhds
  change IsUnit (A + (0 : ℝ) • X + s • 1)
  simpa only [zero_smul, add_zero] using h

private theorem isUnit_shift {A : Mat ι} (hA : A.PosDef) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (A + s • 1) :=
  (hA.add_posSemidef (Matrix.PosSemidef.one.smul hs)).isUnit

/-- The derivative along `K` of two actual `Y` derivatives of the real trace kernel. -/
theorem hasDerivAt_kernel_mixed (A K Y : Mat ι) (s : ℝ) (h : IsUnit (A + s • 1)) :
    HasDerivAt (fun k : ℝ =>
      deriv (deriv fun y : ℝ => (cubicResolventKernel (A + k • K + y • Y) s).trace.re) 0)
      ((thirdMatrix A K Y s).trace.re) 0 := by
  have houter := hasDerivAt_affine A K 0
  have hunit : ∀ᶠ k in 𝓝 (0 : ℝ), IsUnit (A + k • K + s • 1) :=
    eventually_isUnit_affine h
  have hd := (traceRe (ι := ι)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_second_third (Y := Y) houter
      (by simpa only [zero_smul, add_zero] using h))
  have hd' : HasDerivAt (fun k : ℝ => (secondMatrix (A + k • K) Y s).trace.re)
      (thirdMatrix A K Y s).trace.re 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero, traceRe_apply] using hd
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [hunit] with k hk
  let B := A + k • K
  change deriv (deriv fun y : ℝ => (cubicResolventKernel (B + y • Y) s).trace.re) 0 =
    (secondMatrix B Y s).trace.re
  have hy := hasDerivAt_affine B Y 0
  have hyunit : ∀ᶠ y in 𝓝 (0 : ℝ), IsUnit (B + y • Y + s • 1) :=
    eventually_isUnit_affine hk
  have h2 := (traceRe (ι := ι)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_first_second hy (by simpa only [zero_smul, add_zero] using hk))
  have h2' : HasDerivAt (fun y : ℝ => (firstMatrix (B + y • Y) Y s).trace.re)
      (secondMatrix B Y s).trace.re 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero, traceRe_apply] using h2
  refine (h2'.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hyunit] with y hyu
  exact ((traceRe (ι := ι)).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_kernel_first (hasDerivAt_affine B Y y) hyu)).deriv

end Pointwise

section Factored

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def normalizedResolvent (A : Mat ι) (c s : ℝ) : Mat ι := (c + s) • resolvent A s

private def weight (c s : ℝ) : ℝ := (1 + s)⁻¹ * (c + s)⁻¹

private def polynomial (A : Mat ι) : Mat ι := A ^ 3 * (A - 1)

private def polynomialFirst (A X : Mat ι) : Mat ι :=
  cubicFirst A X * (A - 1) + A ^ 3 * X

private def polynomialSecond (A Y : Mat ι) : Mat ι :=
  (2 • cubicSecond A Y) * (A - 1) + 2 • (cubicFirst A Y * Y)

private def cubicMixed (A K Y : Mat ι) : Mat ι :=
  (Y * K * A + Y * A * K) + (K * Y * A + A * Y * K) + (K * A * Y + A * K * Y)

private def polynomialMixed (A K Y : Mat ι) : Mat ι :=
  cubicMixed A K Y * (A - 1) + cubicFirst A Y * K + cubicFirst A K * Y

private def polynomialThird (A K Y : Mat ι) : Mat ι :=
  (2 • cubicSecond K Y) * (A - 1) + (2 • cubicSecond A Y) * K +
    2 • (cubicMixed A K Y * Y)

private def inverseFirst (N X : Mat ι) : Mat ι := -(N * X * N)

private def inverseMixed (N K Y : Mat ι) : Mat ι :=
  N * K * N * Y * N + N * Y * N * K * N

private def factoredFirst (A N Y : Mat ι) (z : ℝ) : Mat ι :=
  polynomialFirst A Y * N + polynomial A * inverseFirst N (z • Y)

private def factoredSecond (A N Y : Mat ι) (z : ℝ) : Mat ι :=
  polynomialSecond A Y * N + 2 • (polynomialFirst A Y * inverseFirst N (z • Y)) +
    polynomial A * (2 • wordTwo N (z • Y))

private def factoredThird (A N K Y : Mat ι) (z : ℝ) : Mat ι :=
  (polynomialThird A K Y * N + polynomialSecond A Y * inverseFirst N (z • K)) +
    2 • (polynomialMixed A K Y * inverseFirst N (z • Y) +
      polynomialFirst A Y * inverseMixed N (z • K) (z • Y)) +
    (polynomialFirst A K * (2 • wordTwo N (z • Y)) +
      polynomial A * (-(2 • orderedThird N (z • K) (z • Y))))

private theorem hasDerivAt_normalized {a : ℝ → Mat ι} {x c s : ℝ} {X : Mat ι}
    (ha : HasDerivAt a X x) (hu : IsUnit (a x + s • 1)) (hcs : c + s ≠ 0) :
    HasDerivAt (fun b => normalizedResolvent (a b) c s)
      (inverseFirst (normalizedResolvent (a x) c s) ((c + s)⁻¹ • X)) x := by
  refine ((hasDerivAt_resolvent ha hu).const_smul (c + s)).congr_deriv ?_
  have hcancel :
      normalizedResolvent (a x) c s * ((c + s)⁻¹ • X) = resolvent (a x) s * X := by
    rw [normalizedResolvent, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hcs, one_smul]
  rw [inverseFirst, hcancel, normalizedResolvent, Matrix.mul_smul, smul_neg]

private theorem hasDerivAt_cubicMixed {a : ℝ → Mat ι} {x : ℝ} {K : Mat ι}
    (ha : HasDerivAt a K x) (Y : Mat ι) :
    HasDerivAt (fun b => cubicFirst (a b) Y) (cubicMixed (a x) K Y) x := by
  refine ((((ha.const_mul Y).mul ha).add ((ha.mul_const Y).mul ha)).add
    ((ha.mul ha).mul_const Y)).congr_deriv ?_
  simp only [cubicMixed, add_mul]

private theorem hasDerivAt_inverseFirst {r : ℝ → Mat ι} {x : ℝ} {K : Mat ι}
    (hr : HasDerivAt r (inverseFirst (r x) K) x) (Y : Mat ι) :
    HasDerivAt (fun b => inverseFirst (r b) Y) (inverseMixed (r x) K Y) x := by
  refine (((hr.mul_const Y).mul hr).neg).congr_deriv ?_
  unfold inverseFirst inverseMixed
  noncomm_ring

private theorem hasDerivAt_factoredFirst {a r : ℝ → Mat ι} {x z : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) (hr : HasDerivAt r (inverseFirst (r x) (z • Y)) x) :
    HasDerivAt (fun b => polynomial (a b) * r b) (factoredFirst (a x) (r x) Y z) x :=
  ((hasDerivAt_cubic ha).mul (ha.sub_const 1)).mul hr

private theorem hasDerivAt_factoredSecond {a r : ℝ → Mat ι} {x z : ℝ} {Y : Mat ι}
    (ha : HasDerivAt a Y x) (hr : HasDerivAt r (inverseFirst (r x) (z • Y)) x) :
    HasDerivAt (fun b => factoredFirst (a b) (r b) Y z)
      (factoredSecond (a x) (r x) Y z) x := by
  have hp := (hasDerivAt_cubic ha).mul (ha.sub_const 1)
  have hp' := (((hasDerivAt_cubicFirst ha).mul (ha.sub_const 1)).add
    ((hasDerivAt_cubic ha).mul_const Y)).congr_deriv
    (show _ = polynomialSecond (a x) Y by simp only [polynomialSecond, two_nsmul, add_assoc])
  have hr' := hasDerivAt_inverseFirst hr (z • Y)
  refine ((hp'.mul hr).add (hp.mul hr')).congr_deriv ?_
  simp only [factoredSecond, polynomial, polynomialFirst, inverseMixed, wordTwo, two_nsmul,
    Pi.add_apply, Pi.mul_apply, mul_add]
  abel

private theorem hasDerivAt_factoredThird {a r : ℝ → Mat ι} {x z : ℝ} {K Y : Mat ι}
    (ha : HasDerivAt a K x) (hr : HasDerivAt r (inverseFirst (r x) (z • K)) x) :
    HasDerivAt (fun b => factoredSecond (a b) (r b) Y z)
      (factoredThird (a x) (r x) K Y z) x := by
  have hc := hasDerivAt_cubic ha
  have hm := hasDerivAt_cubicMixed ha Y
  have hd := hasDerivAt_cubicSecond ha Y
  have hp := hc.mul (ha.sub_const 1)
  have hp' := ((hm.mul (ha.sub_const 1)).add (hc.mul_const Y)).congr_deriv
    (by rfl : _ = polynomialMixed (a x) K Y)
  have hmy := hm.mul_const Y
  have hp'' := ((hd.add hd).mul (ha.sub_const 1)).add (hmy.add hmy)
  have hr' := hasDerivAt_inverseFirst hr (z • Y)
  have hr'' := hasDerivAt_wordTwo (Y := z • Y) hr
  have hcross := hp'.mul hr'
  simp only [factoredSecond, polynomialSecond, two_nsmul]
  refine (((hp''.mul hr).add (hcross.add hcross)).add (hp.mul (hr''.add hr''))).congr_deriv ?_
  simp only [factoredThird, polynomialThird, polynomialSecond, polynomialFirst, polynomial,
    two_nsmul, Pi.add_apply, Pi.mul_apply, ← neg_add]

/-- Differentiating the factored kernel preserves the same two reciprocal factors at
all three orders. A spectral floor bounds the normalized resolvent used in this factorization. -/
private theorem factored_identities (A K Y : Mat ι) {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hA : A.PosDef) :
    let N := normalizedResolvent A c s
    let z := (c + s)⁻¹
    cubicResolventKernel A s = weight c s • (polynomial A * N) ∧
    firstMatrix A Y s = weight c s • factoredFirst A N Y z ∧
    secondMatrix A Y s = weight c s • factoredSecond A N Y z ∧
    thirdMatrix A K Y s = weight c s • factoredThird A N K Y z := by
  have hcs := (add_pos_of_pos_of_nonneg hc hs).ne'
  have hfactor (B : Mat ι) (hB : B.PosDef) :
      cubicResolventKernel B s = weight c s • (polynomial B * normalizedResolvent B c s) := by
    rw [cubicResolventKernel_eq_factored B hB hs]
    simp only [weight, polynomial, normalizedResolvent, resolvent, Matrix.mul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hcs, mul_one]
  -- Polynomial division and scalar normalization hold on the open set of shifted units.
  have hfactorUnit (B : Mat ι) (hB : IsUnit (B + s • 1)) :
      cubicResolventKernel B s = weight c s • (polynomial B * normalizedResolvent B c s) := by
    have hinv : (B + s • (1 : Mat ι)) * resolvent B s = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
    have hsub : B - 1 = (B + s • 1) - (1 + s) • (1 : Mat ι) := by
      rw [add_smul, one_smul, add_sub_add_right_eq_sub]
    have hq : (B - 1) * resolvent B s =
        1 - (1 + s) • resolvent B s := by
      rw [hsub, sub_mul, hinv, Matrix.smul_mul, one_mul]
    simp only [weight, normalizedResolvent, polynomial, Matrix.mul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hcs, mul_one]
    rw [hq, mul_sub, mul_one, Matrix.mul_smul, smul_sub, smul_smul,
      inv_mul_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one hs).ne', one_smul] <;> rfl
  have hfirst {B : Mat ι} (hB : IsUnit (B + s • 1)) :
      firstMatrix B Y s =
        weight c s • factoredFirst B (normalizedResolvent B c s) Y (c + s)⁻¹ := by
    have ha := hasDerivAt_affine B Y 0
    have hu : IsUnit (B + (0 : ℝ) • Y + s • 1) := by simpa only [zero_smul, add_zero] using hB
    have hr := hasDerivAt_normalized (c := c) ha hu hcs
    have hd := ((hasDerivAt_factoredFirst ha hr).const_smul (weight c s)).congr_of_eventuallyEq
      (show (fun b : ℝ => cubicResolventKernel (B + b • Y) s) =ᶠ[𝓝 (0 : ℝ)]
          (fun b => weight c s • (polynomial (B + b • Y) * normalizedResolvent (B + b • Y) c s)) from
        (eventually_isUnit_affine (X := Y) hB).mono fun b hb => hfactorUnit (B + b • Y) hb)
    simpa only [zero_smul, add_zero] using (hasDerivAt_kernel_first ha hu).unique hd
  have hsecond {B : Mat ι} (hB : IsUnit (B + s • 1)) :
      secondMatrix B Y s =
        weight c s • factoredSecond B (normalizedResolvent B c s) Y (c + s)⁻¹ := by
    have ha := hasDerivAt_affine B Y 0
    have hu : IsUnit (B + (0 : ℝ) • Y + s • 1) := by simpa only [zero_smul, add_zero] using hB
    have hr := hasDerivAt_normalized (c := c) ha hu hcs
    have hd := ((hasDerivAt_factoredSecond ha hr).const_smul (weight c s)).congr_of_eventuallyEq
      (show (fun b : ℝ => firstMatrix (B + b • Y) Y s) =ᶠ[𝓝 (0 : ℝ)]
          (fun b => weight c s • factoredFirst (B + b • Y) (normalizedResolvent (B + b • Y) c s)
            Y (c + s)⁻¹) from
        (eventually_isUnit_affine (X := Y) hB).mono fun _ hb => hfirst hb)
    simpa only [zero_smul, add_zero] using (hasDerivAt_first_second ha hu).unique hd
  have hAu := isUnit_shift hA hs
  refine ⟨hfactor A hA, hfirst hAu, hsecond hAu, ?_⟩
  have ha := hasDerivAt_affine A K 0
  have hu : IsUnit (A + (0 : ℝ) • K + s • 1) := by simpa only [zero_smul, add_zero] using hAu
  have hr := hasDerivAt_normalized (c := c) ha hu hcs
  have hd := ((hasDerivAt_factoredThird (Y := Y) ha hr).const_smul (weight c s)).congr_of_eventuallyEq
    (show (fun b : ℝ => secondMatrix (A + b • K) Y s) =ᶠ[𝓝 (0 : ℝ)]
        (fun b => weight c s • factoredSecond (A + b • K) (normalizedResolvent (A + b • K) c s)
          Y (c + s)⁻¹) from
      (eventually_isUnit_affine (X := K) hAu).mono fun _ hb => hsecond hb)
  simpa only [zero_smul, add_zero] using (hasDerivAt_second_third (Y := Y) ha hu).unique hd

end Factored

section Integral

variable {n : ℕ}

private theorem posDef_of_floor {A : Mat (Fin n)} {c : ℝ}
    (hc : 0 < c) (h : c • (1 : Mat (Fin n)) ≤ A) : A.PosDef :=
  ((IsStrictlyPositive.smul hc isStrictlyPositive_one).of_le h).posDef

private theorem continuousAt_resolvent_shift (A : Mat (Fin n)) (hA : A.PosDef)
    {s : ℝ} (hs : 0 ≤ s) : ContinuousAt (resolvent A) s := by
  have h := hasDerivAt_resolvent (s := 0) (hasDerivAt_affine A (1 : Mat (Fin n)) s)
    (by simpa only [zero_smul, add_zero] using isUnit_shift hA hs)
  change ContinuousAt (fun b : ℝ => (A + b • (1 : Mat (Fin n)))⁻¹) s
  simpa only [resolvent, zero_smul, add_zero] using h.continuousAt

private theorem weight_le {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    weight c s ≤ (1 + c) / (c + s) ^ 2 := by
  have hcs := add_pos_of_pos_of_nonneg hc hs
  have h1s := add_pos_of_pos_of_nonneg zero_lt_one hs
  have hratio : 1 / (1 + s) ≤ (1 + c) / (c + s) :=
    (div_le_div_iff₀ h1s hcs).2 (by nlinarith [mul_nonneg hc.le hs])
  rw [one_div, div_eq_mul_inv] at hratio
  calc
    weight c s ≤ ((1 + c) * (c + s)⁻¹) * (c + s)⁻¹ :=
      mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr hcs.le)
    _ = (1 + c) / (c + s) ^ 2 := by rw [div_eq_mul_inv, ← inv_pow, pow_two, mul_assoc]

private abbrev NormalizedParameters (n : ℕ) := Mat (Fin n) × Mat (Fin n) × ℝ

/-- The spectral floor bounds the normalized resolvent by one in operator norm.
Compactness is used only for the remaining continuous polynomial on bounded inputs. -/
private theorem normalized_bound {F : Mat (Fin n) → ℝ → ℝ}
    {p : NormalizedParameters n → ℝ} (hp : Continuous p) {c : ℝ} (hc : 0 < c) (L : ℝ)
    (hF : ∀ B : Mat (Fin n), B.PosDef → ∀ s : ℝ, 0 ≤ s →
      F B s = weight c s * p (B, normalizedResolvent B c s, (c + s)⁻¹)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Mat (Fin n), ‖B‖ ≤ L →
      c • (1 : Mat (Fin n)) ≤ B → ∀ s : ℝ, 0 ≤ s →
      ‖F B s‖ ≤ C * ((1 + c) / (c + s) ^ 2) := by
  let domain : Set (NormalizedParameters n) :=
    Metric.closedBall 0 L ×ˢ (Metric.closedBall 0 1 ×ˢ Icc 0 c⁻¹)
  have hcompact : IsCompact domain :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hp.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro B hB hfloor s hs
  have hcs := add_pos_of_pos_of_nonneg hc hs
  have hn : ‖normalizedResolvent B c s‖ ≤ 1 := by
    rw [normalizedResolvent, norm_smul, Real.norm_eq_abs, abs_of_pos hcs]
    exact (mul_le_mul_of_nonneg_left (inverse_shift_norm_bound B c s hc hs hfloor)
      hcs.le).trans_eq (mul_inv_cancel₀ hcs.ne')
  have hpoint : (B, normalizedResolvent B c s, (c + s)⁻¹) ∈ domain :=
    ⟨mem_closedBall_zero_iff.mpr hB, mem_closedBall_zero_iff.mpr hn,
      inv_nonneg.mpr hcs.le, (inv_le_inv₀ hcs hc).2 (by linarith)⟩
  have hval : ‖p (B, normalizedResolvent B c s, (c + s)⁻¹)‖ ≤ max C 0 :=
    (hC (mem_image_of_mem _ hpoint)).trans (le_max_left _ _)
  have hw : 0 ≤ weight c s := mul_nonneg (by positivity) (inv_nonneg.mpr hcs.le)
  rw [hF B (posDef_of_floor hc hfloor) s hs, norm_mul, Real.norm_eq_abs (weight c s),
    abs_of_nonneg hw]
  calc
    _ ≤ weight c s * max C 0 := mul_le_mul_of_nonneg_left hval hw
    _ ≤ max C 0 * ((1 + c) / (c + s) ^ 2) := by
      rw [mul_comm (weight c s)]
      exact mul_le_mul_of_nonneg_left (weight_le hc hs) (le_max_right _ _)

private theorem measurable_normalized {F : Mat (Fin n) → ℝ → ℝ}
    {p : NormalizedParameters n → ℝ} (hp : Continuous p) {c : ℝ} (hc : 0 < c)
    (hF : ∀ B : Mat (Fin n), B.PosDef → ∀ s : ℝ, 0 ≤ s →
      F B s = weight c s * p (B, normalizedResolvent B c s, (c + s)⁻¹))
    (B : Mat (Fin n)) (hB : B.PosDef) : AEStronglyMeasurable (F B) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro s hs
  have hs₀ : 0 < s := hs
  have hz : ContinuousAt (fun u : ℝ => (c + u)⁻¹) s :=
    (continuousAt_const.add continuousAt_id).inv₀ (add_pos hc hs₀).ne'
  have hw₁ : ContinuousAt (fun u : ℝ => (1 + u)⁻¹) s :=
    (continuousAt_const.add continuousAt_id).inv₀ (add_pos zero_lt_one hs₀).ne'
  have hn : ContinuousAt (normalizedResolvent B c) s :=
    (continuousAt_const.add continuousAt_id).smul (continuousAt_resolvent_shift B hB hs₀.le)
  have hv : ContinuousAt (fun u => p (B, normalizedResolvent B c u, (c + u)⁻¹)) s :=
    hp.continuousAt.comp (continuousAt_const.prodMk (hn.prodMk hz))
  exact ((hw₁.mul hz).mul hv).continuousWithinAt.congr
    (fun u hu => hF B hB u (show 0 < u from hu).le) (hF B hB s hs₀.le)

private theorem integrate_affine_kernel (A X : Mat (Fin n)) (x c : ℝ) (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 x, c • (1 : Mat (Fin n)) ≤ A + b • X)
    {F G : Mat (Fin n) → ℝ → ℝ} {p q : NormalizedParameters n → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hF : ∀ B : Mat (Fin n), B.PosDef → ∀ s : ℝ, 0 ≤ s →
      F B s = weight c s * p (B, normalizedResolvent B c s, (c + s)⁻¹))
    (hG : ∀ B : Mat (Fin n), B.PosDef → ∀ s : ℝ, 0 ≤ s →
      G B s = weight c s * q (B, normalizedResolvent B c s, (c + s)⁻¹))
    (hd : ∀ (b s : ℝ), (A + b • X).PosDef → 0 ≤ s →
      HasDerivAt (fun u : ℝ => F (A + u • X) s) (G (A + b • X) s) b) :
    IntegrableOn (G (A + x • X)) (Ioi 0) ∧
      HasDerivAt (fun b : ℝ => ∫ s in Ioi (0 : ℝ), F (A + b • X) s)
        (∫ s in Ioi (0 : ℝ), G (A + x • X) s) x := by
  let L := ‖A + x • X‖ + 1
  let U := {b : ℝ | c • (1 : Mat (Fin n)) ≤ A + b • X ∧ ‖A + b • X‖ < L}
  have hnorm : Continuous fun b : ℝ => ‖A + b • X‖ := by fun_prop
  have hU : U ∈ 𝓝 x := by
    have hlocal : {b : ℝ | ‖A + b • X‖ < L} ∈ 𝓝 x :=
      (isOpen_lt hnorm continuous_const).mem_nhds (by change ‖A + x • X‖ < L; dsimp [L]; linarith)
    exact hfloor.and hlocal
  have hx : c • (1 : Mat (Fin n)) ≤ A + x • X := (mem_of_mem_nhds hU).1
  obtain ⟨C₀, _, h₀⟩ := normalized_bound hp hc L hF
  obtain ⟨C₁, _, h₁⟩ := normalized_bound hq hc L hG
  have hbi (C : ℝ) :
      IntegrableOn (fun s : ℝ => C * ((1 + c) / (c + s) ^ 2)) (Ioi 0) := by
    have h := ((scalarKernel_integrable c hc).div_const c).const_mul (C * (1 + c))
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hcs := (add_pos hc (show 0 < s from hs)).ne'
    field_simp [hc.ne', hcs] <;> ring
  have hm : ∀ᶠ b in 𝓝 x, AEStronglyMeasurable (F (A + b • X)) (volume.restrict (Ioi 0)) :=
    hfloor.mono fun b hb => measurable_normalized hp hc hF _ (posDef_of_floor hc hb)
  have hi : IntegrableOn (F (A + x • X)) (Ioi 0) := by
    refine (hbi C₀).mono' (measurable_normalized hp hc hF _ (posDef_of_floor hc hx)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact h₀ _ (by dsimp [L]; linarith) hx s (show 0 < s from hs).le
  have hbd : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ b ∈ U,
      ‖G (A + b • X) s‖ ≤ C₁ * ((1 + c) / (c + s) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro b hb
    exact h₁ _ hb.2.le hb.1 _ (show 0 < s from hs).le
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ b ∈ U,
      HasDerivAt (fun u : ℝ => F (A + u • X) s) (G (A + b • X) s) b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro b hb
    exact hd b s (posDef_of_floor hc hb.1) (show 0 < s from hs).le
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hm hi
    (measurable_normalized hq hc hG _ (posDef_of_floor hc hx)) hbd (hbi C₁) hdiff

private def spectralTrace (A : Mat (Fin n)) : ℝ := ((3 : ℝ) • (A ^ 3 * CFC.log A)).trace.re

private def integralFirst (A Y : Mat (Fin n)) : ℝ :=
  3 * ∫ s in Ioi (0 : ℝ), (firstMatrix A Y s).trace.re

private def integralSecond (A Y : Mat (Fin n)) : ℝ :=
  3 * ∫ s in Ioi (0 : ℝ), (secondMatrix A Y s).trace.re

private theorem integrate_first_second (A Y : Mat (Fin n)) (x c : ℝ) (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 x, c • (1 : Mat (Fin n)) ≤ A + b • Y) :
    HasDerivAt (fun b : ℝ => spectralTrace (A + b • Y)) (integralFirst (A + x • Y) Y) x ∧
      HasDerivAt (fun b : ℝ => integralFirst (A + b • Y) Y) (integralSecond (A + x • Y) Y) x := by
  let p : NormalizedParameters n → ℝ := fun v => traceRe (polynomial v.1 * v.2.1)
  let q : NormalizedParameters n → ℝ := fun v => traceRe (factoredFirst v.1 v.2.1 Y v.2.2)
  let r : NormalizedParameters n → ℝ := fun v => traceRe (factoredSecond v.1 v.2.1 Y v.2.2)
  have hp : Continuous p := by dsimp only [p, polynomial]; fun_prop
  have hq : Continuous q := by
    dsimp only [q, factoredFirst, polynomialFirst, polynomial, cubicFirst, inverseFirst]
    fun_prop
  have hr : Continuous r := by
    dsimp only [r, factoredSecond, polynomialSecond, polynomialFirst, polynomial, cubicSecond,
      cubicFirst, inverseFirst, wordTwo]
    fun_prop
  have h₀ (B : Mat (Fin n)) (hB : B.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      traceRe (cubicResolventKernel B s) = weight c s * p (B, normalizedResolvent B c s, (c + s)⁻¹) := by
    rw [(factored_identities B Y Y hc hs hB).1, map_smul] <;> rfl
  have h₁ (B : Mat (Fin n)) (hB : B.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      traceRe (firstMatrix B Y s) = weight c s * q (B, normalizedResolvent B c s, (c + s)⁻¹) := by
    rw [(factored_identities B Y Y hc hs hB).2.1, map_smul] <;> rfl
  have h₂ (B : Mat (Fin n)) (hB : B.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      traceRe (secondMatrix B Y s) = weight c s * r (B, normalizedResolvent B c s, (c + s)⁻¹) := by
    rw [(factored_identities B Y Y hc hs hB).2.2.1, map_smul] <;> rfl
  have d₁ := (integrate_affine_kernel A Y x c hc hfloor hp hq h₀ h₁
    (fun b s hb hs => (traceRe (ι := Fin n)).hasFDerivAt.comp_hasDerivAt b
      (hasDerivAt_kernel_first (hasDerivAt_affine A Y b) (isUnit_shift hb hs)))).2
  have d₂ := (integrate_affine_kernel A Y x c hc hfloor hq hr h₁ h₂
    (fun b s hb hs => (traceRe (ι := Fin n)).hasFDerivAt.comp_hasDerivAt b
      (hasDerivAt_first_second (hasDerivAt_affine A Y b) (isUnit_shift hb hs)))).2
  refine ⟨(d₁.const_mul 3).congr_of_eventuallyEq ?_, d₂.const_mul 3⟩
  filter_upwards [hfloor] with b hb
  exact congrArg Complex.re (cubic_trace_log_resolvent _ (posDef_of_floor hc hb)).2.2

private theorem integrate_third (A K Y : Mat (Fin n)) (x c : ℝ) (hc : 0 < c)
    (hfloor : ∀ᶠ b : ℝ in 𝓝 x, c • (1 : Mat (Fin n)) ≤ A + b • K) :
    IntegrableOn (fun s : ℝ => (thirdMatrix (A + x • K) K Y s).trace.re) (Ioi 0) ∧
      HasDerivAt (fun b : ℝ => integralSecond (A + b • K) Y)
        (3 * ∫ s in Ioi (0 : ℝ), (thirdMatrix (A + x • K) K Y s).trace.re) x := by
  let p : NormalizedParameters n → ℝ := fun v => traceRe (factoredSecond v.1 v.2.1 Y v.2.2)
  let q : NormalizedParameters n → ℝ := fun v => traceRe (factoredThird v.1 v.2.1 K Y v.2.2)
  have hp : Continuous p := by
    dsimp only [p, factoredSecond, polynomialSecond, polynomialFirst, polynomial, cubicSecond,
      cubicFirst, inverseFirst, wordTwo]
    fun_prop
  have hq : Continuous q := by
    dsimp only [q, factoredThird, polynomialThird, polynomialSecond, polynomialMixed, polynomialFirst,
      polynomial, cubicSecond, cubicMixed, cubicFirst, inverseFirst, inverseMixed, wordTwo, orderedThird]
    fun_prop
  have h₂ (B : Mat (Fin n)) (hB : B.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      traceRe (secondMatrix B Y s) = weight c s * p (B, normalizedResolvent B c s, (c + s)⁻¹) := by
    rw [(factored_identities B K Y hc hs hB).2.2.1, map_smul] <;> rfl
  have h₃ (B : Mat (Fin n)) (hB : B.PosDef) (s : ℝ) (hs : 0 ≤ s) :
      traceRe (thirdMatrix B K Y s) = weight c s * q (B, normalizedResolvent B c s, (c + s)⁻¹) := by
    rw [(factored_identities B K Y hc hs hB).2.2.2, map_smul] <;> rfl
  obtain ⟨hi, hd⟩ := integrate_affine_kernel A K x c hc hfloor hp hq h₂ h₃
    (fun b s hb hs => (traceRe (ι := Fin n)).hasFDerivAt.comp_hasDerivAt b
      (hasDerivAt_second_third (Y := Y) (hasDerivAt_affine A K b) (isUnit_shift hb hs)))
  exact ⟨hi, hd.const_mul 3⟩

set_option maxHeartbeats 450000 in
/-- The mixed third derivative of the actual cubic CFC trace log on the real affine
plane spanned by the two physical insertions. The lower bound is local on this plane. -/
theorem hasDerivAt_cubic_trace_log_mixed (A K Y : Mat (Fin n)) {c : ℝ} (hc : 0 < c)
    (hfloor : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      c • (1 : Mat (Fin n)) ≤ A + p.1 • K + p.2 • Y) :
    IntegrableOn (fun s : ℝ => (thirdMatrix A K Y s).trace.re) (Ioi 0) ∧
    HasDerivAt
      (fun k : ℝ => deriv (deriv fun y : ℝ =>
        ((3 : ℝ) • ((A + k • K + y • Y) ^ 3 * CFC.log (A + k • K + y • Y))).trace.re) 0)
      (3 * ∫ s in Ioi (0 : ℝ), (thirdMatrix A K Y s).trace.re) 0 := by
  let floorRegion : Set (ℝ × ℝ) := {p | c • (1 : Mat (Fin n)) ≤ A + p.1 • K + p.2 • Y}
  have hregion : floorRegion ∈ 𝓝 (0, 0) := hfloor
  obtain ⟨U, hU, hOpen, horigin⟩ := mem_nhds_iff.mp hregion
  have floor_of_mem {k y : ℝ} (h : (k, y) ∈ U) :
      c • (1 : Mat (Fin n)) ≤ A + k • K + y • Y :=
    show (k, y) ∈ floorRegion from hU h
  have hKnear : ∀ᶠ k : ℝ in 𝓝 0, (k, (0 : ℝ)) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem
      (hOpen.mem_nhds horigin)
  have hKfloor : ∀ᶠ k : ℝ in 𝓝 0, c • (1 : Mat (Fin n)) ≤ A + k • K := by
    filter_upwards [hKnear] with k hk
    simpa only [zero_smul, add_zero] using floor_of_mem hk
  have hYfloor {k y : ℝ} (hky : (k, y) ∈ U) :
      ∀ᶠ u : ℝ in 𝓝 y, c • (1 : Mat (Fin n)) ≤ A + k • K + u • Y :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hOpen.mem_nhds hky)).mono fun _ hu => floor_of_mem hu
  obtain ⟨hi, hd⟩ := integrate_third A K Y 0 c hc hKfloor
  simp only [zero_smul, add_zero] at hi hd
  refine ⟨hi, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hKnear] with k hk
  have h₂ := (integrate_first_second (A + k • K) Y 0 c hc (hYfloor hk)).2
  simp only [zero_smul, add_zero] at h₂
  refine (h₂.congr_of_eventuallyEq ?_).deriv
  have hnear : ∀ᶠ y : ℝ in 𝓝 0, (k, y) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hOpen.mem_nhds hk)
  filter_upwards [hnear] with y hy
  exact (integrate_first_second (A + k • K) Y y c hc (hYfloor hy)).1.deriv

end Integral

section ColdBase

open D5.S3.Quantum.Semigroups.WuUniformGibbsWeightedCubic (M weightedSq)
open D5.S3.Quantum.Semigroups.WuRealWeightedResolvent
  (realResolventWord norm_trace_realResolventWord_small)

private abbrev ColdMat := D5.S3.Quantum.Semigroups.WuCubicOperatorBridge.Mat

private theorem realResolventWord_three (t s : ℝ) (X₀ X₁ X₂ : ColdMat) :
    let R := resolvent (M t (1 : ColdMat)) s
    realResolventWord t s ![X₀, X₁, X₂] = R * M t X₀ * R * M t X₁ * R * M t X₂ * R := by
  have hR : (s • (1 : ColdMat) + M t 1)⁻¹ = resolvent (M t (1 : ColdMat)) s := by
    rw [resolvent, add_comm]
  simp [realResolventWord, hR, List.ofFn_succ, mul_assoc]

/-- At the cold base, the three ordered words in the mixed derivative use the same
marked-weight estimate as the terms of the real resolvent expansion. -/
theorem norm_trace_orderedThird_cold_small {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (K Y : ColdMat) :
    s ^ 3 * ‖(orderedThird (resolvent (M t (1 : ColdMat)) s) (M t K) (M t Y)).trace‖ ≤
      48 * (s + t)⁻¹ * weightedSq t Y * ‖K‖ := by
  have h₀ := norm_trace_realResolventWord_small (by decide : 3 ≤ 3) ht ht1 hs hs1
    (![K, Y, Y] : Fin 3 → ColdMat) Y (a := 1) (b := 2) (by decide) (by simp) (by simp)
  have h₁ := norm_trace_realResolventWord_small (by decide : 3 ≤ 3) ht ht1 hs hs1
    (![Y, K, Y] : Fin 3 → ColdMat) Y (a := 0) (b := 2) (by decide) (by simp) (by simp)
  have h₂ := norm_trace_realResolventWord_small (by decide : 3 ≤ 3) ht ht1 hs hs1
    (![Y, Y, K] : Fin 3 → ColdMat) Y (a := 0) (b := 1) (by decide) (by simp) (by simp)
  have e₀ : (Finset.univ.erase (1 : Fin 3)).erase 2 = {0} := by decide
  have e₁ : (Finset.univ.erase (0 : Fin 3)).erase 2 = {1} := by decide
  have e₂ : (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} := by decide
  norm_num [e₀, e₁, e₂] at h₀ h₁ h₂
  let w₀ := (realResolventWord t s ![K, Y, Y]).trace
  let w₁ := (realResolventWord t s ![Y, K, Y]).trace
  let w₂ := (realResolventWord t s ![Y, Y, K]).trace
  have hsum : (orderedThird (resolvent (M t (1 : ColdMat)) s) (M t K) (M t Y)).trace =
      w₀ + w₁ + w₂ := by
    simp only [w₀, w₁, w₂, realResolventWord_three, orderedThird, Matrix.trace_add]
  rw [hsum]
  calc
    _ ≤ s ^ 3 * (‖w₀‖ + ‖w₁‖ + ‖w₂‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (pow_nonneg hs _)
    _ = s ^ 3 * ‖w₀‖ + s ^ 3 * ‖w₁‖ + s ^ 3 * ‖w₂‖ := by ring
    _ ≤ _ := by
      dsimp only [w₀, w₁, w₂]
      nlinarith only [h₀, h₁, h₂]

end ColdBase

end WuRealResolventDifferentiation
