/- GID: D5/S3/Quantum/Information/RecordWriting/ThreeRecordBathDisplacement
   generality: I
   mirror-B: none(waiver:included-in-sharp-three-record-cost-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Log-density control for shared-rate baths and a majority readout construction. -/

import D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
The finite-step log-density estimate on an oriented matching. The pair index
can have any positive finite cardinality. The two endpoint profiles are in
the same uniform-density tube. Norms are ordinary Euclidean norms.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.Quantum.Information.RecordWriting.LocalBathLogDisplacement

variable {ι : Type*} [Fintype ι]

/-- View a finite real profile in its Euclidean norm. -/
private def l2 (f : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 f

private def mean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

private def center (f : ι → ℝ) (i : ι) : ℝ := f i - mean f

private theorem l2_sq (f : ι → ℝ) : ‖l2 f‖ ^ 2 = ∑ i, f i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (l2 f)

private theorem sq_bound_of_abs_bound {a b C : ℝ} (hC : 0 ≤ C) (h : |a| ≤ C * |b|) :
    a ^ 2 ≤ C ^ 2 * b ^ 2 := by
  have hs := (sq_le_sq₀ (abs_nonneg a) (mul_nonneg hC (abs_nonneg b))).2 h
  simpa only [mul_pow, sq_abs] using hs

private theorem l2_le_of_abs_le {f g : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C * |g i|) : ‖l2 f‖ ≤ C * ‖l2 g‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  rw [mul_pow, l2_sq, l2_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => sq_bound_of_abs_bound hC (h i)

private theorem sum_center [Nonempty ι] (f : ι → ℝ) : (∑ i, center f i) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι).ne'
  simp only [center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mean]
  field_simp [hn] <;> ring

private theorem center_sub (f g : ι → ℝ) :
    center (fun i => f i - g i) = fun i => center f i - center g i := by
  funext i
  simp only [center, mean, Finset.sum_sub_distrib, sub_div]
  ring

private theorem center_mul (r : ℝ) (f : ι → ℝ) :
    center (fun i => r * f i) = fun i => r * center f i := by
  funext i
  simp only [center, mean, ← Finset.mul_sum]
  ring

private theorem l2_center_pythagorean [Nonempty ι] (f : ι → ℝ) :
    ‖l2 f‖ ^ 2 = ‖l2 (center f)‖ ^ 2 + ‖l2 (fun _ : ι => mean f)‖ ^ 2 := by
  simp only [l2_sq]
  have hexpand (i : ι) :
      f i ^ 2 = center f i ^ 2 + mean f ^ 2 + (2 * mean f) * center f i := by
    unfold center
    ring
  calc
    _ = ∑ i, (center f i ^ 2 + mean f ^ 2 + (2 * mean f) * center f i) :=
      Finset.sum_congr rfl (fun i _ => hexpand i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_center, mul_zero, add_zero]

private theorem norm_center_le [Nonempty ι] (f : ι → ℝ) : ‖l2 (center f)‖ ≤ ‖l2 f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [l2_center_pythagorean f]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem norm_mean_le [Nonempty ι] (f : ι → ℝ) :
    ‖l2 (fun _ : ι => mean f)‖ ≤ ‖l2 f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [l2_center_pythagorean f]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The exact sum-of-squares identity for centered profiles. -/
private theorem pairwise_sq_sum [Nonempty ι] (f : ι → ℝ) :
    (∑ i, ∑ j, (f i - f j) ^ 2) = 2 * (Fintype.card ι : ℝ) * ‖l2 (center f)‖ ^ 2 := by
  have hinner (i : ι) : (∑ j, (f i - f j) ^ 2) =
      (Fintype.card ι : ℝ) * center f i ^ 2 + ∑ j, center f j ^ 2 := by
    have hexpand (j : ι) : (f i - f j) ^ 2 =
        center f i ^ 2 + center f j ^ 2 - (2 * center f i) * center f j := by
      unfold center
      ring
    simp_rw [hexpand]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_center, mul_zero, sub_zero]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hinner]
  rw [l2_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Pairwise difference bounds pass to centered Euclidean norms with the same constant. -/
private theorem norm_center_le_of_pairwise [Nonempty ι] {f g : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, |f i - f j| ≤ C * |g i - g j|) :
    ‖l2 (center f)‖ ≤ C * ‖l2 (center g)‖ := by
  have hn : 0 < 2 * (Fintype.card ι : ℝ) := by
    have hcard : 0 < (Fintype.card ι : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    positivity
  have hs : (∑ i, ∑ j, (f i - f j) ^ 2) ≤ C ^ 2 * (∑ i, ∑ j, (g i - g j) ^ 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => sq_bound_of_abs_bound hC (h i j)
  rw [pairwise_sq_sum f, pairwise_sq_sum g] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ C ^ 2 * (2 * (Fintype.card ι : ℝ) * ‖l2 (center g)‖ ^ 2) := hs
    _ = _ := by ring

private def logRemainder (x : ℝ) : ℝ := Real.log (1 + x) - x

private def contrastRemainder (x : ℝ) : ℝ :=
  (Real.log (1 + x) - Real.log (1 - x)) / 2 - x

private theorem hasDerivAt_logOne_add {x : ℝ} (h : 0 < 1 + x) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 + x)⁻¹ x := by
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_log h.ne').comp x ((hasDerivAt_id' x).const_add 1)

private theorem hasDerivAt_logOne_sub {x : ℝ} (h : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
  simpa only [Function.comp_def, mul_neg, mul_one] using
    (Real.hasDerivAt_log h.ne').comp x ((hasDerivAt_id' x).const_sub 1)

/-- Mean-value bound for the log minus the identity on the density tube. -/
private theorem logRemainder_lipschitz {β x y : ℝ} (hβ : β < 1) (hx : |x| ≤ β) (hy : |y| ≤ β) :
    |logRemainder x - logRemainder y| ≤ β / (1 - β) * |x - y| := by
  let D (a : ℝ) := -a / (1 + a)
  have hderiv (a : ℝ) (ha : a ∈ Set.Icc (-β) β) :
      HasDerivWithinAt logRemainder (D a) (Set.Icc (-β) β) a := by
    have hpos : 0 < 1 + a := by linarith only [hβ, ha.1]
    have heq : (1 + a)⁻¹ - 1 = D a := by
      dsimp [D]
      field_simp [hpos.ne'] <;> ring
    rw [← heq]
    exact ((hasDerivAt_logOne_add hpos).sub (hasDerivAt_id' a)).hasDerivWithinAt
  have hbound (a : ℝ) (ha : a ∈ Set.Icc (-β) β) : ‖D a‖ ≤ β / (1 - β) := by
    have hpos : 0 < 1 + a := by linarith only [hβ, ha.1]
    rw [Real.norm_eq_abs]
    change |(-a) / (1 + a)| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hpos]
    calc
      _ ≤ β / (1 + a) := div_le_div_of_nonneg_right (abs_le.2 ha) hpos.le
      _ ≤ _ := div_le_div_of_nonneg_left ((abs_nonneg x).trans hx) (by linarith)
        (by linarith only [ha.1])
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
      (abs_le.1 hy) (abs_le.1 hx)

/-- The derivative of the log half-odds minus the normalized contrast is
`u ^ 2 / (1 - u ^ 2)` throughout the tube. -/
private theorem contrastRemainder_lipschitz {β x y : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hx : |x| ≤ β) (hy : |y| ≤ β) :
    |contrastRemainder x - contrastRemainder y| ≤ β ^ 2 / (1 - β ^ 2) * |x - y| := by
  let D (a : ℝ) := a ^ 2 / (1 - a ^ 2)
  have hderiv (a : ℝ) (ha : a ∈ Set.Icc (-β) β) :
      HasDerivWithinAt contrastRemainder (D a) (Set.Icc (-β) β) a := by
    have hp : 0 < 1 + a := by linarith only [hβ, ha.1]
    have hm : 0 < 1 - a := by linarith only [hβ, ha.2]
    have hden : 0 < 1 - a ^ 2 := by
      nlinarith only [mul_pos hp hm]
    have heq : ((1 + a)⁻¹ - (-(1 - a)⁻¹)) / 2 - 1 = D a := by
      dsimp [D]
      field_simp [hp.ne', hm.ne', hden.ne'] <;> ring
    rw [← heq]
    exact ((((hasDerivAt_logOne_add hp).sub (hasDerivAt_logOne_sub hm)).div_const 2).sub
      (hasDerivAt_id' a)).hasDerivWithinAt
  have hbden : 0 < 1 - β ^ 2 := by
    nlinarith only [mul_pos (show 0 < 1 - β by linarith) (show 0 < 1 + β by linarith)]
  have hbound (a : ℝ) (ha : a ∈ Set.Icc (-β) β) : ‖D a‖ ≤ β ^ 2 / (1 - β ^ 2) := by
    have hsq : a ^ 2 ≤ β ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg a) hβ₀).2 (abs_le.2 ha)
    have haden : 0 < 1 - a ^ 2 := by linarith only [hsq, hbden]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg a) haden.le)]
    exact (div_le_div_of_nonneg_right hsq haden.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg β) hbden (by linarith only [hsq]))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
      (abs_le.1 hy) (abs_le.1 hx)

/-- The centered nonlinear contrast error is controlled by the actual
normalized current. The shared bias cancels from every pairwise difference. -/
private theorem norm_rate_center_contrast_error_le [Nonempty ι] {β t r : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β < 1) (hr : 0 ≤ r) (u g : ι → ℝ) (hu : ∀ i, |u i| ≤ β)
    (hg : ∀ i, g i = t - r * u i) :
    ‖l2 (fun i => r * center (fun j => contrastRemainder (u j)) i)‖ ≤
      β ^ 2 / (1 - β ^ 2) * ‖l2 g‖ := by
  let C := β ^ 2 / (1 - β ^ 2)
  have hden : 0 < 1 - β ^ 2 := by
    nlinarith only [mul_pos (show 0 < 1 - β by linarith) (show 0 < 1 + β by linarith)]
  have hC : 0 ≤ C := div_nonneg (sq_nonneg β) hden.le
  have hpoint (i j : ι) :
      |r * contrastRemainder (u i) - r * contrastRemainder (u j)| ≤ C * |g i - g j| := by
    have hd : g i - g j = -(r * (u i - u j)) := by
      rw [hg i, hg j]
      ring
    rw [← mul_sub, abs_mul, abs_of_nonneg hr, hd, abs_neg, abs_mul, abs_of_nonneg hr]
    calc
      _ ≤ r * (C * |u i - u j|) :=
        mul_le_mul_of_nonneg_left (contrastRemainder_lipschitz hβ₀ hβ (hu i) (hu j)) hr
      _ = _ := by ring
  rw [← center_mul]
  exact (norm_center_le_of_pairwise hC hpoint).trans
    (mul_le_mul_of_nonneg_left (norm_center_le g) hC)

private abbrev PairProfile (ι : Type*) := Bool × ι → ℝ

/-- The pair current as opposite displacements of the two endpoints. -/
private def signed (w : ι → ℝ) (k : Bool × ι) : ℝ := if k.1 then w k.2 else -w k.2

private theorem norm_signed (w : ι → ℝ) : ‖l2 (signed w)‖ = Real.sqrt 2 * ‖l2 w‖ := by
  have hs : ‖l2 (signed w)‖ ^ 2 = (Real.sqrt 2 * ‖l2 w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), l2_sq, l2_sq,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [signed, Bool.false_eq_true, if_false, if_true, neg_sq]
    rw [← two_mul]
  have hleft : 0 ≤ ‖l2 (signed w)‖ := norm_nonneg _
  have hright : 0 ≤ Real.sqrt 2 * ‖l2 w‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact le_antisymm ((sq_le_sq₀ hleft hright).1 hs.le) ((sq_le_sq₀ hright hleft).1 hs.ge)

private theorem norm_signed_le {f g : ι → ℝ} {C : ℝ}
    (h : ‖l2 f‖ ≤ C * ‖l2 g‖) : ‖l2 (signed f)‖ ≤ C * ‖l2 (signed g)‖ := by
  rw [norm_signed, norm_signed]
  calc
    _ ≤ Real.sqrt 2 * (C * ‖l2 g‖) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem norm_add_profiles_le {κ : Type*} [Fintype κ] (f g : κ → ℝ) :
    ‖l2 (fun i => f i + g i)‖ ≤ ‖l2 f‖ + ‖l2 g‖ :=
  norm_add_le (l2 f) (l2 g)

/-- Half the oriented difference of the two endpoint values. -/
private def halfGap (x : PairProfile ι) (i : ι) : ℝ := (x (true, i) - x (false, i)) / 2

/-- The average density of the two endpoints, before subtracting one. -/
private def pairDensity (x : PairProfile ι) (i : ι) : ℝ := 1 + (x (true, i) + x (false, i)) / 2

private def pairContrast (x : PairProfile ι) (i : ι) : ℝ := halfGap x i / pairDensity x i

private def centeredLog {κ : Type*} [Fintype κ] (x : κ → ℝ) : κ → ℝ :=
  center (fun k => Real.log (1 + x k))

/-- The pair-antisymmetric component with its uniform pair mode removed. -/
private def reducedPairPart (y : PairProfile ι) : PairProfile ι := signed (center (halfGap y))

private def normalizedCurrent (x : PairProfile ι) (t r : ℝ) (i : ι) : ℝ := t - r * pairContrast x i

private theorem pairDensity_bounds {x : PairProfile ι} {β : ℝ} (hx : ∀ k, |x k| ≤ β)
    (i : ι) : 1 - β ≤ pairDensity x i ∧ pairDensity x i ≤ 1 + β := by
  have hp := abs_le.1 (hx (true, i))
  have hm := abs_le.1 (hx (false, i))
  unfold pairDensity
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

private theorem pairContrast_abs_le {x : PairProfile ι} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β < 1) (hx : ∀ k, |x k| ≤ β) (i : ι) : |pairContrast x i| ≤ β := by
  have hm : 0 < pairDensity x i := lt_of_lt_of_le (by linarith) (pairDensity_bounds hx i).1
  have hp := abs_le.1 (hx (true, i))
  have hn := abs_le.1 (hx (false, i))
  have hmβ : 0 ≤ 1 - β := by linarith
  have hpβ : 0 ≤ 1 + β := by linarith
  apply abs_le.2
  constructor
  · change -β ≤ halfGap x i / pairDensity x i
    apply (le_div_iff₀ hm).2
    unfold halfGap pairDensity
    nlinarith only [mul_le_mul_of_nonneg_left hn.2 hmβ, mul_le_mul_of_nonneg_left hp.1 hpβ]
  · change halfGap x i / pairDensity x i ≤ β
    apply (div_le_iff₀ hm).2
    unfold halfGap pairDensity
    nlinarith only [mul_le_mul_of_nonneg_left hp.2 hmβ, mul_le_mul_of_nonneg_left hn.1 hpβ]

/-- Centering the whole log profile leaves every log half-gap unchanged. -/
private theorem log_halfGap_sub_pairContrast {x : PairProfile ι} {β : ℝ} (hβ : β < 1)
    (hx : ∀ k, |x k| ≤ β) (i : ι) :
    halfGap (centeredLog x) i - pairContrast x i = contrastRemainder (pairContrast x i) := by
  have hm : 0 < pairDensity x i := lt_of_lt_of_le (by linarith) (pairDensity_bounds hx i).1
  have hp : 0 < 1 + x (true, i) := by linarith only [hβ, (abs_le.1 (hx (true, i))).1]
  have hn : 0 < 1 + x (false, i) := by linarith only [hβ, (abs_le.1 (hx (false, i))).1]
  have heplus : 1 + pairContrast x i = (1 + x (true, i)) / pairDensity x i := by
    unfold pairContrast
    field_simp [hm.ne'] <;> unfold halfGap pairDensity <;> ring
  have heminus : 1 - pairContrast x i = (1 + x (false, i)) / pairDensity x i := by
    unfold pairContrast
    field_simp [hm.ne'] <;> unfold halfGap pairDensity <;> ring
  rw [contrastRemainder, heplus, heminus, Real.log_div hp.ne' hm.ne', Real.log_div hn.ne' hm.ne']
  unfold halfGap centeredLog center
  ring

private theorem sum_signed (w : ι → ℝ) : ∑ k : Bool × ι, signed w k = 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [signed, Finset.sum_neg_distrib]

/-- The finite log increment differs from the displacement by the Lipschitz
bound for log minus the identity. Centering is a contraction. -/
private theorem norm_centered_log_increment_error_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 1) (x x' Δ : κ → ℝ)
    (hx : ∀ k, |x k| ≤ β) (hx' : ∀ k, |x' k| ≤ β)
    (hΔ : ∀ k, x' k - x k = Δ k) (hsum : ∑ k, Δ k = 0) :
    ‖l2 (fun k => centeredLog x' k - centeredLog x k - Δ k)‖ ≤
      β / (1 - β) * ‖l2 Δ‖ := by
  let R : κ → ℝ := fun k => logRemainder (x' k) - logRemainder (x k)
  have hcenterΔ : center Δ = Δ := by
    funext k
    simp [center, mean, hsum]
  have hR : R =
      fun k => (Real.log (1 + x' k) - Real.log (1 + x k)) - Δ k := by
    funext k
    dsimp [R, logRemainder]
    rw [← hΔ k]
    ring
  have heq :
      center R = fun k => centeredLog x' k - centeredLog x k - Δ k := by
    rw [hR, center_sub, center_sub, hcenterΔ] <;> rfl
  rw [← heq]
  exact (norm_center_le R).trans (l2_le_of_abs_le (div_nonneg hβ₀ (by linarith)) (fun k => by
    change |logRemainder (x' k) - logRemainder (x k)| ≤ _
    rw [← hΔ k]
    exact logRemainder_lipschitz hβ (hx' k) (hx k)))

/-- Endpoint reconstruction for a density deviation of total sum zero. -/
private theorem norm_centeredLog_sub_le {β : ℝ} [Nonempty ι] (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ β) (hsum : ∑ i, x i = 0) :
    ‖l2 (fun i => centeredLog x i - x i)‖ ≤ β / (1 - β) * ‖l2 x‖ := by
  have hzero : centeredLog (fun _ : ι => (0 : ℝ)) = fun _ => 0 := by
    funext i
    simp [centeredLog, center, mean]
  have h := norm_centered_log_increment_error_le hβ₀ hβ (fun _ => 0) x x
    (fun _ => by simpa only [abs_zero] using hβ₀) hx (fun _ => sub_zero _) hsum
  simpa only [hzero, sub_zero] using h

/-- The error in the discrete update with homogeneous part `I - r Q` and
injection `mean(g) s`. Here `Q` is `reducedPairPart`. -/
private def stepError (x x' : PairProfile ι) (t r : ℝ) : PairProfile ι :=
  fun k => centeredLog x' k - centeredLog x k -
    (signed (fun _ : ι => mean (normalizedCurrent x t r)) k -
      r * reducedPairPart (centeredLog x) k)

/-- Actual finite-step displacement bound. The statement allows every
nonnegative rate sum, including the full stochastic interval `[0, 2]`.
The first bound controls the shared-mode injection in joint Euclidean norm. -/
private theorem norm_stepError_le [Nonempty ι] {β t r : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hr : 0 ≤ r) (x x' : PairProfile ι) (w : ι → ℝ)
    (hx : ∀ k, |x k| ≤ β) (hx' : ∀ k, |x' k| ≤ β)
    (hΔ : ∀ k, x' k - x k = signed w k)
    (hw : ∀ i, w i = pairDensity x i * normalizedCurrent x t r i) :
    ‖l2 (signed (fun _ : ι => mean (normalizedCurrent x t r)))‖ ≤
      (1 / (1 - β)) * ‖l2 (fun k => x' k - x k)‖ ∧
    ‖l2 (stepError x x' t r)‖ ≤
      (2 * (β / (1 - β)) + (β ^ 2 / (1 - β ^ 2)) / (1 - β)) *
        ‖l2 (fun k => x' k - x k)‖ := by
  let g := normalizedCurrent x t r
  let u := pairContrast x
  let z := halfGap (centeredLog x)
  let E : ι → ℝ := fun i => r * center (fun j => contrastRemainder (u j)) i
  let A : PairProfile ι := fun k => centeredLog x' k - centeredLog x k - signed w k
  let L := β / (1 - β)
  let K := β ^ 2 / (1 - β ^ 2)
  have hb : 0 < 1 - β := by linarith
  have hL : 0 ≤ L := div_nonneg hβ₀ hb.le
  have hK : 0 ≤ K := by
    have hden : 0 < 1 - β ^ 2 := by
      nlinarith only [mul_pos hb (show 0 < 1 + β by linarith)]
    exact div_nonneg (sq_nonneg β) hden.le
  have hprofile : (fun k => x' k - x k) = signed w := funext hΔ
  rw [hprofile]
  have hgp (i : ι) : |g i| ≤ (1 / (1 - β)) * |w i| := by
    rw [one_div, inv_mul_eq_div]
    apply (le_div_iff₀ hb).2
    have hd := pairDensity_bounds hx i
    have hm : 0 < pairDensity x i := hb.trans_le hd.1
    rw [hw i, abs_mul, abs_of_pos hm]
    calc
      _ = (1 - β) * |g i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd.1 (abs_nonneg _)
  have hg := l2_le_of_abs_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hb.le) hgp
  constructor
  · exact norm_signed_le ((norm_mean_le g).trans hg)
  have hwp (i : ι) : |w i - g i| ≤ L * |w i| := by
    have hd := pairDensity_bounds hx i
    have hdabs : |pairDensity x i - 1| ≤ β :=
      abs_le.2 ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
    have hdiff : w i - g i = (pairDensity x i - 1) * g i := by
      change w i - normalizedCurrent x t r i =
        (pairDensity x i - 1) * normalizedCurrent x t r i
      rw [hw i]
      ring
    rw [hdiff, abs_mul]
    calc
      _ ≤ β * |g i| := mul_le_mul_of_nonneg_right hdabs (abs_nonneg _)
      _ ≤ β * ((1 / (1 - β)) * |w i|) := mul_le_mul_of_nonneg_left (hgp i) hβ₀
      _ = _ := by dsimp [L]; ring
  have hwg := norm_signed_le (l2_le_of_abs_le hL hwp)
  have hE := norm_signed_le (norm_rate_center_contrast_error_le hβ₀ hβ hr u g
    (pairContrast_abs_le hβ₀ hβ hx) (fun _ => rfl))
  have hA : ‖l2 A‖ ≤ L * ‖l2 (signed w)‖ :=
    norm_centered_log_increment_error_le hβ₀ hβ x x' (signed w) hx hx' hΔ (sum_signed w)
  have hcenter : center g = fun i => -(r * center u i) := by
    change center (fun i => t - r * u i) = _
    rw [center_sub, center_mul]
    have ht : center (fun _ : ι => t) = fun _ => 0 := by
      have hn : (Fintype.card ι : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι).ne'
      funext i
      simp only [center, mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn] <;> ring
    simp only [ht, zero_sub]
  have hEpoint (i : ι) : E i = r * (center z i - center u i) := by
    have hz : (fun j => contrastRemainder (u j)) = fun j => z j - u j :=
      funext (fun j => (log_halfGap_sub_pairContrast hβ hx j).symm)
    dsimp only [E]
    rw [hz, center_sub]
  have hgpoint (i : ι) : g i = mean g - r * center u i := by
    have hi := congrFun hcenter i
    change g i - mean g = -(r * center u i) at hi
    linarith only [hi]
  have herr : stepError x x' t r =
      fun k => A k + (signed (fun i => w i - g i) k + signed E k) := by
    funext k
    rcases k with ⟨b, i⟩
    have hgi := hgpoint i
    have hei := hEpoint i
    cases b <;>
      simp only [stepError, A, reducedPairPart, signed, Bool.false_eq_true, if_false, if_true]
    · change _ - (-mean g - r * -center z i) =
        _ + (-(w i - g i) + -E i)
      rw [hei, hgi]
      ring
    · change _ - (mean g - r * center z i) = _ + (w i - g i + E i)
      rw [hei, hgi]
      ring
  rw [herr]
  calc
    _ ≤ ‖l2 A‖ + ‖l2 (signed (fun i => w i - g i))‖ + ‖l2 (signed E)‖ := by
      calc
        _ ≤ ‖l2 A‖ + ‖l2 (fun k => signed (fun i => w i - g i) k + signed E k)‖ :=
          norm_add_profiles_le _ _
        _ ≤ ‖l2 A‖ + (‖l2 (signed (fun i => w i - g i))‖ + ‖l2 (signed E)‖) :=
          add_le_add_right (norm_add_profiles_le _ _) _
        _ = _ := by ring
    _ ≤ L * ‖l2 (signed w)‖ + L * ‖l2 (signed w)‖ +
        K * ((1 / (1 - β)) * ‖l2 (signed w)‖) :=
      add_le_add (add_le_add hA hwg) (hE.trans
        (mul_le_mul_of_nonneg_left (norm_signed_le hg) hK))
    _ = _ := by dsimp [L, K]; ring

section Cube

open LocalBathWeakRecording (Point Fiber Rates dimension endpoint current generator)
open TwoRegister (Law)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The density deviation in the oriented pair coordinates of the pinned bath model. -/
private def bathProfile (i : κ) (p : Law (Point κ)) : PairProfile (Fiber i) :=
  fun k => dimension κ * p.mass (endpoint i k.1 k.2) - 1

private theorem current_eq_density_mul_normalizedCurrent (i : κ) (rates : Rates)
    (p : Law (Point κ)) (y : Fiber i)
    (hm : 0 < pairDensity (bathProfile i p) y) :
    dimension κ * current i rates.up rates.down p y =
      pairDensity (bathProfile i p) y *
        normalizedCurrent (bathProfile i p) (rates.up - rates.down) (rates.up + rates.down) y := by
  unfold normalizedCurrent pairContrast
  field_simp [hm.ne'] <;> unfold pairDensity halfGap bathProfile current <;> ring

/-- The displacement identity and bound applied directly to a scheduled
step of the pinned stochastic bath. -/
private theorem norm_bath_stepError_le (i : κ) (rates : Rates) (p : Law (Point κ)) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hx : ∀ k, |bathProfile i p k| ≤ β)
    (hx' : ∀ k, |bathProfile i (rates.apply i p) k| ≤ β) :
    let x := bathProfile i p
    let x' := bathProfile i (rates.apply i p)
    let t := rates.up - rates.down
    let r := rates.up + rates.down
    ‖l2 (signed (fun _ : Fiber i => mean (normalizedCurrent x t r)))‖ ≤
      (1 / (1 - β)) * ‖l2 (fun k => x' k - x k)‖ ∧
    ‖l2 (stepError x x' t r)‖ ≤
      (2 * (β / (1 - β)) + (β ^ 2 / (1 - β ^ 2)) / (1 - β)) *
        ‖l2 (fun k => x' k - x k)‖ := by
  letI : Nonempty (Fiber i) := ⟨fun _ => false⟩
  let w (y : Fiber i) := dimension κ * current i rates.up rates.down p y
  change
    ‖l2 (signed (fun _ : Fiber i => mean (normalizedCurrent (bathProfile i p)
      (rates.up - rates.down) (rates.up + rates.down))))‖ ≤ _ ∧
    ‖l2 (stepError (bathProfile i p) (bathProfile i (rates.apply i p))
      (rates.up - rates.down) (rates.up + rates.down))‖ ≤ _
  apply norm_stepError_le hβ₀ hβ (add_nonneg rates.up_nonneg rates.down_nonneg)
    (bathProfile i p) (bathProfile i (rates.apply i p)) w hx hx'
  · rintro ⟨b, y⟩
    calc
      _ = dimension κ * ((rates.apply i p).mass (endpoint i b y) -
          p.mass (endpoint i b y)) := by unfold bathProfile; ring
      _ = dimension κ * generator i rates.up rates.down p (endpoint i b y) := by
        rw [rates.apply_sub]
      _ = signed w (b, y) := by
        cases b <;> simp [generator, endpoint, signed, w]
  · intro y
    exact current_eq_density_mul_normalizedCurrent i rates p y
      ((show 0 < 1 - β by linarith).trans_le (pairDensity_bounds hx y).1)

end Cube

end D5.S3.Quantum.Information.RecordWriting.LocalBathLogDisplacement

end

/-! The majority readout witness for three binary records in the finite
scheduled local-bath model of Chung's Section VIII. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators Topology
open Filter

namespace D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

open TwoRegister (Law)

private def cubeTuple : Point (Fin 3) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun z := ![z.1, z.2.1, z.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨a, b, c⟩
    rfl

private theorem cube_sum (f : Point (Fin 3) → ℝ) :
    (∑ x, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← cubeTuple.symm.sum_comp f]
  simp only [Fintype.sum_prod_type] <;> rfl

private def majorityGate : Equiv.Perm (Point (Fin 3)) :=
  cubeTuple.symm.permCongr (Equiv.swap (true, false, false) (false, true, true))

private def majority (x : Point (Fin 3)) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

private theorem majorityGate_bit (x : Point (Fin 3)) :
    majorityGate.symm x 0 = majority x := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := cubeTuple.symm.surjective x
  cases a <;> cases b <;> cases c <;> decide

private theorem cube_card : Fintype.card (Point (Fin 3)) = 8 := by
  rw [Fintype.card_congr cubeTuple] <;> norm_num [Fintype.card_prod, Fintype.card_bool]

private theorem firstFiber_card : Fintype.card (Fiber (0 : Fin 3)) = 4 := by
  have h : Fintype.card (Point (Fin 3)) = 2 * Fintype.card (Fiber (0 : Fin 3)) := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using
      Fintype.card_congr (Equiv.piSplitAt (0 : Fin 3) (fun _ => Bool))
  rw [cube_card] at h
  omega

private theorem uniform_mass_three (x : Point (Fin 3)) :
    (uniform : Law (Point (Fin 3))).mass x = 1 / 8 := by
  norm_num [uniform, dimension, cube_card]

private def majorityRates (s : ℝ) (hs : |s| < 1) : Rates where
  up := (1 + s) / 2
  down := (1 - s) / 2
  up_nonneg := by linarith [(abs_lt.mp hs).1]
  down_nonneg := by linarith [(abs_lt.mp hs).2]
  up_le_one := by linarith [(abs_lt.mp hs).2]
  down_le_one := by linarith [(abs_lt.mp hs).1]

private def majorityBranch (s : ℝ) (hs : |s| < 1) :
    Protocol (uniform : Law (Point (Fin 3))) :=
  let r := majorityRates s hs
  .bath uniform 0 r (logCharge 0 r.up r.down uniform)
    (logCharge_fluxBound 0 r.up_nonneg r.down_nonneg uniform (by
      intro y
      simp only [uniform_mass_three]
      have hu : 0 < r.up := by
        change 0 < (1 + s) / 2
        linarith [(abs_lt.mp hs).1]
      have hd : 0 < r.down := by
        change 0 < (1 - s) / 2
        linarith [(abs_lt.mp hs).2]
      have h₈ : (0 : ℝ) < 1 / 8 := by norm_num
      exact iff_of_false (mul_pos hu h₈).ne' (mul_pos hd h₈).ne'))
    (.gate majorityGate .stop)

private theorem majorityBranch_current (s : ℝ) (hs : |s| < 1) (y : Fiber (0 : Fin 3)) :
    current 0 (majorityRates s hs).up (majorityRates s hs).down uniform y = s / 8 := by
  simp only [current, uniform_mass_three, majorityRates]
  ring

private theorem majorityBranch_mass (s : ℝ) (hs : |s| < 1) (x : Point (Fin 3)) :
    (majorityBranch s hs).final.mass x =
      if majority x then (1 + s) / 8 else (1 - s) / 8 := by
  change ((majorityRates s hs).apply 0 uniform).mass (majorityGate.symm x) = _
  simp only [Rates.apply, generator, majorityBranch_current, uniform_mass_three]
  change (1 / 8 : ℝ) + (if majorityGate.symm x 0 then s / 8 else -(s / 8)) = _
  rw [majorityGate_bit]
  cases majority x <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ring

private theorem majorityBranch_activity (s : ℝ) (hs : |s| < 1) :
    (majorityBranch s hs).activity = 1 / 2 := by
  have h (y : Fiber (0 : Fin 3)) :
      edgeActivity 0 (majorityRates s hs).up (majorityRates s hs).down uniform y = 1 / 8 := by
    simp only [edgeActivity, uniform_mass_three, majorityRates]
    ring
  norm_num [majorityBranch, Protocol.activity, h, Finset.sum_const, Finset.card_univ,
    firstFiber_card, nsmul_eq_mul]

private theorem majorityBranch_entropy (s : ℝ) (hs : |s| < 1) :
    (majorityBranch s hs).entropy = (s / 2) * Real.log ((1 + s) / (1 - s)) := by
  have hRatio :
      ((1 + s) / 2 * (1 / 8 : ℝ)) / ((1 - s) / 2 * (1 / 8)) = (1 + s) / (1 - s) := by
    have hne : 1 - s ≠ 0 := by linarith [(abs_lt.mp hs).2]
    field_simp [hne] <;> ring
  have h (y : Fiber (0 : Fin 3)) :
      logCharge 0 (majorityRates s hs).up (majorityRates s hs).down uniform y =
        (s / 8) * Real.log ((1 + s) / (1 - s)) := by
    rw [logCharge, majorityBranch_current]
    simp only [uniform_mass_three, majorityRates, hRatio]
  simp only [majorityBranch, Protocol.entropy, add_zero, h, Finset.sum_const, Finset.card_univ,
    firstFiber_card, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem majorityBranch_bitMass (s : ℝ) (hs : |s| < 1) (i : Fin 3) (b : Bool) :
    (∑ x, if x i = b then (majorityBranch s hs).final.mass x else 0) =
      (1 + (if b then s / 2 else -(s / 2))) / 2 := by
  rw [cube_sum]
  fin_cases i <;> cases b <;>
    simp [Fintype.sum_bool, majorityBranch_mass, majority, Matrix.cons_val_two] <;> ring

private theorem sum_of_guesses (f : Point (Fin 3) → ℝ) (i : Fin 3) (guess : Bool → Bool) :
    (∑ x, if guess (x i) then f x else 0) =
      (if guess false then (∑ x, if x i = false then f x else 0) else 0) +
      (if guess true then (∑ x, if x i = true then f x else 0) else 0) := by
  calc
    _ = ∑ x, ((if guess false then (if x i = false then f x else 0) else 0) +
        (if guess true then (if x i = true then f x else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      cases hx : x i <;> simp [hx]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      cases hf : guess false <;> cases ht : guess true <;> simp [hf, ht]

private theorem majorityBranch_readout (t : ℝ) (ht : |t| < 1) (hn : |(-t)| < 1)
    (i : Fin 3) (guess : Bool → Bool) :
    readoutError (majorityBranch t ht).final (majorityBranch (-t) hn).final i guess =
      ((if guess false then (1 - t / 2) / 2 else (1 + t / 2) / 2) +
        (if guess true then (1 + t / 2) / 2 else (1 - t / 2) / 2)) / 2 := by
  have hneg :
      (∑ x, if guess (x i) then 0 else (majorityBranch (-t) hn).final.mass x) =
        ∑ x, if !(guess (x i)) then (majorityBranch (-t) hn).final.mass x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    cases guess (x i) <;> rfl
  rw [readoutError, hneg, sum_of_guesses _ i guess, sum_of_guesses _ i (fun b => !(guess b))]
  simp only [majorityBranch_bitMass, Bool.false_eq_true, if_false, if_true]
  cases hf : guess false <;> cases ht' : guess true <;> simp [hf, ht'] <;> ring

/-- One shared-rate bath from uniform in each branch, with opposing bias
2*m, followed by the common swap of 100 and 011. Each true-bit marginal
has contrast m, and guessing the opposite bit attains the Bayes error.
The bath charge is the input flux-affinity charge. -/
private theorem three_record_majority_log_witness {m : ℝ} (hm : 0 < m) (hm' : m < 1 / 2) :
    ∃ p₀ p₁ : Protocol (uniform : Law (Point (Fin 3))),
      productCost p₀ p₁ = (2 * m / 4) * Real.log ((1 + 2 * m) / (1 - 2 * m)) ∧
      ∀ i : Fin 3,
        (∑ x, if x i = true then p₀.final.mass x else 0) = (1 + m) / 2 ∧
        (∑ x, if x i = true then p₁.final.mass x else 0) = (1 - m) / 2 ∧
        readoutError p₀.final p₁.final i (fun b => !b) = (1 - m) / 2 ∧
        ∀ guess, (1 - m) / 2 ≤ readoutError p₀.final p₁.final i guess := by
  let t := 2 * m
  have ht : |t| < 1 := by
    apply abs_lt.mpr
    dsimp only [t]
    exact ⟨by linarith, by linarith⟩
  have hn : |(-t)| < 1 := by simpa only [abs_neg] using ht
  have htm : t / 2 = m := by dsimp only [t]; ring
  have hlog :
      Real.log ((1 + -t) / (1 - -t)) = -Real.log ((1 + t) / (1 - t)) := by
    have hp : 1 + t ≠ 0 := by linarith [(abs_lt.mp ht).1]
    have hq : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
    rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring,
      Real.log_div hq hp, Real.log_div hp hq]
    ring
  refine ⟨majorityBranch t ht, majorityBranch (-t) hn, ?_, ?_⟩
  · simp only [productCost, majorityBranch_activity, majorityBranch_entropy, hlog]
    change _ = (t / 4) * Real.log ((1 + t) / (1 - t))
    ring
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [majorityBranch_bitMass, if_true, htm]
    · simp only [majorityBranch_bitMass, if_true]
      linarith only [htm]
    · rw [majorityBranch_readout]
      simp [htm] <;> ring
    · intro guess
      rw [majorityBranch_readout]
      cases hf : guess false <;> cases htrue : guess true <;>
        simp [hf, htrue, htm] <;> linarith

/-- The normalized cost of the majority witness tends to two at zero contrast. -/
private theorem three_record_majority_log_cost_ratio_tendsto :
    Tendsto (fun m : ℝ =>
        ((2 * m / 4) * Real.log ((1 + 2 * m) / (1 - 2 * m))) / m ^ 2)
      (𝓝[>] 0) (𝓝 2) := by
  have hlin := (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hone := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have hp : HasDerivAt (fun m : ℝ => Real.log (1 + 2 * m)) 2 0 := by
    simpa using (hone.add hlin).log (by norm_num)
  have hq : HasDerivAt (fun m : ℝ => Real.log (1 - 2 * m)) (-2) 0 := by
    simpa using (hone.sub hlin).log (by norm_num)
  have hd : HasDerivAt (fun m : ℝ => Real.log (1 + 2 * m) - Real.log (1 - 2 * m)) 4 0 := by
    simpa only [Pi.sub_def, show (2 : ℝ) - (-2) = 4 by norm_num] using hp.sub hq
  have hs : Tendsto (fun m : ℝ => m⁻¹ * (Real.log (1 + 2 * m) - Real.log (1 - 2 * m)))
      (𝓝[>] 0) (𝓝 4) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
  have hhalf : Tendsto (fun m : ℝ =>
      (1 / 2 : ℝ) * (m⁻¹ * (Real.log (1 + 2 * m) - Real.log (1 - 2 * m))))
      (𝓝[>] 0) (𝓝 2) := by
    simpa only [show (1 / 2 : ℝ) * 4 = 2 by norm_num] using hs.const_mul (1 / 2 : ℝ)
  refine hhalf.congr' ?_
  have hpos : ∀ᶠ m : ℝ in 𝓝[>] 0, m ∈ Set.Ioi 0 := self_mem_nhdsWithin
  have hlt : ∀ᶠ m : ℝ in 𝓝[>] 0, m < 1 / 2 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hlt] with m hm hm'
  have hm₀ : 0 < m := hm
  have hne : m ≠ 0 := hm₀.ne'
  have hplus : 1 + 2 * m ≠ 0 := by linarith
  have hminus : 1 - 2 * m ≠ 0 := by linarith
  rw [Real.log_div hplus hminus]
  field_simp [hne] <;> ring

end D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

end
