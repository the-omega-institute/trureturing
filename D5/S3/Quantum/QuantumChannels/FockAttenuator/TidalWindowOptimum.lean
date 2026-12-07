/- GID: D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum
   generality: G
   mirror-B: D5/B/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: []
   utility: none
   digest: The exact thermal threshold is strictly convex and attains a unique minimum on every positive capped window. -/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set

namespace D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum

noncomputable section

def transmission (A x : ℝ) : ℝ := A * x ^ 2 * Real.exp (-x)

def occupation (B x : ℝ) : ℝ := B * (1 - Real.exp (-x))

def threshold (A B x : ℝ) : ℝ :=
  occupation B x * (1 + occupation B x - transmission A x) / transmission A x

private def numerator (B x : ℝ) : ℝ :=
  (1 + B) * Real.exp x + B * Real.exp (-x) - (1 + 2 * B)

private def numerator' (B x : ℝ) : ℝ :=
  (1 + B) * Real.exp x - B * Real.exp (-x)

private def numerator'' (B x : ℝ) : ℝ :=
  (1 + B) * Real.exp x + B * Real.exp (-x)

private def secondNumerator (B x : ℝ) : ℝ :=
  x ^ 2 * numerator'' B x - 4 * x * numerator' B x + 6 * numerator B x

private def expanded (A B x : ℝ) : ℝ :=
  B / A * (numerator B x / x ^ 2) - B + B * Real.exp (-x)

private theorem threshold_eq_expanded (A B x : ℝ) (hA : A ≠ 0) (hx : x ≠ 0) :
    threshold A B x = expanded A B x := by
  unfold threshold occupation transmission expanded numerator
  rw [Real.exp_neg]
  field_simp [hA, hx, (Real.exp_pos x).ne']
  ring

private theorem exp_neg_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg

private theorem numerator_hasDerivAt (B x : ℝ) :
    HasDerivAt (numerator B) (numerator' B x) x := by
  convert (((Real.hasDerivAt_exp x).const_mul (1 + B)).add
    ((exp_neg_hasDerivAt x).const_mul B)).sub_const (1 + 2 * B) using 1
  · funext t
    rfl
  · change (1 + B) * Real.exp x - B * Real.exp (-x) =
      (1 + B) * Real.exp x + B * -Real.exp (-x)
    ring

private theorem numerator'_hasDerivAt (B x : ℝ) :
    HasDerivAt (numerator' B) (numerator'' B x) x := by
  convert ((Real.hasDerivAt_exp x).const_mul (1 + B)).sub
    ((exp_neg_hasDerivAt x).const_mul B) using 1
  · funext t
    rfl
  · change (1 + B) * Real.exp x + B * Real.exp (-x) =
      (1 + B) * Real.exp x - B * -Real.exp (-x)
    ring

private theorem numerator''_hasDerivAt (B x : ℝ) :
    HasDerivAt (numerator'' B) (numerator' B x) x := by
  convert ((Real.hasDerivAt_exp x).const_mul (1 + B)).add
    ((exp_neg_hasDerivAt x).const_mul B) using 1
  · funext t
    rfl
  · change (1 + B) * Real.exp x - B * Real.exp (-x) =
      (1 + B) * Real.exp x + B * -Real.exp (-x)
    ring

private def positiveTerm (x : ℝ) : ℝ := Real.exp x * (x ^ 2 - 2 * x + 2)

private def symmetricTerm (x : ℝ) : ℝ := positiveTerm x - positiveTerm (-x)

private theorem positiveTerm_hasDerivAt (x : ℝ) :
    HasDerivAt positiveTerm (x ^ 2 * Real.exp x) x := by
  convert (Real.hasDerivAt_exp x).mul
    ((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 2)).add_const 2)
    using 1
  · funext t
    rfl
  · simp only [id_eq, Pi.pow_apply, Pi.sub_apply, Nat.cast_ofNat]
    ring

private theorem symmetricTerm_hasDerivAt (t : ℝ) :
    HasDerivAt symmetricTerm (t ^ 2 * Real.exp t + t ^ 2 * Real.exp (-t)) t := by
  convert (positiveTerm_hasDerivAt t).sub
    ((positiveTerm_hasDerivAt (-t)).comp t (hasDerivAt_id t).neg) using 1
  · funext u
    rfl
  · simp

private theorem symmetricTerm_pos {x : ℝ} (hx : 0 < x) : 0 < symmetricTerm x := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (f := symmetricTerm)
    (fun t _ => (symmetricTerm_hasDerivAt t).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(symmetricTerm_hasDerivAt t).deriv]
      exact add_pos (mul_pos (sq_pos_of_pos ht) (Real.exp_pos _))
        (mul_pos (sq_pos_of_pos ht) (Real.exp_pos _)))
  simpa [symmetricTerm] using hmono (show 0 ∈ Ici (0 : ℝ) by simp) hx.le hx

private theorem secondNumerator_hasDerivAt (B x : ℝ) :
    HasDerivAt (secondNumerator B) (positiveTerm x + B * symmetricTerm x) x := by
  convert ((((hasDerivAt_id x).pow 2).mul (numerator''_hasDerivAt B x)).sub
    (((hasDerivAt_id x).mul (numerator'_hasDerivAt B x)).const_mul 4)).add
    ((numerator_hasDerivAt B x).const_mul 6) using 1
  · funext t
    simp only [secondNumerator, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    ring
  · simp only [positiveTerm, symmetricTerm, numerator', numerator'', id_eq, Pi.pow_apply,
      Nat.cast_ofNat, neg_sq]
    ring

private theorem secondNumerator_pos {B x : ℝ} (hB : 0 < B) (hx : 0 < x) :
    0 < secondNumerator B x := by
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) (f := secondNumerator B)
    (fun t _ => (secondNumerator_hasDerivAt B t).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(secondNumerator_hasDerivAt B t).deriv]
      apply add_pos
      · unfold positiveTerm
        apply mul_pos (Real.exp_pos _)
        nlinarith [sq_nonneg (t - 1)]
      · exact mul_pos hB (symmetricTerm_pos ht))
  have hzero : secondNumerator B 0 = 0 := by
    simp [secondNumerator, numerator]
    ring
  rw [← hzero]
  exact hmono (by simp) hx.le hx

private def firstQuotientNumerator (B x : ℝ) : ℝ :=
  x * numerator' B x - 2 * numerator B x

private theorem quotient_hasDerivAt (B x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => numerator B t / t ^ 2)
      (firstQuotientNumerator B x / x ^ 3) x := by
  convert (numerator_hasDerivAt B x).div ((hasDerivAt_id x).pow 2)
    (pow_ne_zero _ hx) using 1
  · funext t
    rfl
  · simp only [firstQuotientNumerator, id_eq, Pi.pow_apply, Nat.cast_ofNat]
    field_simp [hx]
    ring

private theorem firstQuotientNumerator_hasDerivAt (B x : ℝ) :
    HasDerivAt (firstQuotientNumerator B) (x * numerator'' B x - numerator' B x) x := by
  convert ((hasDerivAt_id x).mul (numerator'_hasDerivAt B x)).sub
    ((numerator_hasDerivAt B x).const_mul 2) using 1
  · funext t
    rfl
  · simp only [id_eq]
    ring

private theorem firstQuotient_hasDerivAt (B x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => firstQuotientNumerator B t / t ^ 3)
      (secondNumerator B x / x ^ 4) x := by
  convert (firstQuotientNumerator_hasDerivAt B x).div ((hasDerivAt_id x).pow 3)
    (pow_ne_zero _ hx) using 1
  · funext t
    rfl
  · simp only [firstQuotientNumerator, secondNumerator, id_eq, Pi.pow_apply, Nat.cast_ofNat]
    field_simp [hx]
    ring

private def expanded' (A B x : ℝ) : ℝ :=
  B / A * (firstQuotientNumerator B x / x ^ 3) - B * Real.exp (-x)

private theorem expanded_hasDerivAt (A B x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (expanded A B) (expanded' A B x) x := by
  convert (((quotient_hasDerivAt B x hx).const_mul (B / A)).sub_const B).add
    ((exp_neg_hasDerivAt x).const_mul B) using 1
  · funext t
    rfl
  · change B / A * (firstQuotientNumerator B x / x ^ 3) - B * Real.exp (-x) = _
    ring

private theorem expanded'_hasDerivAt (A B x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (expanded' A B)
      (B / A * (secondNumerator B x / x ^ 4) + B * Real.exp (-x)) x := by
  convert ((firstQuotient_hasDerivAt B x hx).const_mul (B / A)).sub
    ((exp_neg_hasDerivAt x).const_mul B) using 1
  · funext t
    rfl
  · ring

private theorem expanded_second_deriv_pos {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < x) :
    0 < deriv (deriv (expanded A B)) x := by
  have hlocal : deriv (expanded A B) =ᶠ[nhds x] expanded' A B :=
    by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
      exact (expanded_hasDerivAt A B t ht.ne').deriv
  rw [hlocal.deriv_eq, (expanded'_hasDerivAt A B x hx.ne').deriv]
  exact add_pos (mul_pos (div_pos hB hA)
    (div_pos (secondNumerator_pos hB hx) (pow_pos hx _))) (mul_pos hB (Real.exp_pos _))

/-- The exact single-rail thermal threshold is strictly convex in the positive pulse length. -/
private theorem threshold_strictConvexOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictConvexOn ℝ (Ioi 0) (threshold A B) := by
  have hc : StrictConvexOn ℝ (Ioi 0) (expanded A B) :=
    strictConvexOn_of_deriv2_pos' (convex_Ioi _) (fun x hx =>
      (expanded_hasDerivAt A B x (ne_of_gt hx)).continuousAt.continuousWithinAt)
      (fun _ hx => expanded_second_deriv_pos hA hB hx)
  refine ⟨hc.1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  rw [threshold_eq_expanded A B x hA.ne' (ne_of_gt hx),
    threshold_eq_expanded A B y hA.ne' (ne_of_gt hy),
    threshold_eq_expanded A B _ hA.ne'
      (ne_of_gt (hc.1 hx hy ha.le hb.le hab))]
  exact hc.2 hx hy hxy ha hb hab

private theorem threshold_lower_bound {A B x : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : 0 < x) :
    B / A / x - B ≤ threshold A B x := by
  have hsym : 0 ≤ Real.exp x + Real.exp (-x) - 2 := by
    linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
  have hn : x ≤ numerator B x := by
    unfold numerator
    nlinarith [Real.add_one_le_exp x, mul_nonneg hB.le hsym]
  have hdiv : 1 / x ≤ numerator B x / x ^ 2 := by
    calc
      1 / x = x / x ^ 2 := by
        field_simp [hx.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hn (sq_nonneg x)
  rw [threshold_eq_expanded A B x hA.ne' hx.ne']
  have hscaled := mul_le_mul_of_nonneg_left hdiv (div_pos hB hA).le
  rw [mul_one_div] at hscaled
  unfold expanded
  linarith [mul_pos hB (Real.exp_pos (-x))]

private theorem exists_capped_minimizer {A B L : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hL : 0 < L) :
    ∃ x ∈ Ioc 0 L, IsMinOn (threshold A B) (Ioc 0 L) x := by
  let c := |threshold A B L| + B + 1
  let l := min L (B / A / c)
  have hc : 0 < c := by
    dsimp [c]
    linarith [abs_nonneg (threshold A B L)]
  have hl : 0 < l := lt_min hL (div_pos (div_pos hB hA) hc)
  have hlL : l ≤ L := min_le_left _ _
  have hLc : L ∈ Icc l L := ⟨hlL, le_rfl⟩
  have hcont : ContinuousOn (threshold A B) (Icc l L) := by
    intro x hx
    have hxpos : 0 < x := hl.trans_le hx.1
    have hlocal : threshold A B =ᶠ[nhds x] expanded A B := by
      filter_upwards [Ioi_mem_nhds hxpos] with t (ht : 0 < t)
      exact threshold_eq_expanded A B t hA.ne' ht.ne'
    exact (((expanded_hasDerivAt A B x hxpos.ne').congr_of_eventuallyEq
      hlocal).continuousAt).continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨L, hLc⟩ hcont
  refine ⟨m, ⟨hl.trans_le hm.1, hm.2⟩, ?_⟩
  intro x hx
  by_cases hxl : l ≤ x
  · exact hmin (show x ∈ Icc l L from ⟨hxl, hx.2⟩)
  · have hsmall : x < B / A / c := (lt_of_not_ge hxl).trans_le (min_le_right _ _)
    have hlarge : c < B / A / x := by
      apply (lt_div_iff₀ hx.1).mpr
      rw [mul_comm]
      exact (lt_div_iff₀ hc).mp hsmall
    have hbound := threshold_lower_bound hA hB hx.1
    have hmL : threshold A B m ≤ threshold A B L := hmin hLc
    dsimp [c] at hlarge
    have hLx : threshold A B L < threshold A B x := by
      linarith only [hlarge, hbound, le_abs_self (threshold A B L)]
    exact hmL.trans hLx.le

/-- The exact thermal threshold is strictly convex, determines at most one minimizer on
each positive convex domain, and attains that minimum under every positive upper cutoff. -/
theorem classification {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictConvexOn ℝ (Ioi 0) (threshold A B) ∧
    (∀ S : Set ℝ, Convex ℝ S → S ⊆ Ioi 0 → ∀ x y : ℝ, x ∈ S → y ∈ S →
      IsMinOn (threshold A B) S x → IsMinOn (threshold A B) S y → x = y) ∧
    (∀ L : ℝ, 0 < L → ∃ x ∈ Ioc 0 L, IsMinOn (threshold A B) (Ioc 0 L) x) := by
  have hconv := threshold_strictConvexOn hA hB
  refine ⟨hconv, ?_, fun _ hL => exists_capped_minimizer hA hB hL⟩
  intro S hS hsubset x y hx hy hminx hminy
  exact (hconv.subset hsubset hS).eq_of_isMinOn hminx hminy hx hy

end

end D5.S3.Quantum.QuantumChannels.FockAttenuator.TidalWindowOptimum
