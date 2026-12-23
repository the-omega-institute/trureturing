/- GID: D5/S3/Zeros/SeparatedComplexProduct
   generality: G
   mirror-B: D5/B/S3/Zeros/SeparatedComplexProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Product and logarithmic-derivative bounds for separated imaginary roots. -/

import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SeparatedComplexProduct

open scoped BigOperators

variable {k : ℕ}

/-- The two imaginary centers at frequency `ω i`, with `false` selecting the positive sign. -/
def center (ω : Fin k → ℝ) (p : Fin k × Bool) : ℂ :=
  match p.2 with
  | false => (ω p.1 : ℂ) * Complex.I
  | true => -((ω p.1 : ℂ) * Complex.I)

private theorem center_norm (ω : Fin k → ℝ) (p : Fin k × Bool) :
    ‖center ω p‖ = |ω p.1| := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [center, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]

private theorem frequency_gap (ω : Fin k → ℝ) (hω : ∀ i, 4 < ω i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    {i j : Fin k} (hij : i < j) : 16 * ω i < ω j := by
  have hmono : StrictMono ω := by
    cases k with
    | zero =>
      intro a
      exact Fin.elim0 a
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      linarith only [hstep a.castSucc a.succ rfl, hω a.castSucc]
  change i.val < j.val at hij
  let next : Fin k := ⟨i.val + 1, by
    have hj := j.isLt
    omega⟩
  have hnext : next ≤ j := by
    change i.val + 1 ≤ j.val
    omega
  exact (hstep i next rfl).trans_le (hmono.monotone hnext)

/-- Distinct signed centers have distance strictly greater than eight. -/
theorem center_separated (ω : Fin k → ℝ) (hω : ∀ i, 4 < ω i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    {p q : Fin k × Bool} (hpq : p ≠ q) : 8 < ‖center ω p - center ω q‖ := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  by_cases hij : i = j
  · subst j
    have him : 8 < |(center ω (i, b) - center ω (i, c)).im| := by
      cases b <;> cases c
      · exact (hpq rfl).elim
      · apply lt_of_lt_of_le _ (le_abs_self _)
        simp only [center, Complex.sub_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
        linarith only [hω i]
      · apply lt_of_lt_of_le _ (neg_le_abs _)
        simp only [center, Complex.sub_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re]
        linarith only [hω i]
      · exact (hpq rfl).elim
    exact him.trans_le (Complex.abs_im_le_norm _)
  · have hi : 0 ≤ ω i := by linarith only [hω i]
    have hj : 0 ≤ ω j := by linarith only [hω j]
    have hd := abs_norm_sub_norm_le (center ω (i, b)) (center ω (j, c))
    rw [center_norm ω (i, b), center_norm ω (j, c)] at hd
    change abs (abs (ω i) - abs (ω j)) ≤ _ at hd
    rw [abs_of_nonneg hi, abs_of_nonneg hj] at hd
    apply lt_of_lt_of_le _ hd
    rcases lt_or_gt_of_ne hij with h | h
    · exact (show 8 < -(ω i - ω j) by
        linarith only [frequency_gap ω hω hstep h, hω i]).trans_le (neg_le_abs _)
    · exact (show 8 < ω i - ω j by
        linarith only [frequency_gap ω hω hstep h, hω j]).trans_le (le_abs_self _)

/-- The real part gives a uniform lower bound on the distance to each signed center. -/
theorem norm_sub_center_ge (ω : Fin k → ℝ) {t : ℂ}
    (ht : t.re ≤ -(1 / (k : ℝ))) (p : Fin k × Bool) :
    1 / (k : ℝ) ≤ ‖t - center ω p‖ := by
  have hre : (center ω p).re = 0 := by
    rcases p with ⟨i, b⟩
    cases b <;> simp [center, Complex.neg_re, Complex.mul_I_re]
  have hd := Complex.abs_re_le_norm (t - center ω p)
  rw [Complex.sub_re, hre, sub_zero] at hd
  simpa only [neg_neg] using (neg_le_neg ht).trans ((neg_le_abs t.re).trans hd)

private theorem signed_pair (ω : Fin k → ℝ) (t : ℂ) (i : Fin k) :
    (t - center ω (i, true)) * (t - center ω (i, false)) =
      t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ) := by
  change (t - (-((ω i : ℂ) * Complex.I))) * (t - (ω i : ℂ) * Complex.I) = _
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hsquare : ((ω i : ℂ) * Complex.I) ^ 2 = -((ω i ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, hI, mul_neg_one, Complex.ofReal_pow]
  calc
    _ = t ^ 2 - ((ω i : ℂ) * Complex.I) ^ 2 := by ring
    _ = _ := by rw [hsquare, sub_neg_eq_add]

/-- Reindex the quadratic product as a product over all signed centers. -/
theorem prod_sub_center_eq (ω : Fin k → ℝ) (t : ℂ) :
    (∏ p : Fin k × Bool, (t - center ω p)) =
      ∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)) := by
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ =>
    (Fintype.prod_bool (fun b => t - center ω (i, b))).trans (signed_pair ω t i)

/-- At most one quadratic factor requires the distance bound from the real part. -/
theorem norm_prod_lower_bound (hk : 0 < k) (ω : Fin k → ℝ) (L : ℝ)
    (hω : ∀ i, 4 < ω i) (hL : ∀ i, ω i ^ 2 ≤ L)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → 16 * ω i < ω j)
    (t : ℂ) (ht : t.re ≤ -(1 / (k : ℝ))) :
    (∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2)) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤
      ‖∏ i : Fin k, (t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ))‖ := by
  let i₀ : Fin k := ⟨0, hk⟩
  let factor : Fin k → ℂ := fun i => t ^ 2 + ((ω i ^ 2 : ℝ) : ℂ)
  let weight : Fin k → ℝ := fun i => max (‖t‖ ^ 2) (ω i ^ 2)
  let loss : ℝ := (k : ℝ) ^ 2 * L
  let inBand : Fin k → Prop := fun i => ‖t‖ / 2 ≤ ω i ∧ ω i ≤ 2 * ‖t‖
  have hkReal : 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hkPos : 0 < (k : ℝ) := by linarith only [hkReal]
  have hL₁ : 1 ≤ L := by
    nlinarith only [hω i₀, hL i₀, sq_nonneg (ω i₀ - 4)]
  have hL₀ : 0 ≤ L := by linarith only [hL₁]
  have hloss : 1 ≤ loss := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ loss := mul_le_mul (one_le_pow₀ hkReal) hL₁ (by norm_num) (sq_nonneg _)
  have hpos (i : Fin k) : 0 ≤ ω i := by linarith only [hω i]
  have hnorm (i : Fin k) :
      ‖factor i‖ = ‖t - center ω (i, true)‖ * ‖t - center ω (i, false)‖ := by
    rw [← Complex.norm_mul]
    exact congrArg (fun z : ℂ => ‖z‖) (signed_pair ω t i).symm
  have hfar (i : Fin k) (hi : ¬ inBand i) : weight i ≤ 4 * ‖factor i‖ := by
    have hd (b : Bool) : max ‖t‖ (ω i) / 2 ≤ ‖t - center ω (i, b)‖ := by
      have hrev := abs_norm_sub_norm_le t (center ω (i, b))
      rw [center_norm ω (i, b), abs_of_nonneg (hpos i)] at hrev
      by_cases hleft : ω i < ‖t‖ / 2
      · rw [max_eq_left (by linarith only [hleft, norm_nonneg t])]
        linarith only [hleft, (le_abs_self (‖t‖ - ω i)).trans hrev]
      · have hright : 2 * ‖t‖ < ω i :=
          lt_of_not_ge (fun h => hi ⟨le_of_not_gt hleft, h⟩)
        rw [max_eq_right (by linarith only [hright, norm_nonneg t])]
        linarith only [hright, (neg_le_abs (‖t‖ - ω i)).trans hrev]
    have hmax : weight i = max ‖t‖ (ω i) ^ 2 := by
      dsimp only [weight]
      by_cases h : ‖t‖ ≤ ω i
      · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg t) h 2)]
      · have h' := le_of_not_ge h
        rw [max_eq_left h', max_eq_left (pow_le_pow_left₀ (hpos i) h' 2)]
    have hhalf : 0 ≤ max ‖t‖ (ω i) / 2 :=
      div_nonneg ((norm_nonneg t).trans (le_max_left _ _)) (by norm_num)
    have hp := mul_le_mul (hd true) (hd false) hhalf (norm_nonneg _)
    rw [hmax, hnorm]
    nlinarith only [hp]
  have hnear (i : Fin k) (hi : inBand i) : weight i ≤ 4 * (loss * ‖factor i‖) := by
    have hsq : (1 / (k : ℝ)) ^ 2 ≤ ‖factor i‖ := by
      rw [hnorm, pow_two]
      exact mul_le_mul (norm_sub_center_ge ω ht (i, true))
        (norm_sub_center_ge ω ht (i, false)) (by positivity) (norm_nonneg _)
    rw [div_pow, one_pow] at hsq
    have hscaled := (div_le_iff₀ (pow_pos hkPos 2)).mp hsq
    have htω : ‖t‖ ≤ 2 * ω i := by linarith only [hi.1]
    have hweight : weight i ≤ 4 * L := by
      apply max_le
      · have hs := pow_le_pow_left₀ (norm_nonneg t) htω 2
        nlinarith only [hs, hL i]
      · nlinarith only [hL i, hL₀]
    calc
      weight i ≤ 4 * L := hweight
      _ ≤ 4 * (loss * ‖factor i‖) := by
        dsimp only [loss]
        nlinarith only [mul_le_mul_of_nonneg_left hscaled hL₀]
  have hband_order {i j : Fin k} (hi : inBand i) (hj : inBand j) (hij : i < j) :
      False := by
    linarith only [frequency_gap ω hω hstep hij, hi.1, hj.2, norm_nonneg t]
  obtain ⟨exceptional, hother⟩ : ∃ j : Fin k, ∀ i, i ≠ j → ¬ inBand i := by
    by_cases h : ∃ j, inBand j
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun i hij hi => ?_⟩
      rcases lt_or_gt_of_ne hij with hij | hji
      · exact hband_order hi hj hij
      · exact hband_order hj hi hji
    · -- When every factor is far, the first factor can also absorb the loss.
      exact ⟨i₀, fun i _ hi => h ⟨i, hi⟩⟩
  let scale : Fin k → ℝ := fun i => if i = exceptional then loss else 1
  have hpoint (i : Fin k) : weight i ≤ 4 * (scale i * ‖factor i‖) := by
    by_cases hi : i = exceptional
    · simp only [scale, if_pos hi]
      by_cases hb : inBand i
      · exact hnear i hb
      · have h := mul_nonneg (sub_nonneg.mpr hloss) (norm_nonneg (factor i))
        nlinarith only [hfar i hb, h]
    · simpa only [scale, if_neg hi, one_mul] using hfar i (hother i hi)
  have hscale : (∏ i : Fin k, scale i) = loss := by
    exact Fintype.prod_ite_eq' exceptional (fun _ : Fin k => loss)
  have hprod : (∏ i : Fin k, weight i) ≤ (4 : ℝ) ^ k * (loss * ‖∏ i, factor i‖) := by
    calc
      _ ≤ ∏ i : Fin k, (4 * (scale i * ‖factor i‖)) :=
        Finset.prod_le_prod₀ (fun i _ => (sq_nonneg _).trans (le_max_left _ _))
          (fun i _ => hpoint i)
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hscale, Complex.norm_prod]
  change (∏ i : Fin k, weight i) / ((4 : ℝ) ^ k * (k : ℝ) ^ 2 * L) ≤ ‖∏ i, factor i‖
  rw [mul_assoc]
  change (∏ i : Fin k, weight i) / ((4 : ℝ) ^ k * loss) ≤ ‖∏ i, factor i‖
  have hdenom : 0 < (4 : ℝ) ^ k * loss :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hloss)
  exact (div_le_iff₀ hdenom).mpr (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod)

end SeparatedComplexProduct

namespace SeparatedComplexLogDerivative

open Polynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Logarithmic derivative of a finite product of linear factors. -/
theorem derivative_eval_div_eq_sum (c : ι → ℂ) (t : ℂ)
    (hne : ∀ i, t - c i ≠ 0) :
    let E : ℂ[X] := ∏ i, (X - C (c i))
    E.derivative.eval t / E.eval t = ∑ i, 1 / (t - c i) := by
  classical
  dsimp
  simp only [derivative_prod_finset, derivative_X_sub_C, mul_one,
    eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul Finset.univ (fun j => t - c j) hi]
  have hprod : (∏ j ∈ Finset.univ.erase i, (t - c j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hne j)
  field_simp [hprod, hne i] <;> ring

/-- The distance from a point in the prescribed half-plane to each center. -/
theorem one_div_le_distance {k : ℕ} (hk : 0 < k) (c t : ℂ)
    (hc : c.re = 0) (ht : t.re ≤ -(1 / (k : ℝ))) :
    1 / (k : ℝ) ≤ ‖t - c‖ := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := Complex.abs_re_le_norm (t - c)
  rw [Complex.sub_re, hc, sub_zero, abs_of_nonpos (by
    linarith [show 0 < 1 / (k : ℝ) by positivity])] at h
  linarith

/-- The reciprocal-distance sum is controlled by a closest center and its complement. -/
theorem norm_sum_reciprocal_lt {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card ι = 2 * k) (c : ι → ℂ) (t : ℂ)
    (hc : ∀ i, (c i).re = 0)
    (hsep : ∀ i j, i ≠ j → 8 < ‖c i - c j‖)
    (ht : t.re ≤ -(1 / (k : ℝ))) :
    ‖∑ i, 1 / (t - c i)‖ < 3 * (k : ℝ) / 2 := by
  classical
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcardpos : 0 < Fintype.card ι := by omega
  letI : Nonempty ι := Fintype.card_pos_iff.mp hcardpos
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset ι) (fun j => ‖t - c j‖)
      Finset.univ_nonempty
  have hd (j : ι) : 1 / (k : ℝ) ≤ ‖t - c j‖ :=
    one_div_le_distance hk (c j) t (hc j) ht
  have hdistpos (j : ι) : 0 < ‖t - c j‖ :=
    lt_of_lt_of_le (by positivity) (hd j)
  have hnear : ‖1 / (t - c i)‖ ≤ (k : ℝ) := by
    rw [Complex.norm_div, norm_one, div_le_iff₀ (hdistpos i)]
    have h := (div_le_iff₀ hkR).mp (hd i)
    simpa [mul_comm] using h
  have hfar (j : ι) (hj : j ∈ Finset.univ.erase i) :
      ‖1 / (t - c j)‖ ≤ (1 / 4 : ℝ) := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have htriangle : ‖c j - c i‖ ≤ ‖t - c i‖ + ‖t - c j‖ := by
      have heq : c j - c i = (t - c i) - (t - c j) := by ring
      rw [heq]
      exact norm_sub_le _ _
    have hfour : 4 < ‖t - c j‖ := by
      linarith [hsep j i hji, hmin j (Finset.mem_univ j)]
    rw [Complex.norm_div, norm_one, div_le_iff₀ (hdistpos j)]
    linarith
  have herase : (Finset.univ.erase i).card = 2 * k - 1 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_univ, hcard]
  have hcount : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    norm_num
  calc
    ‖∑ j, 1 / (t - c j)‖ ≤ ∑ j, ‖1 / (t - c j)‖ :=
      norm_sum_le _ _
    _ = (∑ j ∈ Finset.univ.erase i, ‖1 / (t - c j)‖) +
        ‖1 / (t - c i)‖ := (Finset.sum_erase_add _ _ hi).symm
    _ ≤ (∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ)) + (k : ℝ) :=
      add_le_add (Finset.sum_le_sum hfar) hnear
    _ = (2 * (k : ℝ) - 1) * (1 / 4) + (k : ℝ) := by
      simp [herase, hcount, nsmul_eq_mul]
    _ < 3 * (k : ℝ) / 2 := by linarith

/-- Both bounds for the linear-factor polynomial and its derivative perturbation.
The finite carrier may in particular be `Fin k × Bool`. -/
theorem bounds {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card ι = 2 * k) (c : ι → ℂ) (t : ℂ)
    (hc : ∀ i, (c i).re = 0)
    (hsep : ∀ i j, i ≠ j → 8 < ‖c i - c j‖)
    (ht : t.re ≤ -(1 / (k : ℝ))) :
    let E : ℂ[X] := ∏ i, (X - C (c i))
    let P : ℂ[X] := E + C (1 / (2 * (k : ℂ))) * E.derivative
    ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 ∧
      ‖E.eval t‖ / 4 ≤ ‖P.eval t‖ := by
  classical
  dsimp only
  let E : ℂ[X] := ∏ i, (X - C (c i))
  change ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 ∧
    ‖E.eval t‖ / 4 ≤ ‖(E + C (1 / (2 * (k : ℂ))) * E.derivative).eval t‖
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hne (i : ι) : t - c i ≠ 0 := by
    have h := one_div_le_distance hk (c i) t (hc i) ht
    intro hz
    rw [hz, norm_zero] at h
    exact (not_le_of_gt (by positivity : 0 < 1 / (k : ℝ))) h
  have hE : E.eval t ≠ 0 := by
    simp only [E, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have hlog : ‖E.derivative.eval t / E.eval t‖ < 3 * (k : ℝ) / 2 := by
    rw [show E.derivative.eval t / E.eval t = ∑ i, 1 / (t - c i) from
      derivative_eval_div_eq_sum c t hne]
    exact norm_sum_reciprocal_lt hk hcard c t hc hsep ht
  refine ⟨hlog, ?_⟩
  rw [Complex.norm_div, div_lt_iff₀ (norm_pos_iff.mpr hE)] at hlog
  have hnorm : ‖(2 * (k : ℂ))‖ = 2 * (k : ℝ) := by
    simp [Complex.norm_mul, Complex.norm_natCast]
  have hpert : ‖1 / (2 * (k : ℂ)) * E.derivative.eval t‖ <
      3 * ‖E.eval t‖ / 4 := by
    rw [Complex.norm_mul, Complex.norm_div, norm_one, hnorm]
    have hrewrite : (1 / (2 * (k : ℝ))) * ‖E.derivative.eval t‖ =
        ‖E.derivative.eval t‖ / (2 * (k : ℝ)) := by ring
    rw [hrewrite, div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
    nlinarith
  simp only [eval_add, eval_mul, eval_C]
  have htriangle := norm_sub_le
    (E.eval t + 1 / (2 * (k : ℂ)) * E.derivative.eval t)
    (1 / (2 * (k : ℂ)) * E.derivative.eval t)
  rw [add_sub_cancel_right] at htriangle
  nlinarith [htriangle, hpert]

end SeparatedComplexLogDerivative
