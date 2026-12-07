/- GID: D5/S3/Topology/Measures/SphericalFourthDefect
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/SphericalFourthDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact fourth-moment corrections for signed-permutation-invariant spherical laws. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic

/-! The difference between the fourth moments along a coordinate and a bisector
determines the corrections to both rotation-invariant coordinate moments. -/

open MeasureTheory
open scoped BigOperators

namespace D5.S3.Topology.Measures.SphericalFourthDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem integral_comp_eq {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {T : (Fin d → ℝ) → (Fin d → ℝ)} (hT : Measurable T) (hμ : μ.map T = μ)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map hT.aemeasurable hf.aestronglyMeasurable, hμ]

/-- For a probability law on the real unit sphere invariant under coordinate
permutations and single-coordinate sign flips, the axis–bisector fourth-moment
difference determines the deviations of the pure and mixed fourth moments. -/
theorem fourth_moment_correction {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, (∑ k, (x k) ^ 2) = 1)
    (hperm : ∀ σ : Equiv.Perm (Fin d),
      μ.map (fun (x : Fin d → ℝ) k => x (σ k)) = μ)
    (hflip : ∀ k : Fin d,
      μ.map (fun (x : Fin d → ℝ) l => if l = k then -x l else x l) = μ)
    (i j : Fin d) (hij : i ≠ j) :
    let a := ∫ x, (x i) ^ 4 ∂μ
    let b := ∫ x, (x i) ^ 2 * (x j) ^ 2 ∂μ
    let Δ := a - ∫ x, ((x i + x j) / Real.sqrt 2) ^ 4 ∂μ
    a - 3 / ((d : ℝ) * (d + 2)) = 2 * (d - 1) * Δ / (d + 2) ∧
      b - 1 / ((d : ℝ) * (d + 2)) = -2 * Δ / (d + 2) := by
  classical
  let second (k : Fin d) (x : Fin d → ℝ) := (x k) ^ 2
  let mixed (k l : Fin d) (x : Fin d → ℝ) := second k x * second l x
  let a := ∫ x, (x i) ^ 4 ∂μ
  let b := ∫ x, mixed i j x ∂μ
  let q := ∫ x, (x i + x j) ^ 4 ∂μ
  let Δ := a - ∫ x, ((x i + x j) / Real.sqrt 2) ^ 4 ∂μ
  change a - 3 / ((d : ℝ) * (d + 2)) = 2 * (d - 1) * Δ / (d + 2) ∧
    b - 1 / ((d : ℝ) * (d + 2)) = -2 * Δ / (d + 2)
  have hdNat : 0 < d := i.pos
  have hd : 0 < (d : ℝ) := by exact_mod_cast hdNat
  have hbound : ∀ᵐ x ∂μ, ∀ k : Fin d, |x k| ≤ 1 := by
    filter_upwards [hsphere] with x hx k
    have hk := Finset.single_le_sum (f := fun l : Fin d => (x l) ^ 2)
      (fun l _ => sq_nonneg (x l)) (Finset.mem_univ k)
    rw [hx] at hk
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsecond (k : Fin d) : Integrable (second k) μ := by
    refine Integrable.of_bound ((measurable_pi_apply k).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hbound] with x hx
    simpa [second, Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
  have hmixed (k l : Fin d) : Integrable (mixed k l) μ := by
    refine Integrable.of_bound (by unfold mixed second; fun_prop) 1 ?_
    filter_upwards [hbound] with x hx
    have hk := pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
    have hl := pow_le_pow_left₀ (abs_nonneg _) (hx l) 2
    simpa [mixed, second, Real.norm_eq_abs, abs_mul, abs_pow] using
      mul_le_mul hk hl (by positivity) (by positivity)
  have hfour (k : Fin d) : Integrable (fun x : Fin d → ℝ => (x k) ^ 4) μ := by
    convert hmixed k k using 1
    ext x
    unfold mixed second
    ring
  have hplus : Integrable (fun x : Fin d → ℝ => (x i + x j) ^ 4) μ := by
    refine Integrable.of_bound (by fun_prop) 16 ?_
    filter_upwards [hbound] with x hx
    have hs : |x i + x j| ≤ 2 := (abs_add_le _ _).trans (by linarith [hx i, hx j])
    simpa [Real.norm_eq_abs, abs_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hs 4
  have hminus : Integrable (fun x : Fin d → ℝ => (-x i + x j) ^ 4) μ := by
    refine Integrable.of_bound (by fun_prop) 16 ?_
    filter_upwards [hbound] with x hx
    have hs : |-x i + x j| ≤ 2 := (abs_add_le _ _).trans (by
      rw [abs_neg]
      linarith [hx i, hx j])
    simpa [Real.norm_eq_abs, abs_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hs 4
  have hpermInt (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) :
      (∫ x, f (fun k => x (σ k)) ∂μ) = ∫ x, f x ∂μ :=
    integral_comp_eq (Measurable.of_eval fun k => measurable_pi_apply (σ k)) (hperm σ) hf
  have hsecond_eq (k : Fin d) : (∫ x, second k x ∂μ) = ∫ x, second i x ∂μ := by
    simpa [second] using
      hpermInt (Equiv.swap i k) (f := second i) (by unfold second; fun_prop)
  have hdiag_eq : (∫ x, (x j) ^ 4 ∂μ) = a := by
    simpa [a] using
      hpermInt (Equiv.swap i j) (f := fun x => (x i) ^ 4) (by fun_prop)
  have hmixed_eq (k : Fin d) (hk : k ≠ i) : (∫ x, mixed i k x ∂μ) = b := by
    simpa [b, mixed, second, Equiv.swap_apply_of_ne_of_ne hij hk.symm] using
      hpermInt (Equiv.swap j k) (f := mixed i j) (by unfold mixed second; fun_prop)
  have hsum_second : (∑ k, ∫ x, second k x ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun k _ => hsecond k)]
    calc
      (∫ x, ∑ k, second k x ∂μ) = ∫ _ : Fin d → ℝ, (1 : ℝ) ∂μ :=
        integral_congr_ae hsphere
      _ = 1 := by simp
  have hsecond_norm : (d : ℝ) * (∫ x, second i x ∂μ) = 1 := by
    simpa only [hsecond_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using hsum_second
  have hrow : (∑ k, ∫ x, mixed i k x ∂μ) = ∫ x, second i x ∂μ := by
    rw [← integral_finsetSum _ (fun k _ => hmixed i k)]
    apply integral_congr_ae
    filter_upwards [hsphere] with x hx
    simp only [mixed, ← Finset.mul_sum, second, hx, mul_one]
  have hrow_value : (∫ x, second i x ∂μ) = a + (d - 1 : ℝ) * b := by
    have hdiag : (∫ x, mixed i i x ∂μ) = a := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by unfold mixed second; ring)
    rw [← hrow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag]
    rw [Finset.sum_congr rfl (fun k hk => hmixed_eq k (Finset.mem_erase.mp hk).1)]
    simp [Finset.card_erase_of_mem, Nat.cast_sub hdNat]
  have hnormalization : (d : ℝ) * (a + (d - 1) * b) = 1 := by
    rwa [hrow_value] at hsecond_norm
  have hreflection : (∫ x, (-x i + x j) ^ 4 ∂μ) = q := by
    have hm : Measurable (fun (x : Fin d → ℝ) l => if l = i then -x l else x l) := by
      apply Measurable.of_eval
      intro l
      by_cases h : l = i <;> simp only [h, ite_true, ite_false] <;> fun_prop
    simpa [q, Ne.symm hij] using
      integral_comp_eq hm (hflip i) (f := fun x => (x i + x j) ^ 4) (by fun_prop)
  have hsum_four : q + q = 2 * a + 2 * (∫ x, (x j) ^ 4 ∂μ) + 12 * b := by
    conv_lhs => arg 2; rw [← hreflection]
    dsimp only [q, a, b]
    have hadd : Integrable (fun x : Fin d → ℝ => 2 * (x i) ^ 4 + 2 * (x j) ^ 4) μ :=
      ((hfour i).const_mul 2).add ((hfour j).const_mul 2)
    rw [← integral_add hplus hminus, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul,
      ← integral_add ((hfour i).const_mul 2) ((hfour j).const_mul 2),
      ← integral_add hadd ((hmixed i j).const_mul 12)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by unfold mixed second; ring)
  have hscale : Real.sqrt (2 : ℝ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hbisector : (∫ x, ((x i + x j) / Real.sqrt 2) ^ 4 ∂μ) = q / 4 := by
    simp_rw [div_pow, hscale]
    exact integral_div _ _
  have hdelta : 2 * Δ = a - 3 * b := by
    change 2 * (a - (∫ x, ((x i + x j) / Real.sqrt 2) ^ 4 ∂μ)) = a - 3 * b
    rw [hbisector]
    rw [hdiag_eq] at hsum_four
    linarith
  have hlinear : a + (d - 1) * b = 1 / (d : ℝ) := by
    apply (eq_div_iff hd.ne').2
    rwa [mul_comm]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  constructor <;> field_simp [hd.ne', hd2] <;>
    nlinarith [congrArg (fun t : ℝ => (d : ℝ) * t) hdelta]

end D5.S3.Topology.Measures.SphericalFourthDefect
