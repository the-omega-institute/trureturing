/- GID: D5/S3/Analytic/Probability/GaussianPairComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/Probability/GaussianPairComparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Probability.Distributions.Gaussian.Real]
   utility: none
   digest: Pair-exchange comparisons and the mixed second moment of Gaussian likelihood ratios. -/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
set_option autoImplicit false
open scoped BigOperators Real NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace D5.S3.Analytic.Probability.GaussianPairComparison

/-- Two coordinate blocks of equal finite dimension. -/
abbrev Space (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

noncomputable section

/-- The product of centered Gaussian densities with one variance per block. -/
def density (d : ℕ) (a b : ℝ) (x : Space d) : ℝ :=
  (∏ i, gaussianPDFReal 0 a.toNNReal (x.1 i)) *
    (∏ i, gaussianPDFReal 0 b.toNNReal (x.2 i))

/-- The integral of an observable against the product density. -/
def mean (d : ℕ) (a b : ℝ) (f : Space d → ℝ) : ℝ :=
  ∫ x, f x * density d a b x

private theorem positive {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Space d) :
    0 < density d a b x := by
  unfold density
  have pa : a.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr ha)
  have pb : b.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hb)
  exact mul_pos (Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ pa)
    (Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ pb)

@[fun_prop] private theorem measurable_density (d : ℕ) (a b : ℝ) :
    Measurable (density d a b) := by
  unfold density
  exact (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 a.toNNReal).comp
    ((measurable_pi_apply i).comp measurable_fst)).mul
    (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 b.toNNReal).comp
    ((measurable_pi_apply i).comp measurable_snd))

private theorem integrable_density (d : ℕ) (a b : ℝ) : Integrable (density d a b) := by
  unfold density
  rw [Measure.volume_eq_prod]
  have hi (v : ℝ) : Integrable (fun z : Fin d → ℝ =>
      ∏ i, gaussianPDFReal 0 v.toNNReal (z i)) :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal _ _
  exact (hi a).mul_prod (hi b)

private theorem normalized {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, density d a b x = 1 := by
  unfold density
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun z : Fin d → ℝ => ∏ i, gaussianPDFReal 0 a.toNNReal (z i))
    (fun z : Fin d → ℝ => ∏ i, gaussianPDFReal 0 b.toNNReal (z i)),
    integral_fintype_prod_volume_eq_pow,
    integral_fintype_prod_volume_eq_pow,
    integral_gaussianPDFReal_eq_one _ (ne_of_gt (Real.toNNReal_pos.mpr ha)),
    integral_gaussianPDFReal_eq_one _ (ne_of_gt (Real.toNNReal_pos.mpr hb))]
  simp

private def energy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem energy_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem energy_smul {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    energy (t • x) = t^2 * energy x := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private def normalizer (a b : ℝ) : ℝ := (2 * π * √(a*b))⁻¹

private theorem normalizer_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < normalizer a b := by
  unfold normalizer
  positivity

private theorem normalizer_same {a : ℝ} (ha : 0 < a) :
    normalizer a a = (2 * π * a)⁻¹ := by
  rw [normalizer, Real.sqrt_mul_self ha.le]

private theorem density_eq {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Space d) :
    density d a b x =
      normalizer a b ^ d * Real.exp (-energy x.1 / (2*a) - energy x.2 / (2*b)) := by
  have block (v : ℝ) (hv : 0 < v) (y : Fin d → ℝ) :
      (∏ i, gaussianPDFReal 0 v.toNNReal (y i)) =
        (√(2*π*v))⁻¹ ^ d * Real.exp (-energy y / (2*v)) := by
    simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal v hv.le, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [energy, ← Finset.sum_neg_distrib, Finset.sum_div]
  rw [density, block a ha, block b hb, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [show -energy x.2 / (2*b) = -(energy x.2 / (2*b)) by ring, Real.exp_neg]
  have hn : (√(2*π*a))⁻¹ * (√(2*π*b))⁻¹ = normalizer a b := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity : 0 ≤ 2*π*a),
      show 2*π*a*(2*π*b) = (2*π)*(2*π)*(a*b) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2*π*(2*π)), Real.sqrt_mul_self (by positivity),
      normalizer]
  rw [← hn, mul_pow]
  ring

private theorem density_swap (d : ℕ) (a b : ℝ) (x : Space d) :
    density d a b x.swap = density d b a x := by
  simp only [density, Prod.fst_swap, Prod.snd_swap]
  ring

private theorem mean_swap {d : ℕ} (a b : ℝ) (f : Space d → ℝ)
    (hf : ∀ᵐ x ∂(volume : Measure (Space d)), f x.swap = f x) : mean d a b f = mean d b a f := by
  let e : Space d ≃ᵐ Space d := MeasurableEquiv.prodComm
  have hswap : MeasurePreserving e volume volume := Measure.measurePreserving_swap
  unfold mean
  rw [← hswap.integral_comp' (fun x => f x * density d a b x)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  change f x.swap * density d a b x.swap = _
  rw [hx, density_swap]

private theorem density_same_scale {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Space d) :
    density d a a x = a⁻¹ ^ d * density d 1 1 ((√a)⁻¹ • x) := by
  have ht : (√a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, Real.sq_sqrt ha.le]
  rw [density_eq ha ha, density_eq zero_lt_one zero_lt_one, normalizer_same ha,
    normalizer_same zero_lt_one, Prod.smul_fst, Prod.smul_snd, energy_smul, energy_smul, ht]
  have he (x : Fin d → ℝ) : -energy x / (2*a) = -(a⁻¹ * energy x) / (2*1) := by
    field_simp
  have hn : (2*π*a)⁻¹ = a⁻¹ * (2*π*1)⁻¹ := by
    rw [mul_one, mul_inv]
    ring
  rw [he, show energy x.2 / (2*a) = a⁻¹ * energy x.2 / (2*1) by field_simp, hn, mul_pow]
  ring

/-- The isotropic reference law on the two coordinate blocks. -/
def reference (d : ℕ) : Measure (Space d) :=
  volume.withDensity fun x => ENNReal.ofReal (density d 1 1 x)

private theorem weighted_same_scale {d : ℕ} {a : ℝ} (ha : 0 < a) (f : Space d → ℝ)
    (hf : ∀ (t : ℝ), 0 < t → ∀ᵐ x ∂(volume : Measure (Space d)), f (t • x) = f x) :
    (fun x => f x * density d a a x) =ᵐ[volume]
      fun x => a⁻¹ ^ d * (fun y => f y * density d 1 1 y) ((√a)⁻¹ • x) := by
  filter_upwards [hf _ (inv_pos.2 (Real.sqrt_pos.2 ha))] with x hx
  rw [density_same_scale ha, hx, mul_left_comm]

private instance volume_block_haar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Space d)) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) := isAddHaarMeasure_volume_pi _
  exact inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (Fin d → ℝ)).prod volume))

private theorem mean_same_scale {d : ℕ} {a : ℝ} (ha : 0 < a) (f : Space d → ℝ)
    (hf : ∀ (t : ℝ), 0 < t → ∀ᵐ x ∂(volume : Measure (Space d)), f (t • x) = f x) :
    mean d a a f = mean d 1 1 f := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have he := weighted_same_scale ha f hf
  rw [mean, integral_congr_ae he, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => f y * density d 1 1 y)
      (hR := hs.le)]
  rw [Module.finrank_prod, Module.finrank_fin_fun, ← two_mul, pow_mul, Real.sq_sqrt ha.le,
    smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
  rfl

private theorem integrable_same_scale {d : ℕ} {a : ℝ} (ha : 0 < a) (f : Space d → ℝ)
    (hf : ∀ (t : ℝ), 0 < t → ∀ᵐ x ∂(volume : Measure (Space d)), f (t • x) = f x)
    (hI : Integrable (fun x => f x * density d 1 1 x)) :
    Integrable (fun x => f x * density d a a x) := by
  rw [integrable_congr (weighted_same_scale ha f hf)]
  exact (hI.comp_smul (inv_ne_zero (Real.sqrt_pos.2 ha).ne')).const_mul _

private theorem normalizer_compare {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    normalizer a b = (v / √(a*b)) * normalizer v v := by
  have hp : 0 < √(a*b) := by positivity
  rw [normalizer_same hv, normalizer]
  field_simp

private theorem exp_mean_le (x y : ℝ) : Real.exp ((x+y)/2) ≤ (Real.exp x + Real.exp y)/2 := by
  have hx : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have hy : 0 ≤ Real.exp y := (Real.exp_pos y).le
  have hm : 0 ≤ Real.exp ((x+y)/2) := (Real.exp_pos _).le
  have he : Real.exp ((x+y)/2)^2 = Real.exp x * Real.exp y := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  nlinarith [sq_nonneg (Real.exp x - Real.exp y)]

private theorem local_compare {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Space d) :
    let m := 2*a*b/(a+b)
    (m/√(a*b))^d * density d m m x ≤ (density d a b x + density d b a x)/2 ∧
      (density d a b x + density d b a x)/2 ≤
        ((a/√(a*b))^d * density d a a x + (b/√(a*b))^d * density d b b x)/2 := by
  let m := 2*a*b/(a+b)
  change (m/√(a*b))^d * density d m m x ≤ _ ∧ _ ≤ _
  have hm : 0 < m := by dsimp [m]; positivity
  have hn : normalizer b a = normalizer a b := by rw [normalizer, normalizer, mul_comm b a]
  have hn0 : 0 ≤ normalizer a b ^ d := pow_nonneg (normalizer_pos ha hb).le _
  have hscale (v : ℝ) (hv : 0 < v) :
      (v/√(a*b))^d * density d v v x =
        normalizer a b ^ d * Real.exp (-energy x.1/(2*v) - energy x.2/(2*v)) := by
    rw [density_eq hv hv, ← mul_assoc, ← mul_pow, ← normalizer_compare ha hb hv]
  rw [density_eq ha hb, density_eq hb ha, hn, hscale _ hm, hscale _ ha, hscale _ hb]
  constructor
  · have he : -energy x.1/(2*m) - energy x.2/(2*m) =
        ((-energy x.1/(2*a) - energy x.2/(2*b)) +
         (-energy x.1/(2*b) - energy x.2/(2*a)))/2 := by
      dsimp [m]
      have hab : a+b ≠ 0 := by positivity
      field_simp
      ring
    have he' : -energy x.1 / (2*(2*a*b)/(a+b)) - energy x.2 / (2*(2*a*b)/(a+b)) =
        ((-energy x.1/(2*a) - energy x.2/(2*b)) +
         (-energy x.1/(2*b) - energy x.2/(2*a)))/2 := by
      rw [mul_div_assoc]
      exact he
    rw [← mul_add, ← mul_div_assoc, he']
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (exp_mean_le
      (-energy x.1/(2*a) - energy x.2/(2*b))
      (-energy x.1/(2*b) - energy x.2/(2*a))) hn0
  · have hmono (u v z : ℝ) (hu : 0 < u) (hv : 0 < v) (hz : 0 ≤ z) (huv : u ≤ v) :
        Real.exp (-z/(2*u)) ≤ Real.exp (-z/(2*v)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hz (by positivity) (by linarith)
    have hprod : 0 ≤ (Real.exp (-energy x.1/(2*a)) - Real.exp (-energy x.1/(2*b))) *
        (Real.exp (-energy x.2/(2*a)) - Real.exp (-energy x.2/(2*b))) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hmono a b _ ha hb (energy_nonneg _) hab))
          (sub_nonpos.mpr (hmono a b _ ha hb (energy_nonneg _) hab))
      · exact mul_nonneg (sub_nonneg.mpr (hmono b a _ hb ha (energy_nonneg _) hba))
          (sub_nonneg.mpr (hmono b a _ hb ha (energy_nonneg _) hba))
    rw [sub_eq_add_neg (-energy x.1/(2*a)), Real.exp_add,
      sub_eq_add_neg (-energy x.1/(2*b)), Real.exp_add,
      sub_eq_add_neg (-energy x.1/(2*a)), Real.exp_add,
      sub_eq_add_neg (-energy x.1/(2*b)), Real.exp_add]
    simp only [neg_div] at hprod ⊢
    rw [← mul_add, ← mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hprod]) hn0) (by norm_num)

/-- Compare a swap-invariant, positively scale-invariant observable with its isotropic mean. -/
theorem scale_swap_bounds {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : Space d → ℝ} (hlo : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ f x)
    (hI : Integrable (fun x => f x * density d 1 1 x))
    (hs : ∀ᵐ x ∂(volume : Measure (Space d)), f x.swap = f x)
    (ht : ∀ (t : ℝ), 0 < t → ∀ᵐ x ∂(volume : Measure (Space d)), f (t • x) = f x) :
    let m := 2*a*b/(a+b)
    (m/√(a*b))^d * mean d 1 1 f ≤ mean d a b f ∧
      mean d a b f ≤ (((a/√(a*b))^d + (b/√(a*b))^d)/2) * mean d 1 1 f := by
  let m := 2*a*b/(a+b)
  change (m/√(a*b))^d * mean d 1 1 f ≤ _ ∧ _ ≤ _
  have hm : 0 < m := by dsimp [m]; positivity
  have hf : AEMeasurable f volume := by
    have h := hI.aestronglyMeasurable.aemeasurable.div
      (measurable_density d 1 1).aemeasurable
    have heq : (fun x => f x * density d 1 1 x / density d 1 1 x) = f := by
      funext x
      exact mul_div_cancel_right₀ (f x) (positive zero_lt_one zero_lt_one x).ne'
    exact heq ▸ h
  let g (u v : ℝ) (x : Space d) := f x * density d u v x
  have ig (u : ℝ) (hu : 0 < u) : Integrable (g u u) := integrable_same_scale hu f ht hI
  have ig_mixed (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : Integrable (g u v) := by
    have hU := (((ig u hu).const_mul ((u/√(u*v))^d)).add
      ((ig v hv).const_mul ((v/√(u*v))^d)))
    refine hU.mono' (hf.mul (measurable_density d u v).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hlo] with x hx
    have hnon : 0 ≤ g v u x := mul_nonneg hx (positive hv hu x).le
    have hnn : 0 ≤ g u v x := mul_nonneg hx (positive hu hv x).le
    have h := mul_le_mul_of_nonneg_left (local_compare hu hv x).2 hx
    change ‖g u v x‖ ≤ (u/√(u*v))^d * g u u x + (v/√(u*v))^d * g v v x
    rw [Real.norm_of_nonneg hnn]
    dsimp [g] at *
    linarith
  have hS : (∫ x, (g a b x + g b a x)/2) = mean d a b f := by
    rw [integral_div, integral_add (ig_mixed a b ha hb) (ig_mixed b a hb ha)]
    change (mean d a b f + mean d b a f)/2 = _
    rw [← mean_swap _ _ _ hs]
    ring
  have hT (v : ℝ) (hv : 0 < v) : (∫ x, g v v x) = mean d 1 1 f :=
    mean_same_scale hv f ht
  have hlow : ∀ᵐ x ∂(volume : Measure (Space d)),
      (m/√(a*b))^d * g m m x ≤ (g a b x + g b a x)/2 := by
    filter_upwards [hlo] with x hx
    have h := mul_le_mul_of_nonneg_left (local_compare ha hb x).1 hx
    convert h using 1 <;> dsimp [g] <;> ring
  have hhigh : ∀ᵐ x ∂(volume : Measure (Space d)), (g a b x + g b a x)/2 ≤
      ((a/√(a*b))^d * g a a x + (b/√(a*b))^d * g b b x)/2 := by
    filter_upwards [hlo] with x hx
    have h := mul_le_mul_of_nonneg_left (local_compare ha hb x).2 hx
    convert h using 1 <;> dsimp [g] <;> ring
  constructor
  · have h := integral_mono_ae ((ig m hm).const_mul ((m/√(a*b))^d))
      (((ig_mixed a b ha hb).add (ig_mixed b a hb ha)).div_const 2) hlow
    erw [integral_const_mul, hT _ hm, hS] at h
    exact h
  · have h := integral_mono_ae (((ig_mixed a b ha hb).add (ig_mixed b a hb ha)).div_const 2)
      ((((ig a ha).const_mul ((a/√(a*b))^d)).add
        ((ig b hb).const_mul ((b/√(a*b))^d))).div_const 2) hhigh
    erw [hS, integral_div,
      integral_add ((ig a ha).const_mul ((a/√(a*b))^d)) ((ig b hb).const_mul ((b/√(a*b))^d)),
      integral_const_mul, integral_const_mul, hT _ ha, hT _ hb] at h
    linarith [h]

private theorem abs_mul_lt_one {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) : |r*s| < 1 := by
  rw [abs_mul]
  calc
    |r| * |s| ≤ |r| * 1 := mul_le_mul_of_nonneg_left hs.le (abs_nonneg r)
    _ < 1 := by simpa using hr

private theorem mixed_factorization {d : ℕ} {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1)
    (x : Space d) :
    let u := (1+r)*(1+s)/(1-r*s)
    let v := (1-r)*(1-s)/(1-r*s)
    density d (1+r) (1-r) x * density d (1+s) (1-s) x / density d 1 1 x =
      (1-r*s)⁻¹ ^ d * density d u v x := by
  let a := 1+r
  let b := 1-r
  let c := 1+s
  let e := 1-s
  let j := 1-r*s
  let u := a*c/j
  let v := b*e/j
  have ⟨hrl,hru⟩ := abs_lt.mp hr
  have ⟨hsl,hsu⟩ := abs_lt.mp hs
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have he : 0 < e := by dsimp [e]; linarith
  have hj : 0 < j := by
    have h := (abs_lt.mp (abs_mul_lt_one hr hs)).2
    dsimp [j]
    linarith
  have hu : 0 < u := div_pos (mul_pos ha hc) hj
  have hv : 0 < v := div_pos (mul_pos hb he) hj
  change density d a b x * density d c e x / density d 1 1 x = j⁻¹ ^ d * density d u v x
  let p (v w : ℝ) := -energy x.1/(2*v) - energy x.2/(2*w)
  have hh : p a b + p c e - p 1 1 = p u v := by
    dsimp [p, a, b, c, e, j, u, v]
    have ha' : 1 + r ≠ 0 := ha.ne'
    have hb' : 1 - r ≠ 0 := hb.ne'
    have hc' : 1 + s ≠ 0 := hc.ne'
    have he' : 1 - s ≠ 0 := he.ne'
    field_simp
    ring
  have hnorm : normalizer a b * normalizer c e / normalizer 1 1 = j⁻¹ * normalizer u v := by
    have hrad : √(u*v) * j = √(a*b) * √(c*e) := by
      rw [← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
      have hmul : u*v = ((a*b)*(c*e)) / (j*j) := by dsimp [u,v]; ring
      rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_mul_self hj.le,
        div_mul_cancel₀ _ hj.ne']
    have h1 : 0 < √(a*b) := by positivity
    have h2 : 0 < √(c*e) := by positivity
    have h3 : 0 < √(u*v) := by positivity
    rw [normalizer_same zero_lt_one, normalizer, normalizer, normalizer]
    field_simp
    rw [mul_comm j]
    exact hrad
  rw [density_eq ha hb, density_eq hc he, density_eq zero_lt_one zero_lt_one, density_eq hu hv]
  change normalizer a b ^ d * Real.exp (p a b) * (normalizer c e ^ d * Real.exp (p c e)) /
    (normalizer 1 1 ^ d * Real.exp (p 1 1)) = j⁻¹ ^ d * (normalizer u v ^ d * Real.exp (p u v))
  calc
    _ = (normalizer a b * normalizer c e / normalizer 1 1) ^ d *
          (Real.exp (p a b) * Real.exp (p c e) / Real.exp (p 1 1)) := by
        rw [div_pow, mul_pow]
        ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_sub, hh, hnorm, mul_pow, ← mul_assoc]

/-- The mixed second moment of the two likelihood ratios at the isotropic Gaussian. -/
theorem mixed_integral (d : ℕ) {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) :
    (∫ x : Space d, density d (1+r) (1-r) x * density d (1+s) (1-s) x / density d 1 1 x) =
      (1-r*s)⁻¹ ^ d := by
  have ⟨hrl,hru⟩ := abs_lt.mp hr
  have ⟨hsl,hsu⟩ := abs_lt.mp hs
  have hj : 0 < 1-r*s := by
    have h := (abs_lt.mp (abs_mul_lt_one hr hs)).2
    linarith
  have hu : 0 < (1+r)*(1+s)/(1-r*s) :=
    div_pos (mul_pos (by linarith) (by linarith)) hj
  have hv : 0 < (1-r)*(1-s)/(1-r*s) :=
    div_pos (mul_pos (by linarith) (by linarith)) hj
  simp_rw [mixed_factorization hr hs]
  rw [integral_const_mul, normalized hu hv, mul_one]


private theorem ref_meas (d : ℕ) :
    Measurable (fun x => ENNReal.ofReal (density d 1 1 x)) :=
  (measurable_density d 1 1).ennreal_ofReal

private theorem ref_top (d : ℕ) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ENNReal.ofReal (density d 1 1 x) < ⊤ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top

private instance ref_probability (d : ℕ) : IsProbabilityMeasure (reference d) where
  measure_univ := by
    rw [reference, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_density d 1 1)
        (ae_of_all _ fun x => (positive zero_lt_one zero_lt_one x).le),
      normalized zero_lt_one zero_lt_one, ENNReal.ofReal_one]

private theorem ref_integral {d : ℕ} (g : Space d → ℝ) :
    ∫ x, g x ∂reference d = mean d 1 1 g := by
  rw [reference, integral_withDensity_eq_integral_toReal_smul (ref_meas d) (ref_top d), mean]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (positive zero_lt_one zero_lt_one x).le, smul_eq_mul, mul_comm]

private def ratio (d : ℕ) (r : ℝ) (x : Space d) : ℝ :=
  density d (1+r) (1-r) x / density d 1 1 x

@[fun_prop] private theorem ratio_meas (d : ℕ) (r : ℝ) : Measurable (ratio d r) :=
  (measurable_density d (1+r) (1-r)).div (measurable_density d 1 1)

private theorem ratio_second_integrable {d : ℕ} {r : ℝ} (hr : |r| < 1) :
    Integrable (fun x => ratio d r x ^ 2) (reference d) := by
  rw [reference, integrable_withDensity_iff_integrable_smul' (ref_meas d) (ref_top d)]
  have hEq (x : Space d) : (ENNReal.ofReal (density d 1 1 x)).toReal • ratio d r x ^ 2 =
      (1-r*r)⁻¹ ^ d * density d ((1+r)*(1+r)/(1-r*r)) ((1-r)*(1-r)/(1-r*r)) x := by
    rw [ENNReal.toReal_ofReal (positive zero_lt_one zero_lt_one x).le, smul_eq_mul, ratio,
      ← mixed_factorization hr hr]
    field_simp [(positive zero_lt_one zero_lt_one x).ne']
  simp_rw [hEq]
  exact (integrable_density d _ _).const_mul _

private theorem ratio_lp {d : ℕ} {r : ℝ} (hr : |r| < 1) :
    MemLp (ratio d r) 2 (reference d) :=
  (memLp_two_iff_integrable_sq (ratio_meas d r).aestronglyMeasurable).2 (ratio_second_integrable hr)

private theorem density_ratio_cancel {d : ℕ} (r : ℝ) (x : Space d) :
    ratio d r x * density d 1 1 x = density d (1+r) (1-r) x := by
  rw [ratio, div_mul_cancel₀ _ (positive zero_lt_one zero_lt_one x).ne']

private theorem ratio_expectation {d : ℕ} {r : ℝ} (hr : |r| < 1) :
    ∫ x, ratio d r x ∂reference d = 1 := by
  have h := abs_lt.mp hr
  rw [ref_integral, mean]
  simp_rw [density_ratio_cancel]
  exact normalized (by linarith) (by linarith)

private theorem ratio_mixed {d : ℕ} {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) :
    ∫ x, ratio d r x * ratio d s x ∂reference d = (1-r*s)⁻¹ ^ d := by
  rw [ref_integral, mean, ← mixed_integral d hr hs]
  congr 1
  ext x
  rw [mul_assoc, density_ratio_cancel, ratio, div_mul_eq_mul_div]

private theorem cov_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, g x^2 ∂μ) := by
  let u := hf.toLp f
  let v := hg.toLp g
  have huv : ⟪u, v⟫_ℝ = ∫ x, f x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change ⟪u x, v x⟫_ℝ = _
    rw [hx, hy, real_inner_comm]
    rfl
  have huu : ‖u‖^2 = ∫ x, f x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change ⟪u x, u x⟫_ℝ = _
    rw [hx, pow_two]
    rfl
  have hvv : ‖v‖^2 = ∫ x, g x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change ⟪v x, v x⟫_ℝ = _
    rw [hx, pow_two]
    rfl
  have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rwa [sq_abs, mul_pow, huv, huu, hvv] at hb


private theorem variance_ratio {d : ℕ} {r : ℝ} (hr : |r| < 1) :
    variance (ratio d r) (reference d) = (1-r*r)⁻¹ ^ d - 1 := by
  rw [variance_eq_sub (ratio_lp hr)]
  change (∫ x, ratio d r x ^ 2 ∂reference d) -
    (∫ x, ratio d r x ∂reference d)^2 = _
  rw [ratio_expectation hr, one_pow]
  simp only [pow_two]
  rw [ratio_mixed hr hr]

private theorem ratio_weighted {d : ℕ} (r : ℝ) (f : Space d → ℝ) :
    ∫ x, f x * ratio d r x ∂reference d = mean d (1+r) (1-r) f := by
  rw [ref_integral, mean, mean]
  simp_rw [mul_assoc, density_ratio_cancel]

private theorem sym_ratio_variance {d : ℕ} {r : ℝ} (hr : |r| < 1) :
    variance (fun x => (1/2 : ℝ) * (ratio d r x + ratio d (-r) x)) (reference d) =
      ((1-r^2)⁻¹ ^ d + (1+r^2)⁻¹ ^ d)/2 - 1 := by
  let μ := reference d
  have hneg : |-r| < 1 := by simpa using hr
  have hrp : MemLp (ratio d r) 2 μ := ratio_lp hr
  have hrn : MemLp (ratio d (-r)) 2 μ := ratio_lp hneg
  have hcov : covariance (ratio d r) (ratio d (-r)) μ = (1+r^2)⁻¹ ^ d - 1 := by
    rw [covariance_eq_sub hrp hrn]
    change (∫ x, ratio d r x * ratio d (-r) x ∂μ) -
      (∫ x, ratio d r x ∂μ) * (∫ x, ratio d (-r) x ∂μ) = _
    rw [ratio_mixed hr hneg, ratio_expectation hr, ratio_expectation hneg,
      mul_one, pow_two, mul_neg, sub_neg_eq_add]
  rw [variance_const_mul, variance_fun_add hrp hrn, variance_ratio hr, variance_ratio hneg,
    hcov, neg_mul_neg, pow_two]
  ring

/-- The squared change of mean is controlled by the observable and likelihood variances. -/
theorem swap_covariance_bound {d : ℕ} {r : ℝ} (hr : |r| < 1)
    {f : Space d → ℝ} (hf2 : MemLp f 2 (reference d))
    (hs : ∀ᵐ x ∂(volume : Measure (Space d)), f x.swap = f x) :
    (mean d (1+r) (1-r) f - mean d 1 1 f)^2 ≤
      mean d 1 1 (fun x => (f x - mean d 1 1 f)^2) *
        (((1-r^2)⁻¹ ^ d + (1+r^2)⁻¹ ^ d)/2 - 1) := by
  let μ := reference d
  let g (x : Space d) := (1/2 : ℝ) * (ratio d r x + ratio d (-r) x)
  have hneg : |-r| < 1 := by simpa using hr
  have hrp : MemLp (ratio d r) 2 μ := ratio_lp hr
  have hrn : MemLp (ratio d (-r)) 2 μ := ratio_lp hneg
  have hg2 : MemLp g 2 μ := (hrp.add hrn).const_mul _
  have heg : ∫ x, g x ∂μ = 1 := by
    rw [show g = fun x => (1/2 : ℝ) * (ratio d r x + ratio d (-r) x) from rfl,
      integral_const_mul, integral_add (hrp.integrable (by simp)) (hrn.integrable (by simp)),
      ratio_expectation hr, ratio_expectation hneg]
    norm_num
  have hems : mean d (1 + -r) (1 - -r) f = mean d (1+r) (1-r) f := by
    rw [← sub_eq_add_neg, sub_neg_eq_add, mean_swap (1-r) (1+r) f hs]
  have hef : ∫ x, f x ∂μ = mean d 1 1 f := ref_integral _
  have hproduct : ∫ x, f x * g x ∂μ = mean d (1+r) (1-r) f := by
    have heq (x : Space d) :
        f x * g x = (1/2 : ℝ) * (f x * ratio d r x + f x * ratio d (-r) x) := by
      dsimp [g]
      ring
    simp_rw [heq]
    erw [integral_const_mul, integral_add (hf2.integrable_mul hrp) (hf2.integrable_mul hrn),
      ratio_weighted, ratio_weighted, hems]
    ring
  have hgvar : variance g μ = ((1-r^2)⁻¹ ^ d + (1+r^2)⁻¹ ^ d)/2 - 1 :=
    sym_ratio_variance hr
  have hcov : covariance f g μ = mean d (1+r) (1-r) f - mean d 1 1 f := by
    rw [covariance_eq_sub hf2 hg2]
    change (∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) = _
    rw [hproduct, hef, heg, mul_one]
  have hCS := cov_sq_le (hf2.sub (memLp_const (∫ x, f x ∂μ)))
    (hg2.sub (memLp_const (∫ x, g x ∂μ)))
  change (covariance f g μ)^2 ≤
    (∫ x, (f x - (∫ y, f y ∂μ))^2 ∂μ) * (∫ x, (g x - (∫ y, g y ∂μ))^2 ∂μ) at hCS
  rw [← variance_eq_integral hf2.aemeasurable, ← variance_eq_integral hg2.aemeasurable, hcov] at hCS
  rw [hgvar] at hCS
  have hvar_exact :
      variance f μ = mean d 1 1 (fun x => (f x - mean d 1 1 f)^2) := by
    rw [variance_eq_integral hf2.aemeasurable, hef]
    exact ref_integral _
  change (mean d (1+r) (1-r) f - mean d 1 1 f)^2 ≤ variance f μ * _ at hCS
  rwa [hvar_exact] at hCS

end
end D5.S3.Analytic.Probability.GaussianPairComparison
