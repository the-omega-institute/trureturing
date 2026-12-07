/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite products of positive Poisson weights delay the exact prime-power jumps. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonPrimePowers
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The highest continuous derivative of a product-weighted cosine trace differs from a
signed single-width trace by a differentiable function. The product may have repeated widths. -/

set_option autoImplicit false

noncomputable section

open Real Set
open scoped ContDiff
open D5.S3.Weil.Mertens.IntegratedExplicit
open D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonWidth

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct

private def tailWeight (widths : List ℝ) (x : ℝ) : ℝ :=
  (widths.map fun r => (r + x)⁻¹).prod

private def attenuation (widths : List ℝ) (x : ℝ) : ℝ :=
  (widths.map fun r => x / (r + x)).prod

private theorem tailWeight_nonneg (widths : List ℝ)
    (hwidths : ∀ r ∈ widths, 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ tailWeight widths x := by
  apply List.prod_nonneg
  rintro _ h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  exact inv_nonneg.mpr (add_nonneg (hwidths r hr).le hx)

private theorem reciprocal_bound {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (1 + x) * (r + x)⁻¹ ≤ 1 + r⁻¹ := by
  have hpositive := add_pos_of_pos_of_nonneg hr hx
  rw [← div_eq_mul_inv, div_le_iff₀ hpositive]
  have hnonneg : 0 ≤ r⁻¹ * x := mul_nonneg (inv_nonneg.mpr hr.le) hx
  rw [add_mul, one_mul, mul_add, inv_mul_cancel₀ hr.ne']
  linarith

private theorem tailWeight_bound (widths : List ℝ)
    (hwidths : ∀ r ∈ widths, 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ widths.length * tailWeight widths x ≤
      (widths.map fun r => 1 + r⁻¹).prod := by
  induction widths with
  | nil => simp [tailWeight]
  | cons r widths ih =>
    have hr : 0 < r := hwidths r (by simp)
    have htail : ∀ a ∈ widths, 0 < a := fun a ha => hwidths a (by simp [ha])
    simp only [tailWeight, List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    change ((1 + x) * (1 + x) ^ widths.length) *
        ((r + x)⁻¹ * tailWeight widths x) ≤
      (1 + r⁻¹) * (widths.map fun a => 1 + a⁻¹).prod
    rw [mul_mul_mul_comm]
    exact mul_le_mul (reciprocal_bound hr hx) (ih htail)
      (mul_nonneg (pow_nonneg (by linarith) _) (tailWeight_nonneg _ htail hx)) (by positivity)

private theorem abs_pow_bound (g : ℝ) {k n : ℕ} (hk : k ≤ 2 * n) :
    |g| ^ k ≤ (1 + g ^ 2) ^ n := by
  by_cases hg : |g| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg g) hg).trans
      (one_le_pow₀ (by linarith [sq_nonneg g]))
  · calc
      _ ≤ |g| ^ (2 * n) := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hg)) hk
      _ = (g ^ 2) ^ n := by rw [pow_mul, sq_abs]
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg g) (by linarith) _

private theorem attenuation_eq (widths : List ℝ) (x : ℝ) :
    attenuation widths x = x ^ widths.length * tailWeight widths x := by
  induction widths with
  | nil => simp [attenuation, tailWeight]
  | cons r widths ih =>
    change x / (r + x) * attenuation widths x =
      x ^ (widths.length + 1) * ((r + x)⁻¹ * tailWeight widths x)
    rw [ih, pow_succ, div_eq_mul_inv]
    ring

private theorem attenuation_bounds (widths : List ℝ)
    (hwidths : ∀ r ∈ widths, 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ attenuation widths x ∧ attenuation widths x ≤ 1 ∧
      x * (1 - attenuation widths x) ≤ widths.sum := by
  induction widths with
  | nil => simp [attenuation]
  | cons r widths ih =>
    have hr := hwidths r (by simp)
    have hp := add_pos_of_pos_of_nonneg hr hx
    have hb : 0 ≤ x / (r + x) := div_nonneg hx hp.le
    have hle : x / (r + x) ≤ 1 := (div_le_one hp).mpr (by linarith)
    obtain ⟨h₀, h₁, h₂⟩ := ih (fun a ha => hwidths a (by simp [ha]))
    change 0 ≤ x / (r + x) * attenuation widths x ∧
      x / (r + x) * attenuation widths x ≤ 1 ∧
      x * (1 - x / (r + x) * attenuation widths x) ≤ r + widths.sum
    refine ⟨mul_nonneg hb h₀, (mul_le_of_le_one_right hb h₁).trans hle, ?_⟩
    have hsingle : x * (1 - x / (r + x)) = r * (x / (r + x)) := by
      field_simp [hp.ne']
      ring
    have hremaining : x * (1 - attenuation widths x) * (x / (r + x)) ≤
        x * (1 - attenuation widths x) :=
      mul_le_of_le_one_right (mul_nonneg hx (sub_nonneg.mpr h₁)) hle
    calc
      _ = x * (1 - x / (r + x)) +
          x * (1 - attenuation widths x) * (x / (r + x)) := by ring
      _ ≤ r + widths.sum :=
        add_le_add (hsingle ▸ mul_le_of_le_one_right hr.le hle) (hremaining.trans h₂)

private def mode (r : ℝ) (widths : List ℝ) (g t : ℝ) : ℝ :=
  (r + g ^ 2)⁻¹ * tailWeight widths (g ^ 2) * cos (g * t)

private theorem contDiff_mode (r g : ℝ) (widths : List ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (mode r widths g) := by
  have hcos : ContDiff ℝ n (fun t : ℝ => cos (g * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul hcos

private theorem mode_iter (r g t : ℝ) (widths : List ℝ) (k : ℕ) :
    iteratedDeriv k (mode r widths g) t =
      ((r + g ^ 2)⁻¹ * tailWeight widths (g ^ 2)) *
        (g ^ k * iteratedDeriv k cos (g * t)) := by
  unfold mode
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul Real.contDiff_cos g]

private theorem mode_bound {r : ℝ} (hr : 0 < r) (widths : List ℝ)
    (hwidths : ∀ a ∈ widths, 0 < a) (g t : ℝ) (k : ℕ) (hk : k ≤ 2 * widths.length) :
    ‖iteratedFDeriv ℝ k (mode r widths g) t‖ ≤
      ((widths.map fun a => 1 + a⁻¹).prod) * (r + g ^ 2)⁻¹ := by
  have hrg : 0 < r + g ^ 2 := by positivity
  have hw := tailWeight_nonneg widths hwidths (sq_nonneg g)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mode_iter, Real.norm_eq_abs]
  simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hrg, abs_of_nonneg hw]
  calc
    _ ≤ ((r + g ^ 2)⁻¹ * tailWeight widths (g ^ 2)) * |g| ^ k :=
      mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (Real.abs_iteratedDeriv_cos_le_one k (g * t)))
        (mul_nonneg (inv_nonneg.mpr hrg.le) hw)
    _ = (|g| ^ k * tailWeight widths (g ^ 2)) * (r + g ^ 2)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (abs_pow_bound g hk) hw).trans
        (tailWeight_bound widths hwidths (sq_nonneg g))) (inv_nonneg.mpr hrg.le)

private def cosineSeries {ι : Type*} (g w : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, w i * cos (g i * t)

private theorem cosineSeries_summable {ι : Type*} (g w : ι → ℝ) (hw : Summable fun i => |w i|)
    (t : ℝ) : Summable fun i => w i * cos (g i * t) := by
  apply hw.of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private def correctionWeight (r : ℝ) (widths : List ℝ) (g : ℝ) : ℝ :=
  (r + g ^ 2)⁻¹ * (attenuation widths (g ^ 2) - 1)

private theorem correctionWeight_bound {r : ℝ} (hr : 0 < r) (widths : List ℝ)
    (hwidths : ∀ a ∈ widths, 0 < a) (g : ℝ) :
    |correctionWeight r widths g| ≤ (r + g ^ 2)⁻¹ ∧
      |correctionWeight r widths g * g| ≤ (1 + widths.sum) * (r + g ^ 2)⁻¹ := by
  have hrg : 0 < r + g ^ 2 := by positivity
  obtain ⟨h₀, h₁, h₂⟩ := attenuation_bounds widths hwidths (sq_nonneg g)
  have hg : |g| ≤ 1 + g ^ 2 := by
    nlinarith [sq_abs g, sq_nonneg (|g| - 1)]
  have hdef : |correctionWeight r widths g| =
      (r + g ^ 2)⁻¹ * (1 - attenuation widths (g ^ 2)) := by
    simp only [correctionWeight, abs_mul, abs_inv, abs_of_pos hrg,
      abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub]
  constructor
  · rw [hdef]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hrg.le) (by linarith)
  · rw [abs_mul, hdef]
    calc
      _ ≤ (r + g ^ 2)⁻¹ * (1 - attenuation widths (g ^ 2)) * (1 + g ^ 2) :=
        mul_le_mul_of_nonneg_left hg (mul_nonneg (inv_nonneg.mpr hrg.le) (sub_nonneg.mpr h₁))
      _ = ((1 - attenuation widths (g ^ 2)) +
          g ^ 2 * (1 - attenuation widths (g ^ 2))) * (r + g ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (by linarith) h₂) (inv_nonneg.mpr hrg.le)

private theorem correction_differentiable {ι : Type*} (g : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (widths : List ℝ) (hwidths : ∀ a ∈ widths, 0 < a)
    (hs : Summable fun i => (r + g i ^ 2)⁻¹) :
    Differentiable ℝ (cosineSeries g (fun i => correctionWeight r widths (g i))) := by
  intro t
  let w (i : ι) : ℝ := correctionWeight r widths (g i)
  have h := hasDerivAt_tsum (g := fun i x => w i * cos (g i * x))
    (g' := fun i x => -(w i * g i) * sin (g i * x)) (y₀ := 0)
    (hs.mul_left (1 + widths.sum)) ?_ ?_ ?_ t
  · exact h.differentiableAt
  · intro i x
    convert (((hasDerivAt_id x).const_mul (g i)).cos.const_mul (w i)) using 1
    · rfl
    · simp only [mul_comm (g i), id_eq]
      ring
  · intro i x
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (correctionWeight_bound hr widths hwidths (g i)).2
  · simp only [mul_zero, cos_zero, mul_one]
    exact hs.of_norm_bounded fun i => by
      rw [Real.norm_eq_abs]
      exact (correctionWeight_bound hr widths hwidths (g i)).1

private theorem series_top_deriv {ι : Type*} (g : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (widths : List ℝ) (hwidths : ∀ a ∈ widths, 0 < a)
    (hs : Summable fun i => (r + g i ^ 2)⁻¹) :
    ContDiff ℝ (↑(2 * widths.length : ℕ)) (fun t => ∑' i, mode r widths (g i) t) ∧
      iteratedDeriv (2 * widths.length) (fun t => ∑' i, mode r widths (g i) t) =
        fun t => (-1 : ℝ) ^ widths.length *
          (cosineSeries g (fun i => (r + g i ^ 2)⁻¹) t +
            cosineSeries g (fun i => correctionWeight r widths (g i)) t) := by
  let C := (widths.map fun a => 1 + a⁻¹).prod
  let N := 2 * widths.length
  have hb (k : ℕ) (i : ι) (t : ℝ) (hk : (k : ℕ∞) ≤ N) :
      ‖iteratedFDeriv ℝ k (mode r widths (g i)) t‖ ≤ C * (r + g i ^ 2)⁻¹ :=
    mode_bound hr widths hwidths (g i) t k (by exact_mod_cast hk)
  have hsC := hs.mul_left C
  refine ⟨contDiff_tsum (fun i => contDiff_mode r (g i) widths _) (fun _ _ => hsC) hb, ?_⟩
  funext t
  have hreg := iteratedFDeriv_tsum_apply
    (f := fun i => mode r widths (g i))
    (v := fun _ i => C * (r + g i ^ 2)⁻¹)
    (fun i => contDiff_mode r (g i) widths N)
    (fun _ _ => hsC) hb (k := N) le_rfl t
  have hfs : Summable fun i => iteratedFDeriv ℝ N (mode r widths (g i)) t :=
    hsC.of_norm_bounded fun i => hb _ i t le_rfl
  have hbase : Summable fun i => |(r + g i ^ 2)⁻¹| := by
    convert hs using 1
    funext i
    exact abs_of_nonneg (by positivity)
  have hc : Summable fun i => |correctionWeight r widths (g i)| := by
    apply hs.of_norm_bounded
    intro i
    rw [Real.norm_eq_abs, abs_abs]
    exact (correctionWeight_bound hr widths hwidths (g i)).1
  change iteratedDeriv N (fun t => ∑' i, mode r widths (g i) t) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, hreg, ContinuousMultilinearMap.tsum_eval hfs]
  unfold cosineSeries
  rw [← (cosineSeries_summable g _ hbase t).tsum_add (cosineSeries_summable g _ hc t),
    ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, mode_iter]
  change (r + g i ^ 2)⁻¹ * tailWeight widths (g i ^ 2) *
      (g i ^ (2 * widths.length) * iteratedDeriv (2 * widths.length) cos (g i * t)) = _
  rw [Real.iteratedDeriv_even_cos, pow_mul, correctionWeight, attenuation_eq]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  ring

private theorem actual_resolvent_summable {r : ℝ} (hr : 0 < r) :
    Summable fun i => (r + actualFrequency i ^ 2)⁻¹ := by
  have hs : Summable (baseWeight actualFrequency) :=
    actualBase_summable fun t => Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
  apply (hs.mul_left (1 + r⁻¹)).of_norm_bounded
  intro i
  let g := actualFrequency i
  have hg : 0 ≤ g ^ 2 := sq_nonneg _
  have hpos : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change (r + g ^ 2)⁻¹ ≤ (1 + r⁻¹) * (1 / (1 / 4 + g ^ 2))
  rw [one_div, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc
    _ = (1 / 4 + g ^ 2) * (r + g ^ 2)⁻¹ := mul_comm _ _
    _ ≤ (1 + g ^ 2) * (r + g ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := reciprocal_bound hr hg

/-- The unnormalized cosine trace with one positive squared width and a list of further
positive squared widths, all applied to each occurrence of the same zero. -/
def productTrace (r : ℝ) (widths : List ℝ) (t : ℝ) : ℝ :=
  ∑' i, (r + actualFrequency i ^ 2)⁻¹ *
    (widths.map fun a => (a + actualFrequency i ^ 2)⁻¹).prod * cos (actualFrequency i * t)

/-- A product of `m` positive-width resolvents delays the prime-power corners to the
`2 * (m - 1)`-st derivative. The exact right-minus-left slope changes sign with parity. -/
theorem primePowerJumps (widths : List ℝ) {r : ℝ} (hr : 0 < r)
    (hwidths : ∀ a ∈ widths, 0 < a) :
    let k := 2 * widths.length
    let W := iteratedDeriv k (productTrace r widths)
    ContDiff ℝ (↑k) (productTrace r widths) ∧
      (∀ {t : ℝ}, 0 < t →
        (DifferentiableAt ℝ W t ↔ ∀ q : ℕ, IsPrimePow q → t ≠ log q)) ∧
      (∀ {q : ℕ}, IsPrimePow q →
        DifferentiableWithinAt ℝ W (Iic (log q)) (log q) ∧
        DifferentiableWithinAt ℝ W (Ici (log q)) (log q) ∧
        derivWithin W (Ici (log q)) (log q) - derivWithin W (Iic (log q)) (log q) =
          (-1 : ℝ) ^ widths.length * (ArithmeticFunction.vonMangoldt q / sqrt q)) := by
  dsimp only
  have hs := actual_resolvent_summable hr
  obtain ⟨hreg, htop⟩ := series_top_deriv actualFrequency hr widths hwidths hs
  let c := cosineSeries actualFrequency (fun i => correctionWeight r widths (actualFrequency i))
  let S := actualTrace (sqrt r)
  let a := (-1 : ℝ) ^ widths.length
  have hpos : 0 < sqrt r := sqrt_pos.2 hr
  have ha : a ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hd : Differentiable ℝ c :=
    correction_differentiable actualFrequency hr widths hwidths hs
  have hS : cosineSeries actualFrequency (fun i => (r + actualFrequency i ^ 2)⁻¹) = S := by
    funext t
    simp only [S, actualTrace, actualFrequency, cosineSeries, sq_sqrt hr.le, one_div]
  have hW : iteratedDeriv (2 * widths.length) (productTrace r widths) =
      fun t => a * (S t + c t) := by
    rw [hS] at htop
    exact htop
  rw [hW]
  obtain ⟨_, hregular, hcorners⟩ := ActualPoissonPrimePowers.classify hpos
  refine ⟨hreg, ?_, ?_⟩
  · intro t ht
    rw [← hregular ht]
    constructor
    · intro h
      have heq : (fun x => a⁻¹ * (a * (S x + c x)) - c x) = S := by
        funext x
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, add_sub_cancel_right]
      have hscaled := (h.const_mul a⁻¹).sub (hd t)
      change DifferentiableAt ℝ (fun x => a⁻¹ * (a * (S x + c x)) - c x) t at hscaled
      rw [heq] at hscaled
      exact hscaled
    · intro h
      exact (h.add (hd t)).const_mul a
  · intro q hq
    obtain ⟨hl, hr, hj⟩ := hcorners hq
    let t := log (q : ℝ)
    have hci : HasDerivWithinAt c (deriv c t) (Ici t) t :=
      (hd t).hasDerivAt.hasDerivWithinAt
    have hic : HasDerivWithinAt c (deriv c t) (Iic t) t :=
      (hd t).hasDerivAt.hasDerivWithinAt
    refine ⟨(hl.add hic.differentiableWithinAt).const_mul a,
      (hr.add hci.differentiableWithinAt).const_mul a, ?_⟩
    change derivWithin (fun x => a * (S x + c x)) (Ici t) t -
        derivWithin (fun x => a * (S x + c x)) (Iic t) t = _
    rw [derivWithin_const_mul_field, derivWithin_const_mul_field,
      derivWithin_fun_add hr hci.differentiableWithinAt,
      derivWithin_fun_add hl hic.differentiableWithinAt,
      hci.derivWithin (uniqueDiffWithinAt_Ici _), hic.derivWithin (uniqueDiffWithinAt_Iic _)]
    linear_combination a * hj

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonProduct
