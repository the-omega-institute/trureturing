/- GID: D5/S3/Weil/Pick/ThreeHeightBackgroundBudget
   generality: G
   mirror-B: D5/B/S3/Weil/Pick/ThreeHeightBackgroundBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sharp complete positive-measure budget for the three-height mirror witness. -/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Finiteness

/-!
# The sharp complete-measure budget of a three-height mirror witness

The real-pole response profile is maximized at one positive point. Its full
integral against every finite positive measure is bounded sharply by total
weighted mass. Equal atoms at the two square roots attain the bound.
The result controls the normalized cancelling direction; it does not identify
an arithmetic transfer or classify positivity of the full complex Gram.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set

namespace D5.S3.Weil.Pick.ThreeHeightBackgroundBudget

/-- The positive mirror-witness denominator at three heights above one. -/
def mirrorDenominator (a b c : ℝ) : ℝ :=
  (a ^ 2 - 1) * (b ^ 2 - 1) * (c ^ 2 - 1)

/-- The complete normalized response of a real pole with squared location x. -/
def profile (a b c x : ℝ) : ℝ :=
  x * (x + 1) / ((x + a ^ 2) * (x + b ^ 2) * (x + c ^ 2))

/-- Integrating over every real pole retains the full weighted positive measure. -/
def response (a b c : ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ t, profile a b c (t ^ 2) ∂μ

/-- Balanced weighted atoms of total mass B at the two square roots of s. -/
def balancedAtoms (s B : ℝ) : Measure ℝ :=
  ENNReal.ofReal (B / 2) • Measure.dirac (Real.sqrt s) +
    ENNReal.ofReal (B / 2) • Measure.dirac (-Real.sqrt s)

private theorem product_pos (a b c x : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hx : 0 ≤ x) :
    0 < (x + a ^ 2) * (x + b ^ 2) * (x + c ^ 2) := by
  positivity

private theorem stationary_exists (D C : ℝ) (hD : 0 < D) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ C = s ^ 2 + D * (s / (s + 1)) ^ 2 := by
  let h : ℝ → ℝ := fun u => u ^ 2 + D * (u / (u + 1)) ^ 2
  have hden : ∀ x ∈ Icc (0 : ℝ) (C + 1), x + 1 ≠ 0 := by
    intro x hx
    linarith [hx.1]
  have hcont : ContinuousOn h (Icc (0 : ℝ) (C + 1)) :=
    (continuousOn_id.pow 2).add (continuousOn_const.mul
      ((continuousOn_id.div (continuousOn_id.add continuousOn_const) hden).pow 2))
  have hzero : h 0 ≤ C := by simpa [h] using hC.le
  have htop : C ≤ h (C + 1) := by
    dsimp [h]
    nlinarith [mul_nonneg hD.le (sq_nonneg ((C + 1) / (C + 1 + 1)))]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ C + 1 by linarith) hcont ⟨hzero, htop⟩
  have hspos : 0 < s := by
    by_contra hn
    have hs0 : s = 0 := by linarith [hs.1]
    simp [hs0, h] at he
    linarith
  exact ⟨s, hspos, he.symm⟩

set_option maxRecDepth 2048 in
private theorem profile_gap (a b c s x : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (hx : 0 ≤ x)
    (hstat : a ^ 2 * b ^ 2 * c ^ 2 =
      s ^ 2 + mirrorDenominator a b c * (s / (s + 1)) ^ 2) :
    profile a b c s - profile a b c x =
      (x - s) ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2 + s ^ 2 * x) * (s + 1) /
        (s * ((x + a ^ 2) * (x + b ^ 2) * (x + c ^ 2)) *
          ((s + a ^ 2) * (s + b ^ 2) * (s + c ^ 2))) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hp := ne_of_gt (product_pos a b c x ha hb hc hx)
  have hps := ne_of_gt (product_pos a b c s ha hb hc hs.le)
  have hstation : a ^ 2 * b ^ 2 * c ^ 2 * (s + 1) ^ 2 =
      s ^ 2 * ((s + 1) ^ 2 + mirrorDenominator a b c) := by
    field_simp [hs1] at hstat
    linear_combination hstat
  unfold profile
  field_simp [ne_of_gt hs, hp, hps]
  dsimp [mirrorDenominator] at hstation
  linear_combination -x * (x - s) * hstation

private theorem profile_peak (a b c s : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hstat : a ^ 2 * b ^ 2 * c ^ 2 =
      s ^ 2 + mirrorDenominator a b c * (s / (s + 1)) ^ 2) :
    0 < profile a b c s ∧ ∀ x : ℝ, 0 ≤ x →
      profile a b c x ≤ profile a b c s ∧
        (profile a b c x = profile a b c s ↔ x = s) := by
  refine ⟨div_pos (mul_pos hs (by linarith))
    (product_pos a b c s ha hb hc hs.le), ?_⟩
  intro x hx
  have hcoeff : 0 < (a ^ 2 * b ^ 2 * c ^ 2 + s ^ 2 * x) * (s + 1) /
      (s * ((x + a ^ 2) * (x + b ^ 2) * (x + c ^ 2)) *
        ((s + a ^ 2) * (s + b ^ 2) * (s + c ^ 2))) := by
    apply div_pos
    · positivity
    · exact mul_pos (mul_pos hs (product_pos a b c x ha hb hc hx))
        (product_pos a b c s ha hb hc hs.le)
  have hg := profile_gap a b c s x ha hb hc hs hx hstat
  rw [mul_assoc, mul_div_assoc] at hg
  have hnonneg := mul_nonneg (sq_nonneg (x - s)) hcoeff.le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have hz : (x - s) ^ 2 = 0 := by
      have hz' : (x - s) ^ 2 *
          ((a ^ 2 * b ^ 2 * c ^ 2 + s ^ 2 * x) * (s + 1) /
            (s * ((x + a ^ 2) * (x + b ^ 2) * (x + c ^ 2)) *
              ((s + a ^ 2) * (s + b ^ 2) * (s + c ^ 2)))) = 0 := by
        linarith
      exact (mul_eq_zero.mp hz').resolve_right (ne_of_gt hcoeff)
    nlinarith [sq_nonneg (x - s)]
  · rintro rfl
    rfl

private theorem response_bound (a b c s : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c)
    (hpeak : ∀ x : ℝ, 0 ≤ x → profile a b c x ≤ profile a b c s)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t : ℝ => profile a b c (t ^ 2)) μ ∧
      response a b c μ ≤ μ.real univ * profile a b c s := by
  have hcont : Continuous (fun t : ℝ => profile a b c (t ^ 2)) := by
    unfold profile
    fun_prop (disch := intro t; positivity)
  have hi : Integrable (fun t : ℝ => profile a b c (t ^ 2)) μ := by
    apply (integrable_const (profile a b c s)).mono' hcont.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold profile; positivity)]
    exact hpeak (t ^ 2) (sq_nonneg t)
  refine ⟨hi, ?_⟩
  simpa [response, integral_const, smul_eq_mul] using
    integral_mono hi (integrable_const (profile a b c s))
      (fun t => hpeak (t ^ 2) (sq_nonneg t))

private instance balancedAtoms_finite (s B : ℝ) : IsFiniteMeasure (balancedAtoms s B) := by
  constructor
  simp only [balancedAtoms, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  finiteness

private theorem balanced_mass (s B : ℝ) (hB : 0 ≤ B) :
    (balancedAtoms s B).real univ = B := by
  have hhalf : 0 ≤ B / 2 := by linarith
  have hu : balancedAtoms s B univ = ENNReal.ofReal B := by
    simp only [balancedAtoms, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hhalf hhalf]
    congr 1
    ring
  rw [measureReal_def, hu, ENNReal.toReal_ofReal hB]

private theorem balanced_response (a b c s B : ℝ) (hs : 0 ≤ s) (hB : 0 ≤ B) :
    response a b c (balancedAtoms s B) = B * profile a b c s := by
  let f : ℝ → ℝ := fun t => profile a b c (t ^ 2)
  have hi (u : ℝ) : Integrable f (ENNReal.ofReal (B / 2) • Measure.dirac u) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  change (∫ t, f t ∂balancedAtoms s B) = _
  rw [balancedAtoms, integral_add_measure (hi _) (hi _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, f, neg_sq,
    Real.sq_sqrt hs, ENNReal.toReal_ofReal (show 0 ≤ B / 2 by linarith)]
  ring

/-- The normalized three-height response has a unique positive peak and a sharp
complete-measure budget. The two balanced weighted atoms attain every
nonnegative prescribed mass, including the zero measure. -/
theorem sharp_complete_background_budget (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < mirrorDenominator a b c) :
    ∃ s : ℝ, 0 < s ∧
      a ^ 2 * b ^ 2 * c ^ 2 =
        s ^ 2 + mirrorDenominator a b c * (s / (s + 1)) ^ 2 ∧
      (∀ u : ℝ, 0 < u →
        a ^ 2 * b ^ 2 * c ^ 2 =
          u ^ 2 + mirrorDenominator a b c * (u / (u + 1)) ^ 2 → u = s) ∧
      0 < profile a b c s ∧
      (∀ x : ℝ, 0 ≤ x → profile a b c x ≤ profile a b c s ∧
        (profile a b c x = profile a b c s ↔ x = s)) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Integrable (fun t : ℝ => profile a b c (t ^ 2)) μ ∧
          response a b c μ ≤ μ.real univ * profile a b c s) ∧
      ∀ B : ℝ, 0 ≤ B →
        (balancedAtoms s B).real univ = B ∧
        response a b c (balancedAtoms s B) = B * profile a b c s ∧
        ((∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.real univ ≤ B →
          response a b c μ < 2 / mirrorDenominator a b c) ↔
          B < 2 / (mirrorDenominator a b c * profile a b c s)) := by
  have hC : 0 < a ^ 2 * b ^ 2 * c ^ 2 := by positivity
  obtain ⟨s, hs, hstat⟩ := stationary_exists (mirrorDenominator a b c)
    (a ^ 2 * b ^ 2 * c ^ 2) hD hC
  obtain ⟨hphi, hpeak⟩ := profile_peak a b c s ha hb hc hs hstat
  have hunique : ∀ u : ℝ, 0 < u →
      a ^ 2 * b ^ 2 * c ^ 2 =
        u ^ 2 + mirrorDenominator a b c * (u / (u + 1)) ^ 2 → u = s := by
    intro u hu hstation
    have hother := (profile_peak a b c u ha hb hc hu hstation).2
    exact (hpeak u hu.le).2.mp (le_antisymm (hpeak u hu.le).1 (hother s hs.le).1)
  have hbound := response_bound a b c s ha hb hc (fun x hx => (hpeak x hx).1)
  refine ⟨s, hs, hstat, hunique, hphi, hpeak, hbound, ?_⟩
  intro B hB
  have hmass := balanced_mass s B hB
  have hatt := balanced_response a b c s B hs.le hB
  refine ⟨hmass, hatt, ?_⟩
  constructor
  · intro h
    have hr := h (balancedAtoms s B) hmass.le
    rw [hatt] at hr
    have he : B < (2 / mirrorDenominator a b c) / profile a b c s :=
      (lt_div_iff₀ hphi).2 hr
    simpa only [div_div] using he
  · intro h μ _ hμ
    have hr : B * profile a b c s < 2 / mirrorDenominator a b c :=
      (lt_div_iff₀ hphi).1 (by simpa only [div_div] using h)
    exact lt_of_le_of_lt ((hbound μ).2.trans (mul_le_mul_of_nonneg_right hμ hphi.le)) hr

#print axioms sharp_complete_background_budget

end D5.S3.Weil.Pick.ThreeHeightBackgroundBudget
