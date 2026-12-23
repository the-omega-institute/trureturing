/- GID: D5/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/PressureResonanceGrowth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The limiting dust-pressure cubic has an attained maximal real growth rate. -/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth

/-- The shift exponent polynomial with nonnegative squared pressure and positive feedback. -/
def dispersion (z : ℂ) (p κ : ℝ) : ℂ := z^3 + (p : ℂ) * z - Complex.I * (κ : ℂ)

/-- The real growth supported by the completed square on the quadratic factor. -/
noncomputable def growth (p t : ℝ) : ℝ := Real.sqrt (3 * t^2 - 4 * p) / 2

private lemma positive_factor (p κ : ℝ) (hp : 0 ≤ p) (hκ : 0 < κ) :
    ∃ t : ℝ, 0 < t ∧ p < t^2 ∧ t^3 - p * t = κ := by
  let s := Real.sqrt p
  let M := s + κ + 1
  let g : ℝ → ℝ := fun t => t^3 - p * t
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = p := Real.sq_sqrt hp
  have hsm : s ≤ M := by dsimp [M]; linarith
  have hMκ : κ < M := by dsimp [M]; linarith
  have hgs : g s = 0 := by
    change s^3 - p*s = 0
    rw [← hs2]
    ring
  have hM2 : 1 ≤ M^2 - p := by
    dsimp [M]
    nlinarith [mul_nonneg hs hκ.le, sq_nonneg κ]
  have hgM : κ < g M := by
    change κ < M^3 - p*M
    calc
      κ < M := hMκ
      _ = M * 1 := (mul_one _).symm
      _ ≤ M * (M^2 - p) := mul_le_mul_of_nonneg_left hM2 (by linarith)
      _ = M^3 - p*M := by ring
  have hc : Continuous g := by unfold g; fun_prop
  have hmem : κ ∈ Set.Icc (g s) (g M) := ⟨by rw [hgs]; exact hκ.le, hgM.le⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hsm hc.continuousOn hmem
  change t^3 - p*t = κ at heq
  have htn : 0 ≤ t := hs.trans ht.1
  have htp : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := le_antisymm h htn
    rw [ht0] at heq
    norm_num at heq
    linarith
  have ht2 : p < t^2 := by
    by_contra! h
    have hb := mul_nonpos_of_nonneg_of_nonpos htn (sub_nonpos.mpr h)
    nlinarith
  exact ⟨t, htp, ht2, heq⟩

private lemma factor_dispersion (z : ℂ) {p κ t : ℝ} (ht : t^3 - p*t = κ) :
    dispersion z p κ =
      (z + (t : ℂ) * Complex.I) *
        (z^2 - (t : ℂ) * Complex.I * z + (p : ℂ) - (t : ℂ)^2) := by
  have htc : (t : ℂ)^3 - (p : ℂ)*(t : ℂ) = (κ : ℂ) := by exact_mod_cast ht
  unfold dispersion
  linear_combination Complex.I * htc + (t : ℂ)^2 * z * Complex.I_sq

private lemma real_part_bound (z : ℂ) {p κ t : ℝ}
    (ht : t^3 - p*t = κ) (hz : dispersion z p κ = 0) :
    z.re ≤ growth p t := by
  rw [factor_dispersion z ht, mul_eq_zero] at hz
  have hG : 0 ≤ growth p t := by unfold growth; positivity
  rcases hz with hz | hz
  · have hre := congrArg Complex.re hz
    have hz' : z.re = 0 := by simpa [Complex.mul_re] using hre
    rwa [hz']
  · let v := 2*z - (t : ℂ)*Complex.I
    have hv : v^2 = (↑(3*t^2 - 4*p : ℝ) : ℂ) := by
      dsimp [v]
      push_cast
      linear_combination 4 * hz + (t : ℂ)^2 * Complex.I_sq
    have vre : v.re = 2*z.re := by simp [v, Complex.mul_re]
    by_cases hvz : v.re = 0
    · have hz' : z.re = 0 := by linarith
      rwa [hz']
    · have hi := congrArg Complex.im hv
      simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at hi
      have hi' : v.re * v.im = 0 := by nlinarith [hi]
      have him := (mul_eq_zero.mp hi').resolve_left hvz
      have hr := congrArg Complex.re hv
      simp only [pow_two, Complex.mul_re, Complex.ofReal_re, him, zero_mul, sub_zero] at hr
      have hr2 : v.re^2 = 3*t^2-4*p := by simpa only [pow_two] using hr
      have hh : 0 ≤ 3*t^2-4*p := hr2 ▸ sq_nonneg v.re
      have hle : v.re ≤ Real.sqrt (3*t^2-4*p) := by
        by_contra! hn
        have hm := mul_pos (sub_pos.mpr hn)
          (by linarith [Real.sqrt_nonneg (3*t^2-4*p)] :
            0 < v.re + Real.sqrt (3*t^2-4*p))
        nlinarith [Real.sq_sqrt hh]
      unfold growth
      linarith

private lemma attained_real_part {p κ t : ℝ} (ht : t^3 - p*t = κ) :
    ∃ z : ℂ, dispersion z p κ = 0 ∧ z.re = growth p t := by
  by_cases h : 0 ≤ 3*t^2-4*p
  · let s := Real.sqrt (3*t^2-4*p)
    let z : ℂ := ((s : ℂ) + (t : ℂ)*Complex.I)/2
    have hsc : (s : ℂ)^2 = (↑(3*t^2-4*p : ℝ) : ℂ) := by
      have hsr : s^2 = 3*t^2-4*p := Real.sq_sqrt h
      exact_mod_cast hsr
    refine ⟨z, ?_, ?_⟩
    · rw [factor_dispersion z ht]
      apply mul_eq_zero.mpr
      right
      dsimp only [z]
      push_cast at hsc
      linear_combination (1 / 4 : ℂ) * hsc - ((t : ℂ)^2 / 4) * Complex.I_sq
    · simp [z, s, growth, Complex.mul_re]
  · refine ⟨-(t : ℂ)*Complex.I, ?_, ?_⟩
    · rw [factor_dispersion _ ht]
      apply mul_eq_zero.mpr
      left
      ring
    · simp [Complex.mul_re, growth, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]

/-- The limiting pressure cubic has an attained real-part envelope and a sharp growth threshold. -/
theorem growth_max :
    let f : ℂ → ℝ → ℝ → ℂ := dispersion
    ∀ p κ : ℝ, 0 ≤ p → 0 < κ →
      ∃ t : ℝ, 0 < t ∧ p < t^2 ∧ t^3 - p*t = κ ∧
        (∀ z : ℂ, f z p κ = 0 → z.re ≤ growth p t) ∧
        (∃ z : ℂ, f z p κ = 0 ∧ z.re = growth p t) ∧
        (0 < growth p t ↔ 4*p^3 < 27*κ^2) := by
  dsimp only
  intro p κ hp hκ
  obtain ⟨t, htp, ht2, ht⟩ := positive_factor p κ hp hκ
  refine ⟨t, htp, ht2, ht, fun z hz => real_part_bound z ht hz,
    attained_real_part ht, ?_⟩
  have hd : 4*p^3 - 27*κ^2 = (4*p - 3*t^2)*(3*t^2-p)^2 := by
    rw [← ht]
    ring
  have hfactor : 0 < (3*t^2-p)^2 := by
    have hpos : 0 < 3*t^2 - p := by nlinarith
    positivity
  unfold growth
  rw [div_pos_iff_of_pos_right (by norm_num), Real.sqrt_pos]
  constructor
  · intro h
    have hn := mul_neg_of_neg_of_pos (show 4*p-3*t^2 < 0 by linarith) hfactor
    linarith
  · intro h
    have hprod : (4*p-3*t^2)*(3*t^2-p)^2 < 0 := by linarith
    have hn : 4*p-3*t^2 < 0 := neg_of_mul_neg_left hprod hfactor.le
    linarith

end D5.S3.Quantum.Analysis.NullConeGravity.PressureResonanceGrowth
