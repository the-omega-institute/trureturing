/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RadiationTraceRoot
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RadiationTraceRoot
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive radiation density has the exact second trace coefficient. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quadratic trace coefficient of the radiation density

The positive algebraic branch of the marked radiation Legendre density is rationalized
at an aligned rest state. The kinetic and gradient parameters enter the second coefficient
with opposite signs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot

private noncomputable def energy (a t : ℝ) : ℝ := (1 - a * t) ^ 2

private noncomputable def innerRadicand (a b t : ℝ) : ℝ :=
  energy a t ^ 2 - b * t ^ 2 / 3

private noncomputable def restEnergy (a b t : ℝ) : ℝ :=
  (energy a t + Real.sqrt (innerRadicand a b t)) / 2

private noncomputable def densityRadicand (a b t : ℝ) : ℝ :=
  restEnergy a b t ^ 3 - b * t ^ 2 * restEnergy a b t / 4

/-- The normalized positive radiation density, evaluated on the trace momentum germ. -/
public noncomputable def density (a b t : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (densityRadicand a b t))

/-- The quadratic quotient after removing the rest value and its linear response. -/
public noncomputable def secondQuotient (a b t : ℝ) : ℝ :=
  (density a b t - 1 + 3 * a * t / 2) / t ^ 2

private noncomputable def affine (a t : ℝ) : ℝ := 1 - 3 * a * t / 2

private noncomputable def innerDenom (a b t : ℝ) : ℝ :=
  energy a t + Real.sqrt (innerRadicand a b t)

private noncomputable def innerCorrection (a b t : ℝ) : ℝ :=
  -b / (6 * innerDenom a b t)

private noncomputable def energyRemainder (a t : ℝ) : ℝ :=
  3 * a ^ 2 / 2 - 13 * a ^ 3 * t / 2 + 159 * a ^ 4 * t ^ 2 / 16
    - 6 * a ^ 5 * t ^ 3 + a ^ 6 * t ^ 4

private noncomputable def remainder (a b t : ℝ) : ℝ :=
  innerCorrection a b t *
    (restEnergy a b t ^ 2 + restEnergy a b t * energy a t + energy a t ^ 2)
    - b * restEnergy a b t / 4 + energyRemainder a t

private noncomputable def outerDenom (a b t : ℝ) : ℝ :=
  density a b t ^ 3 + density a b t ^ 2 * affine a t
    + density a b t * affine a t ^ 2 + affine a t ^ 3

private theorem energy_factor (a t : ℝ) :
    energy a t ^ 3 - affine a t ^ 4 = t ^ 2 * energyRemainder a t := by
  unfold energy affine energyRemainder
  ring

private theorem rest_factor (a b t : ℝ) (h : 0 ≤ innerRadicand a b t)
    (hn : innerDenom a b t ≠ 0) :
    restEnergy a b t - energy a t = t ^ 2 * innerCorrection a b t := by
  have hs := Real.sq_sqrt h
  unfold innerRadicand at hs
  unfold innerCorrection
  rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hn)]
  unfold restEnergy innerDenom innerRadicand
  linear_combination 3 * hs

private theorem density_factor (a b t : ℝ) (hi : 0 ≤ innerRadicand a b t)
    (ho : 0 ≤ densityRadicand a b t) (hn : innerDenom a b t ≠ 0) :
    density a b t ^ 4 - affine a t ^ 4 = t ^ 2 * remainder a b t := by
  have hd : density a b t ^ 4 = densityRadicand a b t := by
    unfold density
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt ho]
  rw [hd]
  unfold densityRadicand remainder
  linear_combination
    rest_factor a b t hi hn *
      (restEnergy a b t ^ 2 + restEnergy a b t * energy a t + energy a t ^ 2)
    + energy_factor a t

/-- The quadratic trace coefficient in the aligned radiation pressure branch. -/
public theorem radiation_trace_root :
    let readout := secondQuotient
    ∀ a b : ℝ, Tendsto (readout a b) (𝓝[≠] 0) (𝓝 ((3 * a ^ 2 - b) / 8)) := by
  intro readout a b
  change Tendsto (secondQuotient a b) (𝓝[≠] 0) (𝓝 ((3 * a ^ 2 - b) / 8))
  have hi : Continuous (innerRadicand a b) := by
    unfold innerRadicand energy
    fun_prop
  have ho : Continuous (densityRadicand a b) := by
    unfold densityRadicand restEnergy innerRadicand energy
    fun_prop
  have hn : Continuous (innerDenom a b) := by
    unfold innerDenom innerRadicand energy
    fun_prop
  have hd : Continuous (outerDenom a b) := by
    unfold outerDenom density densityRadicand restEnergy innerRadicand energy affine
    fun_prop
  have hinner : ContinuousAt (fun t => 6 * innerDenom a b t) 0 :=
    continuousAt_const.mul hn.continuousAt
  have hr : ContinuousAt (remainder a b) 0 := by
    unfold remainder innerCorrection
    refine ((continuousAt_const.div hinner ?_).mul ?_).sub ?_ |>.add ?_
    · norm_num [innerDenom, innerRadicand, energy]
    · unfold restEnergy innerRadicand energy
      fun_prop
    · unfold restEnergy innerRadicand energy
      fun_prop
    · unfold energyRemainder
      fun_prop
  have hzeroD : outerDenom a b 0 = 4 := by
    norm_num [outerDenom, density, densityRadicand, restEnergy, innerRadicand, energy, affine]
  have hzeroR : remainder a b 0 = (3 * a ^ 2 - b) / 2 := by
    norm_num [remainder, innerCorrection, innerDenom, energyRemainder,
      restEnergy, innerRadicand, energy]
    ring
  have hquot : ContinuousAt (fun t => remainder a b t / outerDenom a b t) 0 :=
    hr.div hd.continuousAt (by rw [hzeroD]; norm_num)
  have hlim : Tendsto (fun t => remainder a b t / outerDenom a b t)
      (𝓝[≠] 0) (𝓝 ((3 * a ^ 2 - b) / 8)) := by
    have ht := hquot.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa only [hzeroR, hzeroD, div_div, show (2 : ℝ) * 4 = 8 by norm_num] using ht
  apply hlim.congr'
  have ev_pos {g : ℝ → ℝ} (hg : Continuous g) (hp : 0 < g 0) :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < g t := by
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ Ioi 0 :=
      hg.continuousAt.tendsto (Ioi_mem_nhds hp)
    exact he.filter_mono nhdsWithin_le_nhds
  have hip := ev_pos hi (by norm_num [innerRadicand, energy])
  have hop := ev_pos ho (by norm_num [densityRadicand, restEnergy, innerRadicand, energy])
  have hnp := ev_pos hn (by norm_num [innerDenom, innerRadicand, energy])
  have hdp := ev_pos hd (by rw [hzeroD]; norm_num)
  filter_upwards [hip, hop, hnp, hdp, self_mem_nhdsWithin] with t h_i h_o h_n h_d h_t
  have ht : t ≠ 0 := by simpa using h_t
  symm
  unfold secondQuotient
  rw [div_eq_div_iff (pow_ne_zero 2 ht) (ne_of_gt h_d)]
  have hf := density_factor a b t h_i.le h_o.le (ne_of_gt h_n)
  unfold outerDenom
  rw [show density a b t - 1 + 3 * a * t / 2 = density a b t - affine a t by
    unfold affine
    ring]
  linear_combination hf

end D5.S3.Quantum.Analysis.NullConeGravity.RadiationTraceRoot
