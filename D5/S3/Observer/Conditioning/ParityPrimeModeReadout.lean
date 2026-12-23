/- GID: D5/S3/Observer/Conditioning/ParityPrimeModeReadout
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/ParityPrimeModeReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real coordinate of a square-root-normalized critical-line mode detects the complete small-noise parity event. -/
import D5.S3.Observer.Conditioning.ParitySmallNoisePhaseDiagram
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace D5.S3.Observer.Conditioning.ParityPrimeModeReadout
open Real Set ParitySmallNoisePhaseDiagram

private def cosineRead (x : ℝ) := |cos (2*π*x)|

/-- The two closed real-coordinate ranges corresponding to the successful parity neighbourhoods. -/
def bandsOnCoordinate (r a : ℝ) : Prop := cos (6*π*r) ≤ |a| ∨ |a| ≤ sin (4*π*r)

/-- Negative radii never fit; radii from one twentieth include every mode. -/
def accepted (r a : ℝ) : Prop := 0 ≤ r ∧ (1/20 ≤ r ∨ bandsOnCoordinate r a)

private theorem decreasing {u v : ℝ} (u₀ : 0≤u) (uπ : u≤π) (v₀ : 0≤v) (vπ : v≤π) :
    cos u ≤ cos v ↔ v≤u := by
  refine ⟨fun h => le_of_not_gt fun hv => ?_,fun h => cos_le_cos_of_nonneg_of_le_pi v₀ uπ h⟩
  exact (not_lt_of_ge h) (cos_lt_cos_of_nonneg_of_le_pi u₀ vπ hv)

private theorem folded (x r : ℝ) (lo : 0≤x) (hi : x≤1/4) (rr : 0≤r) (small : r≤1/20) :
    (x≤3*r ∨ 1/4-x≤2*r) ↔ bandsOnCoordinate r (cosineRead x) := by
  have angleLo : 0≤2*π*x := by positivity
  have angleHi : 2*π*x≤π/2 := by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr hi)]
  have capLo : 0≤6*π*r := by positivity
  have capHi : 6*π*r≤π := by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr small),pi_pos]
  have cutLo : 0≤π/2-4*π*r := by nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr small),pi_pos]
  have cutHi : π/2-4*π*r≤π := by nlinarith only [mul_nonneg pi_pos.le rr,pi_pos]
  have positive := cos_nonneg_of_mem_Icc (show 2*π*x∈Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],angleHi⟩)
  simp only [bandsOnCoordinate,cosineRead,abs_of_nonneg positive,← cos_pi_div_two_sub (4*π*r)]
  rw [decreasing capLo capHi angleLo (by linarith [pi_pos]),decreasing angleLo (by linarith [pi_pos]) cutLo cutHi]
  constructor <;> rintro (h|h)
  · left; nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr h)]
  · right; nlinarith only [mul_nonneg pi_pos.le (sub_nonneg.mpr h)]
  · left; by_contra! bad; nlinarith only [mul_pos pi_pos (sub_pos.mpr bad),h]
  · right; by_contra! bad; nlinarith only [mul_pos pi_pos (sub_pos.mpr bad),h]

private theorem half_period (x : ℝ) : cosineRead (x+1/2)=cosineRead x := by
  unfold cosineRead
  rw [show 2*π*(x+1/2)=2*π*x+π by ring,cos_add_pi,abs_neg]

private theorem mirror (x : ℝ) : cosineRead (-x)=cosineRead x := by simp [cosineRead]

private theorem real_bands (x r : ℝ) (lo : 0≤x) (hi : x≤1) (rr : 0≤r) (small : r≤1/20) :
    bands r x ↔ bandsOnCoordinate r (cosineRead x) := by
  unfold bands
  by_cases first : x≤1/4
  · rw [← folded x r lo first rr small]
    grind
  by_cases second : x≤1/2
  · have eq : cosineRead x=cosineRead (1/2-x) := by
      calc
        _ = cosineRead (-(1/2-x)+1/2) := by congr 1; ring
        _ = _ := (half_period _).trans (mirror _)
    rw [eq,←folded (1/2-x) r (by linarith) (by linarith) rr small]
    grind
  by_cases third : x≤3/4
  · have eq : cosineRead x=cosineRead (x-1/2) := by
      convert half_period (x-1/2) using 1; ring_nf
    rw [eq,←folded (x-1/2) r (by linarith) (by linarith) rr small]
    grind
  · have eq : cosineRead x=cosineRead (1-x) := by
      calc
        _ = cosineRead (-(1-x)+1/2+1/2) := by congr 1; ring
        _ = _ := (half_period _).trans ((half_period _).trans (mirror _))
    rw [eq,←folded (1-x) r (by linarith) (by linarith) rr small]
    grind

/-- A mode records its positive base, complex argument and closed angular tolerance in turns. -/
structure Mode where
  base : ℝ
  argument : ℂ
  radius : ℝ

/-- Real coordinate after dividing the complex power by the square root of its base. -/
def observed (p : Mode) := (((p.base : ℂ)^p.argument)/(sqrt p.base : ℂ)).re

/-- Canonical phase representative of the ordinate mode in turns. -/
def turn (p : Mode) := Int.fract (p.argument.im*log p.base/(2*π))

private theorem value (p : Mode) (hp : 0<p.base) (critical : p.argument.re=1/2) :
    observed p=cos (p.argument.im*log p.base) := by
  unfold observed
  rw [Complex.div_ofReal_re,Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_log hp.le,Complex.exp_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,zero_mul,add_zero,critical]
  rw [← Real.rpow_def_of_pos hp, ← Real.sqrt_eq_rpow, mul_comm (log p.base) p.argument.im]
  field_simp [ne_of_gt (sqrt_pos.mpr hp)]

private theorem phase_cos (p : Mode) : cosineRead (turn p)=|cos (p.argument.im*log p.base)| := by
  let y := p.argument.im*log p.base/(2*π)
  have eq : 2*π*Int.fract y = p.argument.im*log p.base-(⌊y⌋:ℝ)*(2*π) := by
    change 2*π*(y-(⌊y⌋:ℝ)) = _
    rw [mul_sub]
    have hy : 2*π*y = p.argument.im*log p.base := by
      dsimp only [y]
      field_simp [pi_ne_zero]
    rw [hy,mul_comm (2*π)]
  change |cos (2*π*Int.fract y)|=_
  rw [eq,cos_sub_int_mul_two_pi]

/-- At every positive base and critical-line argument the real normalized mode alone
decides whether a six-bit circle fit admits at least 36 noisy parity matches. -/
theorem prime_mode_parity_criterion (p : Mode) (hp : 0<p.base) (critical : p.argument.re=1/2)
    : succeeds (turn p) p.radius ↔ accepted p.radius (observed p) := by
  have low : 0≤turn p := Int.fract_nonneg _
  have upper : turn p≤1 := (Int.fract_lt_one _).le
  have typed := (parity_phase_diagram p.radius).1 (turn p)
  change ((turn p∈Icc (0:ℝ) 1 ∧ succeeds (turn p) p.radius) ↔ _) at typed
  have inside : turn p∈Icc (0:ℝ) 1 := ⟨low,upper⟩
  simp only [inside,true_and] at typed
  rw [typed]
  by_cases rr : 0 ≤ p.radius
  · by_cases saturated : 1/20 ≤ p.radius
    · have all : bands p.radius (turn p) := by
        unfold bands
        grind
      exact ⟨fun _ => ⟨rr,Or.inl saturated⟩, fun _ => all⟩
    · rw [real_bands (turn p) p.radius low upper rr (le_of_lt (lt_of_not_ge saturated)),phase_cos,value p hp critical]
      simp only [accepted, rr, true_and, saturated, false_or, bandsOnCoordinate, abs_abs]
  · have empty : ¬bands p.radius (turn p) := by
      unfold bands
      grind
    simp [empty,accepted,rr]

end D5.S3.Observer.Conditioning.ParityPrimeModeReadout
