/- GID: D5/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/MUBCommonRawLoopObstruction
   mirror-E: none(waiver:literal-common-c3-raw-loop)
   anchors: []
   utility: none
   digest: Literal common-C3 overlap magnitudes and raw Bargmann loop phases obstruct uniform cancellation. -/
import D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.FourierCircuit.MUBCommonRawLoopObstruction
open D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

def phased (x y : ℝ) (s : Bool) : ℂ := ⟨x, if s then y else -y⟩

/-- With common positive real part and equal, strictly smaller nonzero imaginary
magnitude, an observed cyclic Bargmann quartic is real exactly on the
two coherent sign patterns. All other signs survive as nonzero imaginary
obstructions, rather than disappearing under the cyclic quartic. -/
theorem raw_bargmann_loop_real_iff (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hsmall : y < x) (a b c : Bool) :
    (crossD (phased x y a) (phased x y b) (phased x y c)).im = 0 ↔
      a=b ∧ b=c := by
  have hp : 0 < 4*x*y*(x-y)*(x+y) := by positivity
  have hq : 0 < 2*x*y*(x*x+y*y) := by positivity
  cases a <;> cases b <;> cases c <;>
    simp [phased,crossD,crossC,Complex.star_def,Complex.mul_re,Complex.mul_im] <;>
    (try intro h) <;>
    ring_nf at * <;> nlinarith only [h,hp,hq]

theorem flat_product_magnitude (p q r : ℝ)
    (h : p*q*r < 1/8) (y : ℝ) (hy : 0<y) (hm : (1/4:ℝ)^2+y^2=p*q*r) :
    y < 1/4 := by
  by_contra! he
  have hh := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ y+1/4 by positivity)
  nlinarith only [hh,h,hm]

open D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination.LiteralTransportField

theorem actual_trace_orientation_controls_transport
    (a b c : Fin 3 → Fin 2 → ℂ) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hsmall : y < x) (sign : Fin 3 → Bool)
    (ht : ∀ i, Matrix.trace (projector (a i) * projector (b i) * projector (c i)) =
      phased x y (sign i)) :
    let u := fun i => overlap (a i) (b i)
    let v := fun i => overlap (b i) (c i)
    let w := fun i => overlap (a i) (c i)
    (crossD (u 0) (u 1) (u 2) * crossD (v 0) (v 1) (v 2) *
      star (crossD (w 0) (w 1) (w 2))).im = 0 ↔
      sign 0 = sign 1 ∧ sign 1 = sign 2 := by
  dsimp
  have h := literal_transport_from_spinors a b c
  dsimp at h
  rw [h, ht 0, ht 1, ht 2]
  have eq : phased x y (sign 0) * phased x y (sign 2) *
      star (phased x y (sign 1))^2 =
    crossD (phased x y (sign 0)) (phased x y (sign 1)) (phased x y (sign 2)) := by
    simp only [crossD,crossC,star_mul,star_star]
    ring
  simp only [Complex.star_def] at eq ⊢
  rw [eq]
  exact raw_bargmann_loop_real_iff x y hx hy hsmall _ _ _

def rawLine (x a : ℝ) : ℂ := ⟨x,a⟩

theorem line_loop_im (x a b c : ℝ) :
    (crossD (rawLine x a) (rawLine x b) (rawLine x c)).im =
    x*((a+c)*(x^2-b^2)-2*b*(x^2-a*c)) := by
  simp [rawLine,crossD,crossC,Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem two_real_line_loops_force_trace_equality (x a b c : ℝ)
    (hx : 0 < x) (ha : |a| < x) (hb : |b| < x) (hc : |c| < x)
    (h₁ : (crossD (rawLine x a) (rawLine x b) (rawLine x c)).im = 0)
    (h₂ : (crossD (rawLine x b) (rawLine x a) (rawLine x c)).im = 0) :
    a=b ∧ b=c := by
  rw [line_loop_im, mul_eq_zero] at h₁ h₂
  have h₁ := h₁.resolve_left hx.ne'
  have h₂ := h₂.resolve_left hx.ne'
  have hp (u v : ℝ) (hu : |u| < x) (hv : |v| < x) : 0 < x^2+u*v := by
    have h := (mul_le_mul_of_nonneg_right hu.le (abs_nonneg v)).trans_lt (mul_lt_mul_of_pos_left hv hx)
    rw [← abs_mul] at h
    have h' := neg_abs_le (u*v)
    nlinarith only [h,h']
  have hsum : 0 < 3*x^2+a*b+c*(a+b) := by
    linarith only [hp a b ha hb, hp c a hc ha, hp c b hc hb,
      show 3*x^2+a*b+c*(a+b) = (x^2+a*b)+(x^2+c*a)+(x^2+c*b) by ring]
  have hd : (a-b)*(3*x^2+a*b+c*(a+b)) = 0 := by
    linear_combination h₁ - h₂
  have hab : a=b := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hsum.ne')
  subst b
  have he : (c-a)*(x^2+a^2) = 0 := by linear_combination h₁
  exact ⟨rfl, (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))).symm⟩

#print axioms two_real_line_loops_force_trace_equality
#print axioms actual_trace_orientation_controls_transport
#print axioms raw_bargmann_loop_real_iff
#print axioms flat_product_magnitude
end D5.S3.Quantum.FourierCircuit.MUBCommonRawLoopObstruction
