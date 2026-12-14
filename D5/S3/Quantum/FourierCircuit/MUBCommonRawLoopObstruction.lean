import D5.S3.Quantum.FourierCircuit.BipartiteResidualElimination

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

#print axioms actual_trace_orientation_controls_transport
#print axioms raw_bargmann_loop_real_iff
#print axioms flat_product_magnitude
end D5.S3.Quantum.FourierCircuit.MUBCommonRawLoopObstruction
