/- GID: D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannZeroRadicands
   mirror-E: none(waiver:physical-signed-plus-common-c3-chart)
   anchors: []
   utility: none
   digest: Actual Born positivity removes nonzero-radicand restrictions in the Bargmann support obstruction. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.BargmannZeroRadicands

open scoped ComplexConjugate

def c (u v : ℂ) := u * conj v
def d (u v w : ℂ) := c u v * conj (c v w)

/-- If a Born coordinate of a physical edge vanishes, plus closure forces
a second one to vanish; the remaining squared norm cannot sum to 3/2. -/
theorem born_positive
    (u v w : ℂ)
    (hx : Complex.normSq u ≤ 1) (hy : Complex.normSq v ≤ 1)
    (hz : Complex.normSq w ≤ 1)
    (hn : Complex.normSq u+Complex.normSq v+Complex.normSq w=3/2)
    (hc : c u v+c v w+c w u=0) :
    0<Complex.normSq u ∧ 0<Complex.normSq v ∧ 0<Complex.normSq w := by
  unfold c at hc
  have nonzero (a b c : ℂ) (hb : Complex.normSq b≤1) (hc' : Complex.normSq c≤1)
      (hs : Complex.normSq a+Complex.normSq b+Complex.normSq c=3/2)
      (hr : a*conj b+b*conj c+c*conj a=0) : 0<Complex.normSq a := by
    have ha : a≠0 := by
      intro e
      subst a
      simp at hr hs
      rcases hr with h|h
      · subst b; simp at hs; linarith
      · subst c; simp at hs; linarith
    exact Complex.normSq_pos.mpr ha
  exact ⟨nonzero u v w hy hz hn hc,
    nonzero v w u hz hx (by linarith) (by linear_combination hc),
    nonzero w u v hx hy (by linarith) (by linear_combination hc)⟩

theorem transport_factor_nonzero
    (u v w : ℂ)
    (hx : Complex.normSq u ≤ 1) (hy : Complex.normSq v ≤ 1)
    (hz : Complex.normSq w ≤ 1)
    (hn : Complex.normSq u+Complex.normSq v+Complex.normSq w=3/2)
    (hc : c u v+c v w+c w u=0) : d u v w ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := born_positive u v w hx hy hz hn hc
  have h4 := Complex.normSq_pos.mp h1
  have h5 := Complex.normSq_pos.mp h2
  have h6 := Complex.normSq_pos.mp h3
  simp only [d,c,map_mul,starRingEnd_self_apply]
  exact mul_ne_zero (mul_ne_zero h4 (by simpa)) (mul_ne_zero (by simpa) h6)

/-- Local cancellation uses nonzero full factors, not nonzero imaginary
parts of the unflipped edges. -/
theorem singleton_flip_impossible (A B C : ℂ) (hA : A.im ≠ 0)
    (hB : B ≠ 0) (hC : C ≠ 0)
    (he : A*B*C = conj A*B*C) : False := by
  have h := mul_right_cancel₀ (mul_ne_zero hB hC)
      (show A*(B*C)=conj A*(B*C) by simpa only [mul_assoc] using he)
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  exact hA (by linarith)

/-- Correct orientation convention: in a coherently oriented loop, two
equal-real flipped edges can have opposite imaginary coordinates without
any contradiction. A fixed shared edge need not have nonzero imaginary part. -/
theorem opposite_loop_factors_invariant (A D : ℂ) :
    A*conj A*D = conj A*A*D := by ring

#print axioms born_positive
#print axioms transport_factor_nonzero
#print axioms singleton_flip_impossible
#print axioms opposite_loop_factors_invariant
end D5.S3.Quantum.FourierCircuit.BargmannZeroRadicands
