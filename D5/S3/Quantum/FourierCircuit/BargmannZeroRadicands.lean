/- GID: D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannZeroRadicands
   mirror-E: none(waiver:physical-signed-plus-common-c3-chart)
   anchors: []
   utility: none
   digest: Actual Born positivity removes nonzero-radicand restrictions in the Bargmann support obstruction. -/
import D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation
import D5.S3.Quantum.FourierCircuit.AdjacentBalancedSpokes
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
  exact ⟨MUB.AdjacentBalanced.strict_first u v w hc hy hz hn,
    MUB.AdjacentBalanced.strict_first v w u (by linear_combination hc) hz hx (by linarith),
    MUB.AdjacentBalanced.strict_first w u v (by linear_combination hc) hx hy (by linarith)⟩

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

/-- The oriented transport factor has the cyclic Heron real coordinate.
Its imaginary component is invariant under cyclic rotation. -/
theorem cyclic_factor_coordinates (u v w : ℂ)
    (hc : c u v+c v w+c w u=0) :
    (d u v w).re = BargmannSquareClassIsolation.H
        (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) ∧
    (d v w u).im = (d u v w).im ∧
    (d w u v).im = (d u v w).im := by
  let a := c u v
  let b := c v w
  let e := c w u
  have hs : a + b + e = 0 := hc
  have he : e = -(a+b) := by linear_combination hs
  have h0 : Complex.normSq a=Complex.normSq u*Complex.normSq v := by
    simp [a,c,Complex.normSq_mul,Complex.normSq_conj]
  have h1 : Complex.normSq b=Complex.normSq v*Complex.normSq w := by
    simp [b,c,Complex.normSq_mul,Complex.normSq_conj]
  have h2 : Complex.normSq e=Complex.normSq w*Complex.normSq u := by
    simp [e,c,Complex.normSq_mul,Complex.normSq_conj]
  change (a * conj b).re = _ ∧
    (b * conj e).im = (a * conj b).im ∧ (e * conj a).im = (a * conj b).im
  rw [he] at h2 ⊢
  simp only [Complex.normSq_apply,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.add_im] at h0 h1 h2
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
  refine ⟨?_,?_,?_⟩
  · unfold BargmannSquareClassIsolation.H
    simp only [Complex.normSq_apply]
    nlinarith [h0,h1,h2]
  · ring
  · ring

/-- Conjugating two of three loop factors, with the remaining full factor
nonzero, forces a vanishing imaginary part of the product of the first two. -/
private theorem two_flip_imaginary (a b e : ℂ) (he : e ≠ 0)
    (h : a*b*e=conj a*conj b*e) : a.re*b.im+b.re*a.im=0 := by
  have h' := mul_right_cancel₀ he h
  have hi := congrArg Complex.im h'
  simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re] at hi
  linarith

/-- In an actual cyclic edge closure with positive normalized Born data,
a double conjugation preserving all three cyclic loop products forces
identical ordered Born profiles. The unflipped factors may have zero
imaginary part. -/
theorem double_flip_equal_born (u v w U V W : ℂ)
    (hu : Complex.normSq u≤1) (hv : Complex.normSq v≤1) (hw : Complex.normSq w≤1)
    (hU : Complex.normSq U≤1) (hV : Complex.normSq V≤1) (hW : Complex.normSq W≤1)
    (hn : Complex.normSq u+Complex.normSq v+Complex.normSq w=3/2)
    (hN : Complex.normSq U+Complex.normSq V+Complex.normSq W=3/2)
    (hc : c u v+c v w+c w u=0) (hC : c U V+c V W+c W U=0)
    (hB : (d U V W).im ≠ 0) (e₀ e₁ e₂ : ℂ)
    (he₀ : e₀ ≠ 0) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0)
    (h₀ : d u v w*d U V W*e₀=conj (d u v w)*conj (d U V W)*e₀)
    (h₁ : d v w u*d V W U*e₁=conj (d v w u)*conj (d V W U)*e₁)
    (h₂ : d w u v*d W U V*e₂=conj (d w u v)*conj (d W U V)*e₂) :
    Complex.normSq u=Complex.normSq U ∧ Complex.normSq v=Complex.normSq V ∧
      Complex.normSq w=Complex.normSq W := by
  obtain ⟨pu,pv,pw⟩ := born_positive u v w hu hv hw hn hc
  obtain ⟨h0,ha1,ha2⟩ := cyclic_factor_coordinates u v w hc
  obtain ⟨H0,hb1,hb2⟩ := cyclic_factor_coordinates U V W hC
  have h1 := (cyclic_factor_coordinates v w u (by linear_combination hc)).1
  have h2 := (cyclic_factor_coordinates w u v (by linear_combination hc)).1
  have H1 := (cyclic_factor_coordinates V W U (by linear_combination hC)).1
  have H2 := (cyclic_factor_coordinates W U V (by linear_combination hC)).1
  have p := two_flip_imaginary _ _ _ he₀ h₀
  have q := two_flip_imaginary _ _ _ he₁ h₁
  have r := two_flip_imaginary _ _ _ he₂ h₂
  rw [h0,H0] at p
  rw [h1,H1,ha1,hb1] at q
  rw [h2,H2,ha2,hb2] at r
  exact BargmannSquareClassIsolation.cyclicPairEqualBorn _ _ _ _ _ _ _ _
    pu.ne' pv.ne' pw.ne' hB (by linarith) (by linarith) p q r

/-- All three even two-edge flip patterns at every cyclic sector would
force every cyclic real coordinate of the first Born edge to vanish.
Positive normalized Born data rule this out. -/
theorem independent_even_flips_impossible (u v w : ℂ)
    (hu : Complex.normSq u ≤ 1) (hv : Complex.normSq v ≤ 1)
    (hw : Complex.normSq w ≤ 1)
    (hn : Complex.normSq u + Complex.normSq v + Complex.normSq w = 3/2)
    (hc : c u v + c v w + c w u = 0)
    (A B : Fin 3 → ℂ)
    (D : Fin 3 → ℂ)
    (hD : D 0 = d u v w ∧ D 1 = d v w u ∧ D 2 = d w u v)
    (hIm : ∀ i, (D i).im ≠ 0 ∧ (A i).im ≠ 0 ∧ (B i).im ≠ 0)
    (hDA : ∀ i, D i * A i * B i = conj (D i) * conj (A i) * B i)
    (hDB : ∀ i, D i * B i * A i = conj (D i) * conj (B i) * A i)
    (hAB : ∀ i, A i * B i * D i = conj (A i) * conj (B i) * D i) : False := by
  have nz {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := by
    intro e
    rw [e, Complex.zero_im] at h
    exact h rfl
  have hreal (i : Fin 3) : (D i).re = 0 := by
    obtain ⟨h1, h2, h3⟩ := hIm i
    have p := two_flip_imaginary _ _ _ (nz h3) (hDA i)
    have q := two_flip_imaginary _ _ _ (nz h2) (hDB i)
    have r := two_flip_imaginary _ _ _ (nz h1) (hAB i)
    exact (BargmannSquareClassIsolation.evenFlipsForcePure _ _ _ _ _ _
      h1 h2 h3 p q r).1
  have r0 := hreal 0
  have r1 := hreal 1
  have r2 := hreal 2
  rw [hD.1, (cyclic_factor_coordinates u v w hc).1] at r0
  rw [hD.2.1, (cyclic_factor_coordinates v w u (by linear_combination hc)).1] at r1
  rw [hD.2.2, (cyclic_factor_coordinates w u v (by linear_combination hc)).1] at r2
  obtain ⟨pu,pv,pw⟩ := born_positive u v w hu hv hw hn hc
  have hsum := BargmannSquareClassIsolation.cyclicSum
    (Complex.normSq u) (Complex.normSq v) (Complex.normSq w)
  rw [r0,r1,r2] at hsum
  have hpos : 0 < Complex.normSq u * Complex.normSq v +
      Complex.normSq v * Complex.normSq w + Complex.normSq w * Complex.normSq u := by
    positivity
  linarith

#print axioms born_positive
#print axioms transport_factor_nonzero
#print axioms singleton_flip_impossible
#print axioms opposite_loop_factors_invariant
end D5.S3.Quantum.FourierCircuit.BargmannZeroRadicands
