/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale
   mirror-E: none(waiver:exact-double-swap-scale-certificate)
   anchors: []
   utility: none
   digest: Nonvanishing and the two-root bound for the fixed-ratio double-swap scale polynomial. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Scalar proof by Wenlin Zhang (AlyciaBHZ), source commit
a944cc88fc7f58464ed10ec36bf582d106d3d403. The fixed positive ratio
implies positivity of its reciprocal. The degree argument uses Mathlib.
-/

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def quad (A B C x : R) : R := A*x^2+B*x+C

/-- Three distinct roots force all coefficients to vanish. Handles the degree drop. -/
private theorem quad_three_distinct {A B C x y z : R}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : quad A B C x = 0) (hy : quad A B C y = 0) (hz : quad A B C z = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  classical
  let p : Polynomial R := Polynomial.C A * Polynomial.X^2 +
    Polynomial.C B * Polynomial.X^1 + Polynomial.C C * Polynomial.X^0
  have hd : p.natDegree ≤ 2 := by
    dsimp [p]
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact Polynomial.natDegree_C_mul_X_pow_le _ _
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by decide)
  have he (t : R) : p.eval t = quad A B C t := by simp [p, quad]
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p {x, y, z}
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (he _).trans hx
      · exact (he _).trans hy
      · exact (he _).trans hz
    · simpa [Finset.card_insert_of_notMem, hxy, hxz, hyz] using
        (show p.natDegree < 3 by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using
      congrArg (fun q : Polynomial R => q.coeff 2) hp
  · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using
      congrArg (fun q : Polynomial R => q.coeff 1) hp
  · simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow] using
      congrArg (fun q : Polynomial R => q.coeff 0) hp

/-- The actual four source overlaps preclude an identically zero scale
polynomial. U and V are the two reflection-pair squared overlaps; z and
w are respectively the sum and nonnegative difference of the cross overlaps. -/
theorem physicalScalePolynomial (U V z w r j : R)
    (hU : 0≤U) (hU1 : U<1) (hV : 0≤V)
    (hw : 0≤w) (hz : w+1/2≤z)
    (hw2 : w^2=(1-U)*(1-V)) (hr : 0<r) (hrj : r*j=1) :
    let a := 1-4*U^2
    let m := 1-4*V^2
    let b := 4*U^2*(1-U)
    let n := 4*V^2*(1-V)
    let c := 4*w*z
    let d := w*(3*z^2+w^2-4*z)
    ¬ (d^2-b*r*n*j=0 ∧ 2*c*d-a*n*j-b*r*m=0 ∧ c^2-a*m=0) := by
  dsimp only
  let a := 1-4*U^2
  let m := 1-4*V^2
  let b := 4*U^2*(1-U)
  let n := 4*V^2*(1-V)
  let c := 4*w*z
  let d := w*(3*z^2+w^2-4*z)
  change ¬ (d^2-b*r*n*j=0 ∧ 2*c*d-a*n*j-b*r*m=0 ∧ c^2-a*m=0)
  rintro ⟨hq,hl,hc⟩
  rcases eq_or_lt_of_le hw with hw | hw
  · have hw0 : w=0 := hw.symm
    have hwidth : (1-U)*(1-V)=0 := by simpa [hw0] using hw2.symm
    have hVeq : V=1 := by
      have h := (mul_eq_zero.mp hwidth).resolve_left (by linarith)
      linarith
    by_cases hu0 : U=0
    · norm_num [a,m,c,hw0,hVeq,hu0] at hc
    · have hb : 0<b := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu0))
        (by linarith)
      have hbr := mul_pos hb hr
      have hlinear : 2*c*d-a*n*j-b*r*m = 3*(b*r) := by
        norm_num [c,d,n,m,hw0,hVeq] <;> ring
      linarith only [hl,hlinear,hbr]
  have hj : 0<j := by
    rcases (mul_pos_iff.mp (show 0 < r*j by rw [hrj]; norm_num)) with h | h
    · exact h.2
    · exact (not_lt_of_gt hr h.1).elim
  have hV1 : V<1 := by
    have hwidth : 0 < (1-U)*(1-V) := hw2 ▸ sq_pos_of_ne_zero (ne_of_gt hw)
    rcases mul_pos_iff.mp hwidth with h | h
    · linarith only [h.2]
    · linarith only [h.1, hU1]
  have hz0 : 0<z := by linarith
  have hc0 : 0<c := mul_pos (mul_pos (by norm_num) hw) hz0
  have hprod : 0<a*m := by linarith only [hc, sq_pos_of_ne_zero (ne_of_gt hc0)]
  have haform : a = (1-2*U)*(1+2*U) := by dsimp [a]; ring
  have hmform : m = (1-2*V)*(1+2*V) := by dsimp [m]; ring
  have hab : ¬ (0<a ∧ 0<m) := by
    rintro ⟨ha,hm⟩
    have hu : U<1/2 := by
      by_contra! h
      have hf := mul_nonpos_of_nonpos_of_nonneg (show 1-2*U≤0 by linarith)
        (show 0≤1+2*U by linarith)
      linarith
    have hv : V<1/2 := by
      by_contra! h
      have hf := mul_nonpos_of_nonpos_of_nonneg (show 1-2*V≤0 by linarith)
        (show 0≤1+2*V by linarith)
      linarith
    have hs : (1/2:R)*(1/2) < (1-U)*(1-V) := by
      exact mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
    have hwh : 1/2<w := by
      by_contra! h
      have hh := mul_nonneg (show 0≤1/2-w by linarith) (show 0≤1/2+w by linarith)
      nlinarith
    have haz : a ≤ 1 := by
      dsimp [a]
      nlinarith only [sq_nonneg U]
    have hmz : m ≤ 1 := by
      dsimp [m]
      nlinarith only [sq_nonneg V]
    have hupper := mul_le_mul haz hmz hm.le (by norm_num : (0:R)≤1)
    have hww : (1/2:R)*(1/2)<w*z := mul_lt_mul'' hwh (by linarith) (by norm_num) (by norm_num)
    have hc1 : 1<c := by dsimp [c]; linarith
    have hcl := mul_lt_mul'' hc1 hc1 (by norm_num : (0:R)≤1) (by norm_num : (0:R)≤1)
    nlinarith only [hc,hupper,hcl]
  have ha : a<0 := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact (hab h).elim
    · exact h.1
  have hm : m<0 := by
    rcases (mul_pos_iff.mp hprod) with h | h
    · exact (hab h).elim
    · exact h.2
  have hu : 1/2<U := by
    by_contra! h
    have hf := mul_nonneg (show 0≤1-2*U by linarith) (show 0≤1+2*U by linarith)
    linarith
  have hv : 1/2<V := by
    by_contra! h
    have hf := mul_nonneg (show 0≤1-2*V by linarith) (show 0≤1+2*V by linarith)
    linarith
  have hUV : 1/3<U*V := by
    by_contra! h
    have hu2 : U≤2/3 := by
      by_contra! hu2
      have hlt := mul_lt_mul'' hu2 hv (by norm_num : (0:R)≤2/3) (by norm_num : (0:R)≤1/2)
      norm_num at hlt
      linarith
    have hv2 : V≤2/3 := by
      by_contra! hv2
      have hlt := mul_lt_mul'' hu hv2 (by norm_num : (0:R)≤1/2) (by norm_num : (0:R)≤2/3)
      norm_num at hlt
      linarith
    have hW : (1/3:R)*(1/3)≤w^2 := by
      rw [hw2]
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hW' : 1/3≤w := by
      by_contra! h'
      have hh := mul_pos (show 0<1/3-w by linarith) (show 0<1/3+w by linarith)
      nlinarith only [hW,hh]
    have hz' : 5/6≤z := by linarith
    have hWZ : (1/3:R)*(5/6)≤w*z :=
      mul_le_mul hW' hz' (by norm_num) hw.le
    have hc' : 10/9≤c := by dsimp [c]; linarith
    have hcl := mul_le_mul hc' hc' (by norm_num : (0:R)≤10/9) hc0.le
    have hA : -a≤7/9 := by
      have hh := mul_nonneg (show 0≤2/3-U by linarith) (show 0≤2/3+U by linarith)
      dsimp [a]; nlinarith only [hh]
    have hM : -m≤7/9 := by
      have hh := mul_nonneg (show 0≤2/3-V by linarith) (show 0≤2/3+V by linarith)
      dsimp [m]; nlinarith only [hh]
    have hAM := mul_le_mul hA hM (by linarith : 0≤ -m) (by norm_num : (0:R)≤7/9)
    nlinarith only [hc,hcl,hAM]
  have hb : 0<b := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))) (by linarith)
  have hn : 0<n := mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))) (by linarith)
  have hd : d<0 := by
    by_contra! hd
    have h0 := mul_nonneg (show 0≤2*c by linarith) hd
    have h1 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hn) hj
    have h2 := mul_neg_of_pos_of_neg (mul_pos hb hr) hm
    linarith only [hl,h0,h1,h2]
  have hd2 : d^2 = (4*w*U*V)^2 := by
    have h1 : b*r*n*j=b*n*(r*j) := by ring
    have h2 : b*n=(4*w*U*V)^2 := by
      dsimp [b,n]
      calc
        _ = 16*U^2*V^2*((1-U)*(1-V)) := by ring
        _ = _ := by rw [←hw2]; ring
    rw [h1,hrj,mul_one,h2] at hq
    exact sub_eq_zero.mp hq
  have hwUV : 0<4*w*U*V := mul_pos (mul_pos (mul_pos (by norm_num) hw) (by linarith)) (by linarith)
  have hfac : (d-4*w*U*V)*(d+4*w*U*V)=0 := by nlinarith only [hd2]
  have hdeq : d+4*w*U*V=0 :=
    (mul_eq_zero.mp hfac).resolve_left (ne_of_lt (by linarith))
  have hcancel : w*(3*z^2+w^2-4*z+4*U*V)=0 := by
    calc
      _ = d+4*w*U*V := by dsimp [d]; ring
      _ = 0 := hdeq
  have hzero : 3*z^2+w^2-4*z+4*U*V=0 := (mul_eq_zero.mp hcancel).resolve_left (ne_of_gt hw)
  nlinarith only [hzero,hUV,sq_nonneg (z-2/3),sq_nonneg w]


/-- Literal squared-overlap deficit with determinant-one companion metric.
Here `rho` is the inverse product of the two source intensities. -/
def physicalDeficit (s rho : R) : R := 1-4*s^2*(1-(1-s)*rho)

/-- The undivided four-lane observation at a scaled intensity split. -/
def physicalResidual (U V P Q r j k : R) : R :=
  (physicalDeficit Q k - physicalDeficit P k)^2 -
    physicalDeficit U (r*k) * physicalDeficit V (j*k)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem physicalResidual_quad (U V P Q r j k : R) :
    let z := P+Q
    let w := P-Q
    let a := 1-4*U^2
    let m := 1-4*V^2
    let b := 4*U^2*(1-U)
    let n := 4*V^2*(1-V)
    let c := 4*w*z
    let d := w*(3*z^2+w^2-4*z)
    physicalResidual U V P Q r j k =
      quad (d^2-b*r*n*j) (2*c*d-a*n*j-b*r*m) (c^2-a*m) k := by
  dsimp [physicalResidual, physicalDeficit, quad]
  ring

/-- The exact four-lane squared-overlap condition has at most two scales
at any physical positive intensity split, without a genericity exception. -/
theorem physicalResidual_atMostTwo (U V P Q r j k₁ k₂ k₃ : R)
    (hU : 0≤U) (hU1 : U<1) (hV : 0≤V)
    (hQ : 1/4≤Q) (hPQ : Q≤P)
    (hW : (P-Q)^2=(1-U)*(1-V)) (hr : 0<r) (hrj : r*j=1)
    (h₁ : physicalResidual U V P Q r j k₁=0)
    (h₂ : physicalResidual U V P Q r j k₂=0)
    (h₃ : physicalResidual U V P Q r j k₃=0) :
    k₁=k₂ ∨ k₁=k₃ ∨ k₂=k₃ := by
  by_contra! h
  rw [physicalResidual_quad] at h₁ h₂ h₃
  exact physicalScalePolynomial U V (P+Q) (P-Q) r j hU hU1 hV
    (sub_nonneg.mpr hPQ) (by linarith) hW hr hrj
    (quad_three_distinct h.1 h.2.1 h.2.2 h₁ h₂ h₃)


end


end D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapScale
