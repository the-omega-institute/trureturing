/- GID: D5/S3/Quantum/FourierCircuit/KramersTripleVandermonde
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersTripleVandermonde
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact signed profile discriminant of the literal cyclic component autocorrelation, including zero support. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace D5.S3.Quantum.FourierCircuit.KramersTripleVandermonde
open KramersCommonPhaseAutocorrelation

def vandermonde (x y z : ℝ) : ℝ := (x-y)*(y-z)*(z-x)

private theorem cube_root_identities (w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3) :
    w+conj w = -1 ∧ w*conj w = 1 ∧ w*w = conj w ∧
      conj w*conj w = w := by
  subst w
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im] <;> nlinarith

private theorem mode_product (A C w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3) :
    (A+C)*(A*w+C*conj w)*(A*conj w+C*w)=A^3+C^3 := by
  obtain ⟨h1,h2,h3,h4⟩ := cube_root_identities w s hw hs
  have hp : (A*w+C*conj w)*(A*conj w+C*w)=A^2+C^2-A*C := by
    calc
      _=(A^2+C^2)*(w*conj w)+A*C*(w*w+conj w*conj w) := by ring
      _=_ := by rw [h2,h3,h4,add_comm (conj w) w,h1]; ring
  rw [mul_assoc,hp]
  ring

private theorem mode_norms (A C w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3) :
    Complex.normSq (A+C)=Complex.normSq A+Complex.normSq C+2*(A*conj C).re ∧
    Complex.normSq (A*w+C*conj w)=Complex.normSq A+Complex.normSq C-
      (A*conj C).re+s*(A*conj C).im ∧
    Complex.normSq (A*conj w+C*w)=Complex.normSq A+Complex.normSq C-
      (A*conj C).re-s*(A*conj C).im := by
  subst w
  refine ⟨?_,?_,?_⟩
  · simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]; ring
  · simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination (((A.re-C.re)^2+(A.im-C.im)^2)/4)*hs
  · simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination (((A.re-C.re)^2+(A.im-C.im)^2)/4)*hs

private theorem harmonic_vandermonde (A C w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3) :
    vandermonde (Complex.normSq (A+C)) (Complex.normSq (A*w+C*conj w))
      (Complex.normSq (A*conj w+C*w)) = -6*s*((A*conj C)^3).im := by
  obtain ⟨hy0,hy1,hy2⟩ := mode_norms A C w s hw hs
  rw [hy0,hy1,hy2]
  let K := A*conj C
  change vandermonde (Complex.normSq A+Complex.normSq C+2*K.re)
    (Complex.normSq A+Complex.normSq C-K.re+s*K.im)
    (Complex.normSq A+Complex.normSq C-K.re-s*K.im) = -6*s*(K^3).im
  simp only [vandermonde,pow_succ,pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
  linear_combination (2*s*K.im^3)*hs

private theorem literal_modes (l0 l1 l2 w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3)
    (hz : l0+l1+l2=0) :
    let A := (l0+l1*conj w+l2*w)/3
    let C := (l0+l1*w+l2*conj w)/3
    l0=A+C ∧ l1=A*w+C*conj w ∧ l2=A*conj w+C*w := by
  obtain ⟨h1,h2,h3,h4⟩ := cube_root_identities w s hw hs
  dsimp only
  refine ⟨?_,?_,?_⟩
  · calc
      _=(2*l0+(l1+l2)*(w+conj w))/3 := by rw [h1]; linear_combination hz/3
      _=_ := by ring
  · symm
    calc
      _=(l0*(w+conj w)+2*l1*(w*conj w)+l2*(w*w+conj w*conj w))/3 := by ring
      _=_ := by rw [h1,h2,h3,h4,add_comm (conj w) w,h1]; linear_combination -hz/3
  · symm
    calc
      _=(l0*(w+conj w)+l1*(w*w+conj w*conj w)+2*l2*(w*conj w))/3 := by ring
      _=_ := by rw [h1,h2,h3,h4,add_comm (conj w) w,h1]; linear_combination -hz/3

/-- The literal negative-lag coefficient of adjacent conjugate products. -/
def directedCubeCoefficient (a : Fin 3 → ℂ) (w : ℂ) : ℂ :=
  (conj (a 1)*a 2+(conj (a 2)*a 0)*conj w+(conj (a 0)*a 1)*w)/3

private theorem literal_component_cube_sum (a : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a = 0) :
    (directedCubeCoefficient a w)^3+(directedCubeCoefficient a (conj w))^3 =
      (Complex.normSq (a 0)*Complex.normSq (a 1)*Complex.normSq (a 2) : ℝ) := by
  let l0 := conj (a 1)*a 2
  let l1 := conj (a 2)*a 0
  let l2 := conj (a 0)*a 1
  let A := (l0+l1*conj w+l2*w)/3
  let C := (l0+l1*w+l2*conj w)/3
  have hsum : l0+l1+l2=0 := by
    have h := congrArg conj ha
    simp only [cross,map_add,map_mul,Complex.conj_conj,map_zero] at h
    dsimp [l0,l1,l2]
    linear_combination h
  obtain ⟨h0,h1,h2⟩ : l0=A+C ∧ l1=A*w+C*conj w ∧ l2=A*conj w+C*w :=
    literal_modes l0 l1 l2 w s hw hs hsum
  have hA : directedCubeCoefficient a w=A := rfl
  have hC : directedCubeCoefficient a (conj w)=C := by
    simp [directedCubeCoefficient,C,l0,l1,l2]
  rw [hA,hC]
  calc
    _=l0*l1*l2 := by rw [h0,h1,h2,mode_product A C w s hw hs]
    _=(conj (a 0)*a 0)*(conj (a 1)*a 1)*(conj (a 2)*a 2) := by dsimp [l0,l1,l2]; ring
    _=_ := by
      simp only [mul_comm (conj (a 0)) (a 0),mul_comm (conj (a 1)) (a 1),
        mul_comm (conj (a 2)) (a 2),Complex.mul_conj]
      simp

/-- Actual cyclic component autocorrelation gives the exact signed discriminant;
no division by component products occurs at support-zero boundaries. -/
theorem literal_component_vandermonde (a : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a = 0) :
    vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1)) (Complex.normSq (a 2)) =
      6*s*((directedCubeCoefficient a w)^3).im := by
  let l0 := conj (a 1)*a 2
  let l1 := conj (a 2)*a 0
  let l2 := conj (a 0)*a 1
  let x0 := Complex.normSq (a 0)
  let x1 := Complex.normSq (a 1)
  let x2 := Complex.normSq (a 2)
  let A := (l0+l1*conj w+l2*w)/3
  let C := (l0+l1*w+l2*conj w)/3
  have hsum : l0+l1+l2=0 := by
    have h := congrArg conj ha
    simp only [cross,map_add,map_mul,Complex.conj_conj,map_zero] at h
    dsimp [l0,l1,l2]
    linear_combination h
  obtain ⟨h0,h1,h2⟩ : l0=A+C ∧ l1=A*w+C*conj w ∧ l2=A*conj w+C*w :=
    literal_modes l0 l1 l2 w s hw hs hsum
  have hn0 : Complex.normSq l0=x1*x2 := by simp [l0,x1,x2,Complex.normSq_mul,Complex.normSq_conj]
  have hn1 : Complex.normSq l1=x2*x0 := by simp [l1,x2,x0,Complex.normSq_mul,Complex.normSq_conj]
  have hn2 : Complex.normSq l2=x0*x1 := by simp [l2,x0,x1,Complex.normSq_mul,Complex.normSq_conj]
  have hp : A^3+C^3 = (x0*x1*x2 : ℝ) := by
    simpa [directedCubeCoefficient,A,C,l0,l1,l2,x0,x1,x2] using
      literal_component_cube_sum a w s hw hs ha
  have hre := congrArg Complex.re hp
  have him := congrArg Complex.im hp
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im] at hre him
  have hk : ((A*conj C)^3).im=(A^3).im*(x0*x1*x2) := by
    rw [mul_pow,← map_pow]
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    linear_combination (A^3).im*hre - (A^3).re*him
  have hh := harmonic_vandermonde A C w s hw hs
  rw [←h0,←h1,←h2,hn0,hn1,hn2,hk] at hh
  have hv : vandermonde (x1*x2) (x2*x0) (x0*x1)=-(x0*x1*x2)*vandermonde x0 x1 x2 := by
    unfold vandermonde; ring
  rw [hv] at hh
  have hfinal : (x0*x1*x2)*(vandermonde x0 x1 x2-6*s*(A^3).im)=0 := by
    linear_combination -hh
  change vandermonde x0 x1 x2=6*s*(A^3).im
  rcases mul_eq_zero.mp hfinal with hzero | hdone
  · have hzero' : x0=0 ∨ x1=0 ∨ x2=0 := by
      rcases mul_eq_zero.mp hzero with hz | hz
      · exact (mul_eq_zero.mp hz).elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hz)
    have hL : l0=0 ∧ l1=0 ∧ l2=0 := by
      rcases hzero' with hx|hx|hx
      · have ha0 : a 0=0 := (Complex.normSq_eq_zero).mp hx
        have h1z : l1=0 := by simp [l1,ha0]
        have h2z : l2=0 := by simp [l2,ha0]
        rw [h1z,h2z,add_zero,add_zero] at hsum
        exact ⟨hsum,h1z,h2z⟩
      · have ha1 : a 1=0 := (Complex.normSq_eq_zero).mp hx
        have h0z : l0=0 := by simp [l0,ha1]
        have h2z : l2=0 := by simp [l2,ha1]
        rw [h0z,h2z,zero_add,add_zero] at hsum
        exact ⟨h0z,hsum,h2z⟩
      · have ha2 : a 2=0 := (Complex.normSq_eq_zero).mp hx
        have h0z : l0=0 := by simp [l0,ha2]
        have h1z : l1=0 := by simp [l1,ha2]
        rw [h0z,h1z,zero_add,zero_add] at hsum
        exact ⟨h0z,h1z,hsum⟩
    have hAz : A=0 := by simp [A,hL.1,hL.2.1,hL.2.2]
    have h01 : x0*x1=0 := by rw [←hn2,hL.2.2]; simp
    have h02 : x2*x0=0 := by rw [←hn1,hL.2.1]; simp
    have h12 : x1*x2=0 := by rw [←hn0,hL.1]; simp
    rw [hAz]
    simp only [zero_pow (by decide : (3:ℕ)≠0),Complex.zero_im,mul_zero]
    unfold vandermonde
    rcases mul_eq_zero.mp h01 with hx|hx
    · rcases mul_eq_zero.mp h12 with hy|hy <;> simp [hx,hy]
    · rcases mul_eq_zero.mp h02 with hy|hy <;> simp [hx,hy]
  · exact sub_eq_zero.mp hdone

/-- Three actual autocorrelation profiles, with the two mode-transport equations
from their common real cyclic Bargmann tensor, have the same signed
Vandermonde. The transport equations retain the physical ray labels. -/
theorem three_anchor_vandermonde (a b c : Fin 3 → ℂ) (w : ℂ) (s : ℝ)
    (hw : w = ⟨-1/2,s/2⟩) (hs : s^2=3)
    (ha : cross a a = 0) (hb : cross b b = 0) (hc : cross c c = 0)
    (hB : directedCubeCoefficient b w = conj (directedCubeCoefficient a (conj w)))
    (hC : directedCubeCoefficient c (conj w) = conj (directedCubeCoefficient a w)) :
    vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1)) (Complex.normSq (a 2)) =
      vandermonde (Complex.normSq (b 0)) (Complex.normSq (b 1)) (Complex.normSq (b 2)) ∧
    vandermonde (Complex.normSq (a 0)) (Complex.normSq (a 1)) (Complex.normSq (a 2)) =
      vandermonde (Complex.normSq (c 0)) (Complex.normSq (c 1)) (Complex.normSq (c 2)) := by
  have ha' := literal_component_vandermonde a w s hw hs ha
  have hb' := literal_component_vandermonde b w s hw hs hb
  have hc' := literal_component_vandermonde c w s hw hs hc
  have hsumA := congrArg Complex.im (literal_component_cube_sum a w s hw hs ha)
  have hsumC := congrArg Complex.im (literal_component_cube_sum c w s hw hs hc)
  simp only [Complex.add_im,Complex.ofReal_im] at hsumA hsumC
  rw [hB,← map_pow] at hb'
  rw [hC,← map_pow] at hsumC
  simp only [Complex.conj_im] at hb' hsumC
  constructor
  · linear_combination ha' - hb' + 6*s*hsumA
  · linear_combination ha' - hc' - 6*s*hsumC

end D5.S3.Quantum.FourierCircuit.KramersTripleVandermonde
