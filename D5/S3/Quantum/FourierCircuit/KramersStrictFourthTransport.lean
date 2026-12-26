/- GID: D5/S3/Quantum/FourierCircuit/KramersStrictFourthTransport
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersStrictFourthTransport
   mirror-E: none(waiver:actual-strict-fourth-frame-transport)
   anchors: []
   utility: none
   digest: The two opposite cubic coefficient rotations contradict the exact negative oriented-area determinant of the strict sparse fourth frame. -/
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersStrictFourthTransport

/-- Actual complex-gauged column orthogonality for the fourth frame
reverses the oriented area of the two row-pair triangles. Here the
entries of the first row are real x,y, and the other two rows have
entries s,r and conj t,conj u respectively. -/
theorem actual_fourth_row_area_flip (x y : ℝ) (s r t u : ℂ)
    (hcol : ((x*y:ℝ):ℂ)+t*conj u+conj s*r=0) :
    ((t*s)*conj (u*r)).im =
      -((((x:ℂ)*s)*conj ((y:ℂ)*r)).im) := by
  have he : t*conj u= -((x*y:ℝ):ℂ)-conj s*r := by
    linear_combination hcol
  have hmul : (t*s)*conj (u*r) =
      -(((x:ℂ)*s)*conj ((y:ℂ)*r))-
        (s*conj s)*(r*conj r) := by
    rw [map_mul,map_mul,show conj (y:ℂ)=(y:ℂ) by simp]
    calc
      _=(t*conj u)*(s*conj r) := by ring
      _=_ := by rw [he]; push_cast; ring
  have him := congrArg Complex.im hmul
  norm_num [Complex.sub_im,Complex.neg_im,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im] at him ⊢
  linear_combination him

/-- Literal coefficient transport after normalizing the nonzero
complex vector common to the two cubic rotations to (1,0).
For coefficient matrix M=(a,b;c,d), signed w=±sqrt(3), this is
u M(e-R e)+v(e+M R M e)=0, with R the corresponding rotation
and (u,v) the real unit quaternionic-circle coefficients. -/
def rotatedConstraint (a b c d w u v : ℝ) : Prop :=
  u*(3*a/2-w*b/2)+v*(1+a*(-a/2-w*c/2)+b*(w*a/2-c/2))=0 ∧
  u*(3*c/2-w*d/2)+v*(c*(-a/2-w*c/2)+d*(w*a/2-c/2))=0

private theorem reduced_transport (a b c d w u v : ℝ)
    (hdet : a*d-b*c= -2) (hw : w≠0) (hu : u^2+v^2=1)
    (h : rotatedConstraint a b c d w u v) :
    2*a-d-w*c=0 := by
  obtain ⟨hx,hy⟩ := h
  have he1 : u*(3/2)+v*(-d/2-a/2-w*c/2)=0 := by
    linear_combination -(d/2)*hx+(b/2)*hy+
      (u*(3/2)+v*(-a/2-w*c/2))/2*hdet
  have he2 : -w*u/2+v*w*a/2=0 := by
    linear_combination (c/2)*hx-(a/2)*hy+
      (u*(-w/2)+v*(w*a/2-c/2))/2*hdet
  have hwu : w*(u-v*a)=0 := by linear_combination -2*he2
  have huv : u=v*a := sub_eq_zero.mp ((mul_eq_zero.mp hwu).resolve_left hw)
  have hv : v≠0 := by
    intro hz
    rw [hz,zero_mul] at huv
    rw [huv,hz] at hu
    norm_num at hu
  have ht : v*(2*a-d-w*c)=0 := by
    rw [huv] at he1
    linear_combination 2*he1
  exact (mul_eq_zero.mp ht).resolve_left hv

/-- The actual two opposite cubic rotations of a strict sparse
fourth frame cannot satisfy the coefficient transport constraints
for a real matrix of determinant minus two. The determinant minus
two comes from the true opposite oriented areas of the two row
triangles; that full quaternionic frame reduction remains written. -/
theorem no_strict_fourth_oriented_transport
    (a b c d u1 v1 u2 v2 : ℝ)
    (hdet : a*d-b*c= -2) (h1 : u1^2+v1^2=1) (h2 : u2^2+v2^2=1)
    (hplus : rotatedConstraint a b c d (Real.sqrt 3) u1 v1)
    (hminus : rotatedConstraint a b c d (-Real.sqrt 3) u2 v2) : False := by
  have hs : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hp := reduced_transport a b c d (Real.sqrt 3) u1 v1 hdet hs.ne' h1 hplus
  have hm := reduced_transport a b c d (-Real.sqrt 3) u2 v2 hdet (neg_ne_zero.mpr hs.ne') h2 hminus
  have hx : (2*Real.sqrt 3)*c=0 := by linear_combination hm-hp
  have hc : c=0 := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hs.ne')
  have hd : d=2*a := by rw [hc,mul_zero,sub_zero] at hp; linarith only [hp]
  rw [hc,hd] at hdet
  nlinarith only [hdet,sq_nonneg a]

#print axioms actual_fourth_row_area_flip
#print axioms no_strict_fourth_oriented_transport
end D5.S3.Quantum.FourierCircuit.KramersStrictFourthTransport
