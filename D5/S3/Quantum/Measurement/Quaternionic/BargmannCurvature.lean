/- GID: D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Quaternionic/BargmannCurvature
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Basic.Complex.Basic, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.LinearCombination, mathlib/module/Mathlib.Tactic.NormNum, mathlib/module/Mathlib.Tactic.Positivity]
   utility: none
   digest: Exact cubic endpoint curvature and signed mixed Bargmann products on protected relative quaternion rows. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.Measurement.Quaternionic.BargmannCurvature
open scoped ComplexConjugate

def carrierProduct (a b c u v w t : ℝ) : ℝ :=
  (a+u*t)*(b+v*t)*(c+w*t)

def carrierWeight (a b c u v w t : ℝ) : ℝ :=
  a+b+c-2+(u+v+w)*t

def carrierDefect (a b c u v w t : ℝ) : ℝ :=
  (carrierWeight a b c u v w 0)^2 * carrierProduct a b c u v w t -
    carrierProduct a b c u v w 0 * (carrierWeight a b c u v w t)^2

theorem middle_determinant (x y z : ℝ) :
    2*carrierProduct (1+x) (1+y) (1+z) 0 0 0 0 -
      (carrierWeight (1+x) (1+y) (1+z) 0 0 0 0)^2
    = 1-x^2-y^2-z^2+2*x*y*z := by
  unfold carrierProduct carrierWeight
  ring

theorem scaled_interpolation (a b c u v w A B s : ℝ) :
    A*B*(A+B)*carrierDefect a b c u v w s =
      A*B*(A+B)*(carrierWeight a b c u v w 0)^2*(u*v*w)*s*(s+A)*(s-B) +
      B*s*(s-B)*carrierDefect a b c u v w (-A) +
      A*s*(s+A)*carrierDefect a b c u v w B := by
  unfold carrierDefect carrierWeight carrierProduct
  ring

theorem boundary_amgm (a b c u v w s : ℝ)
    (hb : a+u*s=2 ∨ b+v*s=2 ∨ c+w*s=2) :
    2*carrierProduct a b c u v w s ≤ (carrierWeight a b c u v w s)^2 := by
  unfold carrierProduct carrierWeight
  rcases hb with h|h|h
  · have hp : (a+u*s)*(b+v*s)*(c+w*s)=2*(b+v*s)*(c+w*s) := by rw [h]
    have hw : a+b+c-2+(u+v+w)*s = (b+v*s)+(c+w*s) := by linear_combination h
    rw [hp,hw]
    nlinarith [sq_nonneg ((b+v*s)-(c+w*s))]
  · have hp : (a+u*s)*(b+v*s)*(c+w*s)=2*(a+u*s)*(c+w*s) := by rw [h]; ring
    have hw : a+b+c-2+(u+v+w)*s = (a+u*s)+(c+w*s) := by linear_combination h
    rw [hp,hw]
    nlinarith [sq_nonneg ((a+u*s)-(c+w*s))]
  · have hp : (a+u*s)*(b+v*s)*(c+w*s)=2*(a+u*s)*(b+v*s) := by rw [h]; ring
    have hw : a+b+c-2+(u+v+w)*s = (a+u*s)+(b+v*s) := by linear_combination h
    rw [hp,hw]
    nlinarith [sq_nonneg ((a+u*s)-(b+v*s))]

theorem boundary_defect_negative (a b c u v w s : ℝ)
    (h0 : (carrierWeight a b c u v w 0)^2 < 2*carrierProduct a b c u v w 0)
    (p0 : 0 < carrierProduct a b c u v w 0)
    (ps : 0 < carrierProduct a b c u v w s)
    (hb : a+u*s=2 ∨ b+v*s=2 ∨ c+w*s=2) :
    carrierDefect a b c u v w s < 0 := by
  have h1 := mul_lt_mul_of_pos_right h0 ps
  have h2 := mul_le_mul_of_nonneg_left (boundary_amgm a b c u v w s hb) p0.le
  unfold carrierDefect
  nlinarith

theorem strict_endpoint_defect (a b c u v w A B s : ℝ)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (hA : 0<A) (hB : 0<B) (hs : B<s)
    (hmid : (carrierWeight a b c u v w 0)^2 < 2*carrierProduct a b c u v w 0)
    (hwm : carrierWeight a b c u v w 0 ≠ 0)
    (p0 : 0 < carrierProduct a b c u v w 0)
    (ps : 0 < carrierProduct a b c u v w s)
    (hb : a+u*s=2 ∨ b+v*s=2 ∨ c+w*s=2) :
    carrierDefect a b c u v w (-A)<0 ∨ carrierDefect a b c u v w B<0 := by
  by_contra! h
  have h0 := boundary_defect_negative a b c u v w s hmid p0 ps hb
  have hi := scaled_interpolation a b c u v w A B s
  have hsp : 0<s := lt_trans hB hs
  have hdiff : 0<s-B := sub_pos.mpr hs
  have ha : 0<A+B := add_pos hA hB
  have hplus : 0<s+A := add_pos hsp hA
  have hsq : 0<(carrierWeight a b c u v w 0)^2 := sq_pos_of_ne_zero hwm
  have leftneg : A*B*(A+B)*carrierDefect a b c u v w s<0 :=
    mul_neg_of_pos_of_neg (by positivity) h0
  have rhspos : 0<A*B*(A+B)*(carrierWeight a b c u v w 0)^2*(u*v*w)*s*(s+A)*(s-B) := by positivity
  have hneg : 0 ≤ carrierDefect a b c u v w (-A) := h.1
  have hpos : 0 ≤ carrierDefect a b c u v w B := h.2
  have r1 : 0≤B*s*(s-B)*carrierDefect a b c u v w (-A) := by positivity
  have r2 : 0≤A*s*(s+A)*carrierDefect a b c u v w B := by positivity
  linarith


def entry (a b : ℂ) (i j : Bool) : ℂ :=
  match i,j with
  | false,false => a
  | false,true => b
  | true,false => -star b
  | true,true => star a

def mixed (a b c x y z : ℂ) (i j k : Bool) : ℂ :=
  entry a x i j * entry b y j k * entry c z k i

def mass (x y z : ℂ) : ℂ := x*star x*y*star y*z*star z

theorem mixed_row_product (a b c x y z : ℂ) :
    mixed a b c x y z true false false *
      mixed a b c x y z false true false *
      mixed a b c x y z false false true =
    -(mass x y z)*mixed a b c x y z false false false := by
  unfold mixed entry mass
  ring

theorem mixed_adjacent_product (a b c x y z a' b' c' x' y' z' : ℂ) :
    (star (mixed a b c x y z true false false)*mixed a' b' c' x' y' z' true false false) *
    (star (mixed a b c x y z false true false)*mixed a' b' c' x' y' z' false true false) *
    (star (mixed a b c x y z false false true)*mixed a' b' c' x' y' z' false false true) =
    star (mass x y z)*mass x' y' z' *
      (star (mixed a b c x y z false false false)*mixed a' b' c' x' y' z' false false false) := by
  have h := congrArg star (mixed_row_product a b c x y z)
  have h' := mixed_row_product a' b' c' x' y' z'
  simp only [star_mul, star_neg] at h
  have h0 : star (mixed a b c x y z true false false) *
      star (mixed a b c x y z false true false) *
      star (mixed a b c x y z false false true) =
      -(star (mass x y z))*star (mixed a b c x y z false false false) := by
    calc
      _ = star (mixed a b c x y z false false true) *
        (star (mixed a b c x y z false true false) * star (mixed a b c x y z true false false)) := by ring
      _ = _ := by rw [h]; ring
  calc
    _ = (star (mixed a b c x y z true false false) *
        star (mixed a b c x y z false true false) *
        star (mixed a b c x y z false false true)) *
        (mixed a' b' c' x' y' z' true false false *
        mixed a' b' c' x' y' z' false true false *
        mixed a' b' c' x' y' z' false false true) := by ring
    _ = _ := by rw [h0,h']; ring


open D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation

/-- The signed mixed cycle identity on the literal protected relative rows. -/
theorem supplier_mixed_row_product (a b c d e f : Fin 3 → ℂ) (i : Fin 3) :
    let A := firstRelative a b c d 1 1 1 1 i
    let X := secondRelative a b c d 1 1 1 1 i
    let B := firstRelative c d e f 1 1 1 1 i
    let Y := secondRelative c d e f 1 1 1 1 i
    let C := firstRelative e f a b 1 1 1 1 i
    let Z := secondRelative e f a b 1 1 1 1 i
    mixed A B C X Y Z true false false *
    mixed A B C X Y Z false true false *
    mixed A B C X Y Z false false true =
    -(mass X Y Z)*mixed A B C X Y Z false false false := by
  dsimp
  apply mixed_row_product

/-- The middle reference ray is (1,0); relative C,D are literal quaternionic rows. -/
theorem supplier_bargmann_phase (a b c d l : ℂ) :
    let A := a
    let B := star a*(l*c)+b*star (l*d)
    let C := star (l*c)
    A*B*C = (a*star a)*(c*star c)*(l*star l) +
      a*b*star c*star d*(star l)^2 := by
  dsimp
  simp only [map_mul]
  ring

end D5.S3.Quantum.Measurement.Quaternionic.BargmannCurvature
