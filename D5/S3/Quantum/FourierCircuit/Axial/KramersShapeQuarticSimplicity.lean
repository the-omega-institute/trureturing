/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersShapeQuarticSimplicity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact intrinsic shape quartic discriminant excludes multiple nonminimal roots. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersAnchorShapeElimination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersShapeQuarticSimplicity

open KramersAnchorShapeElimination

private def disc₄ (A B C D E : ℝ) : ℝ :=
  256 * A ^ 3 * E ^ 3 - 192 * A ^ 2 * B * D * E ^ 2 -
    128 * A ^ 2 * C ^ 2 * E ^ 2 + 144 * A ^ 2 * C * D ^ 2 * E -
    27 * A ^ 2 * D ^ 4 + 144 * A * B ^ 2 * C * E ^ 2 -
    6 * A * B ^ 2 * D ^ 2 * E - 80 * A * B * C ^ 2 * D * E +
    18 * A * B * C * D ^ 3 + 16 * A * C ^ 4 * E -
    4 * A * C ^ 3 * D ^ 2 - 27 * B ^ 4 * E ^ 2 +
    18 * B ^ 3 * C * D * E - 4 * B ^ 3 * D ^ 3 -
    4 * B ^ 2 * C ^ 3 * E + B ^ 2 * C ^ 2 * D ^ 2

private theorem mult_root_disc_zero (A B C D E r : ℝ)
    (hp : A * r ^ 4 + B * r ^ 3 + C * r ^ 2 + D * r + E = 0)
    (hd : 4 * A * r ^ 3 + 3 * B * r ^ 2 + 2 * C * r + D = 0) :
    disc₄ A B C D E = 0 := by
  have hD : D = -(4 * A * r ^ 3 + 3 * B * r ^ 2 + 2 * C * r) := by linarith
  have hE : E = 3 * A * r ^ 4 + 2 * B * r ^ 3 + C * r ^ 2 := by
    rw [hD] at hp
    nlinarith only [hp]
  rw [hD, hE]
  unfold disc₄
  ring

private def qA (W U V : ℝ) := 81 * U ^ 2 - 324 * V * W + 648 * W
private def qB (W U V : ℝ) := 432 * U * V - 864 * U - 1728 * W ^ 2
private def qC (W U : ℝ) := 5184 * U * W
private def qD (W U V : ℝ) := -3072 * U ^ 2 - 1536 * V * W + 3072 * W
private def qE (W U V : ℝ) := 2048 * U * V - 4096 * U + 1024 * W ^ 2

/-- Literal formal derivative of the protected shape quartic. -/
def shapeQuarticSlope (W U V r : ℝ) : ℝ :=
  4 * qA W U V * r ^ 3 + 3 * qB W U V * r ^ 2 +
    2 * qC W U * r + qD W U V

def shapeDisc (W U V : ℝ) : ℝ :=
  disc₄ (qA W U V) (qB W U V) (qC W U) (qD W U V) (qE W U V)

private def innerFactor (W U V : ℝ) : ℝ :=
  2 * U ^ 3 - 6 * U * V * W + 12 * U * W - V ^ 3 +
    6 * V ^ 2 - 12 * V - 4 * W ^ 3 + 8

private theorem disc_factor (W U V : ℝ) :
    shapeDisc W U V =
      -3944197523094110208 * (U ^ 3 + 2 * W ^ 3) ^ 2 *
        (innerFactor W U V) ^ 2 := by
  unfold shapeDisc disc₄ qA qB qC qD qE innerFactor
  ring

private theorem sym_factor (a b c : ℝ) :
    innerFactor (a + b + c) (a * b + a * c + b * c) (a * b * c) =
      -((a ^ 3 - 2) * (b ^ 3 - 2) * (c ^ 3 - 2)) := by
  unfold innerFactor
  ring


/-- Exact symmetric shape-discriminant factorization, with no
positivity or leading-coefficient hypothesis. -/
theorem shape_discriminant_factor (a b c : ℝ) :
    shapeDisc (a + b + c) (a * b + a * c + b * c) (a * b * c) =
      -3944197523094110208 *
        ((a * b + a * c + b * c) ^ 3 + 2 * (a + b + c) ^ 3) ^ 2 *
        ((a ^ 3 - 2) * (b ^ 3 - 2) * (c ^ 3 - 2)) ^ 2 := by
  rw [disc_factor, sym_factor]
  ring

/-- The actual symmetric face-shape discriminant is strictly negative
on every nonminimal positive shape triple. -/
theorem shape_discriminant_neg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hna : a ^ 3 ≠ 2) (hnb : b ^ 3 ≠ 2) (hnc : c ^ 3 ≠ 2) :
    shapeDisc (a + b + c) (a * b + a * c + b * c) (a * b * c) < 0 := by
  rw [shape_discriminant_factor]
  have hW : 0 < a + b + c := by positivity
  have hU : 0 < a * b + a * c + b * c := by positivity
  have hpos : 0 < (a * b + a * c + b * c) ^ 3 + 2 * (a + b + c) ^ 3 := by positivity
  have hn : (a ^ 3 - 2) * (b ^ 3 - 2) * (c ^ 3 - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hna) (sub_ne_zero.mpr hnb))
      (sub_ne_zero.mpr hnc)
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hpos))
    (sq_pos_of_ne_zero hn)

/-- Every root of the protected nonminimal positive shape quartic has
nonzero formal derivative, including a possible leading degree drop. -/
theorem shape_quartic_root_simple (a b c r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hna : a ^ 3 ≠ 2) (hnb : b ^ 3 ≠ 2) (hnc : c ^ 3 ≠ 2)
    (hp : shapeQuartic (a + b + c) (a * b + a * c + b * c) (a * b * c) r = 0) :
    shapeQuarticSlope (a + b + c) (a * b + a * c + b * c) (a * b * c) r ≠ 0 := by
  intro hd
  let W := a + b + c
  let U := a * b + a * c + b * c
  let V := a * b * c
  have hP : qA W U V * r ^ 4 + qB W U V * r ^ 3 + qC W U * r ^ 2 +
      qD W U V * r + qE W U V = 0 := by
    unfold qA qB qC qD qE
    unfold shapeQuartic at hp
    dsimp [W, U, V]
    linarith only [hp]
  have hD : 4 * qA W U V * r ^ 3 + 3 * qB W U V * r ^ 2 +
      2 * qC W U * r + qD W U V = 0 := hd
  have hzero : shapeDisc W U V = 0 :=
    mult_root_disc_zero (qA W U V) (qB W U V) (qC W U) (qD W U V) (qE W U V) r hP hD
  have hneg : shapeDisc W U V < 0 := shape_discriminant_neg a b c ha hb hc hna hnb hnc
  linarith

#print axioms shape_discriminant_factor
#print axioms shape_discriminant_neg
#print axioms shape_quartic_root_simple

end D5.S3.Quantum.FourierCircuit.Axial.KramersShapeQuarticSimplicity
