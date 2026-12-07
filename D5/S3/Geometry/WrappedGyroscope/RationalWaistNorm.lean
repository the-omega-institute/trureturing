/- GID: D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/RationalWaistNorm
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Calibrated waist lists with equal half-angle sums and nonzero cosine have the same rational edge-norm square class. -/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational orthogonal waist projections give adjacent sine ratios in the same
quadratic radical. The restricted complex-product expansion then compares the
rational squared edge norms through the cosine of the total half angle. -/

@[expose] public section

namespace D5.S3.Geometry.WrappedGyroscope.RationalWaistNorm

open Real
open scoped Matrix

/-- Two projected right-turn leg vectors at a rational unit waist vertex
have lengths with rational ratio. -/
theorem adjacent_length_ratio (base incoming outgoing : Fin 3 → ℚ)
    (unit : base ⬝ᵥ base = 1)
    (incomingTangent : base ⬝ᵥ incoming = 0)
    (outgoingTangent : base ⬝ᵥ outgoing = 0)
    (rightTurn : incoming ⬝ᵥ outgoing = 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (a_sq : a ^ 2 = ((incoming ⬝ᵥ incoming : ℚ) : ℝ))
    (b_sq : b ^ 2 = ((outgoing ⬝ᵥ outgoing : ℚ) : ℝ)) :
    ∃ r : ℚ, b = (r : ℝ) * a := by
  let det := base ⬝ᵥ (incoming ⨯₃ outgoing)
  have triple : base ⨯₃ (incoming ⨯₃ outgoing) = 0 := by
    rw [Matrix.vec3_dotProduct] at incomingTangent outgoingTangent
    funext j
    fin_cases j <;> simp [cross_apply]
    · linear_combination incoming 0 * outgoingTangent - outgoing 0 * incomingTangent
    · linear_combination incoming 1 * outgoingTangent - outgoing 1 * incomingTangent
    · linear_combination incoming 2 * outgoingTangent - outgoing 2 * incomingTangent
  have det_sq : det ^ 2 = (incoming ⬝ᵥ incoming) * (outgoing ⬝ᵥ outgoing) := by
    have first := cross_dot_cross base (incoming ⨯₃ outgoing) base (incoming ⨯₃ outgoing)
    have second := cross_dot_cross incoming outgoing incoming outgoing
    rw [triple, zero_dotProduct, unit, one_mul,
      dotProduct_comm (incoming ⨯₃ outgoing) base] at first
    rw [rightTurn, zero_mul, sub_zero] at second
    rw [pow_two, ← sub_eq_zero.mp first.symm, second]
  have det_real_sq : ((det : ℚ) : ℝ) ^ 2 = (a * b) ^ 2 := by
    rw [mul_pow, a_sq, b_sq]
    exact_mod_cast det_sq
  have det_abs : |(det : ℝ)| = a * b := by
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp det_real_sq).trans (abs_of_pos (mul_pos ha hb))
  refine ⟨|det| / (incoming ⬝ᵥ incoming), ?_⟩
  push_cast
  rw [← a_sq, det_abs]
  field_simp [ha.ne']

/-- A half angle, its tangent coefficient in a common radical, and the squared
norm of the rational edge numerator. -/
structure HalfArc where
  angle : ℝ
  coefficient : ℚ
  edgeNorm : ℚ

/-- Use a sine identity to express the tangent condition without division. -/
def HalfArc.Calibrated (arc : HalfArc) (radical : ℝ) : Prop :=
  sin arc.angle = cos arc.angle * ((arc.coefficient : ℝ) * radical) ∧
    (arc.edgeNorm : ℝ) = (2 * cos arc.angle) ^ 2

def totalHalfAngle (arcs : List HalfArc) : ℝ :=
  (arcs.map HalfArc.angle).sum

def edgeNormProduct (arcs : List HalfArc) : ℚ :=
  (arcs.map HalfArc.edgeNorm).prod

private noncomputable def cosineWeight : List HalfArc → ℝ
  | [] => 1
  | arc :: rest => (2 * cos arc.angle) * cosineWeight rest

private def rationalParts (square : ℚ) : List HalfArc → ℚ × ℚ
  | [] => (1, 0)
  | arc :: rest =>
    let parts := rationalParts square rest
    ((parts.1 - square * arc.coefficient * parts.2) / 2,
      (parts.2 + arc.coefficient * parts.1) / 2)

private theorem expansion (square : ℚ) (radical : ℝ)
    (radical_sq : radical ^ 2 = (square : ℝ)) (arcs : List HalfArc)
    (legs : ∀ arc ∈ arcs, arc.Calibrated radical) :
    cos (totalHalfAngle arcs) = cosineWeight arcs * ((rationalParts square arcs).1 : ℝ) ∧
      sin (totalHalfAngle arcs) = cosineWeight arcs * ((rationalParts square arcs).2 : ℝ) * radical ∧
      (edgeNormProduct arcs : ℝ) = cosineWeight arcs ^ 2 := by
  induction arcs with
  | nil => simp [totalHalfAngle, cosineWeight, rationalParts, edgeNormProduct]
  | cons arc rest ih =>
    obtain ⟨arcSin, arcNorm⟩ := legs arc (List.mem_cons_self)
    obtain ⟨restCos, restSin, restNorm⟩ := ih
      (fun leg mem => legs leg (List.mem_cons_of_mem _ mem))
    constructor
    · change cos (arc.angle + totalHalfAngle rest) = _
      rw [cos_add, arcSin, restCos, restSin]
      simp only [cosineWeight, rationalParts]
      push_cast
      rw [← radical_sq]
      ring
    · constructor
      · change sin (arc.angle + totalHalfAngle rest) = _
        rw [sin_add, arcSin, restCos, restSin]
        simp only [cosineWeight, rationalParts]
        push_cast
        ring
      · change ((arc.edgeNorm * edgeNormProduct rest : ℚ) : ℝ) =
          ((2 * cos arc.angle) * cosineWeight rest) ^ 2
        push_cast
        rw [arcNorm, restNorm]
        ring

/-- The exact rational multiplier sending the edge norm product to the square
of the cosine of the total half angle. -/
theorem edge_norm_square_factor (square : ℚ) (radical : ℝ)
    (radical_sq : radical ^ 2 = (square : ℝ)) (arcs : List HalfArc)
    (legs : ∀ arc ∈ arcs, arc.Calibrated radical) :
    ∃ factor : ℚ, ((edgeNormProduct arcs * factor ^ 2 : ℚ) : ℝ) =
      cos (totalHalfAngle arcs) ^ 2 := by
  obtain ⟨cosEq, _, normEq⟩ := expansion square radical radical_sq arcs legs
  refine ⟨(rationalParts square arcs).1, ?_⟩
  push_cast
  rw [normEq, cosEq, mul_pow]

/-- Two equal-length lists of calibrated waist legs have the same norm square
class even if each uses a different tangent radical. -/
theorem equal_length_norm_class (left right : List HalfArc) (dLeft dRight : ℚ)
    (rLeft rRight : ℝ) (left_sq : rLeft ^ 2 = (dLeft : ℝ))
    (right_sq : rRight ^ 2 = (dRight : ℝ))
    (left_calibrated : ∀ arc ∈ left, arc.Calibrated rLeft)
    (right_calibrated : ∀ arc ∈ right, arc.Calibrated rRight)
    (sameLength : totalHalfAngle left = totalHalfAngle right)
    (cos_ne_zero : cos (totalHalfAngle left) ≠ 0) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      edgeNormProduct left * a ^ 2 = edgeNormProduct right * b ^ 2 := by
  obtain ⟨a, ha⟩ := edge_norm_square_factor dLeft rLeft left_sq left left_calibrated
  obtain ⟨b, hb⟩ := edge_norm_square_factor dRight rRight right_sq right right_calibrated
  rw [← sameLength] at hb
  have nonzero (arcs : List HalfArc) (s : ℚ)
      (eqn : ((edgeNormProduct arcs * s ^ 2 : ℚ) : ℝ) =
        cos (totalHalfAngle left) ^ 2) : s ≠ 0 := by
    intro hs
    subst s
    exact (pow_ne_zero 2 cos_ne_zero) (by simpa using eqn.symm)
  exact ⟨a, b, nonzero left a ha, nonzero right b hb,
    Rat.cast_injective (α := ℝ) (ha.trans hb.symm)⟩


/-- At an odd half-turn of the total waist angle, the radical square determines
the rational norm class through an exact nonzero multiplier. -/
private theorem zero_cosine_edge_norm_square_factor (square : ℚ) (radical : ℝ)
    (radical_sq : radical ^ 2 = (square : ℝ)) (arcs : List HalfArc)
    (legs : ∀ arc ∈ arcs, arc.Calibrated radical)
    (cos_zero : cos (totalHalfAngle arcs) = 0) :
    ∃ factor : ℚ, factor ≠ 0 ∧ edgeNormProduct arcs * square * factor ^ 2 = 1 := by
  obtain ⟨_, sinEq, normEq⟩ := expansion square radical radical_sq arcs legs
  have sine_sq : sin (totalHalfAngle arcs) ^ 2 = 1 := by
    simpa [cos_zero] using sin_sq_add_cos_sq (totalHalfAngle arcs)
  let factor := (rationalParts square arcs).2
  have exact_norm : edgeNormProduct arcs * square * factor ^ 2 = 1 := by
    have cast_norm : ((edgeNormProduct arcs * square * factor ^ 2 : ℚ) : ℝ) = 1 := by
      push_cast
      calc
        _ = (cosineWeight arcs * (factor : ℝ) * radical) ^ 2 := by
          rw [normEq, ← radical_sq]
          ring
        _ = 1 := by
          change (cosineWeight arcs * ((rationalParts square arcs).2 : ℝ) * radical) ^ 2 = 1
          rw [← sinEq, sine_sq]
    exact_mod_cast cast_norm
  refine ⟨factor, ?_, exact_norm⟩
  intro zero
  simp [zero] at exact_norm

/-- Equal squared total cosines determine the norm class except at zero, where
the two rational radical squares determine whether the classes agree. -/
theorem equal_squared_cosine_norm_class_iff
    (left right : List HalfArc) (dLeft dRight : ℚ) (rLeft rRight : ℝ)
    (left_sq : rLeft ^ 2 = (dLeft : ℝ)) (right_sq : rRight ^ 2 = (dRight : ℝ))
    (left_calibrated : ∀ arc ∈ left, arc.Calibrated rLeft)
    (right_calibrated : ∀ arc ∈ right, arc.Calibrated rRight)
    (sameCos : cos (totalHalfAngle left) ^ 2 = cos (totalHalfAngle right) ^ 2) :
    (∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      edgeNormProduct left * a ^ 2 = edgeNormProduct right * b ^ 2) ↔
    cos (totalHalfAngle left) ≠ 0 ∨
      ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ dLeft * a ^ 2 = dRight * b ^ 2 := by
  by_cases cos_zero : cos (totalHalfAngle left) = 0
  · have right_zero : cos (totalHalfAngle right) = 0 := by
      by_contra h
      exact (pow_ne_zero 2 h) (by simpa [cos_zero] using sameCos.symm)
    have scale (arcs : List HalfArc) (square : ℚ) (radical : ℝ)
        (radical_sq : radical ^ 2 = (square : ℝ))
        (legs : ∀ arc ∈ arcs, arc.Calibrated radical)
        (vanishes : cos (totalHalfAngle arcs) = 0) :
        ∃ s : ℚ, s ≠ 0 ∧ edgeNormProduct arcs = square * s ^ 2 := by
      obtain ⟨factor, nonzero, factor_eq⟩ :=
        zero_cosine_edge_norm_square_factor square radical radical_sq arcs legs vanishes
      have norm_nonzero : edgeNormProduct arcs ≠ 0 := by
        intro norm_zero
        simp [norm_zero] at factor_eq
      refine ⟨edgeNormProduct arcs * factor, mul_ne_zero norm_nonzero nonzero, ?_⟩
      calc
        edgeNormProduct arcs =
            edgeNormProduct arcs * (edgeNormProduct arcs * square * factor ^ 2) := by
              rw [factor_eq, mul_one]
        _ = square * (edgeNormProduct arcs * factor) ^ 2 := by ring
    obtain ⟨s, s_nonzero, left_norm⟩ := scale left dLeft rLeft left_sq left_calibrated cos_zero
    obtain ⟨t, t_nonzero, right_norm⟩ := scale right dRight rRight right_sq right_calibrated right_zero
    simp only [cos_zero, ne_self_iff_false, false_or]
    constructor
    · rintro ⟨a, b, ha, hb, equal⟩
      refine ⟨s * a, t * b, mul_ne_zero s_nonzero ha, mul_ne_zero t_nonzero hb, ?_⟩
      simpa only [mul_pow, ← mul_assoc, ← left_norm, ← right_norm] using equal
    · rintro ⟨a, b, ha, hb, equal⟩
      refine ⟨a * t, b * s, mul_ne_zero ha t_nonzero, mul_ne_zero hb s_nonzero, ?_⟩
      calc
        edgeNormProduct left * (a * t) ^ 2 = (dLeft * a ^ 2) * (s * t) ^ 2 := by
          rw [left_norm]
          ring
        _ = (dRight * b ^ 2) * (s * t) ^ 2 := by rw [equal]
        _ = edgeNormProduct right * (b * s) ^ 2 := by
          rw [right_norm]
          ring
  · refine ⟨fun _ => Or.inl cos_zero, fun _ => ?_⟩
    obtain ⟨a, ha⟩ := edge_norm_square_factor dLeft rLeft left_sq left left_calibrated
    obtain ⟨b, hb⟩ := edge_norm_square_factor dRight rRight right_sq right right_calibrated
    rw [← sameCos] at hb
    have nonzero (arcs : List HalfArc) (factor : ℚ)
        (identity : ((edgeNormProduct arcs * factor ^ 2 : ℚ) : ℝ) =
          cos (totalHalfAngle left) ^ 2) : factor ≠ 0 := by
      intro factor_zero
      exact (pow_ne_zero 2 cos_zero) (by simpa [factor_zero] using identity.symm)
    exact ⟨a, b, nonzero left a ha, nonzero right b hb,
      Rat.cast_injective (α := ℝ) (ha.trans hb.symm)⟩

end D5.S3.Geometry.WrappedGyroscope.RationalWaistNorm
