/- GID: D5/S3/Midline/Cayley/ShiftedRadialReadout
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/ShiftedRadialReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify collisions of paired shifted Cayley radial readouts. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two shifted radial coordinates identify a pair outside one exceptional fibre. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Midline.Cayley.ShiftedRadialReadout

@[expose] public noncomputable def reading (u A : ℝ) : ℝ := u / (A + u ^ 2)

private theorem denominator_pos (u A : ℝ) (hA : 0 < A) : 0 < A + u ^ 2 :=
  add_pos_of_pos_of_nonneg hA (sq_nonneg u)

private theorem reading_mul (u A : ℝ) (hA : 0 < A) :
    reading u A * (A + u ^ 2) = u := by
  unfold reading
  exact div_mul_cancel₀ _ (denominator_pos u A hA).ne'

public theorem shifted_readings (u A d : ℝ) (hA : 0 < A) (hd : d ≠ 0)
    (hmargin : A + u ^ 2 - d * u ≠ 0) :
    let x := reading u A
    let y := reading (u - d) A
    let D := y - x - 2 * d * x * y
    D ≠ 0 ∧ u = -d * x * (1 + d * y) / D ∧
      A = (x * u + y * (u - d) - x ^ 2 * u ^ 2 - y ^ 2 * (u - d) ^ 2) / (x ^ 2 + y ^ 2) := by
  let x := reading u A
  let y := reading (u - d) A
  let D := y - x - 2 * d * x * y
  have hT := (denominator_pos u A hA).ne'
  have hU := (denominator_pos (u - d) A hA).ne'
  have hform : D = -d * (A + u ^ 2 - d * u) / ((A + u ^ 2) * (A + (u - d) ^ 2)) := by
    dsimp [D,x,y,reading]
    field_simp [hT,hU]
    ring
  have hD : D ≠ 0 := by
    rw [hform]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) hmargin) (mul_ne_zero hT hU)
  have hx : x * (A + u ^ 2) = u := reading_mul u A hA
  have hy : y * (A + (u - d) ^ 2) = u - d := reading_mul (u - d) A hA
  have hxy : x ^ 2 + y ^ 2 ≠ 0 := by
    intro h0
    have xx : x ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    have yy : y ^ 2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y]
    have x0 : x = 0 := by
      rcases mul_eq_zero.mp (by simpa only [pow_two] using xx : x * x=0) with h | h <;> exact h
    have y0 : y = 0 := by
      rcases mul_eq_zero.mp (by simpa only [pow_two] using yy : y * y=0) with h | h <;> exact h
    rw [x0, zero_mul] at hx
    rw [y0, zero_mul] at hy
    apply hd
    linarith
  refine ⟨hD, (eq_div_iff hD).mpr ?_, (eq_div_iff hxy).mpr ?_⟩
  · rw [hform]
    dsimp [x,y,reading]
    field_simp [hT,hU]
    ring
  · have hx' := congrArg (fun v : ℝ => x * v) hx
    have hy' := congrArg (fun v : ℝ => y * v) hy
    nlinarith only [hx',hy']

public theorem exceptional_pair (u A d : ℝ) (hA : 0 < A) (hd : d ≠ 0) :
    (reading u A = 1 / d ∧ reading (u - d) A = -1 / d) ↔ A + u ^ 2 - d * u = 0 := by
  have hT := (denominator_pos u A hA).ne'
  have hU := (denominator_pos (u - d) A hA).ne'
  unfold reading
  constructor
  · intro hh
    have h := (div_eq_div_iff hT hd).mp hh.1
    linarith
  · intro h
    constructor
    · apply (div_eq_div_iff hT hd).2
      linarith
    · apply (div_eq_div_iff hU hd).2
      nlinarith only [h]


/-- Exact scalar difference with the two reports evaluated at different heights. -/
private theorem reading_difference (u v A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (reading u A - reading v B) * ((A + u ^ 2) * (B + v ^ 2)) =
      (B - u * v) * (u - v) - v * (A - B) := by
  unfold reading
  field_simp [(denominator_pos u A hA).ne', (denominator_pos v B hB).ne']
  ring

/-- Cramer's rule for two evaluations, without differentiating the observation map. -/
public theorem shifted_reading_differences (u v A B d : ℝ) (hA : 0 < A) (hB : 0 < B) :
    let b₀ := (reading u A - reading v B) * ((A + u ^ 2) * (B + v ^ 2))
    let b₁ := (reading (u - d) A - reading (v - d) B) *
      ((A + (u - d) ^ 2) * (B + (v - d) ^ 2))
    let det := d * (B + v ^ 2 - d * v)
    det * (u - v) = (d - v) * b₀ + v * b₁ ∧
      det * (A - B) = (B - u * v) * b₁ - (B - (u - d) * (v - d)) * b₀ := by
  dsimp only
  rw [reading_difference u v A B hA hB, reading_difference (u - d) (v - d) A B hA hB]
  constructor <;> ring


/-- Two unknown input pairs give the same report exactly on the diagonal and on
the exceptional fibre. Positivity models scaled positive heights. -/
public theorem same_shifted_readings_iff (u v A B d : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hd : d ≠ 0) :
    (reading u A = reading v B ∧ reading (u - d) A = reading (v - d) B) ↔
      (u = v ∧ A = B) ∨ (A + u ^ 2 - d * u = 0 ∧ B + v ^ 2 - d * v = 0) := by
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hBsing : B + v ^ 2 - d * v = 0
    · have hv := (exceptional_pair v B d hB hd).2 hBsing
      have hu : reading u A = 1 / d ∧ reading (u - d) A = -1 / d :=
        ⟨hx.trans hv.1, hy.trans hv.2⟩
      exact Or.inr ⟨(exceptional_pair u A d hA hd).1 hu, hBsing⟩
    · have ⟨hu, hAB⟩ := shifted_reading_differences u v A B d hA hB
      simp only [hx, hy, sub_self, zero_mul, mul_zero, add_zero] at hu hAB
      have hdet := mul_ne_zero hd hBsing
      left
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hdet),
        sub_eq_zero.mp ((mul_eq_zero.mp hAB).resolve_left hdet)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hu, hv⟩)
    · exact ⟨rfl, rfl⟩
    · have hx := (exceptional_pair u A d hA hd).2 hu
      have hy := (exceptional_pair v B d hB hd).2 hv
      exact ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

#print axioms same_shifted_readings_iff
#print axioms shifted_readings
#print axioms exceptional_pair
#print axioms shifted_reading_differences

end D5.S3.Midline.Cayley.ShiftedRadialReadout
