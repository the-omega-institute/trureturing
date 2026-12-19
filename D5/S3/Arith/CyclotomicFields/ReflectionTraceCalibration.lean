/- GID: D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionTraceCalibration
   mirror-E: none(waiver:break-one-reflection-trace-calibration)
   anchors: []
   utility: none
   digest: Recover reflection residue by the square and cube of a centered divided trace, and then by one fixed linear trace pairing. -/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.ReflectionTraceCalibration

variable {F : Type*} [Field F]

private def squareTrace (r d : F) : F := r^2+2*r*d
private def cubeTrace (r d : F) : F := r^3+3*r^2*d
private def pairTrace (r d s e : F) : F := r*s+r*e+s*d

private theorem centered_second_third (r d : F) (h : r+d=0) :
    squareTrace r d = -r^2 ∧ cubeTrace r d = -2*r^3 := by
  have hd : d = -r := by linear_combination h
  subst d
  unfold squareTrace cubeTrace
  constructor <;> ring

private theorem centered_square_zero_iff (r d : F) (h : r+d=0) :
    squareTrace r d=0 ↔ r=0 := by
  rw [(centered_second_third r d h).1,neg_eq_zero,sq_eq_zero_iff]

private theorem centered_cubic_recovers_residue (r d : F)
    (h : r+d=0) (h2 : (2:F)≠0) (hr : r≠0) :
    cubeTrace r d/(2*squareTrace r d)=r := by
  obtain ⟨hs,hc⟩ := centered_second_third r d h
  rw [hs,hc]
  field_simp [h2,hr]
  <;> ring

private theorem arbitrary_residue_from_centered [DecidableEq F] (r d : F) (h2 : (2:F)≠0) :
    let u := r+d
    let b := r-u
    u+(if squareTrace b d=0 then 0 else cubeTrace b d/(2*squareTrace b d))=r := by
  dsimp only
  have hc : r-(r+d)+d=0 := by ring
  by_cases hb : r-(r+d)=0
  · rw [ite_eq_left ((centered_square_zero_iff _ _ hc).2 hb)]
    linear_combination -hb
  · rw [ite_eq_right (fun h => hb ((centered_square_zero_iff _ _ hc).1 h)),
        centered_cubic_recovers_residue _ _ hc h2 hb]
    ring

private theorem fixed_pairing_recovers_residue (r d s e : F)
    (h : s+e=0) (hs : s≠0) :
    (r+d) - pairTrace r d s e/s = r := by
  have he : e = -s := by linear_combination h
  subst e
  unfold pairTrace
  field_simp
  try ring

private theorem paired_trace_determinant (r d s e : F) :
    squareTrace r d * squareTrace s e - pairTrace r d s e ^2 =
      - (r*e-s*d)^2 := by
  unfold squareTrace pairTrace
  try ring

/-- The linear trace functional on the identified dual-number algebra. -/
def dividedTrace (a : DualNumber F) : F := a.fst + a.snd

private theorem square_trace_coordinates (a : DualNumber F) :
    dividedTrace (a^2) = squareTrace a.fst a.snd := by
  simp [dividedTrace, squareTrace, TrivSqZeroExt.snd_pow, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem cube_trace_coordinates (a : DualNumber F) :
    dividedTrace (a^3) = cubeTrace a.fst a.snd := by
  simp [dividedTrace, cubeTrace, TrivSqZeroExt.snd_pow, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem pair_trace_coordinates (a b : DualNumber F) :
    dividedTrace (a*b) = pairTrace a.fst a.snd b.fst b.snd := by
  simp [dividedTrace, pairTrace, DualNumber.snd_mul]
  ring

/-- One centered element with a nonzero residue calibrates the trace pairing.
Recover both genuine dual-number coordinates of every argument. -/
theorem recover_dual_coordinates (a b : DualNumber F)
    (hb : dividedTrace b = 0) (hres : b.fst ≠ 0) (h2 : (2:F) ≠ 0) :
    let residue := dividedTrace (b^3)/(2*dividedTrace (b^2))
    let first := dividedTrace a - dividedTrace (a*b)/residue
    residue = b.fst ∧ first = a.fst ∧ dividedTrace a - first = a.snd := by
  dsimp only
  rw [square_trace_coordinates, cube_trace_coordinates, pair_trace_coordinates]
  have hs := centered_cubic_recovers_residue b.fst b.snd hb h2 hres
  rw [hs]
  have ha := fixed_pairing_recovers_residue a.fst a.snd b.fst b.snd hb hres
  change b.fst = b.fst ∧
    a.fst + a.snd - pairTrace a.fst a.snd b.fst b.snd / b.fst = a.fst ∧
    a.fst + a.snd - (a.fst + a.snd -
      pairTrace a.fst a.snd b.fst b.snd / b.fst) = a.snd
  rw [ha]
  exact ⟨rfl, rfl, by ring⟩

/-- The determinant of the trace pairing of two genuine dual numbers
is the negative square of their coordinate determinant. -/
theorem dual_trace_pair_determinant (a b : DualNumber F) :
    dividedTrace (a^2) * dividedTrace (b^2) - dividedTrace (a*b)^2 =
      -(a.fst*b.snd-b.fst*a.snd)^2 := by
  rw [square_trace_coordinates, square_trace_coordinates, pair_trace_coordinates]
  exact paired_trace_determinant _ _ _ _

/-- Divided traces of the centered argument recover a residue even when it vanishes. -/
theorem recover_dual_residue [DecidableEq F] (a : DualNumber F) (h2 : (2:F) ≠ 0) :
    let t := dividedTrace a
    let b : DualNumber F := a - TrivSqZeroExt.inl t
    t + (if dividedTrace (b^2)=0 then 0 else
      dividedTrace (b^3)/(2*dividedTrace (b^2))) = a.fst := by
  dsimp only
  rw [square_trace_coordinates, cube_trace_coordinates]
  change a.fst + a.snd +
    (if squareTrace (a.fst-(a.fst+a.snd)) a.snd = 0 then 0 else
      cubeTrace (a.fst-(a.fst+a.snd)) a.snd /
        (2*squareTrace (a.fst-(a.fst+a.snd)) a.snd)) = a.fst
  exact arbitrary_residue_from_centered a.fst a.snd h2

end D5.S3.Arith.CyclotomicFields.ReflectionTraceCalibration
