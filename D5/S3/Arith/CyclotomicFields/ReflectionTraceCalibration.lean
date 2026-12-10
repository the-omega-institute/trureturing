/- GID: D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionTraceCalibration
   mirror-E: none(waiver:break-one-reflection-trace-calibration)
   anchors: []
   utility: none
   digest: Recover reflection residue by the square and cube of a centered divided trace, and then by one fixed linear trace pairing. -/
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.ReflectionTraceCalibration

variable {F : Type*} [Field F]

def squareTrace (r d : F) : F := r^2+2*r*d
def cubeTrace (r d : F) : F := r^3+3*r^2*d
def pairTrace (r d s e : F) : F := r*s+r*e+s*d

theorem centered_second_third (r d : F) (h : r+d=0) :
    squareTrace r d = -r^2 ∧ cubeTrace r d = -2*r^3 := by
  have hd : d = -r := by linear_combination h
  subst d
  unfold squareTrace cubeTrace
  constructor <;> ring

theorem centered_square_zero_iff (r d : F) (h : r+d=0) :
    squareTrace r d=0 ↔ r=0 := by
  rw [(centered_second_third r d h).1,neg_eq_zero,sq_eq_zero_iff]

theorem centered_cubic_recovers_residue (r d : F)
    (h : r+d=0) (h2 : (2:F)≠0) (hr : r≠0) :
    cubeTrace r d/(2*squareTrace r d)=r := by
  obtain ⟨hs,hc⟩ := centered_second_third r d h
  rw [hs,hc]
  field_simp [h2,hr]
  <;> ring

theorem arbitrary_residue_from_centered [DecidableEq F] (r d : F) (h2 : (2:F)≠0) :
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

theorem fixed_pairing_recovers_residue (r d s e : F)
    (h : s+e=0) (hs : s≠0) :
    (r+d) - pairTrace r d s e/s = r := by
  have he : e = -s := by linear_combination h
  subst e
  unfold pairTrace
  field_simp
  try ring

theorem paired_trace_determinant (r d s e : F) :
    squareTrace r d * squareTrace s e - pairTrace r d s e ^2 =
      - (r*e-s*d)^2 := by
  unfold squareTrace pairTrace
  try ring

theorem divide_by_residue_normalizes (r d : F) (hr : r≠0) :
    1-(r+d)/r = -d/r := by
  field_simp
  try ring

#print axioms arbitrary_residue_from_centered
#print axioms fixed_pairing_recovers_residue
#print axioms paired_trace_determinant
#print axioms divide_by_residue_normalizes
end D5.S3.Arith.CyclotomicFields.ReflectionTraceCalibration
