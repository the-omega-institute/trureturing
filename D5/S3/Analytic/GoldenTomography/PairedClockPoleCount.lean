/- GID: D5/S3/Analytic/GoldenTomography/PairedClockPoleCount
   generality: I
   mirror-B: D5/B/S3/Analytic/GoldenTomography/PairedClockPoleCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/GoldenTomography/PairedClockPoleCount.claim; result=D5/S3/Analytic/GoldenTomography/PairedClockPoleCount.paired_clock_pole_count_obstruction; claim=D5/S3/Analytic/GoldenTomography/PairedClockPoleCount.claim
   digest: Opposite exterior clock differences and a fixed first residue moment can conceal distinct positive active pole counts. -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paired exterior clocks and signed pole counts

For the scalar Schur response with zero visible offset, each list entry is
its pole and positive residue. The diagonal bound and total residue in the
claim give a strict full-matrix norm bound of three quarters. Issue #36022
asks whether the paired differences at all exterior clocks together with
an independently measured first moment identify the number of active poles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.PairedClockPoleCount

def response (rows : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (rows.map fun row => row.2 / (x - row.1)).sum

def moment (rows : List (ℝ × ℝ)) (k : ℕ) : ℝ :=
  (rows.map fun row => row.2 * row.1 ^ k).sum

def admissible (rows : List (ℝ × ℝ)) : Prop :=
  (rows.map Prod.fst).Nodup ∧
    (∀ row ∈ rows, |row.1| ≤ 1/2 ∧ 0 < row.2) ∧
    moment rows 0 = 1/16 ∧ moment rows 1 = 0

private def two : List (ℝ × ℝ) := [(1/4, 1/24), (-1/2, 1/48)]

private def four : List (ℝ × ℝ) :=
  [(1/4, 1/48), (-1/4, 1/48), (1/2, 1/96), (-1/2, 1/96)]

private theorem two_admissible : admissible two := by
  simp [admissible, two, moment, List.nodup_cons] <;> norm_num

private theorem four_admissible : admissible four := by
  simp [admissible, four, moment, List.nodup_cons] <;> norm_num

private theorem paired (x : ℝ) (hx : 1 ≤ x) :
    response two x - response two (-x) =
      response four x - response four (-x) := by
  have h1 : x - 1/4 ≠ 0 := by linarith
  have h2 : x - (-1/4) ≠ 0 := by linarith
  have h3 : x - 1/2 ≠ 0 := by linarith
  have h4 : x - (-1/2) ≠ 0 := by linarith
  have h5 : -x - 1/4 ≠ 0 := by linarith
  have h6 : -x - (-1/4) ≠ 0 := by linarith
  have h7 : -x - 1/2 ≠ 0 := by linarith
  have h8 : -x - (-1/2) ≠ 0 := by linarith
  simp only [response, two, four, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Prod.snd, Prod.fst, add_zero]
  field_simp [h1, h2, h3, h4, h5, h6, h7, h8] <;> ring

private theorem complementary_gap :
    (response two 1 + response two (-1)) -
      (response four 1 + response four (-1)) = -1/180 := by
  norm_num [response, two, four]

/-- The proposed implication of paired readings would give equal active pole
counts for admissible models with the same known total residue and first
moment. -/
def claim : Prop :=
  ∀ (rows other : List (ℝ × ℝ)), admissible rows → admissible other →
    (∀ x : ℝ, 1 ≤ x → response rows x - response rows (-x) =
      response other x - response other (-x)) →
    rows.length = other.length

/-- Two versus four distinct positive active poles have the same paired
readings at every real exterior clock and the same first residue moment.
Their complementary readings at one differ by minus one over 180. -/
theorem paired_clock_pole_count_obstruction : ¬ claim := by
  intro identify
  have hCount := identify two four two_admissible four_admissible paired
  norm_num [two, four] at hCount

end D5.S3.Analytic.GoldenTomography.PairedClockPoleCount
