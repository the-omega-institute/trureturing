import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Analysis.IntervalDivision.EqualHeight

/-! The interval function in the equal-division conclusion. -/

namespace Reg.D5.S3.Analysis.IntervalDivision.EqualHeight

open LeanInformationAudit
open _root_.D5.S3.Analysis.IntervalDivision.EqualHeight
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout

abbrev intervalSignature : Signature :=
  signature Unit (fun _ => ℝ → ℝ → ℝ) (fun _ => ℝ → ℝ → ℝ)

def actual : Realization intervalSignature :=
  realize intervalSignature (fun _ _ f => f) (fun e => nomatch e)

private noncomputable def obstructed (a b : ℝ) : ℝ :=
  if a = 0 then if b = 0 then 0 else 1 else 0

noncomputable def rejected : Realization intervalSignature :=
  realize intervalSignature (fun _ _ _ => obstructed) (fun e => nomatch e)

abbrev arena : Arena where
  signature := intervalSignature
  Law R := ∀ {N : ℝ} {f : ℝ → ℝ → ℝ} {p : ℕ},
    0 < p → 0 ≤ N → ContinuousOnSquare N f →
    (∀ s t : Segment N, f s t = -f t s) → IntervalMono N f →
    ∃ x, IsDivision N p (R.readout () () f) x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨x, first, last, _, equal⟩ := law (N := 1) (f := fun _ _ => 0) (p := 2)
    (by decide) zero_le_one (by simp [ContinuousOnSquare, continuousOn_const])
    (by simp) (by simp [IntervalMono])
  have e := equal 1 (by decide)
  change obstructed (x 1) (x (1 + 1)) = obstructed (x 0) (x 1) at e
  change (x (1 + 1) : ℝ) = 1 at last
  rw [first, last] at e
  by_cases midpoint : (x 1 : ℝ) = 0 <;> simp [obstructed, midpoint] at e

def family : Registration arena (type_of% (@exists_division_of_intervalFunction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_division_of_intervalFunction, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), fun _ _ => 0, fun _ _ => 1, ?_⟩
    intro h
    exact zero_ne_one (congrFun (congrFun h (0 : ℝ)) (0 : ℝ))

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_division_of_intervalFunction) (Realization intervalSignature) Unit Unit where
  unitName := `D5.S3.Analysis.IntervalDivision.EqualHeight.exists_division_of_intervalFunction.__information_unit
  realizationName := `Reg.D5.S3.Analysis.IntervalDivision.EqualHeight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature (fun _ _ f => f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalDivision.EqualHeight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analysis.IntervalDivision.EqualHeight
