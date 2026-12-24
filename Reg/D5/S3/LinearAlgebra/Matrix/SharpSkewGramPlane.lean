import D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Registration of the two-column Gram feasibility readout. -/

set_option autoImplicit false

namespace Reg.D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane

open _root_.D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ × ℝ × ℝ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Feasible x.1 x.2.1 x.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let feasible := R.readout () ()
    ∀ (s₁ s₂ k : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → (feasible (s₁, s₂, k) ↔ |k| ≤ s₁+s₂)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law 0 0 0 (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0, 0, 0), (0, 0, 1), ?_⟩
  change Feasible 0 0 0 ≠ Feasible 0 0 1
  have h₀ : Feasible 0 0 0 := (feasible_iff 0 0 0 (by norm_num) (by norm_num)).mpr (by norm_num)
  intro he
  have h₁ := (feasible_iff 0 0 1 (by norm_num) (by norm_num)).mp (Eq.mp he h₀)
  norm_num at h₁

def source : Registration arena (type_of% @feasible_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane.feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Feasible x.1 x.2.1 x.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.SharpSkewGramPlane
