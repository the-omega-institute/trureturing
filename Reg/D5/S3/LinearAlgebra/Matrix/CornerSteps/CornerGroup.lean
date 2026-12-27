import D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
import D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the congruence criterion for the group of the corner steps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup

open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.EvenColumnReduction
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
open _root_.D5.S3.LinearAlgebra.Matrix.CornerSteps.CongruenceLevel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open _root_.Matrix hiding transvection
open _root_.Matrix.SpecialLinearGroup (transvection)
open scoped MatrixGroups

namespace RowSums

private abbrev sig : Signature :=
  signature (ℕ)
    (fun n => SL(n, ℤ))
    (fun n => Fin n → ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ x =>
    x.1 *ᵥ 1) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ p _ =>
    (1 : Fin p → ℤ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law ρ := ∀ {n : ℕ} (g : SL(n, ℤ)) (_ : g ∈ congruenceSubgroup (2 : ℤ))
      (_ : ∀ i, 2 * ((n : ℤ) - 1) ∣ ρ.readout () n g i - 1), g ∈ cornerGroup n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (congruenceSubgroup_le_cornerGroup_iff 3 2).1
    fun g hg => h g hg fun _ => (sub_self (1 : ℤ)).symm ▸ dvd_zero _
  revert h1
  decide

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨2, 1, cornerStep 0, ?_⟩
  change (1 : SL(2, ℤ)).1 *ᵥ 1 ≠ (cornerStep (0 : Fin 2)).1 *ᵥ 1
  decide

def source : Registration arena (type_of% @mem_cornerGroup_of_congr) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_cornerGroup_of_congr, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_cornerGroup_of_congr) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup.mem_cornerGroup_of_congr.__information_unit
  realizationName :=
    `Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup.RowSums.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x =>
    x.1 *ᵥ 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowSums

end Reg.D5.S3.LinearAlgebra.Matrix.CornerSteps.CornerGroup
