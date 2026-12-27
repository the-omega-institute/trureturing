import D5.S3.Arith.ContinuedFractions.CoefficientMatrices
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of the coefficient list in the statement on matrix products. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.ContinuedFractions.CoefficientMatrices

open _root_.D5.S3.Arith.ContinuedFractions.CoefficientMatrices
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega.Arithmetic.ContinuedFraction (alternatingSign continuants matrixProduct)

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => List Int) (fun _ => List Int)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- Every list is read as the empty one. -/
private def constant : Realization sig :=
  realize sig (fun _ _ _ => []) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), [], [1], fun h : ([] : List Int) = [1] => absurd h (by decide)⟩

namespace ListProduct

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ coeffs : List Int,
      continuants coeffs = matrixProduct (R.readout () () coeffs) ∧
        (continuants coeffs).det = alternatingSign coeffs.length

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  have e : (continuants [1]).b = (matrixProduct []).b := congrArg (·.b) (h [1]).1
  exact absurd (e : (1 : Int) = 0) (by decide)

def source : Registration arena (type_of% @list_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@list_product, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@list_product) (Realization sig) Unit Unit where
  unitName := .str ``list_product "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.CoefficientMatrices
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ListProduct

end

end Reg.D5.S3.Arith.ContinuedFractions.CoefficientMatrices
