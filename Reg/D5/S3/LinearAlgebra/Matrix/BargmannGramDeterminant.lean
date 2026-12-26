import D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of one of the three integer quadruples in the scaling laws. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant

open _root_.D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (IntRatio)
open Omega.Geometry.BargmannGram

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => Quad4) (fun _ => Quad4)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The unscaled first quadruple is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .zero) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .zero, .one, fun h =>
    absurd (show (0 : Int) = 1 from congrArg Quad4.w h) (by decide)⟩

private theorem one_ne : ¬ (1 : Int) = 0 := by decide

namespace BargmannTripleScale

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b c : Quad4) (k l m : Omega.Int)
      (_ : Omega.Not (Omega.Eq k Omega.Int.zero)) (_ : Omega.Not (Omega.Eq l Omega.Int.zero))
      (_ : Omega.Not (Omega.Eq m Omega.Int.zero)),
      IntRatio.Equivalent
        (bargmann3 (Quad4.scale k a) (Quad4.scale l b) (Quad4.scale m c))
        (bargmann3 (R.readout () () a) b c)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  h .one .one .one 1 1 1 one_ne one_ne one_ne

def source : Registration arena (type_of% @bargmann_triple_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bargmann_triple_scale, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bargmann_triple_scale) (Realization sig) Unit Unit where
  unitName := .str ``bargmann_triple_scale "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BargmannTripleScale

namespace GramTripleScale

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b c : Quad4) (k l m : Omega.Int)
      (_ : Omega.Not (Omega.Eq k Omega.Int.zero)) (_ : Omega.Not (Omega.Eq l Omega.Int.zero))
      (_ : Omega.Not (Omega.Eq m Omega.Int.zero)),
      IntRatio.Equivalent
        (detGram3 (Quad4.scale k a) (Quad4.scale l b) (Quad4.scale m c))
        (detGram3 (R.readout () () a) b c)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  h .one .one .one 1 1 1 one_ne one_ne one_ne

def source : Registration arena (type_of% @gram_triple_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_triple_scale, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_triple_scale) (Realization sig) Unit Unit where
  unitName := .str ``gram_triple_scale "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GramTripleScale

end

end Reg.D5.S3.LinearAlgebra.Matrix.BargmannGramDeterminant
