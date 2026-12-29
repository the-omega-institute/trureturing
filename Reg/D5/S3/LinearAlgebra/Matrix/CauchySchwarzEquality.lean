import D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the two vectors in the equality case. The rejected realization replaces them by
the empty vectors in the condition on the right. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality

open _root_.D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio rationalRing)
open Omega.LagrangeSchur

noncomputable section

private abbrev Pairs := Sequence (CoordinatePair FiniteRatio)

private abbrev sig : Signature := signature Unit (fun _ => Pairs) (fun _ => Pairs)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The vectors in the right-hand condition are replaced by the empty ones. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => .nil) (fun e => nomatch e)

/-- The vectors `u = (1, 0)` and `v = (0, 1)`. -/
private def basis : Pairs := .cons (.of .one .zero) (.cons (.of .zero .one) .nil)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), .nil, basis, fun h => Sequence.noConfusion rfl (heq_of_eq h)⟩

namespace EqualityIffMinorsVanish

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ xs : Pairs,
      Omega.Iff
        ((FiniteRatio.square (sumUV rationalRing xs)).Equivalent
          ((sumU2 rationalRing xs).mul (sumV2 rationalRing xs)))
        ((R.readout () () xs).AllPairs
          (fun p q => (p.u.mul q.v).Equivalent (q.u.mul p.v)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from (h basis).2 True.intro) (by decide)

def source : Registration arena (type_of% @equality_iff_minors_vanish) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equality_iff_minors_vanish, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equality_iff_minors_vanish) (Realization sig) Unit Unit where
  unitName := .str ``equality_iff_minors_vanish "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualityIffMinorsVanish

namespace EqualityIffDependent

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ xs : Pairs,
      Omega.Iff
        ((FiniteRatio.square (sumUV rationalRing xs)).Equivalent
          ((sumU2 rationalRing xs).mul (sumV2 rationalRing xs)))
        (Omega.Exists fun s : FiniteRatio => Omega.Exists fun t : FiniteRatio =>
          Omega.And
            (Omega.Not (Omega.And (s.Equivalent FiniteRatio.zero)
              (t.Equivalent FiniteRatio.zero)))
            ((R.readout () () xs).All (fun p => (s.mul p.u).Equivalent (t.mul p.v))))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from (h basis).2
    ⟨.one, .zero, fun e => absurd (show (1 : Int) = 0 from e.1) (by decide), True.intro⟩)
    (by decide)

def source : Registration arena (type_of% @equality_iff_dependent) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@equality_iff_dependent, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equality_iff_dependent) (Realization sig) Unit Unit where
  unitName := .str ``equality_iff_dependent "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EqualityIffDependent

end

end Reg.D5.S3.LinearAlgebra.Matrix.CauchySchwarzEquality
