import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source observations for multiplication, inversion, and the identity coordinates. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.IntegralU5

/-- A matrix with a single nonzero entry in the last superdiagonal position. -/
private def lastEntry (a : ℤ) : U5 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, a⟩

private theorem lastEntry_ne_one : lastEntry 1 ≠ 1 := by
  intro h
  have he := congrArg U5.a45 h
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

abbrev productObs : Signature := signature Unit (fun _ => U5) (fun _ => U5 → U5)

def productActual : Realization productObs :=
  realize productObs (fun _ _ x y => x * y) (fun e => nomatch e)

def productOne : Realization productObs :=
  realize productObs (fun _ _ _ _ => 1) (fun e => nomatch e)

theorem productDepends : ObservationalDependence productObs productActual := by
  intro r
  refine ⟨(), lastEntry 1, 1, fun h => lastEntry_ne_one ?_⟩
  exact (mul_one _).symm.trans ((congrFun h 1).trans (mul_one _))

private abbrev inverseObs : Signature := signature Unit (fun _ => U5) (fun _ => U5)

private def inverseActual : Realization inverseObs :=
  realize inverseObs (fun _ _ x => x⁻¹) (fun e => nomatch e)

private def inverseOne : Realization inverseObs :=
  realize inverseObs (fun _ _ _ => 1) (fun e => nomatch e)

private theorem inverseDepends : ObservationalDependence inverseObs inverseActual := by
  intro r
  exact ⟨(), lastEntry 1, 1, fun h => lastEntry_ne_one (inv_injective h)⟩

private abbrev entryObs : Signature := signature Unit (fun _ => ℤ) (fun _ => U5)

private def entryActual : Realization entryObs :=
  realize entryObs (fun _ _ a => lastEntry a) (fun e => nomatch e)

private def entryOne : Realization entryObs :=
  realize entryObs (fun _ _ _ => lastEntry 1) (fun e => nomatch e)

private theorem entryDepends : ObservationalDependence entryObs entryActual := by
  intro r
  exact ⟨(), 1, 0, lastEntry_ne_one⟩

namespace mul_def

private abbrev arena : Arena where
  signature := productObs
  Law R := ∀ x y : U5, R.readout () () x y = U5.product x y

private theorem rejected : ¬ arena.Law productOne := by
  intro h
  have he : (1 : U5) = lastEntry 1 * 1 := h (lastEntry 1) 1
  exact lastEntry_ne_one ((mul_one _).symm.trans he.symm)

def source : Registration arena (type_of% @IntegralU5.U5.mul_def) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.U5.mul_def, productOne, rejected⟩
  sensitivity := sensitivity arena.Law productActual productOne rejected
  dependence := productDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.U5.mul_def) (Realization productObs) Unit Unit where
  unitName := `IntegralU5.U5.mul_def.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates.mul_def.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productObs productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mul_def

namespace inv_def

private abbrev arena : Arena where
  signature := inverseObs
  Law R := ∀ x : U5, R.readout () () x = U5.inverse x

private theorem rejected : ¬ arena.Law inverseOne := by
  intro h
  have he : (1 : U5) = (lastEntry 1)⁻¹ := h (lastEntry 1)
  have hone : (1 : U5)⁻¹ = 1 := rfl
  exact lastEntry_ne_one (inv_injective (he.symm.trans hone.symm))

def source : Registration arena (type_of% @IntegralU5.U5.inv_def) where
  actual := inverseActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.U5.inv_def, inverseOne, rejected⟩
  sensitivity := sensitivity arena.Law inverseActual inverseOne rejected
  dependence := inverseDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.U5.inv_def) (Realization inverseObs) Unit Unit where
  unitName := `IntegralU5.U5.inv_def.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates.inv_def.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize inverseObs inverseActual.readout inverseActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end inv_def

namespace one_def

private abbrev arena : Arena where
  signature := entryObs
  Law R := (1 : U5) = R.readout () () 0

private theorem rejected : ¬ arena.Law entryOne := fun h => lastEntry_ne_one h.symm

def source : Registration arena (type_of% @IntegralU5.U5.one_def) where
  actual := entryActual
  bridge := Iff.rfl
  variation := ⟨@IntegralU5.U5.one_def, entryOne, rejected⟩
  sensitivity := sensitivity arena.Law entryActual entryOne rejected
  dependence := entryDepends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IntegralU5.U5.one_def) (Realization entryObs) Unit Unit where
  unitName := `IntegralU5.U5.one_def.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates.one_def.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize entryObs entryActual.readout entryActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end one_def

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.Coordinates
