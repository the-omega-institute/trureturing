import D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating

open _root_.D5.S3.Quantum.Algebra.AffineWalsh (axisUnitPerm axisAffineUnits_eq_even)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev AxisPerm := Equiv.Perm (Fin 4)
private abbrev Generator := (Fin 3 × Fin 4) → AxisPerm

private abbrev rangeSignature : Signature :=
  signature Unit (fun _ => Generator) (fun _ => Set AxisPerm)

private def actual : Realization rangeSignature :=
  realize rangeSignature (fun _ _ enumerate => Set.range enumerate) (fun e => nomatch e)

private def identityGenerator : Generator := fun _ => 1

private def rejected : Realization rangeSignature :=
  realize rangeSignature (fun _ _ _ => Set.range identityGenerator) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := rangeSignature
  Law R := R.readout () () (fun p : Fin 3 × Fin 4 => axisUnitPerm p.1 p.2) =
    (alternatingGroup (Fin 4) : Set AxisPerm)

private theorem range_differs :
    Set.range (fun p : Fin 3 × Fin 4 => axisUnitPerm p.1 p.2) ≠ Set.range identityGenerator := by
  intro equalRanges
  have present : axisUnitPerm 0 1 ∈ Set.range (fun p : Fin 3 × Fin 4 => axisUnitPerm p.1 p.2) :=
    ⟨(0, 1), rfl⟩
  rw [equalRanges] at present
  obtain ⟨p, equality⟩ := present
  have atZero : (identityGenerator p) 0 = axisUnitPerm 0 1 0 :=
    congrArg (fun perm : AxisPerm => perm 0) equality
  exact (by decide : (0 : Fin 4) ≠ 1) atZero

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  exact range_differs (axisAffineUnits_eq_even.trans law.symm)

private theorem actual_dependence : ObservationalDependence rangeSignature actual := by
  intro role
  cases role
  exact ⟨(), (fun p => axisUnitPerm p.1 p.2), identityGenerator, range_differs⟩

def family : Registration arena (type_of% axisAffineUnits_eq_even) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨axisAffineUnits_eq_even, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    axisAffineUnits_eq_even (Realization rangeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.axisAffineUnits_eq_even.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rangeSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AxisAlternating
