import D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open scoped Quaternion

namespace Reg.D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (action)
open _root_.D5.S3.Quantum.AURICOmega.HurwitzPrimeRegisterSplice (address)
open _root_.D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open _root_.D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
open _root_.Reg.Support

noncomputable section
set_option autoImplicit false

private def witness : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

private theorem witness_plane : witness.imJ = -witness.re ∧ witness.imK = -witness.re := by
  norm_num [witness]

private theorem witness_splice : action 41 (action 38 witness) = action 9 witness :=
  (signed_splice_iff witness).2.2.2.mpr witness_plane

private theorem witness_unit : Quaternion.normSq witness = 1 := by
  norm_num [witness, Quaternion.normSq_def']

private theorem witness_direct_ne_zero : action 9 witness ≠ 0 := by
  intro h
  have hu := (signed_splice_guards witness witness_splice witness_unit).2.1
  rw [h] at hu
  norm_num at hu

namespace Plane

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℍ[ℚ]) (fun _ => ℍ[ℚ])

private def actual : Realization signature :=
  realize signature (fun _ _ q => action 41 (action 38 q)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ q : ℍ[ℚ],
    address 38 = 195 ∧ address 41 = 231 ∧ address 9 = 462 ∧
      (r.readout () () q = action 9 q ↔ q.imJ = -q.re ∧ q.imK = -q.re)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law witness).2.2.2.mpr witness_plane
  exact witness_direct_ne_zero h.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, witness, ?_⟩
  change action 41 (action 38 (0 : ℍ[ℚ])) ≠ action 41 (action 38 witness)
  rw [witness_splice]
  simpa [action, twoSided, ne_comm] using witness_direct_ne_zero

def evidence : Registration arena (type_of% (@signed_splice_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signed_splice_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_splice_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice.signed_splice_iff.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice.Plane.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Plane

namespace Guards

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℍ[ℚ]) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => (star q * action 38 q).re) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (q : ℍ[ℚ]) (_ : action 41 (action 38 q) = action 9 q)
    (_ : Quaternion.normSq q = 1),
    Quaternion.normSq (action 38 q) = 1 ∧ Quaternion.normSq (action 9 q) = 1 ∧
    r.readout () () q = 1/2 ∧ (star (action 38 q) * action 9 q).re = 1/2 ∧
    (star q * action 9 q).re = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law witness witness_splice witness_unit).2.2.1
  norm_num [erased, realize] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, witness, ?_⟩
  change (star (0 : ℍ[ℚ]) * action 38 0).re ≠ (star witness * action 38 witness).re
  rw [(signed_splice_guards witness witness_splice witness_unit).2.2.1]
  norm_num

def evidence : Registration arena (type_of% (@signed_splice_guards)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signed_splice_guards, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_splice_guards) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice.signed_splice_guards.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice.Guards.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Guards

end Reg.D5.S3.Quantum.AURICOmega.NativeOrthogonalSplice
