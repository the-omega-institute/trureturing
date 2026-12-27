import D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch

open _root_.D5.S3.Quantum.Algebra.AffineWalsh.AxisTermLocality
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev scoreSignature := signature Unit (fun _ => Circuit) (fun _ => Nat)

private def actual : Realization scoreSignature :=
  realize scoreSignature (fun _ _ c => score c) (fun e => nomatch e)

private def constantScore (n : Nat) : Realization scoreSignature :=
  realize scoreSignature (fun _ _ _ => n) (fun e => nomatch e)

private theorem score_depends : ObservationalDependence scoreSignature actual := by
  intro _
  obtain ⟨c, hc⟩ := exists_score_eq_eight
  let zero : Circuit := (.constant (constant (0, 0, 0)), .constant (constant (0, 0, 0)))
  refine ⟨(), c, zero, ?_⟩
  change score c ≠ score zero
  rw [hc]
  decide +kernel

namespace Upper

private abbrev arena : Arena where
  signature := scoreSignature
  Law O := ∀ c : Circuit, O.readout () () c ≤ 8

private theorem replacement_fails : ¬ arena.Law (constantScore 9) := by
  intro h
  exact (by decide : ¬ 9 ≤ (8 : Nat)) (h witness)

def family : Registration arena (type_of% score_le_eight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨score_le_eight, constantScore 9, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual (constantScore 9) replacement_fails
  dependence := score_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    score_le_eight (Realization scoreSignature) Unit Unit where
  unitName := .str ``score_le_eight "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ c => score c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper

namespace Lower

private abbrev arena : Arena where
  signature := scoreSignature
  Law O := ∃ c : Circuit, O.readout () () c = 8

private theorem replacement_fails : ¬ arena.Law (constantScore 0) := by
  rintro ⟨_, h⟩
  exact (by decide : (0 : Nat) ≠ 8) h

def family : Registration arena (type_of% exists_score_eq_eight) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_score_eq_eight, constantScore 0, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual (constantScore 0) replacement_fails
  dependence := score_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exists_score_eq_eight (Realization scoreSignature) Unit Unit where
  unitName := .str ``exists_score_eq_eight "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature (fun _ _ c => score c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower
end

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.BiTagAxisMatch
