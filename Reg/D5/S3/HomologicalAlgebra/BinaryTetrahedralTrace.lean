import D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of lifted seam parity and the signed background count. -/

set_option autoImplicit false

namespace Reg.D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Phase

private abbrev sig := signature Unit (fun _ => Holonomies G) (fun _ => ZMod 2)

private def actual : Realization sig :=
  realize sig (fun _ _ a => a.parity) (fun e => nomatch e)

private def zeroReadout : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ (a : Holonomies G), a.Satisfies →
    (r.readout () () a = 1 ↔ NoncentralQuaternion a.g₀) ∧
    (NoncentralQuaternion a.g₀ → generatedBySeamsAndTime a = ⊤)

private def negative : Holonomies G :=
  reconstruct (⟨.a 3, 1⟩, ⟨1, Multiplicative.ofAdd 1⟩, ⟨.a 2, Multiplicative.ofAdd 1⟩)

private theorem negative_satisfies : negative.Satisfies := by
  unfold Holonomies.Satisfies
  decide +kernel

private theorem negative_seam : NoncentralQuaternion negative.g₀ := by
  decide +kernel

private theorem rejected : ¬ arena.Law zeroReadout := by
  intro h
  have he : (0 : ZMod 2) = 1 := (h negative negative_satisfies).1.mpr negative_seam
  exact zero_ne_one he

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), reconstruct (1, 1, 1), negative, ?_⟩
  change (reconstruct (1, 1, 1) : Holonomies G).parity ≠ negative.parity
  decide +kernel

def family : Registration arena (type_of% @phase_and_generation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨phase_and_generation, zeroReadout, rejected⟩
  sensitivity := sensitivity arena.Law actual zeroReadout rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_and_generation) (Realization sig) Type Unit where
  unitName :=
    `D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace.phase_and_generation.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a => a.parity) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some (Holonomies G)
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Phase

namespace Count

attribute [local irreducible] phaseCount

private abbrev sig := signature Unit (fun _ => Bool) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ negative => phaseCount negative) (fun e => nomatch e)

private def zeroReadout : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ negative : Bool,
    Nat.card {a : Holonomies G // a.Satisfies ∧ decide (a.parity = 1) = negative} =
      phaseCount negative ∧
    r.readout () () negative = (if negative then 192 else 456) ∧
    normalizedTraces = (27, 11)

private theorem rejected : ¬ arena.Law zeroReadout := by
  intro h
  have he : (0 : ℕ) = 456 := (h false).2.1
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), false, true, ?_⟩
  simp only [actual, realize]
  intro h
  have hpos : phaseCount false = 456 := (phase_counts_and_traces false).2.1
  have hneg : phaseCount true = 192 := (phase_counts_and_traces true).2.1
  exact (by decide : (456 : ℕ) ≠ 192) (hpos.symm.trans (h.trans hneg))

def family : Registration arena (type_of% @phase_counts_and_traces) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨phase_counts_and_traces, zeroReadout, rejected⟩
  sensitivity := sensitivity arena.Law actual zeroReadout rejected
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_counts_and_traces) (Realization sig) Type Unit where
  unitName :=
    `D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace.phase_counts_and_traces.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ negative => phaseCount negative) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some Bool
  sourceSelection := some {
    owner := `D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

end Reg.D5.S3.HomologicalAlgebra.BinaryTetrahedralTrace
