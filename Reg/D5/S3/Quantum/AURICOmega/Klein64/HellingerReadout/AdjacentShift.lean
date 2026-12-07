import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum (Density)
open _root_.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => Bool) (fun _ => Matrix (Fin 3) (Fin 3) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ shifted => neighboringPairDensity shifted) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ shifted : Bool, Density (r.readout () () shifted)

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have bad : Matrix.trace (0 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := (h false).2
  simp at bad

def family : Registration arena (type_of% (@neighboring_pair_density)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨neighboring_pair_density, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨(), false, true, neighboring_pair_changes⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@neighboring_pair_density) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift.neighboring_pair_density.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ shifted => neighboringPairDensity shifted) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift
