import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount

open _root_.D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Params := Σ n : ℕ, Σ _ : ℕ, Finset (Fin n)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params
    (fun p => Equiv.Perm (Fin p.2.1)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p π => outcomeCount p.2.2 π) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)),
    Fintype.card (AvoidingOutcomes I π) = R.readout () ⟨n, m, I⟩ π

private def twoCarLuckySet : Finset (Fin 2) := {0}

private def descendingPair : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hzero : Fintype.card (AvoidingOutcomes twoCarLuckySet descendingPair) = 0 :=
    h twoCarLuckySet descendingPair
  have hone : outcomeCount twoCarLuckySet descendingPair = 1 := by decide +kernel
  rw [result, hone] at hzero
  cases hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨2, 2, twoCarLuckySet⟩, Equiv.refl _, descendingPair, ?_⟩
  change outcomeCount twoCarLuckySet (Equiv.refl _) ≠ outcomeCount twoCarLuckySet descendingPair
  decide +kernel

def countFamily : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := dependence

def countAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := .str ``result "__information_unit"
  realizationName := ``countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p π => outcomeCount p.2.2 π) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount
