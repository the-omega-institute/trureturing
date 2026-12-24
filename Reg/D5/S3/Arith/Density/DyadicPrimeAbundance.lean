import D5.S3.Arith.Density.DyadicPrimeAbundance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Density.DyadicPrimeAbundance

open _root_.D5.S3.Arith.Density.DyadicPrimeAbundance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ j => (dyadicPrimes j).card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ 1 ≤ j ∧ 3 * j ≤ R.readout () () j

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨j, hj, hpos, hcard⟩ := h 1
  change 3 * j ≤ 0 at hcard
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 2, ?_⟩
  change (dyadicPrimes 0).card ≠ (dyadicPrimes 2).card
  decide

def family : Registration arena (type_of% @exists_large_dyadicPrimes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_large_dyadicPrimes, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_large_dyadicPrimes) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``exists_large_dyadicPrimes "__information_unit"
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
  readout := some (realize signature (fun _ _ j => (dyadicPrimes j).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Density.DyadicPrimeAbundance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Density.DyadicPrimeAbundance
