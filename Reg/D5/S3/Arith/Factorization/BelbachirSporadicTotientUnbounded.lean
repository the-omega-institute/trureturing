import D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded

open _root_.D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ W => W.card) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (α : ℤ) (_hα : 0 < α) (K : ℕ),
    ∃ c : ℤ, 0 < c ∧ α ∣ c ∧ (Int.gcd c α : ℤ) = α ∧
      ∃ W : Finset ℕ, K ≤ R.readout () () W ∧ ∀ n ∈ W, n ∈ F c α

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc, hd, hg, W, hW, hw⟩ := h 1 (by decide) 1
  change 1 ≤ 0 at hW
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), ∅, {1}, ?_⟩
  change (∅ : Finset ℕ).card ≠ ({1} : Finset ℕ).card
  decide

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``result "__information_unit"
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
  readout := some (realize signature (fun _ _ W => W.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Factorization.BelbachirSporadicTotientUnbounded
