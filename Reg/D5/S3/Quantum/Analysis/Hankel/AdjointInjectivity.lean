import D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration for input separation by the shifted Hankel operators. -/

namespace Reg.D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity

open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => H) (fun _ => H)

private def actual : Realization signature :=
  realize signature (fun _ r u => shiftedOperator r u) (fun noAnchor => nomatch noAnchor)

private def blank : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun noAnchor => nomatch noAnchor)

abbrev shiftedInjectivityArena : Arena where
  signature := signature
  Law value := ∀ r : ℝ, 0 ≤ r → Function.Injective (value.readout () r)

private theorem profile_ne_zero : expVector (rate_pos 0) ≠ 0 := by
  intro h
  have hn := expVector_norm_sq (rate_pos 0)
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
  have ht : 0 < (1 : ℝ) / (2 * rate 0) := one_div_pos.mpr (mul_pos (by norm_num) (rate_pos 0))
  exact ht.ne' hn.symm

private theorem blank_rejected : ¬ shiftedInjectivityArena.Law blank := by
  intro h
  exact profile_ne_zero (h 0 le_rfl (a₁ := expVector (rate_pos 0)) (a₂ := 0) rfl)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨0,expVector (rate_pos 0),0,?_⟩
  intro equal
  exact profile_ne_zero (shiftedOperator_injective 0 le_rfl equal)

def shiftedInjectivityFamily :
    Registration shiftedInjectivityArena (type_of% @shiftedOperator_injective) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@shiftedOperator_injective, blank, blank_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    shiftedInjectivityArena.Law actual blank blank_rejected
  dependence := actual_dependence

def shiftedInjectivityAudit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@shiftedOperator_injective) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity.shiftedInjectivityUnit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity.shiftedInjectivityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨shiftedInjectivityArena⟩
  objectArena := .source ⟨shiftedInjectivityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source shiftedInjectivityArena ⟨shiftedInjectivityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r u => shiftedOperator r u)
    (fun noAnchor => nomatch noAnchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "arg"], stateBinder := 0, functionOperand := true,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Analysis.Hankel.AdjointInjectivity
