import D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! At order zero the one-rate list [1] attains its comparison value at zero
spectral argument. Increasing the readout violates the nonnegative deficit. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
  (normalizedRemainder_uniform_deficit)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (positiveRemainder reciprocalProduct)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCriticalPairing (binomialWeight)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev Parameters := Σ _ : List ℝ, Σ _ : ℝ, Σ _ : ℕ, Σ _ : List ℝ, ℕ

private abbrev depthSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

private def actualRemainder : Realization depthSignature :=
  realize depthSignature
    (fun _ ⟨_, _, _, D, n⟩ s => positiveRemainder D n s)
    (fun e => nomatch e)

private def shiftedRemainder : Realization depthSignature :=
  realize depthSignature
    (fun role p s => actualRemainder.readout role p s + 1)
    (fun e => nomatch e)

private def depthArena : Arena where
  signature := depthSignature
  Law R := ∀ {tail : List ℝ} {b : ℝ}, 0 < b →
    (∀ r ∈ tail, 0 ≤ r ∧ r < b) → ∀ d : ℕ,
      ∃ C A ρ : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧
        ∀ (D : List ℝ), D.Perm (List.replicate (d + 1) b ++ tail) →
          ∀ (n : ℕ) (s : ℝ), 0 ≤ s →
            let E := reciprocalProduct (tail.map (· / b)) (-1) -
              (1 + b * s) * (R.readout () ⟨tail, b, d, D, n⟩ s /
                (b ^ n * binomialWeight d n))
            0 ≤ E ∧ E ≤ C / ((n : ℝ) + 1) ∧ (d = 0 → E ≤ A * ρ ^ n)

private theorem shifted_remainder_rejected : ¬ depthArena.Law shiftedRemainder := by
  intro h
  obtain ⟨C, A, ρ, _, _, _, _, hbound⟩ := h (tail := []) (b := 1) zero_lt_one (by simp) 0
  have hs := (hbound [1] (List.Perm.refl _) 0 0 le_rfl).1
  norm_num [shiftedRemainder, actualRemainder, realize, positiveRemainder,
    reciprocalProduct, binomialWeight] at hs

private theorem actual_remainder_dependence :
    ObservationalDependence depthSignature actualRemainder := by
  intro role
  cases role
  by_contra! h
  have he := h ⟨[], 1, 0, [1], 0⟩ (0 : ℝ) 1
  norm_num [actualRemainder, realize, positiveRemainder, reciprocalProduct] at he

def depthFamily : Registration depthArena (type_of% @normalizedRemainder_uniform_deficit) where
  actual := actualRemainder
  bridge := Iff.rfl
  variation := ⟨@normalizedRemainder_uniform_deficit, shiftedRemainder, shifted_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity depthArena.Law
    actualRemainder shiftedRemainder shifted_remainder_rejected
  dependence := actual_remainder_dependence

def depthAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedRemainder_uniform_deficit) (Realization depthSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit.depthAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit.depthFamily
  realizationSource := none
  generated := false
  arena := .source ⟨depthArena⟩
  objectArena := .source ⟨depthArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source depthArena ⟨depthFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize depthSignature actualRemainder.readout actualRemainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
    definition := none
    coordinates := #[0, 1, 4, 8, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "body", "body", "body", "body", "body",
        "value", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanUniformDepthDeficit
