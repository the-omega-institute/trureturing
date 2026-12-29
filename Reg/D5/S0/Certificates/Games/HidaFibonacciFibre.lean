import D5.S0.Certificates.Games.HidaFibonacciFibre
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration for the first coordinate of the excluded endpoint. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S0.Certificates.Games.HidaFibonacciFibre (result)
open _root_.D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation (Realizes)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S0.Certificates.Games.HidaFibonacciFibre

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => Prod.fst p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0 : ℝ)) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∃ (α β uα uβ : ℝ) (pα pβ : ℝ × ℝ),
      let boxedTail (t : ℝ) (z : ℕ → ℝ) : Prop :=
        (∀ j : ℕ, z j ∈ Set.Icc (0 : ℝ) (1 / 5)) ∧ z 0 = t ∧
          ∀ j : ℕ, z (j + 1) = (1 - z j + z (j + 2)) / (Nat.fib (j + 6) : ℝ)
      0 < α ∧ α < 1 / 6 ∧ 1 / 6 < β ∧ β < 1 / 5 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), ∃! z : ℕ → ℝ, boxedTail t z) ∧
      (∀ z : ℕ → ℝ, boxedTail α z → z 1 = uα) ∧
      (∀ z : ℕ → ℝ, boxedTail β z → z 1 = uβ) ∧
      90 * α - 17 * uα = 13 ∧ 143 * β - 27 * uβ = 21 ∧
      pα = (14 - 90 * α + 17 * uα, -7 + 53 * α - 10 * uα) ∧
      pβ = (14 - 90 * β + 17 * uβ, -7 + 53 * β - 10 * uβ) ∧
      R.readout () () pα = 1 ∧ pβ.1 = pβ.2 ∧ pβ.1 < pα.1 ∧
      ∀ q : ℝ × ℝ,
        (∃ x : ℕ → ℝ, Realizes (fun i => Nat.fib (i + 1)) x ∧ (x 0, x 1) = q) ↔
        ∃ r ∈ Set.Ioc (0 : ℝ) 1,
          q = ((1 - r) * pα.1 + r * pβ.1, (1 - r) * pα.2 + r * pβ.2)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, hClauses⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEndpoint, _⟩ := hClauses
  change (0 : ℝ) = 1 at hEndpoint
  exact zero_ne_one hEndpoint

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0, 0), (1, 0), ?_⟩
  change (0 : ℝ) ≠ 1
  exact zero_ne_one

def sourceRegistration : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S0.Certificates.Games.HidaFibonacciFibre.result.__information_unit
  realizationName := `Reg.D5.S0.Certificates.Games.HidaFibonacciFibre.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => Prod.fst p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Certificates.Games.HidaFibonacciFibre
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Enter the six existentials and boxedTail, then select the left side of pα.1 = 1.
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Certificates.Games.HidaFibonacciFibre
