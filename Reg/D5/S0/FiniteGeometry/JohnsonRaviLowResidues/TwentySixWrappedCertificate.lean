import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues (topSpread)
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance25.Wrapped (crossPairs outsidePerShift totalPairs)


namespace WrappedTransverseNumeric

abbrev signature : Signature := Reg.Support.SingleDependentReadout.signature
  (Σ _c : ℕ, Σ _a : List ℕ, List ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3136) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {c h k : ℕ} {a b : List ℕ}
    (_hc₁ : 14 ≤ c) (_hc₂ : c ≤ 25)
    (_ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40) (_hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
    (_hsa : a.Pairwise (fun x y => y ≤ x)) (_hsb : b.Pairwise (fun x y => y ≤ x))
    (_hm : a.sum = 55 + b.sum) (_hp : partitionCost c a + partitionCost c b ≤ 4 * c)
    (_hspread : topSpread a + topSpread b ≤ 25)
    (_hh : 4 ≤ h) (_hk : 1 ≤ k) (_hhk : 28 ≤ h + k),
    min (R.readout () ⟨c, a, b⟩ h + min (k * outsidePerShift c a b) (crossPairs a b))
      (totalPairs a b) ≤ (a.sum + b.sum - 26) * (h + k) + 676

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := @h 24 4 24 [20, 18, 17] [] (by decide) (by decide)
    (by simp) (by simp) (by decide) (by simp) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide)
  exact (by decide +kernel : ¬
    min (3136 + min (24 * outsidePerShift 24 [20, 18, 17] []) (crossPairs [20, 18, 17] []))
      (totalPairs [20, 18, 17] []) ≤ (([20, 18, 17] : List ℕ).sum + ([] : List ℕ).sum - 26) *
        (4 + 24) + 676) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨24, [20, 18, 17], []⟩, 4, 5, ?_⟩
  change horizontalCap 4 24 [20, 18, 17] [] ≠ horizontalCap 5 24 [20, 18, 17] []
  decide +kernel

def family : Registration arena (type_of% (@wrapped_transverse_numeric26)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrapped_transverse_numeric26, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped_transverse_numeric26) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped.wrapped_transverse_numeric26.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate.WrappedTransverseNumeric.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => horizontalCap h p.1 p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
        "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WrappedTransverseNumeric

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCertificate
