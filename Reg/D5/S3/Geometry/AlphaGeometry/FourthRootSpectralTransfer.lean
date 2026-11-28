import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

/-! Owner-side registration for the polynomial lower bound. -/
namespace Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
open LeanInformationAudit

open private quotient moment variation traceK traceK2 numerator
  from D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer

noncomputable section

abbrev Parameters := Σ m : ℕ, Σ _z : Fin m → ℝ, ℝ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => transferPolynomial p.2.1 x p.2.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {m : ℕ}, 0 < m → ∀ (z : Fin m → ℝ) {x y : ℝ},
    0 ≤ x → 0 ≤ y → (∀ i, 0 ≤ z i) →
    12 * (x ^ 17 + y ^ 17) + 36 * x ^ 2 * y ^ 2 * (x + y) *
      (∑ i, z i ^ 8 * (x * y - z i ^ 2) ^ 2) ≤ O.readout () ⟨m, z, y⟩ x

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := @h 1 (by decide) (fun _ => 0) 1 0 (by norm_num) le_rfl (fun _ => le_rfl)
  change 12 * ((1 : ℝ) ^ 17 + 0 ^ 17) + 36 * 1 ^ 2 * 0 ^ 2 * (1 + 0) *
    (∑ _ : Fin 1, (0 : ℝ) ^ 8 * (1 * 0 - 0 ^ 2) ^ 2) ≤ 0 at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, (fun _ => 0), 0⟩, 0, 1, ?_⟩
  change transferPolynomial (fun _ : Fin 1 => 0) 0 0 ≠
    transferPolynomial (fun _ : Fin 1 => 0) 1 0
  norm_num [transferPolynomial, quotient, moment, variation, traceK, traceK2, numerator]

def family : Registration arena (type_of% @transferPolynomial_lower_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transferPolynomial_lower_bound, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@transferPolynomial_lower_bound) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.unit
  realizationName := `Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => transferPolynomial p.2.1 x p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
    definition := none
    coordinates := #[0, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.AlphaGeometry.FourthRootSpectralTransfer
