import D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! Source readout for the optimized complex phase-square bound. -/

open Matrix
open scoped Matrix ComplexOrder

namespace Reg.D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open _root_.D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare (evaluated_phase_square_bound)

set_option autoImplicit false
noncomputable section

universe u

private abbrev Params :=
  (n : Type u) × (_ : Fintype n) × Matrix n n ℂ

private abbrev TestVector : Params.{u} → Type u
  | ⟨n, _⟩ => n → ℂ

private abbrev sig := signature Params.{u} TestVector (fun _ => ℝ)

private def diagonal : (p : Params.{u}) → TestVector p → ℝ
  | ⟨n, finite, K⟩, x =>
    letI : Fintype n := finite
    (star x ⬝ᵥ K *ᵥ x).re

private def actual : Realization sig.{u} :=
  realize sig (fun _ => diagonal) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => -1) (fun e => nomatch e)

private def law (R : Realization sig.{u}) : Prop :=
  ∀ {n : Type u} [finite : Fintype n] [decEq : DecidableEq n]
    (K L : Matrix n n ℂ) (x : n → ℂ) (_ : K.PosDef)
    (_ : ∀ z : ℂ, ‖z‖ = 1 → (K + (z • L + star z • Lᴴ)).PosSemidef),
    (star x ⬝ᵥ (L * K⁻¹ * Lᴴ + Lᴴ * K⁻¹ * L) *ᵥ x).re +
      2 * ‖star x ⬝ᵥ (L * K⁻¹ * L) *ᵥ x‖ ≤
      R.readout () ⟨n, finite, K⟩ x

private abbrev arena : Arena where
  signature := sig.{u}
  Law := law

private abbrev Site := ULift.{u} Unit

private theorem rejectedFails : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad := h (n := Site.{u}) 1 0 0 PosDef.one (by
    intro z _
    simpa using (PosDef.one : (1 : Matrix Site.{u} Site.{u} ℂ).PosDef).posSemidef)
  change _ ≤ (-1 : ℝ) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Site.{u}, inferInstance, 1⟩, 0, 1, ?_⟩
  change diagonal ⟨Site.{u}, inferInstance, 1⟩ 0 ≠
    diagonal ⟨Site.{u}, inferInstance, 1⟩ 1
  norm_num [diagonal, Matrix.one_mulVec, dotProduct, Pi.one_apply]

/-- Registration of the scalar upper bound evaluated on the same test vector. -/
def typedEvidence : Registration arena.{u}
    (type_of% (@evaluated_phase_square_bound.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@evaluated_phase_square_bound.{u}, rejected, rejectedFails⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@evaluated_phase_square_bound.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``typedEvidence "unit"
  realizationName := ``typedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨typedEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ => diagonal) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.BlockNorm.OptimizedPhaseSquare
