import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision

/-! Source-bound registration for the attained positive-part trace. -/

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision

open _root_.D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision
open _root_.D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (E)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ (X : Finset ℝ) (_hX : ∀ a ∈ X, 0 < a)
    (γ ε : ℝ) (_hγ : 1 ≤ γ) (_hε : 0 < ε),
    ∃ (n : ℕ) (ρ₁ σ₁ ρ₂ σ₂ : Matrix (Option (Fin n ⊕ Fin n)) (Option (Fin n ⊕ Fin n)) ℂ),
      (ρ₁.IsDiag ∧ σ₁.IsDiag ∧ ρ₂.IsDiag ∧ σ₂.IsDiag) ∧
      (ρ₁.PosSemidef ∧ σ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ σ₂.PosSemidef) ∧
      (ρ₁.trace = 1 ∧ σ₁.trace = 1 ∧ ρ₂.trace = 1 ∧ σ₂.trace = 1) ∧
      (∀ a ∈ X, gaussianContrast a (ρ₁ - γ • σ₁) = gaussianContrast a (ρ₂ - γ • σ₂)) ∧
      (0 < E γ ρ₁ σ₁ ∧ E γ ρ₁ σ₁ < ε ∧ F.readout () () (E γ ρ₂ σ₂) 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hf⟩ :=
    h ∅ (by simp) 1 1 le_rfl one_pos
  exact hf

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  exact one_ne_zero (Eq.mp (congrFun he 0) rfl)

def family : Registration arena (type_of% @exists_gaussian_readout_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_gaussian_readout_collision, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_gaussian_readout_collision) (Realization signature) Unit Unit := {
  unitName :=
    `D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision.exists_gaussian_readout_collision.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.Divergence.SpectralReadout.GaussianCollision
