import D5.S3.LatticeGauge.KleinGrid.PinStructures
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the square of the scalar in the lift of the reflection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.PinStructures

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.PinStructures

private abbrev sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private abbrev sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem pauli : IsCliffordPair sigmaZ sigmaX := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaZ, sigmaX, Matrix.mul_apply]

namespace PinStructuresLaw

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℂ) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e)

/-- The square of the scalar `c` is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℂ} (_ : IsCliffordPair γ₁ γ₂) {σ : ℂ} (_ : σ ≠ 0),
    (∀ T G : Matrix (Fin 2) (Fin 2) ℂ, IsPinStructure γ₁ γ₂ σ T G ↔
      ∃ ε c : ℂ, (ε = 1 ∨ ε = -1) ∧ R.readout () () c = σ ∧ T = ε • 1 ∧ G = c • γ₂) ∧
    {p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ |
      IsPinStructure γ₁ γ₂ σ p.1 p.2}.ncard = 4

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := (law pauli one_ne_zero).1 (1 • 1) (1 • sigmaX)
  have h1 := h.mp (((pin_structures pauli one_ne_zero).1 _ _).mpr
    ⟨1, 1, Or.inl rfl, one_pow 2, by simp, by simp⟩)
  obtain ⟨_, _, _, h2, _⟩ := h1
  exact zero_ne_one h2

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @pin_structures) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pin_structures, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pin_structures)
    (Realization signature) Unit Unit where
  unitName := .str ``pin_structures "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ c => c ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.PinStructures
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "arg", "arg",
        "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PinStructuresLaw

end Reg.D5.S3.LatticeGauge.KleinGrid.PinStructures
