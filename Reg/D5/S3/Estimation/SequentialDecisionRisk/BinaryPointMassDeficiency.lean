import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
import Reg.Support.DependentFamily

/-! Registrations for the deficiency and simulator readouts as the target laws vary. -/

namespace Reg.D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency

open LeanInformationAudit
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Divergence.ClassicalDPI
open _root_.D5.S3.Estimation.DecisionRisk.DescentDefectBounds
open _root_.D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
open _root_.D5.S3.Estimation.SequentialDecisionRisk.FiniteDeficiencyRiskTransfer
open _root_.D5.S3.TotalVariation.Pinsker

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v o
noncomputable section

set_option linter.checkUnivs false in
abbrev Parameters :=
  Σ X : Type u, Σ Y : Type v, Σ _ : Fintype X, Σ _ : Fintype Y,
    Σ _ : Fin 2 → X → ℝ, Σ _ : X, Y

abbrev targetSignature (output : Parameters.{u, v} → Type o) : Signature where
  Params := Parameters.{u, v}
  State p := Fin 2 → p.2.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := output
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev deficiencySignature := targetSignature.{u, v} (fun _ => ENNReal)
set_option linter.checkUnivs false in
abbrev SimulatorParameters :=
  Σ X : Type u, Σ Y : Type v, Σ _ : Fin 2 → X → ℝ, Σ _ : X, Y

abbrev simulatorSignature : Signature where
  Params := SimulatorParameters.{u, v}
  State p := Fin 2 → p.2.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → p.2.1 → ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def deficiencyActual : Realization deficiencySignature.{u,v} :=
  realize deficiencySignature
    (fun _ ⟨X, Y, fX, fY, P, _⟩ Q => @finiteDeficiency (Fin 2) X Y _ _ fX fY Q P)
    (fun e => nomatch e)

def simulatorActual : Realization simulatorSignature.{u,v} :=
  realize simulatorSignature
    (fun _ ⟨_, _, P, x0, y0⟩ Q => binaryPointMassSimulator (P 1 x0) (Q 1) x0 y0)
    (fun e => nomatch e)

def deficiencyRejected : Realization deficiencySignature.{u,v} :=
  realize deficiencySignature (fun _ _ _ => 0) (fun e => nomatch e)

def simulatorRejected : Realization simulatorSignature.{u,v} :=
  realize simulatorSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

abbrev deficiencyArena : Arena where
  signature := deficiencySignature.{u,v}
  Law R := ∀ {X : Type u} {Y : Type v} [fX : Fintype X] [fY : Fintype Y]
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ) (x0 : X) (y0 : Y),
    IsRowStochastic P → IsRowStochastic Q → P 0 x0 = 1 → Q 0 y0 = 1 →
    R.readout () ⟨X, Y, fX, fY, P, x0, y0⟩ Q =
      ENNReal.ofReal (max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0))

abbrev simulatorArena : Arena where
  signature := simulatorSignature.{u,v}
  Law R := ∀ {X : Type u} {Y : Type v} [fX : Fintype X] [fY : Fintype Y]
    (P : Fin 2 → X → ℝ) (Q : Fin 2 → Y → ℝ) (x0 : X) (y0 : Y),
    IsRowStochastic P → IsRowStochastic Q → P 0 x0 = 1 → Q 0 y0 = 1 →
    ∃ K : FiniteMarkovKernel X Y,
      K.1 = R.readout () ⟨X, Y, P, x0, y0⟩ Q ∧
      (∀ i : Fin 2, totalVariation (Q i) (channelOutput K.1 (P i)) =
        max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0)) ∧
      uniformSimulationError Q P K = max 0 (P 1 x0 - Q 1 y0) / (1 + P 1 x0)


private def fixedNull.{w} : Fin 2 → ULift.{w} (Fin 2) → ℝ :=
  deterministicPostprocess (fun _ => ⟨0⟩)

private def opening.{w} : Fin 2 → ULift.{w} (Fin 2) → ℝ :=
  deterministicPostprocess ULift.up

private theorem deterministic_stochastic {A B : Type*} [Fintype B] (f : A → B) :
    IsRowStochastic (deterministicPostprocess f) := by
  classical
  constructor
  · intro a b
    unfold deterministicPostprocess
    split <;> norm_num
  · intro a
    simp [deterministicPostprocess]

private theorem fixedNull_zero.{w} (i : Fin 2) : fixedNull.{w} i ⟨0⟩ = 1 := by
  classical
  simp [fixedNull, deterministicPostprocess]

private theorem opening_zero.{w} : opening.{w} 0 ⟨0⟩ = 1 := by
  classical
  simp [opening, deterministicPostprocess]

private theorem opening_one.{w} : opening.{w} 1 ⟨0⟩ = 0 := by
  classical
  simp [opening, deterministicPostprocess]

private theorem deficiencyRejected_fails : ¬ deficiencyArena.{u,v}.Law deficiencyRejected := by
  intro law
  have h := law fixedNull.{u} opening.{v} ⟨0⟩ ⟨0⟩
    (deterministic_stochastic _) (deterministic_stochastic _)
    (fixedNull_zero 0) opening_zero
  change 0 = ENNReal.ofReal (max 0 (fixedNull.{u} 1 ⟨0⟩ - opening.{v} 1 ⟨0⟩) /
    (1 + fixedNull.{u} 1 ⟨0⟩)) at h
  rw [fixedNull_zero, opening_one] at h
  have hpos : 0 < max 0 ((1 : ℝ) - 0) / (1 + 1) := by norm_num
  exact (ENNReal.ofReal_pos.mpr hpos).ne' h.symm

private theorem simulatorRejected_fails : ¬ simulatorArena.{u,v}.Law simulatorRejected := by
  intro law
  obtain ⟨K, hK, _⟩ := law fixedNull.{u} fixedNull.{v} ⟨0⟩ ⟨0⟩
    (deterministic_stochastic _) (deterministic_stochastic _) (fixedNull_zero 0) (fixedNull_zero 0)
  have h := K.2.2 ⟨0⟩
  rw [hK] at h
  have hzero : (∑ _ : ULift.{v} (Fin 2), (0 : ℝ)) = 1 := h
  simp at hzero

private theorem sample_zero_deficiency :
    finiteDeficiency fixedNull.{v} fixedNull.{u} = 0 := by
  have h := finite_deficiency_binary_point_mass fixedNull.{u} fixedNull.{v} ⟨0⟩ ⟨0⟩
    (deterministic_stochastic _) (deterministic_stochastic _) (fixedNull_zero 0) (fixedNull_zero 0)
  simp only [fixedNull_zero, sub_self, max_self, zero_div, ENNReal.ofReal_zero] at h
  exact h

private theorem sample_positive_deficiency :
    0 < finiteDeficiency opening.{v} fixedNull.{u} := by
  rw [finite_deficiency_binary_point_mass fixedNull.{u} opening.{v} ⟨0⟩ ⟨0⟩
    (deterministic_stochastic _) (deterministic_stochastic _) (fixedNull_zero 0) opening_zero,
    fixedNull_zero, opening_one]
  apply ENNReal.ofReal_pos.mpr
  norm_num

private def sampleParams : Parameters.{u,v} :=
  ⟨ULift.{u} (Fin 2), ULift.{v} (Fin 2), inferInstance, inferInstance, fixedNull, ⟨0⟩, ⟨0⟩⟩

def deficiencyFamily :
    Registration deficiencyArena.{u,v} (type_of% @finite_deficiency_binary_point_mass.{u,v}) where
  actual := deficiencyActual
  bridge := Iff.rfl
  variation := ⟨@finite_deficiency_binary_point_mass.{u,v}, deficiencyRejected,
    deficiencyRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨deficiencyRejected, ?_, rfl, deficiencyRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨sampleParams, fixedNull, opening, ?_⟩
    change finiteDeficiency fixedNull.{v} fixedNull.{u} ≠ finiteDeficiency opening.{v} fixedNull.{u}
    rw [sample_zero_deficiency]
    exact (sample_positive_deficiency.{u,v}).ne

private theorem sample_simulator_ne :
    binaryPointMassSimulator (fixedNull.{u} 1 ⟨0⟩) (fixedNull.{v} 1)
        (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟨0⟩ ≠
      binaryPointMassSimulator (fixedNull.{u} 1 ⟨0⟩) (opening.{v} 1)
        (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ⟨0⟩ := by
  intro h
  obtain ⟨K₀, hK₀, hlabels₀, _⟩ :=
    exists_attaining_binary_point_mass_simulator fixedNull.{u} fixedNull.{v} ⟨0⟩ ⟨0⟩
      (deterministic_stochastic _) (deterministic_stochastic _)
      (fixedNull_zero 0) (fixedNull_zero 0)
  obtain ⟨K₁, hK₁, hlabels₁, _⟩ :=
    exists_attaining_binary_point_mass_simulator fixedNull.{u} opening.{v} ⟨0⟩ ⟨0⟩
      (deterministic_stochastic _) (deterministic_stochastic _)
      (fixedNull_zero 0) opening_zero
  have hK : K₀.1 = K₁.1 := hK₀.trans (h.trans hK₁.symm)
  have hNull : opening.{v} 0 = fixedNull.{v} 0 := rfl
  have h₀ := hlabels₀ 0
  have h₁ := hlabels₁ 0
  rw [hNull, ← hK, h₀, fixedNull_zero, fixedNull_zero, opening_one] at h₁
  norm_num at h₁

def simulatorFamily :
    Registration simulatorArena.{u,v}
      (type_of% @exists_attaining_binary_point_mass_simulator.{u,v}) where
  actual := simulatorActual
  bridge := Iff.rfl
  variation := ⟨@exists_attaining_binary_point_mass_simulator.{u,v}, simulatorRejected,
    simulatorRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨simulatorRejected, ?_, rfl, simulatorRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    exact ⟨⟨ULift.{u} (Fin 2), ULift.{v} (Fin 2), fixedNull, ⟨0⟩, ⟨0⟩⟩,
      fixedNull, opening, sample_simulator_ne⟩

def deficiencyRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@finite_deficiency_binary_point_mass.{u,v})
      (Realization deficiencySignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency.deficiencyUnit
  realizationName := ``deficiencyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨deficiencyArena.{u,v}⟩
  objectArena := .source ⟨deficiencyArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source deficiencyArena.{u,v} ⟨deficiencyFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize deficiencySignature deficiencyActual.readout deficiencyActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
    definition := none
    coordinates := #[0, 1, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def simulatorRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_attaining_binary_point_mass_simulator.{u,v})
      (Realization simulatorSignature.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency.simulatorUnit
  realizationName := ``simulatorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simulatorArena.{u,v}⟩
  objectArena := .source ⟨simulatorArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simulatorArena.{u,v} ⟨simulatorFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize simulatorSignature simulatorActual.readout simulatorActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
    definition := none
    coordinates := #[0, 1, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Estimation.SequentialDecisionRisk.BinaryPointMassDeficiency
