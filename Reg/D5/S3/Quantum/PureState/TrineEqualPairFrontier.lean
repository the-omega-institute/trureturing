import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrineEqualPairFrontier

/-! Source-bound audits for trine success with two equal probabilities. -/

namespace Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open _root_.D5.S3.Quantum.PureState.TrineEqualPairFrontier
open TrineHeraldedCloning (GramMatrix meanResidualSignature actualMeanResidual zeroMeanResidual
  meanSuccessBoundEvidence primitivePhase primitivePhase_root soleRoleSensitivity)
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

def feasibleLaw (M : Realization meanResidualSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p q : ℝ),
    (∃ S : GramMatrix, S.PosSemidef ∧
      (M.readout () ω S).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)) ↔
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 6 / 7 ∧
      let b := min q (6 - 8 * q)
      2 ≤ Real.sqrt (p * (q + b) / 2) + 2 * Real.sqrt ((1 - p) * (10 - 8 * q + b))

def maximumLaw (M : Realization meanResidualSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3) (p : ℝ),
    let feasible : Set ℝ := {q : ℝ | ∃ S : GramMatrix, S.PosSemidef ∧
      (M.readout () ω S).PosSemidef ∧
      S (σ 0) (σ 0) = (p : ℂ) ∧ S (σ 1) (σ 1) = (q : ℂ) ∧ S (σ 2) (σ 2) = (q : ℂ)}
    (feasible.Nonempty ↔ 0 ≤ p ∧ p ≤ 14 / 15) ∧
      (0 ≤ p ∧ p ≤ 14 / 15 → ∃ Q : ℝ, IsGreatest feasible Q ∧
        (if p ≤ 9 / 16 then Q = 6 / 7
         else if p ≤ 338 / 363 then
           Q ∈ Set.Icc (2 / 3) (6 / 7) ∧
             Real.sqrt (p * (6 - 7 * Q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - Q)) = 2 ∧
             ∀ q ∈ Set.Icc (2 / 3) (6 / 7),
               Real.sqrt (p * (6 - 7 * q) / 2) + 8 * Real.sqrt ((1 - p) * (1 - q)) = 2 → q = Q
         else Q = ((2 * p + Real.sqrt (72 * p * (1 - p) * (14 - 15 * p))) /
           (28 - 27 * p)) ^ 2 / p))

abbrev feasibleArena : Arena where
  signature := meanResidualSignature
  Law := feasibleLaw

abbrev maximumArena : Arena where
  signature := meanResidualSignature
  Law := maximumLaw

private theorem zeroResidualWitness (ω : ℂ) :
    ∃ S : GramMatrix, S.PosSemidef ∧ (zeroMeanResidual.readout () ω S).PosSemidef ∧
      S 0 0 = (1 : ℂ) ∧ S 1 1 = (1 : ℂ) ∧ S 2 2 = (1 : ℂ) := by
  refine ⟨1, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_, ?_⟩ <;> simp

private theorem feasibleLawRejectsZero : ¬ feasibleLaw zeroMeanResidual := by
  intro h
  have hq := ((h primitivePhase primitivePhase_root (Equiv.refl (Fin 3)) 1 1).mp
    (zeroResidualWitness primitivePhase)).2.2.2.1
  norm_num at hq

private theorem maximumLawRejectsZero : ¬ maximumLaw zeroMeanResidual := by
  intro h
  have hp := ((h primitivePhase primitivePhase_root (Equiv.refl (Fin 3)) 1).1.mp
    ⟨1, zeroResidualWitness primitivePhase⟩).2
  norm_num at hp

def feasibleEvidence : Registration feasibleArena (type_of% (@equal_pair_success_feasible_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_feasible_iff, zeroMeanResidual, feasibleLawRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := feasibleArena) actualMeanResidual zeroMeanResidual
    rfl feasibleLawRejectsZero
  dependence := meanSuccessBoundEvidence.dependence

def maximumEvidence : Registration maximumArena (type_of% (@equal_pair_success_maximum_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@equal_pair_success_maximum_iff, zeroMeanResidual, maximumLawRejectsZero⟩
  sensitivity := soleRoleSensitivity (A := maximumArena) actualMeanResidual zeroMeanResidual
    rfl maximumLawRejectsZero
  dependence := meanSuccessBoundEvidence.dependence

def feasibleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equal_pair_success_feasible_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_feasible_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.feasibleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨feasibleArena⟩
  objectArena := .source ⟨feasibleArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source feasibleArena ⟨feasibleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def maximumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@equal_pair_success_maximum_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineEqualPairFrontier.equal_pair_success_maximum_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier.maximumEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨maximumArena⟩
  objectArena := .source ⟨maximumArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source maximumArena ⟨maximumEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineEqualPairFrontier
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg", "body", "arg", "body",
        "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineEqualPairFrontier
