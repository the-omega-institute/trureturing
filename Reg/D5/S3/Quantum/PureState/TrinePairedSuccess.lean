import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrinePairedSuccess

/-! Source-bound audit for the paired trine success optimum. -/

namespace Reg.D5.S3.Quantum.PureState.TrinePairedSuccess

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open _root_.D5.S3.Quantum.PureState.TrinePairedSuccess
open TrineHeraldedCloning (GramMatrix meanResidualSignature actualMeanResidual zeroMeanResidual
  meanSuccessBoundEvidence primitivePhase primitivePhase_root soleRoleSensitivity)
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

def pairedLaw (M : Realization meanResidualSignature) : Prop :=
  ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (σ : Fin 3 ≃ Fin 3),
    let v : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![1, -1, 0] : Fin 3 → ℂ) (σ.symm i)
    let w : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![1, 1, 7 / 4] : Fin 3 → ℂ) (σ.symm i)
    let e : Fin 3 → ℂ := fun i => star (ω ^ i.val) * (![0, 0, 1] : Fin 3 → ℂ) (σ.symm i)
    let feasible := fun (S R : Matrix (Fin 3) (Fin 3) ℂ) =>
      S.PosSemidef ∧ R.PosSemidef ∧ R = M.readout () ω S
    let pairSum := fun (S : Matrix (Fin 3) (Fin 3) ℂ) =>
      (S (σ 0) (σ 0)).re + (S (σ 1) (σ 1)).re
    (∀ S R, feasible S R → pairSum S ≤ 12 / 7) ∧
      (∀ (t : ℝ) S R,
        (feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
          0 ≤ t ∧ t ≤ 9 / 16 ∧
          S = (6 / 7 : ℂ) • outerGram v + (t : ℂ) • outerGram e ∧
          R = (1 / 7 : ℂ) • outerGram w + ((9 / 16 - t : ℝ) : ℂ) • outerGram e) ∧
      (∀ t : ℝ, (∃ S R, feasible S R ∧ pairSum S = 12 / 7 ∧ (S (σ 2) (σ 2)).re = t) ↔
        0 ≤ t ∧ t ≤ 9 / 16)

abbrev pairedArena : Arena where
  signature := meanResidualSignature
  Law := pairedLaw

private theorem pairedLawRejectsZero (ω : ℂ) (hw : IsPrimitiveRoot ω 3) :
    ¬ pairedLaw zeroMeanResidual := by
  intro h
  let S : GramMatrix := outerGram (fun _ => 1)
  have hS : S.PosSemidef := posSemidef_vecMulVec_self_star _
  have hbad := (h ω hw (Equiv.refl (Fin 3))).1 S 0 ⟨hS, Matrix.PosSemidef.zero, rfl⟩
  norm_num [S, outerGram, vecMulVec_apply, Pi.star_apply] at hbad

def pairedEvidence : Registration pairedArena (type_of% (@paired_success_optimum)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@paired_success_optimum, zeroMeanResidual,
    pairedLawRejectsZero primitivePhase primitivePhase_root⟩
  sensitivity := soleRoleSensitivity (A := pairedArena) actualMeanResidual zeroMeanResidual rfl
    (pairedLawRejectsZero primitivePhase primitivePhase_root)
  dependence := meanSuccessBoundEvidence.dependence

def pairedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@paired_success_optimum) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrinePairedSuccess.paired_success_optimum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrinePairedSuccess.pairedEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pairedArena⟩
  objectArena := .source ⟨pairedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source pairedArena ⟨pairedEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrinePairedSuccess
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrinePairedSuccess
