import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrineDesignatedSuccess

/-! Source-bound audits for the designated-label bound and equality characterization. -/

namespace Reg.D5.S3.Quantum.PureState.TrineDesignatedSuccess

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineDesignatedSuccess
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

abbrev designatedSuccessBoundArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (j : Fin 3) (S : GramMatrix)
    (_hS : S.PosSemidef) (_hR : (M.readout () ω S).PosSemidef), (S j j).re ≤ 14 / 15

abbrev designatedSuccessEqIffArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (j : Fin 3) (S : GramMatrix),
    let R := M.readout () ω S
    (S.PosSemidef ∧ R.PosSemidef ∧ (S j j).re = 14 / 15) ↔
      designatedGauge ω j S = (2 / 105 : ℂ) • outerGram ![7, -5, -5] ∧
      designatedGauge ω j R =
        (1 / 60 : ℂ) • outerGram ![2, 5, 5] + (3 / 28 : ℂ) • outerGram ![0, 1, -1] ∧
      S.rank = 1 ∧ R.rank = 2

private theorem designatedSuccessBoundRejects :
    ¬ designatedSuccessBoundArena.Law zeroMeanResidual := by
  intro h
  let v : Fin 3 → ℂ := fun _ => 1
  have hbad := h primitivePhase primitivePhase_root 0 (outerGram v)
    (posSemidef_vecMulVec_self_star v) Matrix.PosSemidef.zero
  norm_num [outerGram, vecMulVec_apply, v] at hbad

private theorem designatedSuccessEqIffRejects :
    ¬ designatedSuccessEqIffArena.Law zeroMeanResidual := by
  intro h
  let v : Fin 3 → ℂ := fun _ => 1
  let S : GramMatrix := (14 / 15 : ℂ) • outerGram v
  have hS : S.PosSemidef :=
    (posSemidef_vecMulVec_self_star v).smul (by norm_num [Complex.nonneg_iff])
  have hp : (S 0 0).re = 14 / 15 := by
    norm_num [S, outerGram, vecMulVec_apply, v, Complex.div_re, Complex.div_im]
  have hRank := ((h primitivePhase primitivePhase_root 0 S).mp
    ⟨hS, Matrix.PosSemidef.zero, hp⟩).2.2.2
  change (0 : GramMatrix).rank = 2 at hRank
  simp at hRank

def designatedSuccessBoundEvidence :
    Registration designatedSuccessBoundArena (type_of% (@designated_success_bound)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@designated_success_bound, zeroMeanResidual, designatedSuccessBoundRejects⟩
  sensitivity := soleRoleSensitivity (A := designatedSuccessBoundArena) actualMeanResidual
    zeroMeanResidual rfl designatedSuccessBoundRejects
  dependence := meanSuccessBoundEvidence.dependence

def designatedSuccessEqIffEvidence :
    Registration designatedSuccessEqIffArena (type_of% (@designated_success_eq_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@designated_success_eq_iff, zeroMeanResidual, designatedSuccessEqIffRejects⟩
  sensitivity := soleRoleSensitivity (A := designatedSuccessEqIffArena) actualMeanResidual
    zeroMeanResidual rfl designatedSuccessEqIffRejects
  dependence := meanSuccessBoundEvidence.dependence

def designatedSuccessBoundRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@designated_success_bound) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineDesignatedSuccess.designated_success_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineDesignatedSuccess.designatedSuccessBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨designatedSuccessBoundArena⟩
  objectArena := .source ⟨designatedSuccessBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source designatedSuccessBoundArena ⟨designatedSuccessBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineDesignatedSuccess
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def designatedSuccessEqIffRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@designated_success_eq_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineDesignatedSuccess.designated_success_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineDesignatedSuccess.designatedSuccessEqIffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨designatedSuccessEqIffArena⟩
  objectArena := .source ⟨designatedSuccessEqIffArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source designatedSuccessEqIffArena ⟨designatedSuccessEqIffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineDesignatedSuccess
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineDesignatedSuccess
