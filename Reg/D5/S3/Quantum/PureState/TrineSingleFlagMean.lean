import Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
import D5.S3.Quantum.PureState.TrineSingleFlagMean

/-! Source-bound audits for sharp mean success with a one-dimensional trine cloning flag. -/

namespace Reg.D5.S3.Quantum.PureState.TrineSingleFlagMean

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open _root_.D5.S3.Quantum.PureState.TrineSingleFlagMean
open Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

private def primitivePhase : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem primitivePhase_root : IsPrimitiveRoot primitivePhase 3 := by
  simpa [primitivePhase] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem soleRoleSensitivity {A : Arena} (actual rejected : Realization A.signature)
    [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (sameAnchors : actual.anchor = rejected.anchor) (negative : ¬ A.Law rejected) :
    Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, sameAnchors, negative⟩
  · intro anchor
    exact (IsEmpty.false anchor).elim

private theorem negativeResidual_not_psd : ¬ (-1 : GramMatrix).PosSemidef := by
  intro h
  have hentry := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
  norm_num [Matrix.one_apply] at hentry

private def zeroMeanResidual : Realization meanResidualSignature :=
  realize meanResidualSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev oneDimensionalMeanBoundArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (z : Fin 3 → ℂ)
    (_hR : (M.readout () ω (outerGram z)).PosSemidef), (outerGram z).trace.re / 3 ≤ 274 / 363

abbrev oneDimensionalMeanEqIffArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (z : Fin 3 → ℂ),
    ((M.readout () ω (outerGram z)).PosSemidef ∧ (outerGram z).trace.re / 3 = 274 / 363) ↔
      ∃ i : Fin 3, ∃ u : ℂ, Complex.normSq u = 1 ∧
        ∀ j, (Real.sqrt (3 / 2) : ℂ) * (ω ^ j.val * z j) =
          (if j = i then (-13 / 11 : ℂ) else 1) * u

private theorem oneDimensionalMeanBoundRejects :
    ¬ oneDimensionalMeanBoundArena.Law zeroMeanResidual := by
  intro h
  let z : Fin 3 → ℂ := ![2, 0, 0]
  have hbad := h primitivePhase primitivePhase_root z Matrix.PosSemidef.zero
  simp only [outerGram, Matrix.trace, diag_apply, vecMulVec_apply, Pi.star_apply,
    Fin.sum_univ_three] at hbad
  norm_num [z] at hbad

private def negativeMeanResidual : Realization meanResidualSignature :=
  realize meanResidualSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem oneDimensionalMeanEqIffRejects :
    ¬ oneDimensionalMeanEqIffArena.Law negativeMeanResidual := by
  intro h
  let ω := primitivePhase
  let s : ℂ := (Real.sqrt (3 / 2) : ℝ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  let x (j : Fin 3) : ℂ := if j = 0 then -13 / 11 else 1
  let z (j : Fin 3) : ℂ := (ω ^ j.val)⁻¹ * (s⁻¹ * x j)
  have hform (j : Fin 3) : s * (ω ^ j.val * z j) = x j * 1 := by
    have hp : ω ^ j.val ≠ 0 := pow_ne_zero _ (primitivePhase_root.ne_zero (by decide))
    dsimp only [z]
    rw [← mul_assoc (ω ^ j.val), mul_inv_cancel₀ hp, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hs, one_mul, mul_one]
  exact negativeResidual_not_psd
    ((h ω primitivePhase_root z).mpr ⟨0, 1, by simp, hform⟩).1

def oneDimensionalMeanBoundEvidence :
    Registration oneDimensionalMeanBoundArena (type_of% (@one_dimensional_mean_success_bound)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation :=
    ⟨@one_dimensional_mean_success_bound, zeroMeanResidual, oneDimensionalMeanBoundRejects⟩
  sensitivity := soleRoleSensitivity (A := oneDimensionalMeanBoundArena) actualMeanResidual
    zeroMeanResidual rfl oneDimensionalMeanBoundRejects
  dependence := meanSuccessBoundEvidence.dependence

def oneDimensionalMeanEqIffEvidence :
    Registration oneDimensionalMeanEqIffArena (type_of% (@one_dimensional_mean_success_eq_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation :=
    ⟨@one_dimensional_mean_success_eq_iff, negativeMeanResidual, oneDimensionalMeanEqIffRejects⟩
  sensitivity := soleRoleSensitivity (A := oneDimensionalMeanEqIffArena) actualMeanResidual
    negativeMeanResidual rfl oneDimensionalMeanEqIffRejects
  dependence := meanSuccessBoundEvidence.dependence

def oneDimensionalMeanBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@one_dimensional_mean_success_bound) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineSingleFlagMean.one_dimensional_mean_success_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineSingleFlagMean.oneDimensionalMeanBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oneDimensionalMeanBoundArena⟩
  objectArena := .source ⟨oneDimensionalMeanBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oneDimensionalMeanBoundArena ⟨oneDimensionalMeanBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineSingleFlagMean
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oneDimensionalMeanEqIffRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@one_dimensional_mean_success_eq_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineSingleFlagMean.one_dimensional_mean_success_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineSingleFlagMean.oneDimensionalMeanEqIffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oneDimensionalMeanEqIffArena⟩
  objectArena := .source ⟨oneDimensionalMeanEqIffArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oneDimensionalMeanEqIffArena ⟨oneDimensionalMeanEqIffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineSingleFlagMean
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.PureState.TrineSingleFlagMean
