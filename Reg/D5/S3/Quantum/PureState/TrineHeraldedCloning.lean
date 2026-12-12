import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.PureState.TrineHeraldedCloning

/-! Source-bound audits for the trine Gram formulas and heralded cloning bounds. -/

namespace Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.TrineHeraldedCloning
open LeanInformationAudit Matrix
open scoped ComplexOrder

set_option autoImplicit false

noncomputable section

abbrev GramMatrix := Matrix (Fin 3) (Fin 3) ℂ

abbrev modeSignature : Signature where
  Params := Unit
  State _ := ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 3 → ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualMode : Realization modeSignature :=
  realize modeSignature (fun _ _ ω => trineMode ω) (fun e => nomatch e)

private def zeroMode : Realization modeSignature :=
  realize modeSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- At fixed trine parameter, the flag Gram determines the residual at each probability. -/
abbrev residualSignature : Signature where
  Params := ℂ
  State _ := GramMatrix
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → GramMatrix
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualResidual : Realization residualSignature :=
  realize residualSignature (fun _ ω C => gramResidual (twoCopyGram ω) (threeCopyGram ω) C)
    (fun e => nomatch e)

private def negativeResidual : Realization residualSignature :=
  realize residualSignature (fun _ _ _ _ => -1) (fun e => nomatch e)

private def primitivePhase : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem primitivePhase_root : IsPrimitiveRoot primitivePhase 3 := by
  simpa [primitivePhase] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem modeScale_ne_zero : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

private theorem mode_gram_zero_diag (ω : ℂ) : outerGram (trineMode ω) 0 0 = 1 / 3 := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [outerGram, vecMulVec_apply, Pi.star_apply, trineMode, ← pow_two, hs]

private theorem modeDependence : ObservationalDependence modeSignature actualMode := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have h := congrFun heq (1 : Fin 3)
  change trineMode 0 1 = trineMode 1 1 at h
  norm_num [trineMode] at h
  exact modeScale_ne_zero h.symm

private theorem residualDependence : ObservationalDependence residualSignature actualResidual := by
  intro role
  refine ⟨primitivePhase, 1, outerGram (fun _ => 1), ?_⟩
  intro heq
  have h := congrArg (fun M : GramMatrix => M 0 1) (congrFun heq 1)
  change gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase) 1 1 0 1 =
    gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase)
      (outerGram (fun _ => 1)) 1 0 1 at h
  have hB := (trine_copy_grams primitivePhase primitivePhase_root).2
  rw [hB] at h
  norm_num [gramResidual, outerGram, vecMulVec_apply, Pi.star_apply,
    Matrix.one_apply, Matrix.hadamard_apply] at h

private theorem soleRoleSensitivity {A : Arena} (actual rejected : Realization A.signature)
    [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor]
    (sameAnchors : actual.anchor = rejected.anchor) (negative : ¬ A.Law rejected) :
    Sensitivity A actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, sameAnchors, negative⟩
  · intro anchor
    exact (IsEmpty.false anchor).elim

abbrev copyGramsArena : Arena where
  signature := modeSignature
  Law R := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3),
    twoCopyGram ω = (3 / 4 : ℂ) • (1 + outerGram (R.readout () () ω)) ∧
    threeCopyGram ω = (9 / 8 : ℂ) • 1 - (1 / 8 : ℂ) • outerGram (fun _ => 1)

abbrev unrestrictedThresholdArena : Arena where
  signature := residualSignature
  Law R := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (p : ℝ) (_hp : 0 ≤ p),
    (∃ C : GramMatrix, C.PosSemidef ∧ (∀ i, C i i = 1) ∧
      (R.readout () ω C p).PosSemidef) ↔ p ≤ 4 / 5

abbrev unrestrictedAttainmentArena : Arena where
  signature := residualSignature
  Law R := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3),
    let P := outerGram (trineMode ω)
    let C := (3 / 2 : ℂ) • (1 - P)
    C.PosSemidef ∧ (∀ i, C i i = 1) ∧ R.readout () ω C (4 / 5) = (3 / 5 : ℂ) • P

abbrev oneDimensionalThresholdArena : Arena where
  signature := residualSignature
  Law R := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) (_hz : ∀ i, z i * star (z i) = 1) (p : ℝ) (_hp : 0 ≤ p),
    (R.readout () ω (outerGram z) p).PosSemidef ↔ p ≤ 2 / 3

abbrev oneDimensionalAttainmentArena : Arena where
  signature := residualSignature
  Law R := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3)
    (z : Fin 3 → ℂ) (_hz : ∀ i, z i * star (z i) = 1),
    R.readout () ω (outerGram z) (2 / 3) =
      (3 / 4 : ℂ) • outerGram (trineMode ω) + (1 / 12 : ℂ) • outerGram z

private theorem copyGramsRejects : ¬ copyGramsArena.Law zeroMode := by
  intro h
  have hbad := (h primitivePhase primitivePhase_root).1
  rw [(trine_copy_grams primitivePhase primitivePhase_root).1] at hbad
  have hentry := congrArg (fun M : GramMatrix => M 0 0) hbad
  have hzero : outerGram 0 0 0 = 0 := by
    simp [outerGram, vecMulVec_apply]
  norm_num [zeroMode, realize, Matrix.one_apply, mode_gram_zero_diag, hzero] at hentry

private theorem negativeResidual_not_psd : ¬ (-1 : GramMatrix).PosSemidef := by
  intro h
  have hentry := (Complex.nonneg_iff.mp (h.diag_nonneg (i := 0))).1
  norm_num [Matrix.one_apply] at hentry

private theorem unrestrictedThresholdRejects : ¬ unrestrictedThresholdArena.Law negativeResidual := by
  intro h
  obtain ⟨C, _, _, hC⟩ :=
    (h primitivePhase primitivePhase_root 0 (by norm_num)).mpr (by norm_num)
  exact negativeResidual_not_psd hC

private theorem unrestrictedAttainmentRejects : ¬ unrestrictedAttainmentArena.Law negativeResidual := by
  intro h
  have hentry := congrArg (fun M : GramMatrix => M 0 0)
    (h primitivePhase primitivePhase_root).2.2
  norm_num [negativeResidual, realize, Matrix.one_apply, mode_gram_zero_diag] at hentry

private theorem oneDimensionalThresholdRejects :
    ¬ oneDimensionalThresholdArena.Law negativeResidual := by
  intro h
  have hR := (h primitivePhase primitivePhase_root (fun _ => 1) (by simp)
    0 (by norm_num)).mpr (by norm_num)
  exact negativeResidual_not_psd hR

private theorem oneDimensionalAttainmentRejects :
    ¬ oneDimensionalAttainmentArena.Law negativeResidual := by
  intro h
  have hentry := congrArg (fun M : GramMatrix => M 0 0)
    (h primitivePhase primitivePhase_root (fun _ => 1) (by simp))
  have hone : outerGram (fun _ => 1) 0 0 = 1 := by
    simp [outerGram, vecMulVec_apply, Pi.star_apply]
  norm_num [negativeResidual, realize, Matrix.one_apply, mode_gram_zero_diag, hone] at hentry

def copyGramsEvidence : Registration copyGramsArena (type_of% (@trine_copy_grams)) where
  actual := actualMode
  bridge := Iff.rfl
  variation := ⟨@trine_copy_grams, zeroMode, copyGramsRejects⟩
  sensitivity := soleRoleSensitivity (A := copyGramsArena) actualMode zeroMode
    rfl copyGramsRejects
  dependence := modeDependence

def unrestrictedThresholdEvidence :
    Registration unrestrictedThresholdArena (type_of% (@unrestricted_threshold)) where
  actual := actualResidual
  bridge := Iff.rfl
  variation := ⟨@unrestricted_threshold, negativeResidual, unrestrictedThresholdRejects⟩
  sensitivity := soleRoleSensitivity (A := unrestrictedThresholdArena) actualResidual negativeResidual
    rfl unrestrictedThresholdRejects
  dependence := residualDependence

def unrestrictedAttainmentEvidence :
    Registration unrestrictedAttainmentArena (type_of% (@unrestricted_attainment)) where
  actual := actualResidual
  bridge := Iff.rfl
  variation := ⟨@unrestricted_attainment, negativeResidual, unrestrictedAttainmentRejects⟩
  sensitivity := soleRoleSensitivity (A := unrestrictedAttainmentArena) actualResidual negativeResidual
    rfl unrestrictedAttainmentRejects
  dependence := residualDependence

def oneDimensionalThresholdEvidence :
    Registration oneDimensionalThresholdArena (type_of% (@one_dimensional_threshold)) where
  actual := actualResidual
  bridge := Iff.rfl
  variation := ⟨@one_dimensional_threshold, negativeResidual, oneDimensionalThresholdRejects⟩
  sensitivity := soleRoleSensitivity (A := oneDimensionalThresholdArena) actualResidual negativeResidual
    rfl oneDimensionalThresholdRejects
  dependence := residualDependence

def oneDimensionalAttainmentEvidence :
    Registration oneDimensionalAttainmentArena (type_of% (@one_dimensional_attainment)) where
  actual := actualResidual
  bridge := Iff.rfl
  variation := ⟨@one_dimensional_attainment, negativeResidual, oneDimensionalAttainmentRejects⟩
  sensitivity := soleRoleSensitivity (A := oneDimensionalAttainmentArena) actualResidual negativeResidual
    rfl oneDimensionalAttainmentRejects
  dependence := residualDependence

def copyGramsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@trine_copy_grams) (Realization modeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.trine_copy_grams.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.copyGramsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨copyGramsArena⟩
  objectArena := .source ⟨copyGramsArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source copyGramsArena ⟨copyGramsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize modeSignature (fun _ _ ω => trineMode ω)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def unrestrictedThresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@unrestricted_threshold) (Realization residualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.unrestricted_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.unrestrictedThresholdEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨unrestrictedThresholdArena⟩
  objectArena := .source ⟨unrestrictedThresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source unrestrictedThresholdArena ⟨unrestrictedThresholdEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residualSignature (fun _ ω C => gramResidual (twoCopyGram ω) (threeCopyGram ω) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def unrestrictedAttainmentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@unrestricted_attainment) (Realization residualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.unrestricted_attainment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.unrestrictedAttainmentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨unrestrictedAttainmentArena⟩
  objectArena := .source ⟨unrestrictedAttainmentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source unrestrictedAttainmentArena ⟨unrestrictedAttainmentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residualSignature (fun _ ω C => gramResidual (twoCopyGram ω) (threeCopyGram ω) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oneDimensionalThresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@one_dimensional_threshold) (Realization residualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.one_dimensional_threshold.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.oneDimensionalThresholdEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oneDimensionalThresholdArena⟩
  objectArena := .source ⟨oneDimensionalThresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oneDimensionalThresholdArena ⟨oneDimensionalThresholdEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residualSignature (fun _ ω C => gramResidual (twoCopyGram ω) (threeCopyGram ω) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def oneDimensionalAttainmentRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@one_dimensional_attainment) (Realization residualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.one_dimensional_attainment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.oneDimensionalAttainmentEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oneDimensionalAttainmentArena⟩
  objectArena := .source ⟨oneDimensionalAttainmentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source oneDimensionalAttainmentArena ⟨oneDimensionalAttainmentEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize residualSignature (fun _ ω C => gramResidual (twoCopyGram ω) (threeCopyGram ω) C)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- The unnormalized success Gram determines the failure Gram at fixed trine phase. -/
abbrev meanResidualSignature : Signature where
  Params := ℂ
  State _ := GramMatrix
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := GramMatrix
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actualMeanResidual : Realization meanResidualSignature :=
  realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e)

private def zeroMeanResidual : Realization meanResidualSignature :=
  realize meanResidualSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev meanSuccessBoundArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (S : GramMatrix)
    (_hS : S.PosSemidef) (_hR : (M.readout () ω S).PosSemidef), S.trace.re / 3 ≤ 4 / 5

abbrev meanSuccessEqIffArena : Arena where
  signature := meanResidualSignature
  Law M := ∀ (ω : ℂ) (_hw : IsPrimitiveRoot ω 3) (S R : GramMatrix),
    let P := outerGram (trineMode ω)
    (S.PosSemidef ∧ R.PosSemidef ∧ R = M.readout () ω S ∧ S.trace.re / 3 = 4 / 5) ↔
      S = (6 / 5 : ℂ) • (1 - P) ∧ R = (3 / 5 : ℂ) • P

private theorem meanResidualDependence :
    ObservationalDependence meanResidualSignature actualMeanResidual := by
  intro role
  refine ⟨primitivePhase, 0, 1, ?_⟩
  intro heq
  have h := congrArg (fun M : GramMatrix => M 0 0) heq
  change gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase) 0 1 0 0 =
    gramResidual (twoCopyGram primitivePhase) (threeCopyGram primitivePhase) 1 1 0 0 at h
  rw [(trine_copy_grams primitivePhase primitivePhase_root).2] at h
  norm_num [gramResidual, Matrix.hadamard_apply, outerGram, vecMulVec_apply,
    Pi.star_apply, Matrix.one_apply] at h
  have hre := congrArg Complex.re h
  simp at hre
  linarith

private theorem meanSuccessBoundRejects : ¬ meanSuccessBoundArena.Law zeroMeanResidual := by
  intro h
  have hbad := h primitivePhase primitivePhase_root 1 Matrix.PosSemidef.one Matrix.PosSemidef.zero
  norm_num [Matrix.trace_one] at hbad

private theorem meanSuccessEqIffRejects : ¬ meanSuccessEqIffArena.Law zeroMeanResidual := by
  intro h
  let P := outerGram (trineMode primitivePhase)
  have hbad := (h primitivePhase primitivePhase_root ((6 / 5 : ℂ) • (1 - P))
    ((3 / 5 : ℂ) • P)).mpr ⟨rfl, rfl⟩
  have hentry := congrArg (fun M : GramMatrix => M 0 0) hbad.2.2.1
  change ((3 / 5 : ℂ) • P) 0 0 = (0 : ℂ) at hentry
  norm_num [P, mode_gram_zero_diag] at hentry

def meanSuccessBoundEvidence :
    Registration meanSuccessBoundArena (type_of% (@mean_success_bound)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@mean_success_bound, zeroMeanResidual, meanSuccessBoundRejects⟩
  sensitivity := soleRoleSensitivity (A := meanSuccessBoundArena) actualMeanResidual
    zeroMeanResidual rfl meanSuccessBoundRejects
  dependence := meanResidualDependence

def meanSuccessEqIffEvidence :
    Registration meanSuccessEqIffArena (type_of% (@mean_success_eq_iff)) where
  actual := actualMeanResidual
  bridge := Iff.rfl
  variation := ⟨@mean_success_eq_iff, zeroMeanResidual, meanSuccessEqIffRejects⟩
  sensitivity := soleRoleSensitivity (A := meanSuccessEqIffArena) actualMeanResidual
    zeroMeanResidual rfl meanSuccessEqIffRejects
  dependence := meanResidualDependence

def meanSuccessBoundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@mean_success_bound) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.mean_success_bound.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.meanSuccessBoundEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨meanSuccessBoundArena⟩
  objectArena := .source ⟨meanSuccessBoundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source meanSuccessBoundArena ⟨meanSuccessBoundEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def meanSuccessEqIffRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@mean_success_eq_iff) (Realization meanResidualSignature) Unit Unit where
  unitName := `D5.S3.Quantum.PureState.TrineHeraldedCloning.mean_success_eq_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning.meanSuccessEqIffEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨meanSuccessEqIffArena⟩
  objectArena := .source ⟨meanSuccessEqIffArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source meanSuccessEqIffArena ⟨meanSuccessEqIffEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize meanResidualSignature
    (fun _ ω S => gramResidual (twoCopyGram ω) (threeCopyGram ω) S 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.TrineHeraldedCloning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.PureState.TrineHeraldedCloning
