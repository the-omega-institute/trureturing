import D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Reg.Support.SingleDependentReadout

/-! Dependent observations of the mixed-rate remainder as the depth varies. -/

set_option autoImplicit false

open LeanInformationAudit Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depth_remainder_expansion)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection (smoothFactor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev remainderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℕ → ℕ → ℝ → ℝ)

private def remainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ a m j s => depthRemainder m j a s) (fun e => nomatch e)

private def negativeRemainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ _ => -1) (fun e => nomatch e)

private def comparisonArena : Arena where
  signature := remainderSignature
  Law U := ∀ {a b s : ℝ}, 0 < a → a ≤ b → 0 ≤ s → ∀ m j : ℕ,
    let R v := U.readout () () v m j s
    0 ≤ R b ∧ R b ≤ R a ∧ R a ≤ (b / a) ^ (m + j) * R b

private def modulusArena : Arena where
  signature := remainderSignature
  Law U := ∀ (m j : ℕ) {lo hi s : ℝ}, 0 < lo → 0 ≤ s →
    ∀ {a b : ℝ}, a ∈ Icc lo hi → b ∈ Icc lo hi →
      let R v := U.readout () () v m j s
      |R a - R b| ≤ (((m + j : ℕ) : ℝ) * (hi / lo) ^ (m + j) * R lo / lo) * |a - b|

private theorem negativeComparison_rejected : ¬ comparisonArena.Law negativeRemainder := by
  intro h
  have he := (h (a := 1) (b := 1) (s := 0) (by norm_num) le_rfl le_rfl 1 0).1
  change (0 : ℝ) ≤ -1 at he
  norm_num at he

private theorem negativeModulus_rejected : ¬ modulusArena.Law negativeRemainder := by
  intro h
  have he := h 1 0 (lo := 1) (hi := 2) (s := 0) (by norm_num) le_rfl
    (a := 1) (b := 2) (by norm_num) (by norm_num)
  change |(-1 : ℝ) - -1| ≤
    ((((1 + 0 : ℕ) : ℝ) * (2 / 1) ^ (1 + 0 : ℕ) * -1 / 1) * |1 - 2|) at he
  norm_num at he

private theorem remainder_dependence : ObservationalDependence remainderSignature remainder := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, fun he => ?_⟩
  have h := congrFun (congrFun (congrFun he 1) 0) 0
  change depthRemainder 1 0 1 0 = depthRemainder 1 0 2 0 at h
  have H (a : ℝ) (ha : 0 < a) : depthRemainder 1 0 a 0 = smoothFactor 1 a 0 := by
    simpa only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] using
      (depth_remainder_expansion 1 0 ha (s := 0) le_rfl).symm
  rw [H 1 (by norm_num), H 2 (by norm_num)] at h
  change (((1 + 0 : ℝ)⁻¹) ^ 2) * (((1 + 0 : ℝ)⁻¹) ^ 1) =
    (((1 + 0 : ℝ)⁻¹) ^ 2) * (((2 + 0 : ℝ)⁻¹) ^ 1) at h
  norm_num at h

def comparisonFamily : Registration comparisonArena (type_of% @depthRemainder_compare) where
  actual := remainder
  bridge := Iff.rfl
  variation := ⟨@depthRemainder_compare, negativeRemainder, negativeComparison_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    comparisonArena.Law remainder negativeRemainder negativeComparison_rejected
  dependence := remainder_dependence

def modulusFamily : Registration modulusArena (type_of% @depthRemainder_depth_lipschitz) where
  actual := remainder
  bridge := Iff.rfl
  variation := ⟨@depthRemainder_depth_lipschitz, negativeRemainder, negativeModulus_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    modulusArena.Law remainder negativeRemainder negativeModulus_rejected
  dependence := remainder_dependence

def comparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainder_compare) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.comparisonAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature remainder.readout remainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def modulusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainder_depth_lipschitz) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.modulusAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.modulusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨modulusArena⟩
  objectArena := .source ⟨modulusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source modulusArena ⟨modulusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature remainder.readout remainder.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ m => depthRemainderMass m) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private def massComparisonArena : Arena where
  signature := massSignature
  Law U := ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ m j : ℕ,
    let J := U.readout () () m (j + 1)
    0 ≤ J b ∧ J b ≤ J a ∧ J a ≤ (b / a) ^ (m + j + 1) * J b

private def massModulusArena : Arena where
  signature := massSignature
  Law U := ∀ (m j : ℕ) {lo hi : ℝ}, 0 < lo →
    ∀ {a b : ℝ}, a ∈ Icc lo hi → b ∈ Icc lo hi →
      let J := U.readout () () m (j + 1)
      |J a - J b| ≤ (((m + j + 1 : ℕ) : ℝ) * (hi / lo) ^ (m + j + 1) * J lo / lo) * |a - b|

private theorem negativeMassComparison_rejected : ¬ massComparisonArena.Law negativeMass := by
  intro h
  have he := (h (a := 1) (b := 1) (by norm_num) le_rfl 0 0).1
  change (0 : ℝ) ≤ -1 at he
  norm_num at he

private theorem negativeMassModulus_rejected : ¬ massModulusArena.Law negativeMass := by
  intro h
  have he := h 0 0 (lo := 1) (hi := 2) (by norm_num)
    (a := 1) (b := 2) (by norm_num) (by norm_num)
  change |(-1 : ℝ) - -1| ≤
    ((((0 + 0 + 1 : ℕ) : ℝ) * (2 / 1) ^ (0 + 0 + 1 : ℕ) * -1 / 1) * |1 - 2|) at he
  norm_num at he

private theorem mass_dependence : ObservationalDependence massSignature mass :=
  _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.mass_dependence

def massComparisonFamily : Registration massComparisonArena (type_of% @depthRemainderMass_compare) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@depthRemainderMass_compare, negativeMass, negativeMassComparison_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    massComparisonArena.Law mass negativeMass negativeMassComparison_rejected
  dependence := mass_dependence

def massComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainderMass_compare) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.massComparisonAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.massComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massComparisonArena⟩
  objectArena := .source ⟨massComparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massComparisonArena ⟨massComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def massModulusFamily : Registration massModulusArena (type_of% @depthRemainderMass_depth_lipschitz) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@depthRemainderMass_depth_lipschitz, negativeMass, negativeMassModulus_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    massModulusArena.Law mass negativeMass negativeMassModulus_rejected
  dependence := mass_dependence

def massModulusAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainderMass_depth_lipschitz) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.massModulusAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison.massModulusFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massModulusArena⟩
  objectArena := .source ⟨massModulusArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massModulusArena ⟨massModulusFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanDepthRemainderComparison
