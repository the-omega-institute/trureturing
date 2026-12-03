import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
import Reg.Support.DependentFamily

/-! Source-bound registrations of monomial differences and Poisson singleton readouts. -/

namespace Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference

open LeanInformationAudit
open scoped BigOperators
open Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
open _root_.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference

noncomputable section

private def zeroColumn {L : ℕ} : State L → ℝ := fun _ => 0

private def oneColumn {L : ℕ} : State L → ℝ := fun _ => 1

private theorem zero_response : augmentedPoissonAtom 1 1 zeroColumn 0 = 0 := by
  rw [augmentedPoissonAtom_zero (by decide) (by norm_num)]
  all_goals norm_num [zeroColumn]

private theorem one_response : augmentedPoissonAtom 1 1 oneColumn 0 = 1 := by
  rw [augmentedPoissonAtom_zero (by decide) (by norm_num)]
  all_goals norm_num [oneColumn]

private theorem normalizer_one_zero : poissonNormalizer 1 1 0 = 1 := by
  change Real.exp ((0 : ℝ) ^ (1 : ℕ)) *
    (∑ r : Fin 1, ((1 : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) * 0) ^ r.val) ^ 2 = 1
  simp

private theorem physical_one_zero : physicalPartition 1 1 0 = 1 := by
  have hbase : (1 : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) * 0 = 0 := mul_zero _
  simp [physicalPartition, Finset.sum_range_succ]
  exact hbase


abbrev monomialSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def monomialActual : Realization monomialSignature :=
  realize monomialSignature (fun _ ⟨q, d⟩ h => (fwdDiff h)^[q] (fun v : ℝ => v ^ d) 0) (fun e => nomatch e)

def monomialRejected : Realization monomialSignature :=
  realize monomialSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev monomialArena : Arena where
  signature := monomialSignature
  Law R := ∀ (q d : ℕ) (h : ℝ),
    R.readout () ⟨q, d⟩ h = (q.factorial : ℝ) * (Nat.stirlingSecond d q : ℝ) * h ^ d

private theorem monomialRejected_fails : ¬ monomialArena.Law monomialRejected := by
  intro law
  have h := law 1 1 1
  norm_num [monomialRejected, realize, Nat.stirlingSecond] at h

def monomialFamily : Registration monomialArena (type_of% @fwdDiff_monomial_at_zero) where
  actual := monomialActual
  bridge := Iff.rfl
  variation := ⟨@fwdDiff_monomial_at_zero, monomialRejected, monomialRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨monomialRejected, ?_, rfl, monomialRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
    change (fwdDiff 0)^[1] (fun v : ℝ => v ^ (1 : ℕ)) 0 ≠
      (fwdDiff 1)^[1] (fun v : ℝ => v ^ (1 : ℕ)) 0
    rw [fwdDiff_monomial_at_zero, fwdDiff_monomial_at_zero]
    norm_num [Nat.stirlingSecond]

def monomialRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fwdDiff_monomial_at_zero) (Realization monomialSignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference.monomialUnit
  realizationName := ``monomialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨monomialArena⟩
  objectArena := .source ⟨monomialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source monomialArena ⟨monomialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize monomialSignature monomialActual.readout monomialActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev seriesSignature : Signature where
  Params := Σ _ : ℕ, Σ _ : ℝ, ℝ
  State p := State p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def seriesActual : Realization seriesSignature :=
  realize seriesSignature (fun _ ⟨L, N, v⟩ K => augmentedPoissonAtom L N K v) (fun e => nomatch e)

def seriesRejected : Realization seriesSignature :=
  realize seriesSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev seriesArena : Arena where
  signature := seriesSignature
  Law R := ∀ {L : ℕ} {N v : ℝ}, 0 < L → 0 < N → 0 ≤ v →
    ∀ (K : State L → ℝ), (∀ x, 0 ≤ K x) → (∀ x, K x ≤ 1) →
    HasSum (fun x : State L =>
      (K x * N ^ (-((x.1.val + x.2.1.val : ℕ) : ℝ) / (L : ℝ)) /
        (x.2.2.factorial : ℝ)) * v ^ (x.1.val + x.2.1.val + L * x.2.2))
      (poissonNormalizer L N v * R.readout () ⟨L, N, v⟩ K)

private theorem seriesRejected_fails : ¬ seriesArena.Law seriesRejected := by
  intro law
  have h := law (L := 1) (N := 1) (v := 0) (by decide) (by norm_num) (by norm_num)
    zeroColumn (by simp [zeroColumn]) (by simp [zeroColumn])
  rw [normalizer_one_zero] at h
  have hz : HasSum (fun _ : State 1 => (0 : ℝ)) 1 := by
    simpa [zeroColumn, seriesRejected, realize] using h
  have hr := hz.tsum_eq
  exact zero_ne_one (by simpa only [tsum_zero] using hr)

def seriesFamily : Registration seriesArena (type_of% @augmentedPoissonAtom_hasSum) where
  actual := seriesActual
  bridge := Iff.rfl
  variation := ⟨@augmentedPoissonAtom_hasSum, seriesRejected, seriesRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨seriesRejected, ?_, rfl, seriesRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1, 0⟩, zeroColumn, oneColumn, ?_⟩
    change augmentedPoissonAtom 1 1 zeroColumn 0 ≠ augmentedPoissonAtom 1 1 oneColumn 0
    rw [zero_response, one_response]
    exact zero_ne_one

def seriesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@augmentedPoissonAtom_hasSum) (Realization seriesSignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference.seriesUnit
  realizationName := ``seriesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨seriesArena⟩
  objectArena := .source ⟨seriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seriesArena ⟨seriesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seriesSignature seriesActual.readout seriesActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev nullSignature : Signature where
  Params := Σ _ : ℕ, ℝ
  State p := State p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def nullActual : Realization nullSignature :=
  realize nullSignature (fun _ ⟨L, N⟩ K => augmentedPoissonAtom L N K 0) (fun e => nomatch e)

def nullRejected : Realization nullSignature :=
  realize nullSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev nullArena : Arena where
  signature := nullSignature
  Law R := ∀ {L : ℕ} {N : ℝ} (hL : 0 < L), 0 < N →
    ∀ (K : State L → ℝ), (∀ x, 0 ≤ K x) → (∀ x, K x ≤ 1) →
    R.readout () ⟨L, N⟩ K = K (⟨0, hL⟩, ⟨0, hL⟩, 0)

private theorem nullRejected_fails : ¬ nullArena.Law nullRejected := by
  intro law
  have h := law (L := 1) (N := 1) (by decide) (by norm_num)
    oneColumn (by simp [oneColumn]) (by simp [oneColumn])
  exact zero_ne_one (show (0 : ℝ) = 1 from h)

def nullFamily : Registration nullArena (type_of% @augmentedPoissonAtom_zero) where
  actual := nullActual
  bridge := Iff.rfl
  variation := ⟨@augmentedPoissonAtom_zero, nullRejected, nullRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨nullRejected, ?_, rfl, nullRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1⟩, zeroColumn, oneColumn, ?_⟩
    change augmentedPoissonAtom 1 1 zeroColumn 0 ≠ augmentedPoissonAtom 1 1 oneColumn 0
    rw [zero_response, one_response]
    exact zero_ne_one

def nullRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@augmentedPoissonAtom_zero) (Realization nullSignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference.nullUnit
  realizationName := ``nullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nullArena⟩
  objectArena := .source ⟨nullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nullArena ⟨nullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize nullSignature nullActual.readout nullActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev errorSignature : Signature where
  Params := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℝ, ℕ
  State p := State p.1 → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def errorActual : Realization errorSignature :=
  realize errorSignature (fun _ ⟨L, N, h, j⟩ K =>
      |augmentedPoissonAtom L (N : ℝ) K ((j : ℝ) * h) -
        1 / physicalPartition L N ((j : ℝ) * h)|) (fun e => nomatch e)

def errorRejected : Realization errorSignature :=
  realize errorSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev errorArena : Arena where
  signature := errorSignature
  Law R := ∀ {L N : ℕ} {h ε : ℝ}, 0 < L → L ≤ N → 0 ≤ h →
    ∀ (q : ℕ) (K : State L → ℝ), (∀ x, 0 ≤ K x) → (∀ x, K x ≤ 1) →
    (∀ j ∈ range (q + 1), R.readout () ⟨L, N, h, j⟩ K ≤ ε) →
    max (-((fwdDiff h)^[q] (fun v => poissonNormalizer L (N : ℝ) v /
        physicalPartition L N v) 0)) 0 /
      (∑ j ∈ range (q + 1), (q.choose j : ℝ) * poissonNormalizer L (N : ℝ) ((j : ℝ) * h)) ≤ ε

private theorem errorRejected_fails : ¬ errorArena.Law errorRejected := by
  intro law
  have h := law (L := 1) (N := 1) (h := 0) (ε := -1)
    (by decide) (by decide) (by norm_num) 0 zeroColumn (by simp [zeroColumn])
    (by simp [zeroColumn]) (by intro j hj; exact le_rfl)
  norm_num [normalizer_one_zero, physical_one_zero] at h

def errorFamily : Registration errorArena (type_of% @augmentedPoisson_allOld_error_lower_bound) where
  actual := errorActual
  bridge := Iff.rfl
  variation := ⟨@augmentedPoisson_allOld_error_lower_bound, errorRejected, errorRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨errorRejected, ?_, rfl, errorRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1, 0, 0⟩, zeroColumn, oneColumn, ?_⟩
    simp only [errorActual, realize, Nat.cast_one, Nat.cast_zero, zero_mul]
    rw [zero_response, one_response, physical_one_zero]
    norm_num

def errorRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@augmentedPoisson_allOld_error_lower_bound) (Realization errorSignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference.errorUnit
  realizationName := ``errorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨errorArena⟩
  objectArena := .source ⟨errorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source errorArena ⟨errorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize errorSignature errorActual.readout errorActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
    definition := none
    coordinates := #[0, 1, 2, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Estimation.SequentialDecisionRisk.PositiveSeriesForwardDifference
