import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.ULift
import Mathlib.Algebra.Order.Star.Rat
import Reg.Support.DependentFamily
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source-bound rank observations for paired block splitting, canonical completion,
strict finite half-splits, and doubled translation orbits. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix FiniteAntipodalGram

set_option autoImplicit false

noncomputable section

namespace Linear

-- The index type and coefficient field have independent universes.
set_option linter.checkUnivs false in
private abbrev rankSignature.{i,k} : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ I : Type i, Σ _ : Fintype I, Σ K : Type k, Field K)
    (fun p => Matrix p.1 p.1 p.2.2.1) (fun _ => ℕ)

private def rankActual.{i,k} : Realization rankSignature.{i,k} :=
  realize rankSignature (fun _ p M => letI := p.2.1; letI := p.2.2.2; M.rank)
    (fun a => nomatch a)

private def rankShifted.{i,k} : Realization rankSignature.{i,k} :=
  realize rankSignature (fun _ p M => letI := p.2.1; letI := p.2.2.2; M.rank.succ)
    (fun a => nomatch a)

private local instance liftStar.{k} : StarRing (ULift.{k} ℝ) := starRingOfComm

private local instance liftTrivialStar.{k} : TrivialStar (ULift.{k} ℝ) :=
  ⟨fun _ => rfl⟩

private local instance liftOrdered.{k} : IsStrictOrderedRing (ULift.{k} ℝ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

private abbrev singletonParams.{i,k} : rankSignature.{i,k}.Params :=
  ⟨ULift.{i} Unit, inferInstance, ULift.{k} ℝ, inferInstance⟩

private theorem singleton_rank_ne.{i,k} :
    (1 : Matrix (ULift.{i} Unit) (ULift.{i} Unit) (ULift.{k} ℝ)).rank ≠
      (0 : Matrix (ULift.{i} Unit) (ULift.{i} Unit) (ULift.{k} ℝ)).rank := by
  simp [Matrix.rank_one, Matrix.rank_zero]

set_option linter.checkUnivs false in
private abbrev pairedArena.{i,k} : Arena where
  signature := rankSignature.{i,k}
  Law r := ∀ {I : Type i} [fi : Fintype I] {K : Type k} [f : Field K]
      (_htwo : (2 : K) ≠ 0) (A B : Matrix I I K),
    (fromBlocks A B B A).rank = r.readout () ⟨I, fi, K, f⟩ (A + B) + (A - B).rank

private theorem paired_shift_fails.{i,k} : ¬ pairedArena.{i,k}.Law rankShifted := by
  intro h
  let A : Matrix (ULift.{i} Unit) (ULift.{i} Unit) (ULift.{k} ℝ) := 1
  have htwo : (2 : ULift.{k} ℝ) ≠ 0 := two_ne_zero
  have hshift := h htwo A 0
  change (fromBlocks A 0 0 A).rank = (A + 0).rank.succ + (A - 0).rank at hshift
  have hr := paired_rank htwo A 0
  omega

private theorem paired_rank_dependence.{i,k} :
    ObservationalDependence rankSignature.{i,k} rankActual := by
  intro j
  -- Both matrices occur as A + B with B = 0 in the same legal singleton fiber.
  refine ⟨singletonParams, (1 : Matrix _ _ _) + 0, (0 : Matrix _ _ _) + 0, ?_⟩
  simpa only [rankActual, realize, add_zero] using singleton_rank_ne.{i,k}

private def pairedFamily.{i,k} :
    Registration pairedArena.{i,k} (type_of% @paired_rank.{i,k}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@paired_rank.{i,k}, rankShifted, paired_shift_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ paired_shift_fails
  dependence := paired_rank_dependence

def pairedRankAudit.{i,k} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_rank.{i,k}) (Realization rankSignature.{i,k}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Linear.pairedUnit
  realizationName := ``pairedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairedArena.{i,k}⟩
  objectArena := .source ⟨pairedArena.{i,k}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairedArena.{i,k} ⟨pairedFamily.{i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{i,k} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
    definition := none
    -- The index and scalar types are coordinates. Their dictionaries are captured.
    coordinates := #[0, 2]
    readouts := #[{
      -- The first rank on the right of the equality, with A + B as its state.
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.checkUnivs false in
private abbrev canonicalArena.{i,k} : Arena where
  signature := rankSignature.{i,k}
  Law r := ∀ {I : Type i} [fi : Fintype I] {K : Type k} [f : Field K] [LinearOrder K]
      [IsOrderedRing K] [StarRing K] [TrivialStar K]
      (A : Matrix I I K) (_hC : (contrast A).PosSemidef),
    (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).PosSemidef ∧
      (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).rank =
        min 1 (Fintype.card I) + r.readout () ⟨I, fi, K, f⟩ (contrast A)

private abbrev singletonObservation.{i,k} (a : ULift.{k} ℝ) :
    Matrix (ULift.{i} Unit) (ULift.{i} Unit) (ULift.{k} ℝ) :=
  Matrix.of fun _ _ => a

private theorem singleton_contrast_one.{i,k} :
    contrast (singletonObservation.{i,k} 1) = 1 := by
  ext x y
  rw [Subsingleton.elim y x, Matrix.one_apply_eq]
  change 2 * (1 : ℝ) - 1 = 1
  ring

private theorem singleton_contrast_half.{i,k} :
    contrast (singletonObservation.{i,k} (1 / 2)) = 0 := by
  ext x y
  change 2 * ((1 : ℝ) / 2) - 1 = 0
  rw [← mul_div_assoc, mul_one, div_self two_ne_zero, sub_self]

private theorem singleton_contrast_one_psd.{i,k} :
    (contrast (singletonObservation.{i,k} 1)).PosSemidef := by
  rw [singleton_contrast_one]
  refine PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_one fun x => ?_
  rw [star_trivial, one_mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)

private theorem singleton_contrast_half_psd.{i,k} :
    (contrast (singletonObservation.{i,k} (1 / 2))).PosSemidef :=
  singleton_contrast_half.{i,k}.symm ▸ PosSemidef.zero

private theorem canonical_shift_fails.{i,k} : ¬ canonicalArena.{i,k}.Law rankShifted := by
  intro h
  let A := singletonObservation.{i,k} 1
  have hshift := (h A singleton_contrast_one_psd).2
  change (fromBlocks A (oppositeBlock A) (oppositeBlock A) A).rank =
    min 1 (Fintype.card (ULift.{i} Unit)) + (contrast A).rank.succ at hshift
  have hr := (canonical_completion_psd_rank_all A singleton_contrast_one_psd).2
  omega

private theorem canonical_rank_dependence.{i,k} :
    ObservationalDependence rankSignature.{i,k} rankActual := by
  intro j
  -- These states are contrasts of two observations that both meet the PSD premise.
  refine ⟨singletonParams, contrast (singletonObservation 1),
    contrast (singletonObservation (1 / 2)), ?_⟩
  change (contrast (singletonObservation.{i,k} 1)).rank ≠
    (contrast (singletonObservation.{i,k} (1 / 2))).rank
  rw [singleton_contrast_one, singleton_contrast_half]
  exact singleton_rank_ne

private def canonicalFamily.{i,k} :
    Registration canonicalArena.{i,k} (type_of% @canonical_completion_psd_rank_all.{i,k}) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@canonical_completion_psd_rank_all.{i,k}, rankShifted, canonical_shift_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ canonical_shift_fails
  dependence := canonical_rank_dependence

def canonicalCompletionAudit.{i,k} :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@canonical_completion_psd_rank_all.{i,k}) (Realization rankSignature.{i,k}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Linear.canonicalUnit
  realizationName := ``canonicalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨canonicalArena.{i,k}⟩
  objectArena := .source ⟨canonicalArena.{i,k}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source canonicalArena.{i,k} ⟨canonicalFamily.{i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{i,k} rankActual.readout rankActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
    definition := none
    -- The index and scalar types are coordinates. Their dictionaries are captured.
    coordinates := #[0, 2]
    readouts := #[{
      -- The contrast rank in the second conjunct, with contrast A as its state.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Linear

end

end Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion

namespace Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix FiniteAntipodalGram

set_option autoImplicit false

noncomputable section

private local instance liftStar.{k} : StarRing (ULift.{k} ℚ) := starRingOfComm

private local instance liftTrivialStar.{k} : TrivialStar (ULift.{k} ℚ) := ⟨fun _ => rfl⟩

private local instance liftOrdered.{k} : IsStrictOrderedRing (ULift.{k} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem identity_psd {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*}
    [Field K] [LinearOrder K] [IsOrderedRing K] [StarRing K] [TrivialStar K] :
    (1 : Matrix ι ι K).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_one fun x => ?_
  rw [star_trivial, one_mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

namespace Recovery

set_option linter.checkUnivs false in
private abbrev signature.{i,k} : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ ι : Type i, Σ _ : Fintype ι, Σ K : Type k, Field K)
    (fun p => Matrix p.1 p.1 p.2.2.1) (fun _ => ℕ)

private def actual.{i,k} : Realization signature.{i,k} :=
  realize signature (fun _ p A =>
    letI := p.2.1
    letI := p.2.2.2
    (contrast A).rank) (fun a => nomatch a)

private def erased.{i,k} : Realization signature.{i,k} :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

set_option linter.checkUnivs false in
private abbrev arena.{i,k} : Arena where
  signature := signature.{i,k}
  Law r := ∀ {ι : Type i} [fi : Fintype ι] {K : Type k} [f : Field K]
      [LinearOrder K] [IsOrderedRing K] [StarRing K] [TrivialStar K]
      {A B : Matrix ι ι K}
      (_hlo : ∀ i j, 0 ≤ A i j) (_hhi : ∀ i j, A i j ≤ 1) (_hdiag : ∀ i, A i i = 1),
    (IsCompletion A B ∧ (fromBlocks A B B A).rank ≤ 3) ↔
      B = oppositeBlock A ∧ (contrast A).PosSemidef ∧ r.readout () ⟨ι, fi, K, f⟩ A ≤ 2

private noncomputable def readings.{i,k} :
    Matrix (ULift.{i} (Fin 3)) (ULift.{i} (Fin 3)) (ULift.{k} ℚ) :=
  of fun i j => if i = j then 1 else 1 / 2

private theorem contrast_readings.{i,k} : contrast readings.{i,k} = 1 := by
  classical
  ext i j
  by_cases h : i = j <;> norm_num [contrast, readings, one_apply, h]

private theorem erased_fails.{i,k} : ¬ arena.{i,k}.Law erased := by
  intro law
  let A := readings.{i,k}
  let B := oppositeBlock A
  have hlo (i j : ULift.{i} (Fin 3)) : 0 ≤ A i j := by
    by_cases h : i = j <;> norm_num [A, readings, h]
  have hhi (i j : ULift.{i} (Fin 3)) : A i j ≤ 1 := by
    by_cases h : i = j <;> norm_num [A, readings, h]
  have hdiag (i : ULift.{i} (Fin 3)) : A i i = 1 := by simp [A, readings]
  have hC : (contrast A).PosSemidef := contrast_readings.symm ▸ identity_psd
  have hfalse := (law (A := A) (B := B) hlo hhi hdiag).mpr ⟨rfl, hC, by decide⟩
  have hrank := ((rank_three_completion_recovery_iff hlo hhi hdiag).mp hfalse).2.2
  rw [show contrast A = 1 from contrast_readings, rank_one, Fintype.card_ulift,
    Fintype.card_fin] at hrank
  omega

private theorem dependence.{i,k} : ObservationalDependence signature.{i,k} actual := by
  let ι := ULift.{i} (Fin 3)
  let K := ULift.{k} ℚ
  let ones : Matrix ι ι K := of fun _ _ => 1
  refine fun _ => ⟨⟨ι, inferInstance, K, inferInstance⟩, readings, ones, ?_⟩
  change (contrast readings.{i,k}).rank ≠ (contrast ones).rank
  have hones : contrast ones = vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    norm_num [contrast, ones, vecMulVec_apply]
  rw [contrast_readings, rank_one, Fintype.card_ulift, Fintype.card_fin, hones]
  have hrank := rank_vecMulVec_le (R := K) (fun _ : ι => 1) (fun _ : ι => 1)
  omega

def family.{i,k} :
    Registration arena.{i,k} (type_of% @rank_three_completion_recovery_iff.{i,k}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_three_completion_recovery_iff.{i,k}, erased, erased_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def audit.{i,k} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_three_completion_recovery_iff.{i,k}) (Realization signature.{i,k}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion.Recovery.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion.Recovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{i,k}⟩
  objectArena := .source ⟨arena.{i,k}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{i,k} ⟨family.{i,k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{i,k} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8, functionOperand := false, stateOperand := none, booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recovery

namespace Minimum

private abbrev signature.{k} : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ K : Type k, Σ _ : Field K, Σ _ : K, K)
    (fun p => Matrix (Fin 3) (Fin 3) p.1) (fun _ => ℕ)

private def actual.{k} : Realization signature.{k} :=
  realize signature (fun _ p B' =>
    letI := p.2.1
    let A := halfSplit p.2.2.1 p.2.2.2
    (fromBlocks A B' B' A).rank) (fun a => nomatch a)

private def erased.{k} : Realization signature.{k} :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena.{k} : Arena where
  signature := signature.{k}
  Law r := ∀ {K : Type k} [f : Field K] [LinearOrder K] [IsOrderedRing K]
      [StarRing K] [TrivialStar K] {t d : K} (_ht : 0 < t) (_hd : d ^ 2 < 1 - t),
    let A := halfSplit t d
    let B := oppositeBlock A
    IsCompletion A B ∧ (fromBlocks A B B A).rank = 4 ∧
      ∀ B', IsCompletion A B' → 4 ≤ r.readout () ⟨K, f, t, d⟩ B'

private theorem erased_fails.{k} : ¬ arena.{k}.Law erased := by
  intro law
  let K := ULift.{k} ℚ
  have ht : (0 : K) < 1 / 2 := by norm_num [K]
  have hd : (0 : K) ^ 2 < 1 - 1 / 2 := by norm_num [K]
  obtain ⟨valid, _, lower⟩ := law (t := (1 / 2 : K)) (d := 0) ht hd
  have impossible : 4 ≤ 0 := lower _ valid
  omega

private theorem dependence.{k} : ObservationalDependence signature.{k} actual := by
  let K := ULift.{k} ℚ
  let A : Matrix (Fin 3) (Fin 3) K := halfSplit (1 / 2) 0
  let B := oppositeBlock A
  refine fun _ => ⟨⟨K, inferInstance, (1 / 2 : K), 0⟩, B, 0, ?_⟩
  change (fromBlocks A B B A).rank ≠ (fromBlocks A 0 0 A).rank
  have ht : (0 : K) < 1 / 2 := by norm_num [K]
  have hd : (0 : K) ^ 2 < 1 - 1 / 2 := by norm_num [K]
  obtain ⟨_, hrank, _⟩ := halfSplit_minimum_rank_four (d := 0) ht hd
  have hdet : A.det = 1 / 2 := by norm_num [A, halfSplit, det_fin_three, K]
  have hn : A.det ≠ 0 := by rw [hdet]; norm_num [K]
  have hA : A.rank = 3 := by
    simpa only [Fintype.card_fin] using rank_of_det_ne_zero hn
  rw [show (fromBlocks A B B A).rank = 4 from hrank,
    paired_rank (K := K) (by norm_num [K]), add_zero, sub_zero, hA]
  decide

def family.{k} :
    Registration arena.{k} (type_of% @halfSplit_minimum_rank_four.{k}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@halfSplit_minimum_rank_four.{k}, erased, erased_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def audit.{k} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@halfSplit_minimum_rank_four.{k}) (Realization signature.{k}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion.Minimum.unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion.Minimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k}⟩
  objectArena := .source ⟨arena.{k}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k} ⟨family.{k}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{k} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
    definition := none
    coordinates := #[0, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 12, functionOperand := false, stateOperand := none, booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimum

end

end Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Completion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Group

open LeanInformationAudit Matrix FiniteAntipodalGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u v

/-- Hold the scalar type, field dictionary and sample size fixed when the sampled matrix varies. -/
abbrev Parameters := Σ (F : Type u), Σ (_ : Field F), ℕ

abbrev signature : Signature.{u + 1, u, 0, 0, 0} where
  Params := Parameters.{u}
  State z := Matrix (Fin z.2.2) (Fin z.2.2) z.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ z M => @Matrix.rank _ _ _ _ z.2.1.toCommSemiring M) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {F : Type u} [f : Field F] [LinearOrder F] [IsOrderedRing F]
    [StarRing F] [TrivialStar F] {G : Type v} [AddMonoid G] {r : ℕ} {K : G → G → F}
    (_htranslate : ∀ x y h, K (x + h) (y + h) = K x y)
    (_hnonneg : ∀ x y, 0 ≤ K x y) (_hdiag : ∀ x, K x x = 1)
    (_hgram : ∀ n (v : Fin n → G),
      let M := Matrix.of fun i j => K (v i) (v j)
      M.PosSemidef ∧ R.readout () ⟨F, f, n⟩ M ≤ r)
    {q : G} (_hqq : q + q = 0) (_hzero : K 0 q = 0)
    (p : Fin 3 → G) (_hcomm : ∀ i, q + p i = p i + q) {t d : F}
    (_ht : 0 < t) (_hd : d ^ 2 < 1 - t)
    (_h01 : K (p 0) (p 1) = t) (_h02 : K (p 0) (p 2) = (1 + d) / 2)
    (_h12 : K (p 1) (p 2) = (1 - d) / 2), 4 ≤ r

private def cyclic {F : Type u} [Field F] (x y : ZMod 6) : F :=
  if x = y then 1 else if x + 3 = y then 0 else 1 / 2

private theorem cyclic_translate {F : Type u} [Field F] (x y h : ZMod 6) :
    cyclic (F := F) (x + h) (y + h) = cyclic x y := by
  simp [cyclic, add_right_comm x h (3 : ZMod 6)]

private theorem cyclic_nonneg {F : Type u} [Field F] [LinearOrder F] [IsOrderedRing F]
    (x y : ZMod 6) : 0 ≤ cyclic (F := F) x y := by
  unfold cyclic
  split_ifs <;> norm_num

private def cyclicProbe : Fin 3 → ZMod 6 := ![0, 1, 2]

private def cyclicIndex : (Fin 3 ⊕ Fin 3) ≃ ZMod 6 := finSumFinEquiv

private theorem cyclic_entries {F : Type u} [Field F] [LinearOrder F] [IsOrderedRing F]
    (a b : Fin 3 ⊕ Fin 3) :
    let A := halfSplit (1 / 2 : F) 0
    let B := oppositeBlock A
    cyclic (cyclicIndex a) (cyclicIndex b) = fromBlocks A B B A a b := by
  cases a <;> cases b <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [cyclic, halfSplit, oppositeBlock,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.of_apply] <;> norm_num

private abbrev Scalar := ULift.{u} ℚ
private abbrev Carrier := ULift.{v} (ZMod 6)

local instance : LinearOrder Scalar.{u} := LinearOrder.lift' ULift.down ULift.down_injective

local instance : IsOrderedRing Scalar.{u} :=
  Function.Injective.isOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl

local instance : StarRing Scalar.{u} := starRingOfComm
local instance : TrivialStar Scalar.{u} := ⟨fun _ => rfl⟩

private def kernel (x y : Carrier.{v}) : Scalar.{u} := cyclic x.down y.down

private theorem sampleGram (n : ℕ) (p : Fin n → Carrier.{v}) :
    let M := Matrix.of fun i j => (kernel (p i) (p j) : Scalar.{u})
    M.PosSemidef ∧ M.rank ≤ 4 := by
  dsimp only
  let A := halfSplit (1 / 2 : Scalar.{u}) 0
  let B := oppositeBlock A
  let e := fun i => cyclicIndex.symm (p i).down
  have hmodel := halfSplit_minimum_rank_four (t := (1 / 2 : Scalar.{u})) (d := 0)
    (show (0 : ℚ) < 1 / 2 by norm_num) (show (0 : ℚ) ^ 2 < 1 - 1 / 2 by norm_num)
  have hM : (Matrix.of fun i j => (kernel (p i) (p j) : Scalar.{u})) =
      (fromBlocks A B B A).submatrix e e := by
    apply Matrix.ext
    intro i j
    change cyclic (p i).down (p j).down = fromBlocks A B B A (e i) (e j)
    simpa only [e, Equiv.apply_symm_apply] using cyclic_entries (F := Scalar.{u}) (e i) (e j)
  rw [hM]
  exact ⟨hmodel.1.1.submatrix e, (rank_submatrix_le _ _ _).trans hmodel.2.1.le⟩

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro law
  have impossible := law (F := Scalar.{u}) (G := Carrier.{v}) (r := 0) (K := kernel)
    (fun x y h => cyclic_translate x.down y.down h.down)
    (fun x y => cyclic_nonneg x.down y.down)
    (fun x => by simp [kernel, cyclic])
    (fun n p => ⟨(sampleGram n p).1, Nat.le_refl 0⟩)
    (q := ⟨3⟩) (ULift.down_injective (show (3 : ZMod 6) + 3 = 0 by decide))
    (show cyclic 0 3 = (0 : Scalar.{u}) by simp (config := { decide := true }))
    (fun i => ⟨cyclicProbe i⟩) (fun _ => add_comm _ _) (t := 1 / 2) (d := 0)
    (show (0 : ℚ) < 1 / 2 by norm_num) (show (0 : ℚ) ^ 2 < 1 - 1 / 2 by norm_num)
    (show cyclic 0 1 = (1 / 2 : Scalar.{u}) by
      simp (config := { decide := true }) [cyclic])
    (show cyclic 0 2 = ((1 + 0) / 2 : Scalar.{u}) by
      simp (config := { decide := true }) [cyclic])
    (show cyclic 1 2 = ((1 - 0) / 2 : Scalar.{u}) by
      simp (config := { decide := true }) [cyclic])
  omega

noncomputable def registration : Registration arena.{u,v}
    (type_of% (@FiniteAntipodalGram.rank_ge_four_of_strict_half_split.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@FiniteAntipodalGram.rank_ge_four_of_strict_half_split.{u,v}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let repeated : Fin 2 → Carrier.{v} := ![0, 0]
    let antipodal : Fin 2 → Carrier.{v} := ![0, 3]
    let R : Matrix (Fin 2) (Fin 2) Scalar.{u} :=
      Matrix.of fun i j => kernel (repeated i) (repeated j)
    let A : Matrix (Fin 2) (Fin 2) Scalar.{u} :=
      Matrix.of fun i j => kernel (antipodal i) (antipodal j)
    refine ⟨⟨Scalar.{u}, inferInstance, 2⟩, R, A, ?_⟩
    have hR : R = vecMulVec (fun _ => 1) (fun _ => 1) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [R, repeated, kernel, cyclic, vecMulVec]
    have hA : A = 1 := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp (config := { decide := true }) [A, antipodal, kernel, cyclic]
    have hr : R.rank ≤ 1 := hR.symm ▸ rank_vecMulVec_le _ _
    change R.rank ≠ A.rank
    rw [hA, rank_one, Fintype.card_fin]
    omega

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
    (@FiniteAntipodalGram.rank_ge_four_of_strict_half_split.{u,v})
    (Realization signature.{u}) Unit Unit where
  unitName := `FiniteAntipodalGram.rank_ge_four_of_strict_half_split.__information_unit
  realizationName := `Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Group.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ z M => @Matrix.rank _ _ _ _ z.2.1.toCommSemiring M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion
    definition := none
    coordinates := #[0, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "domain", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.PositiveKernels.AntipodalGramCompletion.Group
