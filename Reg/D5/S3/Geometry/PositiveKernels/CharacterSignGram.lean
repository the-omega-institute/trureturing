import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.PositiveKernels.CharacterSignGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Source registrations for the zero locus and the separation criterion. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev TestGroup.{g} := ULift.{g} (ZMod 2 × ZMod 2)

private def phase.{g} (x : TestGroup.{g}) : unitary (Plane 1) :=
  if x.down.1 = 0 then 1 else -1

private def sign.{g} (x : TestGroup.{g}) : ℚ :=
  if x.down.2 = 0 then 1 else -1

private theorem phase_sub.{g} (x y : TestGroup.{g}) : phase (x - y) = phase x / phase y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (if a - c = 0 then 1 else -1 : unitary (Plane 1)) =
    (if a = 0 then 1 else -1) / (if c = 0 then 1 else -1)
  fin_cases a <;> fin_cases c <;> decide +kernel

private theorem sign_sub.{g} (x y : TestGroup.{g}) : sign (x - y) = sign x * sign y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (if b - d = 0 then 1 else -1 : ℚ) =
    (if b = 0 then 1 else -1) * (if d = 0 then 1 else -1)
  fin_cases b <;> fin_cases d <;> decide +kernel

private theorem sign_sq.{g} (x : TestGroup.{g}) : sign x ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

private theorem joint.{g} (x : TestGroup.{g}) (hp : phase x = 1) (hs : sign x = 1) :
    x = 0 := by
  rcases x with ⟨a, b⟩
  change (if a = 0 then 1 else -1 : unitary (Plane 1)) = 1 at hp
  change (if b = 0 then 1 else -1 : ℚ) = 1 at hs
  have ha : a = 0 := by
    by_contra h
    rw [ite_eq_right h] at hp
    exact (by decide +kernel : (-1 : unitary (Plane 1)) ≠ 1) hp
  have hb : b = 0 := by
    by_contra h
    rw [ite_eq_right h] at hs
    norm_num at hs
  subst a
  subst b
  rfl

namespace ZeroLocus

private abbrev Params.{g} :=
  Σ G : Type g, Σ _ : AddGroup G, Σ q : ℚ, Σ _ : ℚ, Σ _ : (G → unitary (Plane q)),
    Σ _ : (G → ℚ), G

private abbrev signature.{g} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g} (fun p => p.1) (fun _ => ℚ)

private def actual.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, group, _, w, χ, σ, x⟩ y =>
    letI := group
    kernel χ σ w x y) (fun e => nomatch e)

private def phaseOnly.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, group, _, _, χ, σ, x⟩ y =>
    letI := group
    kernel χ σ 1 x y) (fun e => nomatch e)

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [group : AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    0 < q → 0 < w → w ≤ 1 → (∀ x, σ x ^ 2 = 1) → ∀ x y,
      R.readout () ⟨G, group, q, w, χ, σ, x⟩ y = 0 ↔
        χ (x - y) = -1 ∧ (w = 1 ∨ σ (x - y) = -1)

private theorem phaseOnly_fails.{g} : ¬ arena.{g}.Law phaseOnly.{g} := by
  intro law
  let axis : TestGroup.{g} := ⟨(1, 0)⟩
  have hz : kernel phase sign 1 axis 0 = 0 :=
    (kernel_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) sign_sq axis 0).2
      ⟨by decide +kernel, Or.inl rfl⟩
  have h := (law (χ := phase) (σ := sign) (w := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) sign_sq axis 0).1 hz
  have hs : sign (axis - 0) = 1 := by decide +kernel
  rw [hs] at h
  norm_num at h

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  let both : TestGroup.{g} := ⟨(1, 1)⟩
  refine ⟨⟨TestGroup.{g}, inferInstance, 1, 1 / 2, phase, sign, both⟩, 0, both, ?_⟩
  change kernel phase sign (1 / 2) both 0 ≠ kernel phase sign (1 / 2) both both
  have hz : kernel phase sign (1 / 2) both 0 = 0 :=
    (kernel_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) sign_sq both 0).2
      ⟨by decide +kernel, Or.inr (by decide +kernel)⟩
  have hd : kernel phase sign (1 / 2) both both = 1 := by decide +kernel
  rw [hz, hd]
  norm_num

private def family.{g} : Registration arena.{g} (type_of% @kernel_eq_zero_iff.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@kernel_eq_zero_iff.{g}, phaseOnly.{g}, phaseOnly_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual phaseOnly
    phaseOnly_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_eq_zero_iff.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.ZeroLocus.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroLocus

namespace Separation

private abbrev Params.{g} := Σ G : Type g, G → ℚ

private abbrev signature.{g} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g} (fun p => p.1) (fun _ => ℚ)

private def actual.{g} : Realization signature.{g} :=
  realize signature (fun _ ⟨_, σ⟩ x => σ x) (fun e => nomatch e)

private def ignoreSign.{g} : Realization signature.{g} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena.{g} : Arena where
  signature := signature.{g}
  Law R := ∀ {G : Type g} [AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ},
    (∀ x y, χ (x - y) = χ x / χ y) →
    (∀ x y, σ (x - y) = σ x * σ y) →
    (∀ x, σ x ^ 2 = 1) → 0 < q → 0 < w → w ≤ 1 →
    (IsGramKernel 4 (kernel χ σ w) ↔
      ∀ x, χ x = 1 → (w = 1 ∨ R.readout () ⟨G, σ⟩ x = 1) → x = 0)

private theorem ignoreSign_fails.{g} : ¬ arena.{g}.Law ignoreSign.{g} := by
  intro law
  have certificate : IsGramKernel 4 (kernel phase.{g} sign (1 / 2)) :=
    (isGramKernel_iff phase_sub sign_sub sign_sq (by norm_num) (by norm_num) (by norm_num)).2
      (fun x hp hs => joint x hp (hs.resolve_left (by norm_num)))
  let axis : TestGroup.{g} := ⟨(0, 1)⟩
  have h := (law (χ := phase) (σ := sign) (w := 1 / 2) phase_sub sign_sub sign_sq
    (by norm_num) (by norm_num) (by norm_num)).1 certificate axis (by decide +kernel) (Or.inr rfl)
  exact (by decide +kernel : axis ≠ 0) h

private theorem dependence.{g} : ObservationalDependence signature.{g} actual.{g} := by
  intro _
  refine ⟨⟨TestGroup.{g}, sign⟩, 0, ⟨(0, 1)⟩, ?_⟩
  change sign (0 : TestGroup.{g}) ≠ sign (⟨(0, 1)⟩ : TestGroup.{g})
  decide +kernel

private def family.{g} : Registration arena.{g} (type_of% @isGramKernel_iff.{g}) where
  actual := actual.{g}
  bridge := Iff.rfl
  variation := ⟨@isGramKernel_iff.{g}, ignoreSign.{g}, ignoreSign_fails.{g}⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual ignoreSign
    ignoreSign_fails
  dependence := dependence.{g}

def audit.{g} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGramKernel_iff.{g}) (Realization signature.{g}) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration.Separation.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g}⟩
  objectArena := .source ⟨arena.{g}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g} ⟨family.{g}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "body", "domain", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Separation
end
end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramLocusRegistration

/-! Source-bound observation of rank for the finite character-sign Gram sample. A
sample can repeat one point five times, so counting sample indices is an invalid
replacement for observing the dimension of the column space. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram

set_option autoImplicit false

noncomputable section

-- The carrier and its finite index type have independent universes.
set_option linter.checkUnivs false in
private abbrev Params.{g,i} := Σ G : Type g, Σ _ : AddGroup G, Σ q : ℚ, Σ _ : ℚ,
  Σ _ : (G → unitary (Plane q)), Σ _ : (G → ℚ), Σ ι : Type i, Fintype ι

set_option linter.checkUnivs false in
private abbrev signature.{g,i} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g,i}
    (fun p => p.2.2.2.2.2.2.1 → p.1) (fun _ => ℕ)

private def actual.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, group, _, w, χ, σ, _, finite⟩ v =>
    letI := group
    letI := finite
    (Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)).rank) (fun a => nomatch a)

private def sampleCount.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, _, _, _, _, ι, finite⟩ _ =>
    @Fintype.card ι finite) (fun a => nomatch a)

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} [AddGroup G] {q w : ℚ}
      {χ : G → unitary (Plane q)} {σ : G → ℚ}
      (_hχ : ∀ x y, χ (x - y) = χ x / χ y)
      (_hσ : ∀ x y, σ (x - y) = σ x * σ y)
      (_hq : 0 ≤ q) (_hw : 0 ≤ w) (_hw₁ : w ≤ 1)
      {ι : Type i} [f : Fintype ι] (v : ι → G),
    let M := Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)
    M.PosSemidef ∧ R.readout () ⟨G, inferInstance, q, w, χ, σ, ι, f⟩ v ≤ 4

private theorem sampleCount_fails.{g,i} : ¬ arena.{g,i}.Law sampleCount := by
  intro law
  let χ : ULift.{g} ℤ → unitary (Plane 0) := fun _ => 1
  let σ : ULift.{g} ℤ → ℚ := fun _ => 1
  have h := law (χ := χ) (σ := σ) (w := 0) (by simp [χ]) (by simp [σ])
    le_rfl le_rfl zero_le_one (fun _ : ULift.{i} (Fin 5) => 0)
  have hcount : Fintype.card (ULift.{i} (Fin 5)) ≤ 4 := h.2
  have impossible : 5 ≤ 4 := by simpa only [Fintype.card_ulift, Fintype.card_fin] using hcount
  exact (by decide : ¬ 5 ≤ 4) impossible

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  classical
  intro j
  let G := ULift.{g} (ZMod 2)
  let I := ULift.{i} (Fin 2)
  let χ : G → unitary (Plane 0) := fun _ => 1
  let σ : G → ℚ := fun x => if x.down = 0 then 1 else -1
  let repeatPoint : I → G := fun _ => 0
  let distinctPoints : I → G := fun k => if k.down = 0 then 0 else 1
  let gram (v : I → G) : Matrix I I ℝ :=
    Matrix.of fun j k => (kernel χ σ 0 (v j) (v k) : ℝ)
  refine ⟨⟨G, inferInstance, 0, 0, χ, σ, I, inferInstance⟩, repeatPoint, distinctPoints, ?_⟩
  change (gram repeatPoint).rank ≠ (gram distinctPoints).rank
  have hrepeat : gram repeatPoint = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    change ((kernel χ σ 0 0 0 : ℚ) : ℝ) = 1 * 1
    norm_num [kernel, σ]
  have hdistinct : gram distinctPoints = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : G).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, σ, hneg]
  rw [hrepeat, hdistinct, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]
  exact ne_of_lt (lt_of_le_of_lt (Matrix.rank_vecMulVec_le _ _) (by decide))

private def family.{g,i} : Registration arena.{g,i} (type_of% @kernel_gram.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@kernel_gram.{g,i}, sampleCount, sampleCount_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ sampleCount_fails
  dependence := dependence

def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kernel_gram.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 2, 3, 4, 5, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramRankRegistration

/-! Source-bound observation of the dimension of the sampled active feature span. -/

namespace Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram
namespace CharacterGramExactRegistration

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Omega.Geometry.FixedCarrierGramRank
open Omega.Geometry.FixedCarrierGramRank.CharacterGram

set_option autoImplicit false

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params.{g,i} := Σ G : Type g, Σ _ : Type i, Σ q : ℚ, Σ _ : ℚ,
  Σ _ : (G → unitary (Plane q)), G → ℚ

set_option linter.checkUnivs false in
private abbrev signature.{g,i} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{g,i}
    (fun p => p.2.1 → p.1) (fun _ => ℕ)

private def actual.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, q, w, χ, σ⟩ v =>
    Module.finrank ℝ
      (Submodule.span ℝ (activeFeatures (sampleFeatures χ σ v) (featureWeights q w))))
    (fun a => nomatch a)

private def activeIndices {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ) :
    Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun k => c k ≠ 0 ∧ f k ≠ 0

private def activeIndexCount.{g,i} : Realization signature.{g,i} :=
  realize signature (fun _ ⟨_, _, q, w, χ, σ⟩ v =>
    (activeIndices (sampleFeatures χ σ v) (featureWeights q w)).card) (fun a => nomatch a)

set_option linter.checkUnivs false in
private abbrev arena.{g,i} : Arena where
  signature := signature.{g,i}
  Law R := ∀ {G : Type g} {ι : Type i} [AddGroup G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ},
    (∀ x y, χ (x - y) = χ x / χ y) → (∀ x y, σ (x - y) = σ x * σ y) →
    0 ≤ q → 0 ≤ w → w ≤ 1 → ∀ v : ι → G,
    (Matrix.of fun j k => (kernel χ σ w (v j) (v k) : ℝ)).rank =
      R.readout () ⟨G, ι, q, w, χ, σ⟩ v

private abbrev phase.{g} : ULift.{g} (ZMod 2) → unitary (Plane 3) := fun _ => 1

private def parity.{g} (x : ULift.{g} (ZMod 2)) : ℚ := if x.down = 0 then 1 else -1

private theorem phase_sub.{g} (x y : ULift.{g} (ZMod 2)) :
    phase (x - y) = phase x / phase y := by simp [phase]

private theorem parity_sub.{g} (x y : ULift.{g} (ZMod 2)) :
    parity (x - y) = parity x * parity y := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  fin_cases x <;> fin_cases y <;> decide +kernel

private abbrev repeatPoint.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) := fun _ => 1

private def distinctPoints.{g,i} : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2) :=
  fun k => if k.down = 0 then 0 else 1

private abbrev gram.{g,i} (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
    Matrix (ULift.{i} (Fin 2)) (ULift.{i} (Fin 2)) ℝ :=
  Matrix.of fun j k => (kernel phase parity 0 (v j) (v k) : ℝ)

private theorem repeat_rank.{g,i} : (gram repeatPoint.{g,i}).rank = 1 := by
  let e : ULift.{i} (Fin 1) → ULift.{i} (Fin 2) := fun _ => ⟨0⟩
  have hentry (a b : ULift.{i} (Fin 2)) : gram repeatPoint.{g,i} a b = 1 := by
    change (kernel phase parity 0 (1 : ULift.{g} (ZMod 2)) 1 : ℝ) = 1
    norm_num [kernel, parity]
  have houter : gram repeatPoint.{g,i} = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext a b
    rw [hentry, Matrix.vecMulVec_apply, one_mul]
  have hminor : (gram repeatPoint.{g,i}).submatrix e e = 1 := by
    ext a b
    rw [Matrix.submatrix_apply, hentry, Matrix.one_apply]
    simp [Subsingleton.elim a b]
  apply le_antisymm
  · rw [houter]
    exact Matrix.rank_vecMulVec_le _ _
  · simpa only [hminor, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin] using
      (gram repeatPoint.{g,i}).rank_submatrix_le e e

private theorem distinct_rank.{g,i} : (gram distinctPoints.{g,i}).rank = 2 := by
  have hmatrix : gram distinctPoints.{g,i} = 1 := by
    ext ⟨a⟩ ⟨b⟩
    rw [Matrix.one_apply]
    have hneg : (-1 : ULift.{g} (ZMod 2)).down ≠ 0 := by decide +kernel
    fin_cases a <;> fin_cases b <;> norm_num [gram, distinctPoints, kernel, parity, hneg]
  rw [hmatrix, Matrix.rank_one, Fintype.card_ulift, Fintype.card_fin]

private theorem repeat_active_count.{g,i} :
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint = 2 := by
  classical
  change (activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
    (featureWeights 3 0)).card = 2
  have hsupport : activeIndices (sampleFeatures phase.{g} parity repeatPoint.{g,i})
      (featureWeights 3 0) = ({0, 3} : Finset (Fin 4)) := by
    ext k
    simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases k <;> norm_num [featureWeights, Matrix.cons_val]
    all_goals
      intro h
      have hval := congrFun h (⟨0⟩ : ULift.{i} (Fin 2))
      norm_num [sampleFeatures, Matrix.cons_val, repeatPoint, parity] at hval
  rw [hsupport]
  decide

private theorem count_fails.{g,i} : ¬ arena.{g,i}.Law activeIndexCount := by
  intro law
  have bad := law phase_sub parity_sub (by norm_num : (0 : ℚ) ≤ 3) le_rfl zero_le_one
    repeatPoint.{g,i}
  change (gram repeatPoint.{g,i}).rank =
    activeIndexCount.{g,i}.readout ()
      ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ repeatPoint at bad
  rw [repeat_rank, repeat_active_count] at bad
  exact (by decide : (1 : ℕ) ≠ 2) bad

private theorem dependence.{g,i} : ObservationalDependence signature.{g,i} actual := by
  intro _
  refine ⟨⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩,
    repeatPoint, distinctPoints, ?_⟩
  have exactRank (v : ULift.{i} (Fin 2) → ULift.{g} (ZMod 2)) :
      (gram v).rank = actual.{g,i}.readout ()
        ⟨ULift.{g} (ZMod 2), ULift.{i} (Fin 2), 3, 0, phase, parity⟩ v :=
    rank_eq_finrank_activeFeatures phase_sub parity_sub (by norm_num) le_rfl zero_le_one v
  rw [← exactRank repeatPoint, ← exactRank distinctPoints, repeat_rank, distinct_rank]
  exact (by decide : (1 : ℕ) ≠ 2)

private def family.{g,i} : Registration arena.{g,i}
    (type_of% @rank_eq_finrank_activeFeatures.{g,i}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rank_eq_finrank_activeFeatures.{g,i}, activeIndexCount, count_fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ count_fails
  dependence := dependence

private def audit.{g,i} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rank_eq_finrank_activeFeatures.{g,i}) (Realization signature.{g,i}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram.CharacterGramExactRegistration.unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{g,i}⟩
  objectArena := .source ⟨arena.{g,i}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{g,i} ⟨family.{g,i}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{g,i} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.PositiveKernels.CharacterSignGram
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end CharacterGramExactRegistration
end Reg.D5.S3.Geometry.PositiveKernels.CharacterSignGram
