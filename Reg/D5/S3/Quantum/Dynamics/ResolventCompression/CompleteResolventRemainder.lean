import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate
import Reg.Support.DependentFamily
import D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
open private shiftedInverse compression leakage coisometry gram
  from D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

universe h e

abbrev shiftSignature : DependentFamily.Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization shiftSignature :=
  DependentFamily.realize shiftSignature (fun _ _ u => u) (fun a => nomatch a)

def erased : DependentFamily.Realization shiftSignature :=
  DependentFamily.realize shiftSignature (fun _ _ _ => -2) (fun a => nomatch a)

abbrev arena : DependentFamily.Arena where
  signature := shiftSignature
  Law := fun realization =>
    ∀ {𝕜 : Type} {H : Type h} {E : Type e} [RCLike 𝕜]
      [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      (F : H →L[𝕜] E) (S : H →L[𝕜] H) (a u : ℝ),
      coisometry F → IsSelfAdjoint S → 0 < a →
      (RCLike.ofReal a : 𝕜) • (1 : H →L[𝕜] H) ≤ S → 0 ≤ u →
      let R := shiftedInverse S u
      let R_E := shiftedInverse (compression F S) u
      let C := leakage F S
      let J := C.comp R_E
      let D := compression F R - R_E
      D = gram J R ∧ 0 ≤ D ∧
        ‖D‖ ≤ ‖C‖ ^ 2 / (a + realization.readout () () u) ^ 3

abbrev sourceScope := type_of% (@compressed_resolvent_gram_remainder.{h,e})

theorem source_bridge : sourceScope.{h,e} ↔ arena.{h,e}.Law actual := Iff.rfl

/-- A nonzero cross-block coupling makes the norm bound fail when the shift
in the gap is replaced everywhere by minus two. -/
private theorem erased_fails : ¬ arena.{h,e}.Law erased := by
  intro law
  let H := EuclideanSpace ℝ (ULift.{h} (Fin 2))
  let E := EuclideanSpace ℝ (ULift.{e} (Fin 1))
  let i₀ : ULift.{h} (Fin 2) := ⟨0⟩
  let i₁ : ULift.{h} (Fin 2) := ⟨1⟩
  let j : ULift.{e} (Fin 1) := ⟨0⟩
  let x : H := EuclideanSpace.single i₀ 1
  let y : H := EuclideanSpace.single i₁ 1
  let z : E := EuclideanSpace.single j 1
  have hij : i₁ ≠ i₀ := by
    intro eq
    have := congrArg ULift.down eq
    exact (by decide : (1 : Fin 2) ≠ 0) this
  have hxx : ⟪x, x⟫_ℝ = 1 := by
    change ⟪EuclideanSpace.single i₀ (1 : ℝ), EuclideanSpace.single i₀ (1 : ℝ)⟫_ℝ = 1
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, PiLp.single_apply, ite_true]
  have hxy : ⟪x, y⟫_ℝ = 0 := by
    change ⟪EuclideanSpace.single i₀ (1 : ℝ), EuclideanSpace.single i₁ (1 : ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]
    simp [hij.symm]
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  have hz_inner (v : E) : ⟪z, v⟫_ℝ = v j := by
    change ⟪EuclideanSpace.single j (1 : ℝ), v⟫_ℝ = v j
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hzz : ⟪z, z⟫_ℝ = 1 := by
    rw [hz_inner]
    simp [z]
  have hz (v : E) : ⟪z, v⟫_ℝ • z = v := by
    ext i
    have hi : i = j := Subsingleton.elim _ _
    subst i
    rw [hz_inner]
    change v j * z j = v j
    rw [show z j = 1 by simp [z], mul_one]
  let F : H →L[ℝ] E := rankOne ℝ z x
  let S : H →L[ℝ] H := 1 + rankOne ℝ (x + y) (x + y)
  have hFadj : F.adjoint = rankOne ℝ x z := adjoint_rankOne _ _
  have hF : F.comp F.adjoint = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [F, hFadj, comp_apply, rankOne_apply, inner_smul_right, hxx, mul_one,
      one_apply_eq_self] using hz v
  have hpos := isPositive_rankOne_self (𝕜 := ℝ) (x + y)
  have hS : IsSelfAdjoint S := (isPositive_one.add hpos).isSelfAdjoint
  have hfloor : ((1 : ℝ) : ℝ) • (1 : H →L[ℝ] H) ≤ S := by
    change (S - ((1 : ℝ) : ℝ) • (1 : H →L[ℝ] H)).IsPositive
    simpa [S, add_sub_cancel_left] using hpos
  let C := (1 - F.adjoint.comp F).comp (S.comp F.adjoint)
  have hFadjz : F.adjoint z = x := by
    simp only [hFadj, rankOne_apply, hzz, one_smul]
  have hSx : S x = x + (x + y) := by
    simp only [S, add_apply, one_apply_eq_self, rankOne_apply, inner_add_left, hxx, hyx,
      add_zero, one_smul]
  have hFx : F x = z := by simp only [F, rankOne_apply, hxx, one_smul]
  have hFy : F y = 0 := by simp only [F, rankOne_apply, hxy, zero_smul]
  have hC_apply : C z = y := by
    simp only [C, comp_apply, sub_apply, one_apply_eq_self, hFadjz, hSx, map_add, hFx, hFy,
      map_zero, sub_self, sub_zero, zero_add]
  have hC : C ≠ 0 := by
    intro heq
    have hy : y ≠ 0 := by
      intro hy
      have heq := congrArg (fun v : H => v i₁) hy
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [y] using heq)
    exact hy (hC_apply.symm.trans (by simp [heq]))
  have hbad := (@law ℝ H E _ _ _ _ _ _ _ F S 1 0 hF hS zero_lt_one hfloor le_rfl).2.2
  have hnegative : ‖C‖ ^ 2 / (1 + erased.readout () () 0) ^ 3 < 0 := by
    apply div_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hC) _)
    norm_num [erased, DependentFamily.realize]
  exact (not_lt_of_ge ((norm_nonneg _).trans hbad)) hnegative

def family : DependentFamily.Registration arena.{h,e} sourceScope.{h,e} where
  actual := actual
  bridge := source_bridge
  variation := ⟨compressed_resolvent_gram_remainder, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    exact ⟨(), (0 : ℝ), (1 : ℝ), zero_ne_one⟩

set_option linter.style.longLine false in
def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@compressed_resolvent_gram_remainder.{h,e})
      (DependentFamily.Realization shiftSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder.compressed_resolvent_gram_remainder.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize shiftSignature (fun _ _ u => u) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
