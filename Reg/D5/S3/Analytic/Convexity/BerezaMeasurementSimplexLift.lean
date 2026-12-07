import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift
import Reg.Support.DependentFamily
import Mathlib.Tactic.FinCases

/-!
# Dependence on the outcomes in strict scalability
-/

namespace Reg.D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift

open _root_.Bereza38446
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Module
open scoped BigOperators InnerProductSpace

universe u

abbrev signature : Signature where
  Params := Σ _ : ℕ, Type u
  State p := Fin p.1 → p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Fin p.1 → p.2
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ ψ => ψ) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ ψ i => ψ ⟨0, Nat.zero_lt_of_lt i.isLt⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (S : Set H) (ψ : Fin n → H) (c : Fin n → ℝ),
    Measurement S ψ c → Submodule.span ℝ (Set.range ψ) = ⊤ → finrank ℝ H + 1 < n →
    (StrictSTight (r.readout () ⟨n, H⟩ ψ) ↔ Nonempty (SimplexLift ψ c))

private def outcomes : Fin 3 → ℝ := ![0, 1, -1]
private noncomputable def weights : Fin 3 → ℝ := fun _ => 1 / 3
private def stateInterval : Set ℝ := Set.Icc (-1) 1

private theorem measurement : Measurement stateInterval outcomes weights := by
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [stateInterval, interior_Icc]
  · intro i x hx
    have hl : (-1 : ℝ) ≤ x := hx.1
    have hu : x ≤ (1 : ℝ) := hx.2
    change -1 ≤ ⟪outcomes i, x⟫_ℝ
    fin_cases i <;> norm_num [outcomes, RCLike.inner_apply] <;> linarith
  · intro i
    norm_num [weights]
  · norm_num [weights, Fin.sum_univ_succ]
  · norm_num [weights, outcomes, Fin.sum_univ_succ, smul_eq_mul]

private theorem spans : Submodule.span ℝ (Set.range outcomes) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ (Set.range outcomes) :=
    Submodule.subset_span ⟨1, rfl⟩
  simpa only [smul_eq_mul, mul_one] using
    (Submodule.span ℝ (Set.range outcomes)).smul_mem x h1

private theorem strict : StrictSTight outcomes := by
  refine ⟨fun _ => 1, 2, fun _ => by norm_num, by norm_num, fun x => ?_⟩
  norm_num [outcomes, Fin.sum_univ_succ, RCLike.inner_apply, smul_eq_mul]
  ring

private noncomputable instance liftedInner : InnerProductSpace ℝ (ULift.{u} ℝ) where
  inner x y := ⟪x.down, y.down⟫_ℝ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private noncomputable def lower : ULift.{u} ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.ulift ℝ ℝ

private noncomputable def liftedOutcomes : Fin 3 → ULift.{u} ℝ :=
  fun i => lower.symm (outcomes i)

private noncomputable def liftedBody : Set (ULift.{u} ℝ) := lower ⁻¹' stateInterval

private theorem liftedMeasurement : Measurement liftedBody.{u} liftedOutcomes.{u} weights := by
  refine ⟨lower.toHomeomorph.isCompact_preimage.mpr measurement.compact,
    measurement.convex.linear_preimage lower.toLinearEquiv.toLinearMap, ?_, ?_,
    measurement.positive, measurement.normalized, ?_⟩
  · change (0 : ULift.{u} ℝ) ∈ interior (lower.toHomeomorph ⁻¹' stateInterval)
    rw [← lower.toHomeomorph.preimage_interior]
    exact measurement.zero_interior
  · intro i x hx
    exact measurement.dual i x.down hx
  · apply lower.injective
    simp only [map_sum, map_smul, map_zero, liftedOutcomes, LinearIsometryEquiv.apply_symm_apply]
    exact measurement.closure

private theorem liftedSpans : Submodule.span ℝ (Set.range liftedOutcomes.{u}) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let W := Submodule.span ℝ (Set.range liftedOutcomes.{u})
  have h1 : lower.symm 1 ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hx := W.smul_mem (lower x) h1
  rw [← map_smul, smul_eq_mul, mul_one, LinearIsometryEquiv.symm_apply_apply] at hx
  exact hx

private theorem liftedStrict : StrictSTight liftedOutcomes.{u} := by
  obtain ⟨s, A, hs, hA, hframe⟩ := strict
  refine ⟨s, A, hs, hA, fun x => lower.injective ?_⟩
  simp only [map_sum, map_smul, liftedOutcomes, LinearIsometryEquiv.apply_symm_apply]
  exact hframe x.down

private theorem erased_law : ¬ arena.Law erased.{u} := by
  intro h
  have hn : finrank ℝ (ULift.{u} ℝ) + 1 < 3 := by rw [finrank_ulift]; norm_num
  have hlift := (nonminimal_strictSTightIC_iff_simplexLift
    liftedBody liftedOutcomes weights liftedMeasurement liftedSpans hn).mp liftedStrict
  obtain ⟨s, A, _, hA, hframe⟩ :=
    (h liftedBody liftedOutcomes weights liftedMeasurement liftedSpans hn).mpr hlift
  have he := congrArg lower (hframe (lower.symm 1))
  have hz (i : Fin 3) : erased.readout () ⟨3, ULift.{u} ℝ⟩ liftedOutcomes i = 0 := by
    change lower.symm (outcomes 0) = 0
    rw [show outcomes 0 = 0 from rfl, map_zero]
  simp only [hz, inner_zero_right, mul_zero, map_sum, map_smul, map_zero, Finset.sum_const_zero,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one] at he
  exact hA.ne' he.symm

private theorem actual_dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨⟨3, ULift.{u} ℝ⟩, liftedOutcomes, fun _ => 0, ?_⟩
  intro he
  have h := congrArg lower (congrFun he 1)
  simp only [actual, realize, liftedOutcomes, LinearIsometryEquiv.apply_symm_apply, map_zero] at h
  exact one_ne_zero h

def source_registration :
    Registration arena.{u} (type_of% @nonminimal_strictSTightIC_iff_simplexLift.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonminimal_strictSTightIC_iff_simplexLift, erased, erased_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨erased, fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nonminimal_strictSTightIC_iff_simplexLift.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift.unit
  realizationName := `Reg.D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ ψ => ψ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Analytic.Convexity.BerezaMeasurementSimplexLift
