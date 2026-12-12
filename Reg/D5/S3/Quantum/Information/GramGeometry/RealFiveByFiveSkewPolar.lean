import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical.SkewBlock (Four)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.PolarCommuting
  (skewPart)
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.RetainedSkew
  (singular_caps_of_adapted_slice)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.RetainedSkew

noncomputable section

private abbrev E₅ := EuclideanSpace ℝ (Fin 5)
private abbrev Mat₄ := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- The false role is the full skew block cap. The true role is the lower-left block cap. -/
private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ value ceiling => value ≤ ceiling) (fun e => nomatch e)

private def shifted (i : Bool) : Realization signature :=
  realize signature (fun j _ value ceiling =>
    if j = i then value + 2 ≤ ceiling else value ≤ ceiling) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (a : E₅) (_ha : ‖a‖ = 1)
    (A : E₅ →ₗ[ℝ] Mat₄) (_hcap : ∀ q x, ‖(A q).toEuclideanLin x‖ ≤ ‖q‖ * ‖x‖)
    (e : Four ≃ Fin 4) (U : Mat₄) (_hU : Uᵀ * U = 1) (L R : Mat₂),
    let B : Matrix Four Four ℝ := fromBlocks 0 (-Lᵀ) L R
    skewPart A a = U * reindex e e B * Uᵀ →
      model.readout false () (B.toEuclideanLin.singularValues 0) 1 ∧
      model.readout true () (L.toEuclideanLin.singularValues 0) 1

/-- The zero map supplies an adapted slice satisfying every source premise. -/
private theorem shifted_fails (i : Bool) : ¬ arena.Law (shifted i) := by
  intro law
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hcap : ∀ (q : E₅) (x : EuclideanSpace ℝ (Fin 4)),
      ‖((0 : E₅ →ₗ[ℝ] Mat₄) q).toEuclideanLin x‖ ≤ ‖q‖ * ‖x‖ := by
    simpa only [LinearMap.zero_apply, map_zero, norm_zero] using
      fun q x => mul_nonneg (norm_nonneg q) (norm_nonneg x)
  have h := law (b 0) (b.norm_eq_one 0) 0 hcap finSumFinEquiv 1
    (by simp) 0 0 (by simp [skewPart, fromBlocks_zero])
  have hfull : (shifted i).readout false () 0 1 := by
    simpa only [transpose_zero, neg_zero, fromBlocks_zero, map_zero,
      LinearMap.singularValues_zero, Finsupp.zero_apply] using h.1
  have hlower : (shifted i).readout true () 0 1 := by
    simpa only [map_zero, LinearMap.singularValues_zero, Finsupp.zero_apply] using h.2
  cases i
  · norm_num [shifted, realize] at hfull
  · norm_num [shifted, realize] at hlower

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨shifted i, ?_, ?_, shifted_fails i⟩
    · intro j hj
      funext p value ceiling
      simp [actual, shifted, realize, hj]
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (2 : ℝ), ?_⟩
  intro eq
  have h : (2 : ℝ) ≤ 1 := Eq.mp (congrFun eq 1) (by norm_num : (0 : ℝ) ≤ 1)
  norm_num at h

def source : Registration arena (type_of% @singular_caps_of_adapted_slice) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨singular_caps_of_adapted_slice, shifted false, shifted_fails false⟩
  sensitivity := sensitivity
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@singular_caps_of_adapted_slice) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.RetainedSkew.singular_caps_of_adapted_slice.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.RetainedSkew.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ value ceiling => value ≤ ceiling) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "fn", "arg", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "arg", "fn", "fn"]
        stateBinder := 0
        functionOperand := true
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewPolar.RetainedSkew
