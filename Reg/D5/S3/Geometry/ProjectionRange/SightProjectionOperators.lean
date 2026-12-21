import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProjectionRange.SightProjectionOperators
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Fintype.Card

/-! The longitudinal matrix and the screen it determines. -/

open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section
namespace Reg.D5.S3.Geometry.ProjectionRange.SightProjectionOperators

open _root_.SightProjectionOperators (longitudinal sightline_split)
universe u v

abbrev Parameters := Σ I : Type u, Σ K : Type v, Σ _ : Fintype I, Field K

namespace Parameters
abbrev I (p : Parameters.{u, v}) : Type u := p.1
abbrev K (p : Parameters.{u, v}) : Type v := p.2.1
abbrev finiteIndex (p : Parameters.{u, v}) : Fintype p.I := p.2.2.1
abbrev scalarField (p : Parameters.{u, v}) : Field p.K := p.2.2.2
attribute [instance] finiteIndex scalarField
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := p.I → p.K
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Matrix p.I p.I p.K
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ _ x => longitudinal x) (fun e => nomatch e)

def erased : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open scoped Classical in
abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {K : Type v} [f : Fintype I] [e : DecidableEq I] [k : Field K] (x : I → K),
    let L := R.readout () ⟨I, K, f, k⟩ x
    let P := 1 - L
    let r : ℕ := if SightProjection.squareSum x = 0 then 0 else 1
    (∀ j, P.mulVecLin (SightProjection.basisAxis j) = SightProjection.screenAxis x j) ∧
    Lᵀ = L ∧ Pᵀ = P ∧ L * L = L ∧ P * P = P ∧ L * P = 0 ∧ P * L = 0 ∧ L + P = 1 ∧
    (SightProjection.squareSum x = 0 → L = 0) ∧
    L.rank = r ∧ P.rank = Fintype.card I - r ∧
    L.trace = (r : K) ∧ P.trace = (Fintype.card I : K) - (r : K) ∧
    (SightProjection.squareSum x ≠ 0 →
      LinearMap.range L.mulVecLin = Submodule.span K {x} ∧
      LinearMap.ker P.mulVecLin = Submodule.span K {x})

private def sample : Parameters.{u, v} :=
  ⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance, inferInstance⟩

private def nonzeroSightline : sample.{u, v}.I → sample.{u, v}.K := fun _ => 1

private theorem sample_nonzero :
    SightProjection.squareSum nonzeroSightline.{u, v} ≠ 0 := by
  change (∑ _ : ULift.{u} Unit, (1 : ULift.{v} ℚ) ^ 2) ≠ 0
  simp

private theorem sample_long_ne_zero :
    longitudinal nonzeroSightline.{u, v} ≠ 0 := by
  intro h
  have entry := congrArg (fun m : Matrix sample.{u, v}.I sample.{u, v}.I sample.{u, v}.K =>
    m ⟨()⟩ ⟨()⟩) h
  change (SightProjection.squareSum nonzeroSightline.{u, v})⁻¹ * (1 * 1) = 0 at entry
  exact (inv_ne_zero sample_nonzero) (by simpa using entry)

open scoped Classical in
private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  have hs := @h sample.{u, v}.I sample.{u, v}.K _ _ _ nonzeroSightline.{u, v}
  have hr := hs.2.2.2.2.2.2.2.2.2.1
  change (0 : Matrix sample.{u, v}.I sample.{u, v}.I sample.{u, v}.K).rank =
    if SightProjection.squareSum nonzeroSightline.{u, v} = 0 then 0 else 1 at hr
  simp [sample_nonzero] at hr

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro role
  cases role
  refine ⟨sample.{u, v}, nonzeroSightline.{u, v}, 0, ?_⟩
  intro h
  change longitudinal nonzeroSightline.{u, v} = longitudinal 0 at h
  have hz : (longitudinal (0 : sample.{u, v}.I → sample.{u, v}.K)) = 0 := by
    simp [longitudinal, SightProjection.squareSum]
  exact sample_long_ne_zero (h.trans hz)

def family : Registration arena.{u, v} (type_of% (@sightline_split.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sightline_split.{u, v}, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@sightline_split.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `SightProjectionOperators.sightline_split.__information_unit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.SightProjectionOperators.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => longitudinal x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.SightProjectionOperators
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProjectionRange.SightProjectionOperators
