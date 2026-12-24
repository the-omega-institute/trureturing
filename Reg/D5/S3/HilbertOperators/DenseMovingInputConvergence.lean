import D5.S3.HilbertOperators.DenseMovingInputConvergence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ULift

/-! Registration of pointwise convergence for dense moving-input approximation. -/

set_option autoImplicit false

open Filter Topology

namespace Reg.D5.S3.HilbertOperators.DenseMovingInputConvergence

open _root_.D5.S3.HilbertOperators.DenseMovingInputConvergence
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature.{u+1,u,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun p => p.E) (fun _ => Prop)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p g => readout p g) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,0,0} where
  signature := signature
  Law R :=
    let observe := R.readout ()
    ∀ p : Problem.{u},
      letI := p.field
      letI := p.domain
      letI := p.codomain
      letI := p.domainSpace
      letI := p.codomainSpace
      (∃ C : ℝ, ∀ i, ‖p.R i‖ ≤ C) → Dense p.S →
      (∀ g ∈ p.S, ∃ v : p.I → p.E,
        Tendsto v p.l (𝓝 g) ∧ Tendsto (fun i => p.R i (v i)) p.l (𝓝 (p.T g))) →
      ∀ g, observe p g

-- The witnesses must exist at the same universe as an arbitrary bundled problem.
local instance liftedRealField : NontriviallyNormedField (ULift.{u} ℝ) where
  toNorm := inferInstance
  toField := inferInstance
  toMetricSpace := inferInstance
  dist_eq x y := dist_eq_norm_neg_add x.down y.down
  norm_mul x y := norm_mul x.down y.down
  non_trivial := ⟨⟨2⟩, by change (1 : ℝ) < ‖(2 : ℝ)‖; norm_num⟩

private abbrev sample (T : ULift.{u} ℝ →L[ULift.{u} ℝ] ULift.{u} ℝ) : Problem.{u} where
  K := ULift.{u} ℝ
  E := ULift.{u} ℝ
  F := ULift.{u} ℝ
  I := ULift.{u} Unit
  l := pure ⟨()⟩
  R := fun _ => 0
  T := T
  S := Set.univ

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hb : ∃ C : ℝ, ∀ i, ‖(sample.{u} 0).R i‖ ≤ C := ⟨0, by intro i; simp [sample]⟩
  have hd : Dense (sample.{u} 0).S := dense_univ
  have hg : ∀ g ∈ (sample.{u} 0).S, ∃ v : ULift Unit → ULift ℝ,
      Tendsto v (sample.{u} 0).l (𝓝 g) ∧
      Tendsto (fun i => (sample.{u} 0).R i (v i)) (sample.{u} 0).l
        (𝓝 ((sample.{u} 0).T g)) := by
    intro g _
    exact ⟨fun _ => g, tendsto_const_nhds, by simp [sample]⟩
  exact h (sample.{u} 0) hb hd hg 0

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  let p := sample.{u} (ContinuousLinearMap.id _ _)
  refine ⟨p, 0, 1, ?_⟩
  change readout p 0 ≠ readout p 1
  have h₀ : readout p 0 := by
    change Tendsto (fun _ : ULift.{u} Unit => (0 : ULift.{u} ℝ)) (pure ⟨()⟩) (𝓝 0)
    exact tendsto_const_nhds
  have h₁ : ¬ readout p 1 := by
    intro h
    change Tendsto (fun _ : ULift.{u} Unit => (0 : ULift.{u} ℝ)) (pure ⟨()⟩) (𝓝 1) at h
    exact zero_ne_one (tendsto_const_nhds_iff.mp h)
  intro he
  exact h₁ (he ▸ h₀)

def source : Registration arena.{u} (type_of% @tendsto_of_dense_moving_inputs.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tendsto_of_dense_moving_inputs.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_of_dense_moving_inputs.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.DenseMovingInputConvergence.tendsto_of_dense_moving_inputs.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.DenseMovingInputConvergence.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p g => readout p g) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.DenseMovingInputConvergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.DenseMovingInputConvergence
