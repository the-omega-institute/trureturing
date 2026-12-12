import D5.S3.HilbertOperators.TransportedResidualGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace Reg.D5.S3.HilbertOperators.TransportedResidualGram

open _root_.D5.S3.HilbertOperators.TransportedResidualGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u
noncomputable section

private abbrev signature : Signature.{u+1,u,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun p => ℕ × ℝ × IntervalInput p × IntervalInput p) (fun _ => ℂ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p q => readout p q) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,u,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u},
      let observe := R.readout () p
      (∀ n s r t, s ≤ r → r ≤ t → ∀ x,
        p.U n t r (p.U n r s x) = p.U n t s x) →
      (∀ n s t, s ≤ t → ∀ x y, ⟪p.U n t s x,p.U n t s y⟫_ℂ = ⟪x,y⟫_ℂ) →
      (∀ s t, s ≤ t → ∀ x y,
        Tendsto (fun n => ⟪x,p.U n t s y⟫_ℂ) atTop (𝓝 ⟪x,p.V t s y⟫_ℂ)) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.V t r (p.V r s x) = p.V t s x) →
      (∀ s r t, s ≤ r → r ≤ t → ∀ x, p.R t s x =
        p.R r s x + p.R t r (p.V r s x)) →
      (∀ s t, s ≤ t → ∀ x, ‖p.V t s x‖^2 + ‖p.R t s x‖^2 = ‖x‖^2) →
      (∀ s t r v, s ≤ t → t ≤ r → r ≤ v → ∀ x y,
        ⟪p.R t s x,p.R v r y⟫_ℂ = 0) →
      (∀ b s t, s ≤ b → t ≤ b → ∀ x y,
        Tendsto (fun n => ⟪p.U n b t x,p.U n b s y⟫_ℂ) atTop
          (𝓝 (⟪p.V b t x,p.V b s y⟫_ℂ + ⟪p.R b t x,p.R b s y⟫_ℂ))) ∧
      (∀ b s t r v, s ≤ t → t ≤ b → r ≤ v → v ≤ b → ∀ x y,
        Tendsto (fun n => observe (n,b,(s,t,x),(r,v,y))) atTop
          (𝓝 ⟪p.R t s x,p.R v r y⟫_ℂ)) ∧
      (∀ b s t, s ≤ t → t ≤ b → ∀ x y,
        Tendsto (fun n => ⟪y,p.U n b s x - p.U n b t (p.V t s x)⟫_ℂ) atTop (𝓝 0)) ∧
      (∀ n b s r t, s ≤ r → r ≤ t → t ≤ b → ∀ x,
        p.U n b s x - p.U n b t (p.V t s x) =
          (p.U n b s x - p.U n b r (p.V r s x)) +
          (p.U n b r (p.V r s x) - p.U n b t (p.V t r (p.V r s x)))) ∧
      (∀ b s t r v, s ≤ t → t ≤ r → r ≤ v → v ≤ b → ∀ x y,
        Tendsto (fun n => observe (n,b,(s,t,x),(r,v,y))) atTop (𝓝 0))

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)

private noncomputable def sampleU (n : ℕ) (t s : ℝ) : E.{u} →L[ℂ] E.{u} := by
  classical
  exact if n = 0 ∧ ¬ (t = 0 ↔ s = 0) then
    -(ContinuousLinearMap.id ℂ E.{u}) else ContinuousLinearMap.id ℂ E.{u}

private abbrev sample : Problem.{u} where
  H := E.{u}
  K := E.{u}
  U := sampleU
  V := fun _ _ => ContinuousLinearMap.id ℂ E.{u}
  R := fun _ _ => 0

private theorem sample_comp (n : ℕ) (s r t : ℝ) (x : E.{u}) :
    sampleU n t r (sampleU n r s x) = sampleU n t s x := by
  classical
  by_cases hn : n = 0 <;> by_cases hs : s = 0 <;> by_cases hr : r = 0 <;>
    by_cases ht : t = 0 <;> simp [sampleU, hn, hs, hr, ht]

private theorem sample_iso (n : ℕ) (s t : ℝ) (x y : E.{u}) :
    ⟪sampleU n t s x,sampleU n t s y⟫_ℂ = ⟪x,y⟫_ℂ := by
  classical
  by_cases hn : n = 0 ∧ ¬ (t = 0 ↔ s = 0) <;> simp [sampleU, hn]

private theorem sample_limit (s t : ℝ) (x y : E.{u}) :
    Tendsto (fun n => ⟪x,sampleU n t s y⟫_ℂ) atTop (𝓝 ⟪x,y⟫_ℂ) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [sampleU, show n ≠ 0 by omega]

private def initial : E.{u} :=
  WithLp.toLp 2 (fun _ : ULift.{u} Unit => (1 : ℂ))

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hb := h sample.{u}
    (by intro n s r t _ _ x; exact sample_comp n s r t x)
    (by intro n s t _ x y; exact sample_iso n s t x y)
    (by intro s t _ x y; exact sample_limit s t x y)
    (by intro s r t _ _ x; rfl)
    (by intro s r t _ _ x; simp)
    (by intro s t _ x; simp)
    (by intro s t r v _ _ _ x y; simp)
  have hz := hb.2.1 0 0 0 0 0 le_rfl le_rfl le_rfl le_rfl 0 0
  change Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 ⟪(0 : E.{u}),0⟫_ℂ) at hz
  simp only [inner_zero_left] at hz
  have he := tendsto_nhds_unique hz tendsto_const_nhds
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, (0,1,(0,1,0),(0,1,initial.{u})),
    (0,1,(0,1,initial.{u}),(0,1,initial.{u})), ?_⟩
  change readout sample.{u} (0,1,(0,1,0),(0,1,initial.{u})) ≠
    readout sample.{u} (0,1,(0,1,initial.{u}),(0,1,initial.{u}))
  have hn : -initial.{u} - initial.{u} ≠ 0 := by
    intro h
    have hz := congrArg (fun z : E.{u} => z (ULift.up ())) h
    norm_num [initial] at hz
  simp [readout, sample, sampleU]
  have hp : 0 < ‖-initial.{u} - initial.{u}‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hn) 2
  exact_mod_cast (ne_of_lt hp)

def source : Registration arena.{u} (type_of% @transported_residual_gram.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@transported_residual_gram.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@transported_residual_gram.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.TransportedResidualGram.transported_residual_gram.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.TransportedResidualGram.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => readout p q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.TransportedResidualGram
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.TransportedResidualGram
