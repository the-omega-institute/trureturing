import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime

open _root_.D5.S3.Combinatorics.Graph.Graphon
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter MeasureTheory Set
open scoped Topology unitInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ → ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ f => decide (Tendsto f atTop (𝓝 1))) (fun e => nomatch e)

def zeroLimit : Realization signature :=
  realize signature (fun _ _ f => decide (Tendsto f atTop (𝓝 0))) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (W : I → I → I) (hSym : ∀ x y, W x y = W y x),
      AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume) →
      KernelConnected volume (graphonKernel W) →
      Tendsto (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t} / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) →
      ∀ K : ℕ, 2 ≤ K →
        R.readout () () (fun n => (graphonCommonLaw n).real (paperHittingAgreement W hSym K)) = true

private theorem zeroLimit_rejected : ¬ arena.Law zeroLimit := by
  let W : I → I → I := fun _ _ => 1
  have hSym : ∀ x y, W x y = W y x := fun _ _ => rfl
  have hm : AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume) :=
    measurable_const.aemeasurable
  have hc : KernelConnected volume (graphonKernel W) := by
    intro A hA hleft hright
    change 0 < ∫ _ in A ×ˢ Aᶜ, (1 : ℝ) ∂((volume : Measure I).prod volume)
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod]
    exact ENNReal.toReal_pos (mul_ne_zero hleft.ne' hright.ne')
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have htail : Tendsto (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t} / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
    filter_upwards [hlt] with t ht
    have hdeg (x : I) : graphonDegree volume W x = 1 := by simp [graphonDegree, W]
    simp [hdeg, not_le_of_gt ht]
  intro h
  have h₀ := of_decide_eq_true (h W hSym hm hc htail 2 le_rfl)
  have h₁ := graphon_conjecture_5_1 W hSym hm hc htail 2 le_rfl
  exact one_ne_zero (tendsto_nhds_unique h₁ h₀)

def source_registration : Registration arena
    (∀ (W : I → I → I) (hSym : ∀ x y, W x y = W y x),
      AEMeasurable (Function.uncurry W) ((volume : Measure I).prod volume) →
      KernelConnected volume (graphonKernel W) →
      Tendsto (fun t : ℝ => (volume : Measure I).real {x | graphonDegree volume W x ≤ t} / t)
        (𝓝[>] (0 : ℝ)) (𝓝 0) →
      ∀ K : ℕ, 2 ≤ K →
        Tendsto (fun n => (graphonCommonLaw n).real (paperHittingAgreement W hSym K)) atTop (𝓝 1)) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨fun W hs hm hc ht K hk => decide_eq_true (graphon_conjecture_5_1 W hs hm hc ht K hk),
    zeroLimit, zeroLimit_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroLimit, fun j hij => (hij (Subsingleton.elim j i)).elim, rfl, zeroLimit_rejected⟩
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨(), fun _ => 1, fun _ => 0, ?_⟩
    intro h
    have h₁ : decide (Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)) = true :=
      decide_eq_true tendsto_const_nhds
    have h₀ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) :=
      of_decide_eq_true (h.symm.trans h₁)
    exact one_ne_zero (tendsto_nhds_unique h₀ tendsto_const_nhds)

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@graphon_conjecture_5_1) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => decide (Tendsto f atTop (𝓝 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Graph.Graphon.ConnectivityHittingTime
