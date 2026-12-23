import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition
import Reg.Support.DependentFamily

/-! Source-bound observation of left composition by an integral-kernel operator. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory _root_.NullConeGravity
open scoped ENNReal

universe u

private abbrev Params := Σ X : Type u, Σ m : MeasurableSpace X, @Measure X m

private abbrev Operator (p : Params.{u}) :=
  Lp ℂ 2 p.2.2 →L[ℂ] Lp ℂ 2 p.2.2

abbrev signature : Signature where
  Params := Params.{u}
  State := Operator
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Operator p → Operator p
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ A B => A * B) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ _ => 1) (fun e => nomatch e)

private def compositionLaw (V : Realization signature.{u}) : Prop :=
  ∀ {X : Type u} [m : MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K F G : X × X → ℂ)
    (hK : MemLp K 2 (μ.prod μ)) (hF : MemLp F 2 (μ.prod μ)) (hG : MemLp G 2 (μ.prod μ)),
    (∀ᵐ p ∂μ.prod μ, K p = ∫ t, F (p.1, t) * G (t, p.2) ∂μ) →
    integralKernelOp μ K hK =
      V.readout () ⟨X, m, μ⟩ (integralKernelOp μ F hF) (integralKernelOp μ G hG)

abbrev arena : Arena where
  signature := signature.{u}
  Law := compositionLaw

private abbrev testParams : Params.{u} :=
  ⟨ULift.{u} Unit, ⊤, Measure.dirac ⟨()⟩⟩

private theorem test_nontrivial : Nontrivial (Lp ℂ 2 testParams.{u}.2.2) := by
  let v := indicatorConstLp 2 MeasurableSet.univ
    (μ := testParams.{u}.2.2) (by simp [testParams]) (1 : ℂ)
  refine nontrivial_of_ne v 0 ?_
  intro h
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [testParams]
  rw [h, norm_zero] at hv
  exact zero_ne_one hv

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  let p := testParams.{u}
  let := p.2.1
  let μ := p.2.2
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (Measure.dirac _))
  let := test_nontrivial.{u}
  have h0 : MemLp (0 : p.1 × p.1 → ℂ) 2 (μ.prod μ) := MemLp.zero
  intro h
  have hOne : integralKernelOp μ 0 h0 = (1 : Operator p) :=
    h μ 0 0 0 h0 h0 h0 (by simp)
  have hZero : integralKernelOp μ 0 h0 = (0 : Operator p) := by
    ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae μ 0 h0 f, Lp.coeFn_zero ℂ 2 μ] with x hx hzero
    simpa [KernelSections.kernelEval, hzero] using hx
  exact zero_ne_one (hZero.symm.trans hOne)

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  let := test_nontrivial.{u}
  intro i
  cases i
  refine ⟨testParams.{u}, 0, 1, ?_⟩
  intro h
  have he := congrFun h (1 : Operator testParams.{u})
  simp [actual, realize] at he

def family : Registration arena.{u} (type_of% @integralKernelOp_comp.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integralKernelOp_comp.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim _ _)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integralKernelOp_comp.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `NullConeGravity.integralKernelOp_comp.audit
  realizationName := `Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ A B => A * B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition
