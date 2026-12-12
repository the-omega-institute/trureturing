import D5.S3.Analytic.Fourier.CauchyCornerThinJoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Square-root readouts in the joint Cauchy estimates and uniform deficit. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCornerThinJoint
  (cauchy_corner_thin_joint cauchy_corner_thin_uniform_deficit)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerThinJoint

local notation "vol" => (volume : Measure ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def zeroScale : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev deficitArena : Arena where
  signature := signature
  Law R := ∀ (r : ℝ) (J : Set ℝ) (θ ℓ : ℝ), 0 < r → r ≤ 1 / 19200 →
    ((∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s ∧ ℓ = min s 1) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2 ∧ ℓ = 1)) →
    ∃ (hK : MemLp (tailKernel 1 r J) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      1 - traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
        R.readout () () (r * θ) ∈ Icc (r * ℓ / 240) (r * ℓ / 2)

private theorem zeroScale_fails : ¬ deficitArena.Law zeroScale := by
  intro h
  obtain ⟨hK, hT, hbound⟩ := h (1 / 19200) (Ioi 0) (Real.pi / 2) 1
    (by norm_num) le_rfl (Or.inr ⟨rfl, rfl, rfl⟩)
  have hmax := hbound.2
  change 1 - traceNorm (integralKernelOp vol (tailKernel 1 (1 / 19200) (Ioi 0)) hK) hT /
    0 ≤ (1 / 19200 : ℝ) * 1 / 2 at hmax
  norm_num at hmax

def deficitFamily : Registration deficitArena (type_of% cauchy_corner_thin_uniform_deficit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_uniform_deficit, zeroScale, zeroScale_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    deficitArena.Law actual zeroScale zeroScale_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def deficitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_uniform_deficit (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinJoint.cauchy_corner_thin_uniform_deficit.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinJoint.deficitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨deficitArena⟩
  objectArena := .source ⟨deficitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source deficitArena ⟨deficitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinJoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev jointArena : Arena where
  signature := signature
  Law R := ∀ (r s : ℝ), 0 < r → r ≤ s → r + s ≤ 1 / 2 →
    ∃ (hK : MemLp (tailKernel 1 r (Ioo 0 s)) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK)),
      let n := traceNorm (integralKernelOp vol (tailKernel 1 r (Ioo 0 s)) hK) hT
      let δ := r + s
      |n / R.readout () () (r * Real.arctan s) - (1 - r * δ / 6)| ≤ 2 * δ ^ 4 ∧
      |n / Real.sqrt (r * Real.arctan s) - (1 - r * δ / 6)| ≤ 7 * r * δ ^ 3 ∧
      |n / Real.sqrt (r * s) - (1 - (r ^ 2 + r * s + s ^ 2) / 6)| ≤ 3 * δ ^ 4

private theorem zeroScale_joint_fails : ¬ jointArena.Law zeroScale := by
  intro h
  obtain ⟨_, _, hbound, _, _⟩ := h (1 / 10) (1 / 10) (by norm_num) le_rfl (by norm_num)
  change |(_ : ℝ) / 0 - (1 - (1 / 10 : ℝ) * (1 / 10 + 1 / 10) / 6)| ≤
    2 * ((1 / 10 : ℝ) + 1 / 10) ^ 4 at hbound
  norm_num at hbound

def jointFamily : Registration jointArena (type_of% cauchy_corner_thin_joint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_joint, zeroScale, zeroScale_joint_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    jointArena.Law actual zeroScale zeroScale_joint_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def jointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_joint (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinJoint.cauchy_corner_thin_joint.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinJoint.jointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨jointArena⟩
  objectArena := .source ⟨jointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jointArena ⟨jointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinJoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerThinJoint
