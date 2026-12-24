import D5.S3.Analytic.Fourier.CauchyCornerTailMoment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the signed Cauchy tail moment. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail (tailKernel)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailMoment (cauchy_corner_tail_first_squared_moment)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailMoment

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ q a =>
    ∫ p : ℝ × ℝ in Ioo 0 q.1 ×ˢ Ioi q.2, ((p.1 + p.2) ^ 2 + a ^ 2)⁻¹ ∂volPair)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law V := ∀ (m N : ℝ), 0 ≤ m → 0 < N →
    ∃ hK : ∀ a, MemLp (tailKernel a m (Ioi N)) 2 volPair,
      let D := fun a => integralKernelOp vol (tailKernel a m (Ioi N)) (hK a)
      let E := fun a => (trace (star (D a) * D a)
        (isTraceClass_star_mul_self_of_isHilbertSchmidt
          (integralKernelOp_hilbertSchmidt vol (tailKernel a m (Ioi N)) (hK a)))).re
      (∀ a, E a = V.readout () ⟨m, N⟩ a) ∧
      (∀ a c, E c < E a ↔ 0 < m ∧ |a| < |c|) ∧
      (∀ a c, E c = E a ↔ m = 0 ∨ |a| = |c|) ∧
      E 0 = Real.log (1 + m / N) ∧
      (∀ a, let R := E a - Real.log (1 + m / N) +
          a ^ 2 * (((N ^ 2)⁻¹ - ((N + m) ^ 2)⁻¹) / 6)
        0 ≤ R ∧ R ≤ |a| ^ 4 * (((N ^ 4)⁻¹ - ((N + m) ^ 4)⁻¹) / 20))

private theorem source_equivalence :
    (type_of% cauchy_corner_tail_first_squared_moment) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hexact, _, _, hzero, _⟩ := h 0 1 le_rfl zero_lt_one
  have hbad := (hexact 0).symm.trans hzero
  change (-1 : ℝ) = Real.log (1 + 0 / 1) at hbad
  norm_num at hbad

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  obtain ⟨_, hexact, hstrict, _⟩ :=
    source_equivalence.mp cauchy_corner_tail_first_squared_moment 1 1 zero_le_one zero_lt_one
  have h := (hstrict 0 1).2 (by norm_num)
  rw [hexact 1, hexact 0] at h
  exact h.ne.symm

def family : Registration arena (type_of% cauchy_corner_tail_first_squared_moment) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp cauchy_corner_tail_first_squared_moment, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_first_squared_moment (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerTailMoment.cauchy_corner_tail_first_squared_moment.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ q a =>
    ∫ p : ℝ × ℝ in Ioo 0 q.1 ×ˢ Ioi q.2, ((p.1 + p.2) ^ 2 + a ^ 2)⁻¹ ∂volPair)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailMoment
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "body",
        "fn", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailMoment
