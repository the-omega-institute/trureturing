import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchySlabGram
import Reg.Support.DependentFamily

/-! Source-bound observation of the original factor energy scaled by the squared
relative kernel error. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchySlabGram

open _root_.D5.S3.Analytic.Fourier.CauchySlabGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.QuarterPowerSqrtHilbertSchmidt (hsSq)
open LeanInformationAudit MeasureTheory NullConeGravity HilbertSchmidt

abbrev signature : Signature where
  Params := ℝ
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ ε energy => (2 * ε / (1 - ε)) ^ 2 * energy) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def residualLaw (V : Realization signature) : Prop :=
  ∀ {a ε : ℝ}, 0 < a → 0 ≤ ε → ε ≤ 1 / 2 →
    ∀ (lo hi : ℝ) (φ j : ℝ → ℝ), Measurable φ → Measurable j →
      (∀ x, |j x - 1| ≤ ε) →
      (∀ x y, |φ x - φ y - (x - y)| ≤ ε * |x - y|) →
    ∃ (hK : MemLp (slabKernel a lo hi) 2 ((volume : Measure ℝ).prod volume))
      (hL : MemLp (deformedKernel a lo hi φ j) 2 ((volume : Measure ℝ).prod volume)),
      let A := integralKernelOp volume _ hK
      let B := integralKernelOp volume _ hL
      let hA := integralKernelOp_hilbertSchmidt volume _ hK
      let hB := integralKernelOp_hilbertSchmidt volume _ hL
      hsSq (B - A) (isHilbertSchmidt_sub hB hA) ≤ V.readout () ε (hsSq A hA) ∧
      ∃ hG : IsTraceClass (star B * B - star A * A),
        hsSq B hB = hsSq A hA →
          traceNorm (star B * B - star A * A) hG ≤
            (4 * ε / (1 - ε)) * hsSq A hA

abbrev arena : Arena where
  signature := signature
  Law := residualLaw

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨hK, hL, hres, _⟩ :=
    h (a := 1) (ε := 0) zero_lt_one le_rfl (by norm_num) 0 1 id (fun _ => 1)
      measurable_id measurable_const (by simp) (by simp)
  have hnonneg : 0 ≤ hsSq
      (integralKernelOp volume _ hL - integralKernelOp volume _ hK)
      (isHilbertSchmidt_sub (integralKernelOp_hilbertSchmidt volume _ hL)
        (integralKernelOp_hilbertSchmidt volume _ hK)) :=
    tsum_nonneg fun _ => sq_nonneg _
  simp only [rejected, realize] at hres
  linarith

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1 / 2, 0, 1, ?_⟩
  change (2 * (1 / 2 : ℝ) / (1 - 1 / 2)) ^ 2 * 0 ≠
    (2 * (1 / 2 : ℝ) / (1 - 1 / 2)) ^ 2 * 1
  norm_num

def family : Registration arena (type_of% @cauchy_slab_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cauchy_slab_gram, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · rintro ⟨⟩
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim _ _)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cauchy_slab_gram) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Fourier.CauchySlabGram.unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchySlabGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ ε energy => (2 * ε / (1 - ε)) ^ 2 * energy) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchySlabGram
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchySlabGram
