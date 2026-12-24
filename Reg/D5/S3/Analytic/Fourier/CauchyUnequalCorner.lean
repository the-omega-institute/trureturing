import D5.S3.Analytic.Fourier.CauchyUnequalCorner
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Analytic.Fourier.CauchyUnequalCorner

open LeanInformationAudit MeasureTheory NullConeGravity Real Set TraceClass
open _root_.D5.S3.Analytic.Fourier.CauchyUnequalCorner
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTrace (denom)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev vol : Measure ℝ := volume

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a m θ : ℝ}, 0 < a → 0 ≤ m → ∀ {J output input : Set ℝ},
    ((∃ L : ℝ, m ≤ L ∧ J = Ioo 0 L ∧ θ = arctan (L/a)) ∨
      (J = Ioi 0 ∧ θ = π / 2)) →
    ((output = Ioo 0 m ∧ input = J) ∨ (output = J ∧ input = Ioo 0 m)) →
    ∃ (hK : MemLp (rectangularCornerKernel a output input) 2 (vol.prod vol))
      (hT : IsTraceClass (integralKernelOp vol _ hK)),
      let T := integralKernelOp vol _ hK
      let n := traceNorm T hT
      let r := m/a
      let J₁ := (fun u : ℝ => a*u) ⁻¹' J
      (0 ≤ n - 1/2 * log (1+2*r) ∧
        (0 < r → 0 < n - 1/2 * log (1+2*r)) ∧
        n - 1/2 * log (1+2*r) ≤
          sqrt 2 * (1 - exp (-2) / 2) + sqrt π * sqrt (m/(a+m))) ∧
      (m = 0 → T = 0 ∧ n = 0) ∧
      (r < 1 → |n - sqrt (r*θ)| ≤ sqrt (r*θ) * r / (sqrt 3 * (1-r)) ∧
        (0 < r → |n / sqrt (r*θ) - 1| ≤ r / (sqrt 3 * (1-r)))) ∧
      (∫ y in J₁, ‖(denom 1 0 y)⁻¹‖ ^ 2) = R.readout () () θ ∧
      (0 < θ → -θ/4 ≤ cornerMomentCoefficient J₁ ∧
        cornerMomentCoefficient J₁ ≤ -θ/60) ∧
      (0 < r → r ≤ 1/2 →
        |n / sqrt (r*θ) - 1 - r * cornerMomentCoefficient J₁| ≤ 4*r^2) ∧
      (0 < r → r ≤ θ/480 → θ*r/120 ≤ 1 - n / sqrt (r*θ))

private def actual : Realization signature :=
  realize signature (fun _ _ θ => θ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro hlaw
  have hJ : (∃ L : ℝ, (0 : ℝ) ≤ L ∧ Ioo 0 0 = Ioo 0 L ∧ 0 = arctan (L / 1)) ∨
      (Ioo 0 0 = Ioi (0 : ℝ) ∧ 0 = π / 2) :=
    Or.inl ⟨0, le_rfl, rfl, by simp⟩
  obtain ⟨_, _, h⟩ := hlaw (a := 1) (m := 0) (θ := 0) (J := Ioo 0 0)
    (output := Ioo 0 0) (input := Ioo 0 0) one_pos le_rfl hJ (Or.inl ⟨rfl, rfl⟩)
  have hmass := h.2.2.2.1
  change (∫ y in (fun u : ℝ => 1 * u) ⁻¹' Ioo 0 0, ‖(denom 1 0 y)⁻¹‖ ^ 2) = 1 at hmass
  simp at hmass

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℝ) ≠ 1; exact zero_ne_one⟩

def source : Registration arena (type_of% (@unequal_corner_trace_moment_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unequal_corner_trace_moment_bounds, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@unequal_corner_trace_moment_bounds) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyUnequalCorner.unequal_corner_trace_moment_bounds.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyUnequalCorner.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyUnequalCorner
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Fourier.CauchyUnequalCorner
