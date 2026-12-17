import D5.S3.Analytic.Fourier.CauchyCornerThinSign
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Square-root readouts in the coefficient and relative deficit of a thin Cauchy corner. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCornerThinSign
  (cauchy_corner_thin_coefficient_bounds cauchy_corner_thin_deficit)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerThinSign

local notation "vol" => (volume : Measure ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def increased : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x + 2) (fun e => nomatch e)

private def zeroScale : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev coefficientArena : Arena where
  signature := signature
  Law R := ∀ (θ : ℝ), 0 < θ → θ ≤ Real.pi / 2 →
    (Real.sin θ ^ 2 - R.readout () () ((θ ^ 2 - Real.sin θ ^ 2) / 3)) / (4 * θ) ∈
      Icc (θ / 60) (θ / 4)

private theorem increased_fails : ¬ coefficientArena.Law increased := by
  intro h
  let θ := Real.pi / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hmin := (h θ hθ le_rfl).1
  change θ / 60 ≤ (Real.sin θ ^ 2 - (Real.sqrt ((θ ^ 2 - Real.sin θ ^ 2) / 3) + 2)) /
    (4 * θ) at hmin
  have hnum := (le_div_iff₀ (by positivity : 0 < 4 * θ)).1 hmin
  have hsin : Real.sin θ = 1 := Real.sin_pi_div_two
  rw [hsin] at hnum
  nlinarith only [hnum, sq_nonneg θ, Real.sqrt_nonneg ((θ ^ 2 - 1 ^ 2) / 3)]

private abbrev deficitArena : Arena where
  signature := signature
  Law R := ∀ (r : ℝ) (J : Set ℝ) (θ ℓ : ℝ), 0 < r → r ≤ ℓ / 960 →
    ((∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s ∧ ℓ = min s 1) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2 ∧ ℓ = 1)) →
    ∃ (hK : MemLp (tailKernel 1 r J) 2 (Measure.prod vol vol))
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      1 - traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
        R.readout () () (r * θ) ∈ Icc (r * ℓ / 240) (r * ℓ / 2)

private theorem zeroScale_fails : ¬ deficitArena.Law zeroScale := by
  intro h
  obtain ⟨hK, hT, hbound⟩ := h (1 / 960) (Ioi 0) (Real.pi / 2) 1
    (by norm_num) le_rfl (Or.inr ⟨rfl, rfl, rfl⟩)
  have hmax := hbound.2
  change 1 - traceNorm (integralKernelOp vol (tailKernel 1 (1 / 960) (Ioi 0)) hK) hT /
    0 ≤ (1 / 960 : ℝ) * 1 / 2 at hmax
  norm_num at hmax

def coefficientFamily : Registration coefficientArena (type_of% cauchy_corner_thin_coefficient_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_coefficient_bounds, increased, increased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    coefficientArena.Law actual increased increased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def coefficientAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_coefficient_bounds (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinSign.cauchy_corner_thin_coefficient_bounds.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinSign.coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientArena⟩
  objectArena := .source ⟨coefficientArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientArena ⟨coefficientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinSign
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def deficitFamily : Registration deficitArena (type_of% cauchy_corner_thin_deficit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_thin_deficit, zeroScale, zeroScale_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    deficitArena.Law actual zeroScale zeroScale_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [actual, realize]

def deficitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_thin_deficit (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Fourier.CauchyCornerThinSign.cauchy_corner_thin_deficit.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerThinSign.deficitFamily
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
    owner := `D5.S3.Analytic.Fourier.CauchyCornerThinSign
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

end Reg.D5.S3.Analytic.Fourier.CauchyCornerThinSign
