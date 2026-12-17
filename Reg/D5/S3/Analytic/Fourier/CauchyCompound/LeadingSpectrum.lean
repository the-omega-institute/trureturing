import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Fourier.CauchyCompound.LeadingSpectrum
import Reg.Support.DependentFamily

/-! # The curvature-floor readout in the leading eigenvalue product chord -/

open _root_.D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks
open _root_.D5.S3.Analytic.Fourier.CauchyCompound.ProductAction
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundOperator
open _root_.D5.S3.Analytic.Fourier.CauchyCompoundSharpness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset

namespace Reg.D5.S3.Analytic.Fourier.CauchyCompound.LeadingSpectrum

noncomputable section

abbrev signature : Signature where
  Params := Σ _m : ℝ, ℝ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p k => curvatureFloor k p.2 p.1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m N : ℝ} (hN : 0 < N) (hm : 0 < m),
    ∃ eigenvalues : ℝ → ℕ → ℝ,
      (∀ b (hb : b ∈ Set.Icc (-N) N),
        StrictAnti (eigenvalues b) ∧
        (∀ n, 0 < eigenvalues b n ∧
          Module.End.HasEigenvalue (continuedCauchyScalarOp hN hm hb).toLinearMap
            (eigenvalues b n : ℂ)) ∧
        (∀ n z, z ∈ spectrum ℂ (continuedCauchyScalarOp hN hm hb) →
          (∀ j < n, z ≠ (eigenvalues b j : ℂ)) → ‖z‖ ≤ eigenvalues b n) ∧
        (∀ k, (spectralRadius ℂ (continuedCauchyCompoundOp k hN hm hb)).toReal =
          ∏ j ∈ range k, eigenvalues b j)) ∧
      (∀ k, 0 < k → StrictConvexOn ℝ (Set.Icc (-N) N) (fun b =>
        Real.log (∏ j ∈ range k, eigenvalues b j) - R.readout () ⟨m, N⟩ k / 2 * b ^ 2))

private theorem one_pos_real : (0 : ℝ) < 1 := zero_lt_one
private theorem left_mem : (-1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
private theorem center_mem : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
private theorem right_mem : (1 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num

private def logRadius {b : ℝ} (hb : b ∈ Set.Icc (-1) 1) : ℝ :=
  Real.log (spectralRadius ℂ (continuedCauchyCompoundOp 1 one_pos_real one_pos_real hb)).toReal

private def changedFloor : ℝ :=
  logRadius left_mem + logRadius right_mem - 2 * logRadius center_mem + 2

private def changed : Realization signature :=
  realize signature (fun _ _ _ => changedFloor) (fun e => nomatch e)

private theorem changed_fails : ¬ arena.Law changed := by
  intro h
  obtain ⟨values, hspec, hconvex⟩ := h one_pos_real one_pos_real
  let f (b : ℝ) := Real.log (∏ j ∈ range 1, values b j) - changedFloor / 2 * b ^ 2
  have hstrict : StrictConvexOn ℝ (Set.Icc (-1) 1) f := hconvex 1 Nat.one_pos
  have hchord := hstrict.2 left_mem right_mem (by norm_num : (-1 : ℝ) ≠ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by
    norm_num [smul_eq_mul]
  have hval {b : ℝ} (hb : b ∈ Set.Icc (-1) 1) :
      f b = logRadius hb - changedFloor / 2 * b ^ 2 := by
    unfold f logRadius
    rw [(hspec b hb).2.2.2]
  rw [hmid, hval center_mem, hval left_mem, hval right_mem] at hchord
  simp only [smul_eq_mul] at hchord
  unfold changedFloor at hchord
  linarith

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change curvatureFloor 0 1 1 ≠ curvatureFloor 1 1 1
  norm_num [curvatureFloor]

def family :
    Registration arena (type_of% @continuedCauchyCompoundOp_leadingEigenvalueProducts) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@continuedCauchyCompoundOp_leadingEigenvalueProducts, changed, changed_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨changed, fun j h => (h (@Subsingleton.elim Unit inferInstance j role)).elim,
        funext (fun e => nomatch e), changed_fails⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@continuedCauchyCompoundOp_leadingEigenvalueProducts) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCompound.SpectralBlocks.continuedCauchyCompoundOp_leadingEigenvalueProducts.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCompound.LeadingSpectrum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => curvatureFloor k p.2 p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCompound.LeadingSpectrum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.Fourier.CauchyCompound.LeadingSpectrum
