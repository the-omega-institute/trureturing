import LeanInformationAuditInterface.Contract.Registration
import LeanInformationAuditInterface.Contract.Analysis.Source
import Reg.Support.SingleDependentReadout
import D5.S3.Weil.BurnolGram.CosineDensityCutoff
import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData

/-! Literal norm and real-part observations of the complete cosine-square laws.
The source families retain arbitrary seeds, complex densities and atoms,
exponential integrability and arbitrarily large natural density cutoffs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.BurnolGram.CosineDensityCutoff

open MeasureTheory Set LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZeroSum
open _root_.D5.S3.Weil.TestFunctions
open _root_.D5.S3.Weil.BurnolGram.FiniteMixedWeilMajorant
open _root_.D5.S3.Weil.BurnolGram.CosineDensityCutoff
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def normActual : Realization signature :=
  realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e)

def normRejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem normDependence : ObservationalDependence signature normActual := by
  intro i
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  change ‖(0 : ℂ)‖ ≠ ‖(1 : ℂ)‖
  norm_num

def realPartActual : Realization signature :=
  realize signature (fun _ _ z => z.re) (fun e => nomatch e)

def realPartRejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem realPartDependence : ObservationalDependence signature realPartActual := by
  intro i
  refine ⟨(), (0 : ℂ), (1 : ℂ), ?_⟩
  change (0 : ℂ).re ≠ (1 : ℂ).re
  norm_num

abbrev cutoffArena : Arena where
  signature := signature
  Law R := ∀ (Z : ZeroData) (seed : WeilTestFunction)
      (c : ℂ) (μ : ℝ → ℂ) (b L : ℝ) (hb : (1 / 2 : ℝ) ≤ b)
      (hμ : AEStronglyMeasurable μ)
      (hint : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|))),
    Summable (fun n => mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2) ∧
    Summable (fun n => mixedWeilSummand Z seed seed n * cutoffCosineMixture c μ L (Z.gamma n) ^ 2) ∧
    R.readout () ()
      ((∑' n, mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2) -
        (∑' n, mixedWeilSummand Z seed seed n * cutoffCosineMixture c μ L (Z.gamma n) ^ 2)) ≤
      2 * (∑' n, ‖mixedWeilSummand Z seed seed n‖) *
        (‖c‖ + exponentialMass μ (1 / 2)) * exponentialMass μ b *
          Real.exp (-(b - 1 / 2) * L)

private theorem cutoffRejectedLaw : ¬ cutoffArena.Law normRejected := by
  intro h
  have hz := (h zetaZeroData standardTestFunction 0 (fun _ => 0) 1 0
    (by norm_num) (by fun_prop) (by simp)).2.2
  change (1 : ℝ) ≤ _ at hz
  simp only [exponentialMass, norm_zero, zero_mul, integral_zero, add_zero, mul_zero] at hz
  norm_num at hz

private def cutoffReconstruction : Analysis.Reconstruction
    (type_of% @full_cosine_square_cutoff) (cutoffArena.Law normActual) := .exact

def cutoffFamily : Registration cutoffArena (type_of% @full_cosine_square_cutoff) where
  actual := normActual
  bridge := Iff.rfl
  variation := ⟨@full_cosine_square_cutoff, normRejected, cutoffRejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cutoffArena.Law normActual normRejected cutoffRejectedLaw
  dependence := normDependence

def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_cosine_square_cutoff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.BurnolGram.CosineDensityCutoff.full_cosine_square_cutoff.__information_unit
  realizationName := `Reg.D5.S3.Weil.BurnolGram.CosineDensityCutoff.cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cutoffArena⟩
  objectArena := .source ⟨cutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutoffArena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.BurnolGram.CosineDensityCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev nonnegArena : Arena where
  signature := signature
  Law R := ∀ (Z : ZeroData) (seed : WeilTestFunction)
      (c : ℂ) (μ : ℝ → ℂ) (b : ℝ) (hb : (1 / 2 : ℝ) < b)
      (hμ : AEStronglyMeasurable μ)
      (hint : Integrable (fun t => ‖μ t‖ * Real.exp (b * |t|)))
      (hpos : ∃ᶠ L : ℕ in Filter.atTop, 0 ≤ (∑' n, mixedWeilSummand Z seed seed n *
        cutoffCosineMixture c μ L (Z.gamma n) ^ 2).re),
    0 ≤ R.readout () ()
      (∑' n, mixedWeilSummand Z seed seed n * cosineMixture c μ (Z.gamma n) ^ 2)

private theorem nonnegRejectedLaw : ¬ nonnegArena.Law realPartRejected := by
  intro h
  have hpos : ∃ᶠ L : ℕ in Filter.atTop, 0 ≤ (∑' n, mixedWeilSummand zetaZeroData
      standardTestFunction standardTestFunction n *
        cutoffCosineMixture 0 (fun _ => 0) L (zetaZeroData.gamma n) ^ 2).re := by
    exact (Filter.Eventually.of_forall fun L : ℕ => by
      simp [cutoffCosineMixture]).frequently
  have hz := h zetaZeroData standardTestFunction 0 (fun _ => 0) 1
    (by norm_num) (by fun_prop) (by simp) hpos
  change (0 : ℝ) ≤ -1 at hz
  norm_num at hz

private def nonnegReconstruction : Analysis.Reconstruction
    (type_of% @full_cosine_square_nonneg_of_cutoffs)
    (nonnegArena.Law realPartActual) := .exact

def nonnegFamily : Registration nonnegArena
    (type_of% @full_cosine_square_nonneg_of_cutoffs) where
  actual := realPartActual
  bridge := Iff.rfl
  variation := ⟨@full_cosine_square_nonneg_of_cutoffs, realPartRejected, nonnegRejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    nonnegArena.Law realPartActual realPartRejected nonnegRejectedLaw
  dependence := realPartDependence

def nonnegAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@full_cosine_square_nonneg_of_cutoffs) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.BurnolGram.CosineDensityCutoff.full_cosine_square_nonneg_of_cutoffs.__information_unit
  realizationName := `Reg.D5.S3.Weil.BurnolGram.CosineDensityCutoff.nonnegFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nonnegArena⟩
  objectArena := .source ⟨nonnegArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nonnegArena ⟨nonnegFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.BurnolGram.CosineDensityCutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms cutoffFamily
#print axioms cutoffAudit
#print axioms nonnegFamily
#print axioms nonnegAudit

end Reg.D5.S3.Weil.BurnolGram.CosineDensityCutoff
