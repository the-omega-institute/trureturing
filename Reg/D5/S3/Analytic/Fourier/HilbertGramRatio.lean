import D5.S3.Analytic.Fourier.HilbertGramRatio
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registration for normalized mixed Hilbert Gram determinants. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.HilbertGramRatio

open Finset LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.HilbertGramRatio
open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant (cauchyMatrix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open scoped BigOperators

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin n → ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ b => normalizedGram b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (b : Fin n → ℕ), StrictMono b →
    let r := R.readout () n b
    0 < r ∧
    r =
      (∏ i : Fin n, ∏ j ∈ Ioi i, ((b j : ℝ) - b i) / ((j.val : ℝ) - i.val)) *
      (∏ i : Fin n, ∏ j : Fin n, ((i.val : ℝ) + (j.val + 1)) / ((b i : ℝ) + (j.val + 1))) ∧
    (b = Fin.val → r = 1)

private theorem source_equivalence :
    (type_of% @normalized_gram_ratio) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h := law (n := 0) Fin.val (fun _ _ h => h)
  exact (lt_irrefl (0 : ℝ)) h.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  let one : Fin 1 → ℕ := fun _ => 1
  have hbase := (normalized_gram_ratio (Fin.val : Fin 1 → ℕ) (fun _ _ h => h)).2.2 rfl
  have hone : normalizedGram one = 1 / 2 := by
    norm_num [normalizedGram, gram, cauchyMatrix, Matrix.det_fin_one, one]
  refine ⟨1, Fin.val, one, ?_⟩
  change normalizedGram (Fin.val : Fin 1 → ℕ) ≠ normalizedGram one
  rw [hbase, hone]
  norm_num

def family : Registration arena (type_of% @normalized_gram_ratio) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp normalized_gram_ratio, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_gram_ratio) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.HilbertGramRatio.normalized_gram_ratio "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.HilbertGramRatio.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ b => normalizedGram b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.HilbertGramRatio
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.HilbertGramRatio
