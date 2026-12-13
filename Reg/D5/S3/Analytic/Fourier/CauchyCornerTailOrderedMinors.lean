import D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound registration of the exact half-line Cauchy minor factorization. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors

open _root_.D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
  (cauchy_corner_tail_minor_factorization)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant
open LeanInformationAudit Set MeasureTheory

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ k t => t / (k.factorial : ℝ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law family := ∀ (k : ℕ) (A C : Fin k → ℝ), (∀ i, 0 < A i) → (∀ j, 0 < C j) →
    let J := family.readout () k
      (∫ W, orderedDifferences W ^ 2 / (cauchyDenominator A W * cauchyDenominator C W)
        ∂Measure.pi (fun _ : Fin k => volume.restrict (Ioi (0 : ℝ))))
    0 < J ∧ Matrix.det (fun i j => ∫ w in Ioi (0 : ℝ),
      (A i + w)⁻¹ * (C j + w)⁻¹ : Matrix (Fin k) (Fin k) ℝ) =
      orderedDifferences A * orderedDifferences C * J

private theorem source_equivalence :
    (type_of% cauchy_corner_tail_minor_factorization) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  let empty : Fin 0 → ℝ := Fin.elim0
  have hpos : ∀ i, 0 < empty i := fun i => Fin.elim0 i
  exact (lt_irrefl (0 : ℝ)) (law 0 empty empty hpos hpos).1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨0, (0 : ℝ), (1 : ℝ), ?_⟩
  change (0 : ℝ) / (Nat.factorial 0 : ℝ) ≠ 1 / (Nat.factorial 0 : ℝ)
  norm_num

def family : Registration arena (type_of% cauchy_corner_tail_minor_factorization) where
  actual := actual
  bridge := source_equivalence
  variation :=
    ⟨source_equivalence.mp cauchy_corner_tail_minor_factorization, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_tail_minor_factorization (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors.cauchy_corner_tail_minor_factorization
    "__information_unit"
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => t / (k.factorial : ℝ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerTailOrderedMinors
