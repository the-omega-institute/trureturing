import D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The normalized reciprocal product as an observation of the column array. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant

open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyDeterminant (orderedDifferences)
open _root_.D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature)
open LeanInformationAudit

private abbrev factorSignature : Signature :=
  signature (Σ k : ℕ, Fin k → ℝ) (fun q => Fin q.1 → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization factorSignature :=
  realize factorSignature (fun _ q p => normalizedFactor q.2 p) (fun e => nomatch e)

private def rejected : Realization factorSignature :=
  realize factorSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := factorSignature
  Law family := ∀ {k : ℕ} (y p : Fin k → ℝ),
    let g := family.readout () ⟨k, y⟩ p
    g 0 = 1 ∧ ContinuousAt g 0 ∧
      (∀ t : ℝ, (∀ i, y i ≠ 0) → (∀ i j, 1 + t * p j * y i ≠ 0) →
        (Matrix.of (fun i j => (1 + t * p j * y i)⁻¹)).det =
          (-t) ^ (k * (k - 1) / 2) * (orderedDifferences p * orderedDifferences y * g t)) ∧
      (∀ t : ℝ, StrictMono p → StrictMono y → (∀ i j, 0 < 1 + t * p j * y i) →
        0 < orderedDifferences p * orderedDifferences y * g t)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h : (0 : ℝ) = 1 := (law (k := 0) Fin.elim0 Fin.elim0).1
  exact zero_ne_one h

private theorem actual_dependence : ObservationalDependence factorSignature actual := by
  intro _
  refine ⟨⟨1, fun _ => 1⟩, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have h₁ := congrFun h 1
  change normalizedFactor (k := 1) (fun _ => 1) (fun _ => 0) 1 =
    normalizedFactor (k := 1) (fun _ => 1) (fun _ => 1) 1 at h₁
  norm_num [normalizedFactor, Fin.prod_univ_one] at h₁

def factorEvidence : Registration arena (type_of% @signed_minor_factorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨signed_minor_factorization, rejected, rejected_fails⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def factorRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_minor_factorization) (Realization factorSignature) Unit Unit where
  unitName := .str
    `D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant.signed_minor_factorization
    "__information_unit"
  realizationName := `Reg.D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant.factorEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨factorEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize factorSignature (fun _ q p => normalizedFactor q.2 p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Lattices.HilbertSmith.CauchyProductDeterminant
