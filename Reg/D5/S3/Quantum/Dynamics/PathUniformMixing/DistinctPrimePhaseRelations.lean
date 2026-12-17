import D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
import D5.S3.Fourier.WeightedIntegerRelations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The product readout in the common phase orbit closure. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations (PathIndex)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Fourier.WeightedIntegerRelations (quarter)
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit Set
open scoped BigOperators

noncomputable section

private abbrev phaseProduct : Signature :=
  signature ℕ (fun q => PathIndex q → Circle) (fun _ => Circle)

private abbrev productReadout : Unit → (q : ℕ) → (PathIndex q → Circle) → Circle :=
  fun _ _ z => ∏ j, z j

private def actual : Realization phaseProduct :=
  realize phaseProduct productReadout (fun e => nomatch e)

private def rejected : Realization phaseProduct :=
  realize phaseProduct (fun _ _ _ => quarter) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := phaseProduct
  Law R := ∀ {p q : ℕ}, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
    closure (primeGridOrbit p q '' Ioi 0) =
      {z | (∏ i : PathIndex p, z (Sum.inl i)) = R.readout () q (fun j => z (Sum.inr j))}

private theorem quarter_ne_one : quarter ≠ 1 := by
  intro h
  have him : Complex.I.im = (1 : ℂ).im :=
    congrArg (fun z : Circle => (z : ℂ).im) h
  norm_num at him

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let z : PathIndex 5 ⊕ PathIndex 7 → Circle := fun _ => 1
  have hz : z ∈ closure (primeGridOrbit 5 7 '' Ioi 0) := by
    rw [closure_positive_primeGridOrbit (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [z]
  rw [h (p := 5) (q := 7) (by decide) (by decide) (by decide) (by decide) (by decide)] at hz
  have hfalse : (∏ _ : PathIndex 5, (1 : Circle)) = quarter := hz
  exact quarter_ne_one (by simpa using hfalse.symm)

def phaseProductFamily : Registration arena (type_of% @closure_positive_primeGridOrbit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@closure_positive_primeGridOrbit, rejected, rejected_fails⟩
  sensitivity := sensitivity _ _ _ rejected_fails
  dependence := by
    intro _
    refine ⟨3, fun _ => 1, fun _ => quarter, ?_⟩
    change (∏ _ : PathIndex 3, (1 : Circle)) ≠ ∏ _ : PathIndex 3, quarter
    have hc : Fintype.card (PathIndex 3) = 1 := by decide
    simpa [hc] using Ne.symm quarter_ne_one

def phaseProductAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@closure_positive_primeGridOrbit) (Realization phaseProduct) Unit Unit where
  unitName := Lean.Name.str ``closure_positive_primeGridOrbit "__information_unit"
  realizationName := ``phaseProductFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨phaseProductFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseProduct productReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.DistinctPrimePhaseRelations
