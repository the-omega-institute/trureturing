import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail
import Reg.Support.DependentFamily

/-! Source-bound observation of the signed tail at the physical intensity. -/

namespace Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail
open scoped NNReal

noncomputable section

abbrev tailSignature : Signature where
  Params := Σ _ : ℕ, ℝ≥0
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def tailActual : Realization tailSignature :=
  realize tailSignature (fun _ p j => residualTail p.1 p.2 j) (fun e => nomatch e)

def tailRejected : Realization tailSignature :=
  realize tailSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev tailArena : Arena where
  signature := tailSignature
  Law R := ∀ (L : ℕ) (t : ℝ≥0) (j : ℕ) (_ : 1 ≤ j),
    R.readout () ⟨L, t⟩ j =
      -poissonMass t j *
        (((L : ℝ) - 1 / 2) * ((t : ℝ) * (j : ℝ) + (t : ℝ) ^ 2) +
          ((L : ℝ) - 1) * (t : ℝ))

private theorem massOne_pos : 0 < poissonMass 1 1 := by
  rw [poissonMass, ProbabilityTheory.poissonMeasure_real_singleton]
  positivity

private theorem tailOne : residualTail 1 1 1 = -poissonMass 1 1 := by
  rw [residualTail_eq 1 1 1 le_rfl]
  norm_num

private theorem count_one_mass : poissonMass 1 1 = Real.exp (-1) := by
  rw [poissonMass, ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num

private theorem count_two_tail : residualTail 1 1 2 = -(3 / 4 : ℝ) * Real.exp (-1) := by
  rw [residualTail_eq 1 1 2 (by decide), poissonMass,
    ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num [Nat.factorial_succ] <;> ring

private theorem tailRejected_fails : ¬ tailArena.Law tailRejected := by
  intro law
  have h := law 1 1 1 le_rfl
  change (0 : ℝ) = _ at h
  rw [← residualTail_eq 1 1 1 le_rfl, tailOne] at h
  linarith only [h, massOne_pos]

def tailFamily : Registration tailArena (type_of% @residualTail_eq) where
  actual := tailActual
  bridge := Iff.rfl
  variation := ⟨@residualTail_eq, tailRejected, tailRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨tailRejected, ?_, rfl, tailRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1⟩, 1, 2, ?_⟩
    change residualTail 1 1 1 ≠ residualTail 1 1 2
    rw [tailOne, count_one_mass, count_two_tail]
    linarith only [Real.exp_pos (-1)]

def tailRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@residualTail_eq) (Realization tailSignature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail.tailUnit
  realizationName := ``tailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tailArena⟩
  objectArena := .source ⟨tailArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tailArena ⟨tailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tailSignature tailActual.readout tailActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonPhysicalResidualTail
