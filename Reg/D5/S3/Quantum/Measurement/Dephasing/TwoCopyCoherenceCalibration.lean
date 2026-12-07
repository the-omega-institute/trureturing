import D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

noncomputable section

open scoped BigOperators

namespace Reg.D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration

open _root_.D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration
  (feasible_error_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u v

abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ gain => gain) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law obs :=
    ∀ {State : Type u} {Test : Type v} [Fintype Test] [Nonempty Test]
      (mixed : State) (flat : Test → State)
      (population coherence : State → ℝ) (width gain error : ℝ)
      (_hgain₀ : 0 ≤ gain) (_hgain₁ : gain ≤ 1) (_hwidth : width ≤ 1)
      (_hcoherence : ∀ s, 0 ≤ coherence s)
      (_hpopulation : ∀ s, coherence s ≤ population s)
      (_hrange : ∀ s, population s ≤ width)
      (_hmixed : coherence mixed = 0) (_hmixedPop : population mixed = width)
      (_hflat : ∀ t, coherence (flat t) = width),
      (∃ accept : State → ℝ,
        (∀ s, 0 ≤ accept s ∧ accept s ≤ 1) ∧
        (∑ t, accept (flat t)) ≤ 2 * (Fintype.card Test : ℝ) * accept mixed ∧
        ∀ s, |accept s - gain * coherence s| ≤ error) ↔
      obs.readout () () gain * width / 3 ≤ error

private theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro mutant
  let mixed : ULift.{u} Bool := ⟨false⟩
  let flat : PUnit.{v+1} → ULift.{u} Bool := fun _ => ⟨true⟩
  let population : ULift.{u} Bool → ℝ := fun _ => 1 / 2
  let coherence : ULift.{u} Bool → ℝ := fun s => if s.down then 1 / 2 else 0
  have hcoh (s : ULift.{u} Bool) : 0 ≤ coherence s := by
    rcases s with ⟨s⟩
    cases s <;> norm_num [coherence]
  have hpop (s : ULift.{u} Bool) : coherence s ≤ population s := by
    rcases s with ⟨s⟩
    cases s <;> norm_num [population, coherence]
  have hwidth : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hg : (0 : ℝ) ≤ 1 := by norm_num
  have hm : coherence mixed = 0 := rfl
  have hflat (t : PUnit.{v+1}) : coherence (flat t) = 1 / 2 := rfl
  have allowed := (mutant mixed flat population coherence (1 / 2) 1 0
    hg le_rfl hwidth hcoh hpop (fun _ => le_rfl) hm rfl hflat).mpr (by
      norm_num [erased, realize])
  have impossible := (feasible_error_iff mixed flat population coherence (1 / 2) 1 0
    hg le_rfl hwidth hcoh hpop (fun _ => le_rfl) hm rfl hflat).mp allowed
  norm_num at impossible

def family : Registration arena.{u,v} (type_of% (@feasible_error_iff.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_error_iff.{u,v}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), 1, ?_⟩
    norm_num [actual, realize]

def gainRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_error_iff.{u,v}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration.feasible_error_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ gain => gain) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Measurement.Dephasing.TwoCopyCoherenceCalibration
