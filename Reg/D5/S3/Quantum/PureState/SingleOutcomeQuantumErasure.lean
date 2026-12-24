import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure

/-! The observed quantity is the probability of the marker outcome as the unit
readout varies at fixed priors and record overlap. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure

abbrev Params := Σ _ : ℝ, Σ _ : ℝ, ℝ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => Readout) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ u m => probability u.1 u.2.1 u.2.2 m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p q g v : ℝ) (_ : 0 < p) (_ : 0 < q)
    (_ : p + q = 1) (_ : 0 ≤ g) (_ : g < 1)
    (_ : v ∈ Set.Icc (0 : ℝ) 1),
    (∀ m : Readout, 0 < R.readout () ⟨p, q, g⟩ m) ∧
    (let d := Real.sqrt (1 - v ^ 2)
    let B := Real.sqrt (p * q) * g * v
    let Δ := p * q * (1 - g ^ 2)
    let h := fun t => q * t + p * (1 - t)
    let tPlus := (1 + d) / 2
    let tMinus := (1 - d) / 2
    let upper := 2 * Δ / (1 - |p - q| * d - 2 * B)
    (∀ t ∈ ({tPlus, tMinus} : Set ℝ), 0 < h t + B ∧ 0 < h t - B) ∧
    (∀ t ∈ ({tPlus, tMinus} : Set ℝ), ∀ s : ℝ,
      (∃ m : Readout, probability p q g m = s ∧ population p q g m = t ∧
        visibility p q g m = v) ↔ s ∈ probabilityInterval Δ (h t) B) ∧
    (∀ s : ℝ, (∃ m : Readout, probability p q g m = s ∧ visibility p q g m = v) ↔
      s ∈ probabilityInterval Δ (h tPlus) B ∪ probabilityInterval Δ (h tMinus) B) ∧
    ((probabilityInterval Δ (h tPlus) B ∩ probabilityInterval Δ (h tMinus) B).Nonempty ↔
      |p - q| * d ≤ 2 * B) ∧
    (Δ / (h tPlus - B) ≠ Δ / (h tMinus - B) ↔ p ≠ q ∧ v < 1) ∧
    (∃ m : Readout, probability p q g m = upper ∧ visibility p q g m = v) ∧
    (∀ m : Readout, visibility p q g m = v →
      probability p q g m ≤ upper ∧
        (probability p q g m = upper ↔
          (p - q) * (2 * population p q g m - 1) = |p - q| * d ∧
            (B = 0 ∨ aligned p q g m))))

private def leftReadout : Readout := ⟨(1, 0), by simp⟩
private def rightReadout : Readout := ⟨(0, 1), by simp⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have impossible :=
    (law (1 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1 leftReadout
  change (0 : ℝ) < 0 at impossible
  exact (lt_irrefl _ impossible)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨3 / 4, 1 / 4, 0⟩, leftReadout, rightReadout, ?_⟩
  change probability (3 / 4) (1 / 4) 0 leftReadout ≠
    probability (3 / 4) (1 / 4) 0 rightReadout
  norm_num [probability, leftAmplitude, rightAmplitude, leftReadout, rightReadout,
    Complex.normSq_ofReal, Real.mul_self_sqrt]

def source : Registration arena (type_of% probability_visibility) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨probability_visibility, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    probability_visibility (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure.unit
  realizationName := `Reg.D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ u m => probability u.1 u.2.1 u.2.2 m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end Reg.D5.S3.Quantum.PureState.SingleOutcomeQuantumErasure
