import D5.S3.Observer.GoldenCoding.GoldenRationalShellRigidity
import D5.S3.Observer.GoldenCoding.BaseReadingSequences
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Observer.GoldenCoding.BaseReadingSequences

open _root_.D5.S3.Observer.GoldenCoding.BaseReadingSequences
open _root_.D5.S3.Observer.GoldenCoding.GoldenRationalShellRigidity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter Topology
open scoped NNReal

noncomputable section

private abbrev levelSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def levelActual : Realization levelSignature :=
  realize levelSignature (fun _ _ k => k) (fun e => nomatch e)

private def levelConstant : Realization levelSignature :=
  realize levelSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem levelDepends : ObservationalDependence levelSignature levelActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev sequenceSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ → ℕ) (fun _ => ℕ → ℕ)

private def sequenceActual : Realization sequenceSignature :=
  realize sequenceSignature (fun _ _ k => k) (fun e => nomatch e)

private def sequenceConstant : Realization sequenceSignature :=
  realize sequenceSignature (fun _ _ _ => (fun _ => 1)) (fun e => nomatch e)

private theorem sequenceDepends : ObservationalDependence sequenceSignature sequenceActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ → ℕ) ≠ 1
  exact fun h => Nat.zero_ne_one (congrFun h 0)

/-- No number has all its readings equal to one if some power of the base is at least two. -/
private theorem reading_ne_one {β : ℝ≥0} {l : ℕ} (hl : 2 ≤ β ^ l) (x : ℝ≥0) :
    readingSequence β x ≠ fun _ => 1 := by
  intro h
  have h0 : ⌊β ^ 0 * x⌋₊ = 1 := congrFun h 0
  have h1 : ⌊β ^ l * x⌋₊ = 1 := congrFun h l
  have hx : 1 ≤ x := by simpa using ((Nat.floor_eq_iff zero_le).1 h0).1
  have hlt := ((Nat.floor_eq_iff zero_le).1 h1).2
  refine absurd hlt (not_lt.2 ?_)
  calc ((1 : ℕ) : ℝ≥0) + 1 = 2 * 1 := by norm_num
    _ ≤ β ^ l * x := mul_le_mul' hl hx

private abbrev phi : ℝ≥0 := ⟨Real.goldenRatio, Real.goldenRatio_pos.le⟩

private theorem one_lt_phi : 1 < phi :=
  NNReal.coe_lt_coe.1 Real.one_lt_goldenRatio

private theorem two_le_phi_sq : 2 ≤ phi ^ 2 := by
  refine NNReal.coe_le_coe.1 ?_
  change (2 : ℝ) ≤ Real.goldenRatio ^ 2
  linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem phi_pow_irrational (k : ℕ) (hk : 1 ≤ k) : Irrational ((phi : ℝ) ^ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact golden_ratio_positive_power_irrational d

private abbrev leftLimitArena : Arena where
  signature := levelSignature
  Law F := ∀ (β x : ℝ≥0) (k : ℕ),
    ∀ᶠ y in 𝓝[<] x, readingSequence β y k = leftReadingSequence β x (F.readout () () k)

private theorem leftLimit_rejected : ¬ leftLimitArena.Law levelConstant := by
  intro h
  have : (𝓝[<] (2 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, two_pos⟩
  obtain ⟨y, hy, hy'⟩ := ((eventually_reading_eq_left 2 2 1).and (h 2 2 1)).exists
  have hbad : ⌈(2 : ℝ≥0) ^ 1 * 2⌉₊ - 1 = ⌈(2 : ℝ≥0) ^ 0 * 2⌉₊ - 1 := hy.symm.trans hy'
  norm_num at hbad

def leftLimitFamily : Registration leftLimitArena (type_of% @eventually_reading_eq_left) where
  actual := levelActual
  bridge := Iff.rfl
  variation := ⟨@eventually_reading_eq_left, levelConstant, leftLimit_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ leftLimit_rejected
  dependence := levelDepends

def leftLimitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_reading_eq_left) (Realization levelSignature) Unit Unit where
  unitName :=
    `D5.S3.Observer.GoldenCoding.BaseReadingSequences.eventually_reading_eq_left.__information_unit
  realizationName := `Reg.D5.S3.Observer.GoldenCoding.BaseReadingSequences.leftLimitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftLimitArena⟩
  objectArena := .source ⟨leftLimitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leftLimitArena ⟨leftLimitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize levelSignature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.GoldenCoding.BaseReadingSequences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev classificationArena : Arena where
  signature := sequenceSignature
  Law F := ∀ {β : ℝ≥0} (_ : 1 < β),
    (∀ x : ℝ≥0, PairwiseConsistent β (readingSequence β x)) ∧
    (∀ x : ℝ≥0, 0 < x → PairwiseConsistent β (leftReadingSequence β x)) ∧
    (∀ x : ℝ≥0, 0 < x → (∃ l m : ℕ, β ^ l * x = m) →
      ∀ y : ℝ≥0, readingSequence β y ≠ leftReadingSequence β x) ∧
    ∀ n : ℕ → ℕ, PairwiseConsistent β n →
      ((∃! x : ℝ≥0, readingSequence β x = F.readout () () n) ∧
        ¬ ∃ x : ℝ≥0, 0 < x ∧ (∃ l m : ℕ, β ^ l * x = m) ∧ leftReadingSequence β x = n) ∨
      ((∃! x : ℝ≥0, 0 < x ∧ (∃ l m : ℕ, β ^ l * x = m) ∧ leftReadingSequence β x = n) ∧
        ¬ ∃ x : ℝ≥0, readingSequence β x = n)

private theorem classification_rejected : ¬ classificationArena.Law sequenceConstant := by
  intro h
  obtain ⟨hread, -, -, hclass⟩ := h (β := 2) one_lt_two
  rcases hclass _ (hread 0) with ⟨⟨x, hx, -⟩, -⟩ | ⟨-, hno⟩
  · exact reading_ne_one (l := 1) (by norm_num) x hx
  · exact hno ⟨0, rfl⟩

def classificationFamily : Registration classificationArena (type_of% @pairwiseConsistent_classification) where
  actual := sequenceActual
  bridge := Iff.rfl
  variation := ⟨@pairwiseConsistent_classification, sequenceConstant, classification_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ classification_rejected
  dependence := sequenceDepends

def classificationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairwiseConsistent_classification) (Realization sequenceSignature) Unit Unit where
  unitName :=
    `D5.S3.Observer.GoldenCoding.BaseReadingSequences.pairwiseConsistent_classification.__information_unit
  realizationName := `Reg.D5.S3.Observer.GoldenCoding.BaseReadingSequences.classificationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sequenceSignature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.GoldenCoding.BaseReadingSequences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev irrationalClassificationArena : Arena where
  signature := sequenceSignature
  Law F := ∀ {β : ℝ≥0} (_ : 1 < β) (_ : ∀ k : ℕ, 1 ≤ k → Irrational ((β : ℝ) ^ k)),
    (∀ x : ℝ≥0, PairwiseConsistent β (readingSequence β x)) ∧
    (∀ l m : ℕ, 1 ≤ m →
      PairwiseConsistent β (loweredReadingSequence β l m) ∧
        ∀ x : ℝ≥0, readingSequence β x ≠ loweredReadingSequence β l m) ∧
    ∀ n : ℕ → ℕ, PairwiseConsistent β n →
      ((∃! x : ℝ≥0, readingSequence β x = F.readout () () n) ∧
        ¬ ∃ p : ℕ × ℕ, 1 ≤ p.2 ∧ loweredReadingSequence β p.1 p.2 = n) ∨
      ((∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ loweredReadingSequence β p.1 p.2 = n) ∧
        ¬ ∃ x : ℝ≥0, readingSequence β x = n)

private theorem irrationalClassification_rejected : ¬ irrationalClassificationArena.Law sequenceConstant := by
  intro h
  obtain ⟨hread, -, hclass⟩ := h one_lt_phi phi_pow_irrational
  rcases hclass _ (hread 0) with ⟨⟨x, hx, -⟩, -⟩ | ⟨-, hno⟩
  · exact reading_ne_one two_le_phi_sq x hx
  · exact hno ⟨0, rfl⟩

def irrationalClassificationFamily : Registration irrationalClassificationArena (type_of% @pairwiseConsistent_classification_of_irrational_pow) where
  actual := sequenceActual
  bridge := Iff.rfl
  variation := ⟨@pairwiseConsistent_classification_of_irrational_pow, sequenceConstant, irrationalClassification_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ irrationalClassification_rejected
  dependence := sequenceDepends

def irrationalClassificationRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairwiseConsistent_classification_of_irrational_pow) (Realization sequenceSignature) Unit Unit where
  unitName :=
    `D5.S3.Observer.GoldenCoding.BaseReadingSequences.pairwiseConsistent_classification_of_irrational_pow.__information_unit
  realizationName := `Reg.D5.S3.Observer.GoldenCoding.BaseReadingSequences.irrationalClassificationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨irrationalClassificationArena⟩
  objectArena := .source ⟨irrationalClassificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source irrationalClassificationArena ⟨irrationalClassificationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sequenceSignature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.GoldenCoding.BaseReadingSequences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Observer.GoldenCoding.BaseReadingSequences
