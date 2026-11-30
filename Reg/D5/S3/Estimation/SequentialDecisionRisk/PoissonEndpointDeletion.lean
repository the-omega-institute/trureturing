import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
import Reg.Support.DependentFamily

/-! Source-bound registrations of the law, deletion flow, and clipping. -/

namespace Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion

open LeanInformationAudit MeasureTheory ProbabilityTheory
open scoped NNReal
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion

noncomputable section

abbrev outgoingSignature : Signature where
  Params := ℕ
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def outgoingActual : Realization outgoingSignature :=
  realize outgoingSignature (fun _ L x => ∑' y : State L, q x y) (fun e => nomatch e)

def outgoingRejected : Realization outgoingSignature :=
  realize outgoingSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev outgoingArena : Arena where
  signature := outgoingSignature
  Law R := ∀ {L : ℕ} (x : State L), R.readout () L x = outgoingRate x

private def zeroSource : State 1 := (0, 0, 0)

private def twoSource : State 1 := (0, 0, 2)

private theorem zero_rate : outgoingRate zeroSource = 0 := by
  change (((1 : ℕ) : ℝ) - 1 / 2) * ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) +
    (((1 : ℕ) : ℝ) - 1) * ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) +
    ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) = 0
  norm_num

private theorem two_rate : outgoingRate twoSource = 1 := by
  change (((1 : ℕ) : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) +
    (((1 : ℕ) : ℝ) - 1) * ((2 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) +
    ((0 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 1
  norm_num

private theorem outgoingRejected_fails : ¬ outgoingArena.Law outgoingRejected := by
  intro law
  have h := law twoSource
  change 0 = outgoingRate twoSource at h
  rw [two_rate] at h
  exact zero_ne_one h

def outgoingFamily : Registration outgoingArena (type_of% @outgoing_mass) where
  actual := outgoingActual
  bridge := Iff.rfl
  variation := ⟨@outgoing_mass, outgoingRejected, outgoingRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨outgoingRejected, ?_, rfl, outgoingRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨1, zeroSource, twoSource, ?_⟩
    change (∑' y, q zeroSource y) ≠ ∑' y, q twoSource y
    rw [outgoing_mass, outgoing_mass, zero_rate, two_rate]
    exact zero_ne_one

def outgoingRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@outgoing_mass) (Realization outgoingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion.outgoingUnit
  realizationName := ``outgoingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨outgoingArena⟩
  objectArena := .source ⟨outgoingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outgoingArena ⟨outgoingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outgoingSignature outgoingActual.readout outgoingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def oneSource : State 1 := (0, 0, 1)

private theorem zero_endpoint (u : ℝ≥0) : endpointMass u (0 : Fin 1) = 1 := by
  simp [endpointMass]

private theorem at_zero_joint : jointMass 0 0 zeroSource = 1 := by
  simp [jointMass, zeroSource, zero_endpoint, poissonMeasure_real_singleton]

private theorem at_one_joint : jointMass 0 0 oneSource = 0 := by
  simp [jointMass, oneSource, zero_endpoint, poissonMeasure_real_singleton]

private theorem at_zero_clip : clippedRow 1 zeroSource zeroSource = 1 := by
  have hq : q zeroSource zeroSource = 0 := by simp [q, zeroSource]
  simp [clippedRow, zero_rate]

private theorem at_two_clip : clippedRow 1 zeroSource twoSource = 0 := by
  have hq : q zeroSource twoSource = 0 := by simp [q, zeroSource, twoSource]
  have hne : twoSource ≠ zeroSource := by decide
  simp [clippedRow, hne, hq]

private theorem short_tail (u : ℝ≥0) : endpointTail u (0 : Fin 1) = 0 := by
  simp [endpointTail]


abbrev massSignature : Signature where
  Params := Σ _ : ℝ≥0, Σ _ : ℝ≥0, ℕ
  State p := State p.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def massActual : Realization massSignature :=
  realize massSignature (fun _ ⟨u, τ, _⟩ x => jointMass u τ x) (fun e => nomatch e)

def massRejected : Realization massSignature :=
  realize massSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev massArena : Arena where
  signature := massSignature
  Law R := ∀ (u τ : ℝ≥0) {L : ℕ}, 0 < L →
    (∀ x : State L, 0 ≤ R.readout () ⟨u, τ, L⟩ x) ∧ HasSum (jointMass (L := L) u τ) 1

private theorem massRejected_fails : ¬ massArena.Law massRejected := by
  intro law
  have h := (law 0 0 (L := 1) (by decide)).1 zeroSource
  norm_num [massRejected, realize] at h

def massFamily : Registration massArena (type_of% @jointMass_probability) where
  actual := massActual
  bridge := Iff.rfl
  variation := ⟨@jointMass_probability, massRejected, massRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨massRejected, ?_, rfl, massRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨0, 0, 1⟩, zeroSource, oneSource, ?_⟩
    change jointMass 0 0 zeroSource ≠ jointMass 0 0 oneSource
    rw [at_zero_joint, at_one_joint]
    exact one_ne_zero

def massRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@jointMass_probability) (Realization massSignature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion.massUnit
  realizationName := ``massFamily
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature massActual.readout massActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev clipSignature : Signature where
  Params := Σ _ : ℝ, Σ L : ℕ, State L
  State p := State p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def clipActual : Realization clipSignature :=
  realize clipSignature (fun _ ⟨N, _, x⟩ y => clippedRow N x y) (fun e => nomatch e)

def clipRejected : Realization clipSignature :=
  realize clipSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev clipArena : Arena where
  signature := clipSignature
  Law R := ∀ (N : ℝ), 0 < N → ∀ {L : ℕ} (x : State L),
    (∀ y, 0 ≤ R.readout () ⟨N, L, x⟩ y) ∧ (∑' y, clippedRow N x y) = 1

private theorem clipRejected_fails : ¬ clipArena.Law clipRejected := by
  intro law
  have h := (law 1 (by norm_num) zeroSource).1 zeroSource
  norm_num [clipRejected, realize] at h

def clipFamily : Registration clipArena (type_of% @clippedRow_probability) where
  actual := clipActual
  bridge := Iff.rfl
  variation := ⟨@clippedRow_probability, clipRejected, clipRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨clipRejected, ?_, rfl, clipRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 1, zeroSource⟩, zeroSource, twoSource, ?_⟩
    change clippedRow 1 zeroSource zeroSource ≠ clippedRow 1 zeroSource twoSource
    rw [at_zero_clip, at_two_clip]
    exact one_ne_zero

def clipRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@clippedRow_probability) (Realization clipSignature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion.clipUnit
  realizationName := ``clipFamily
  realizationSource := none
  generated := false
  arena := .source ⟨clipArena⟩
  objectArena := .source ⟨clipArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source clipArena ⟨clipFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize clipSignature clipActual.readout clipActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev errorSignature : Signature where
  Params := Σ _ : ℝ, ℕ
  State p := State p.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def errorActual : Realization errorSignature :=
  realize errorSignature (fun _ ⟨N, _⟩ x => max (outgoingRate x / N - 1) 0) (fun e => nomatch e)

def errorRejected : Realization errorSignature :=
  realize errorSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev errorArena : Arena where
  signature := errorSignature
  Law R := ∀ (N : ℝ), 0 < N → ∀ {L : ℕ} (x : State L),
    (∑' y, |clippedRow N x y - signedRow N x y|) = 2 * R.readout () ⟨N, L⟩ x ∧
      (∑' y, |clippedRow N x y - signedRow N x y|) ≤ 2 * (outgoingRate x / N) ^ 2

private theorem errorRejected_fails : ¬ errorArena.Law errorRejected := by
  intro law
  have hN : 0 < (1 / 2 : ℝ) := by norm_num
  have h := (law (1 / 2) hN twoSource).1
  rw [(clipping_row_l1 _ hN twoSource).1, two_rate] at h
  norm_num [errorRejected, realize] at h

def errorFamily : Registration errorArena (type_of% @clipping_row_l1) where
  actual := errorActual
  bridge := Iff.rfl
  variation := ⟨@clipping_row_l1, errorRejected, errorRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨errorRejected, ?_, rfl, errorRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1 / 2, 1⟩, zeroSource, twoSource, ?_⟩
    change max (outgoingRate zeroSource / (1 / 2) - 1) 0 ≠
      max (outgoingRate twoSource / (1 / 2) - 1) 0
    rw [zero_rate, two_rate]
    norm_num

def errorRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@clipping_row_l1) (Realization errorSignature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion.errorUnit
  realizationName := ``errorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨errorArena⟩
  objectArena := .source ⟨errorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source errorArena ⟨errorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize errorSignature errorActual.readout errorActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev incomingSignature : Signature where
  Params := Σ _ : ℝ≥0, Σ _ : ℝ≥0, Σ L : ℕ, Σ _ : Fin L, Fin L
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def incomingActual : Realization incomingSignature :=
  realize incomingSignature
    (fun _ ⟨u, τ, L, r, s⟩ k => ∑' x : State L, jointMass u τ x * q x (r, s, k))
    (fun e => nomatch e)

def incomingRejected : Realization incomingSignature :=
  realize incomingSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev incomingArena : Arena where
  signature := incomingSignature
  Law R := ∀ (u τ : ℝ≥0) {L : ℕ} (r s : Fin L) (k : ℕ),
    R.readout () ⟨u, τ, L, r, s⟩ k =
      jointMass u τ (r, s, k) *
        (((L : ℝ) - 1 / 2) * (τ : ℝ) ^ 2 + ((L : ℝ) - 1) * (τ : ℝ) +
          (τ : ℝ) * endpointTail u r + (τ : ℝ) * endpointTail u s)

private theorem incomingRejected_fails : ¬ incomingArena.Law incomingRejected := by
  intro law
  have h := law 0 2 (L := 1) 0 0 0
  have hpositive : 0 < Real.exp (-2) := Real.exp_pos _
  norm_num [incomingRejected, realize, jointMass, zero_endpoint, short_tail,
    poissonMeasure_real_singleton] at h
  linarith

def incomingFamily : Registration incomingArena (type_of% @incoming_mass) where
  actual := incomingActual
  bridge := Iff.rfl
  variation := ⟨@incoming_mass, incomingRejected, incomingRejected_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨incomingRejected, ?_, rfl, incomingRejected_fails⟩
      intro other h
      exact (h (Subsingleton.elim _ _)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨0, 2, 1, 0, 0⟩, 0, 1, ?_⟩
    change (∑' x : State 1, jointMass 0 2 x * q x (0, 0, 0)) ≠
      ∑' x : State 1, jointMass 0 2 x * q x (0, 0, 1)
    rw [incoming_mass, incoming_mass]
    have hpositive : 0 < Real.exp (-2) := Real.exp_pos _
    norm_num [jointMass, zero_endpoint, short_tail, poissonMeasure_real_singleton]

def incomingRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@incoming_mass) (Realization incomingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion.incomingUnit
  realizationName := ``incomingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨incomingArena⟩
  objectArena := .source ⟨incomingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source incomingArena ⟨incomingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize incomingSignature incomingActual.readout incomingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Estimation.SequentialDecisionRisk.PoissonEndpointDeletion
