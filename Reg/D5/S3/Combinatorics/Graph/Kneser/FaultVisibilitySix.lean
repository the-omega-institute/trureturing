import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the two visibility maxima at order `k + 6`. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Finset (Edge (k + 6))) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev mutualArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 6)), R.readout () k X = q ∧ MutualShortest X k}
      ((k + 6).choose 2 - k - 5)

abbrev outerArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 6)), R.readout () k X = q ∧ OuterShortest X k}
      ((k + 6).choose 2 - k - 8)

private theorem rejected_law (visibility : (k : ℕ) → Finset (Edge (k + 6)) → Prop)
    (offset : ℕ) (hpositive : 0 < (60 + 6 : ℕ).choose 2 - 60 - offset) :
    ¬ (∀ (k : ℕ), 60 ≤ k →
      IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 6)), rejected.readout () k X = q ∧ visibility k X}
        ((k + 6).choose 2 - k - offset)) := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 60 (by decide)).1
  exact (Nat.ne_of_gt hpositive) hcard.symm

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge (60 + 6) := ⟨{0, 1}, by decide⟩
  refine ⟨60, ∅, {e}, ?_⟩
  simp [actual, realize]

def mutualSource : Registration mutualArena (type_of% (@mutual_six_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_six_exact, rejected,
    rejected_law (fun k X => MutualShortest X k) 5 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualArena.Law actual rejected
    (rejected_law (fun k X => MutualShortest X k) 5 (by decide))
  dependence := actual_depends

def mutualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_six_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_six_exact "__information_unit"
  realizationName := ``mutualSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualArena⟩
  objectArena := .source ⟨mutualArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualArena ⟨mutualSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outerSource : Registration outerArena (type_of% (@outer_six_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_six_exact, rejected,
    rejected_law (fun k X => OuterShortest X k) 8 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerArena.Law actual rejected
    (rejected_law (fun k X => OuterShortest X k) 8 (by decide))
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_six_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_six_exact "__information_unit"
  realizationName := ``outerSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerArena⟩
  objectArena := .source ⟨outerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerArena ⟨outerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

noncomputable section

open SimpleGraph

abbrev degreeSumSignature : Signature where
  Params := Type u
  State V := Finset (Sym2 V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def degreeSumActual : Realization degreeSumSignature.{u} :=
  realize degreeSumSignature (fun _ _ X => X.card) (fun e => nomatch e)

private def degreeSumRejected : Realization degreeSumSignature.{u} :=
  realize degreeSumSignature (fun _ _ _ => 1) (fun e => nomatch e)

-- The filter keeps the source predicate and uses a recursive Boolean comparison in the Law.
private def degreeThresholdLE : ℕ → ℕ → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | i + 1, j + 1 => degreeThresholdLE i j

private theorem degreeThresholdLE_eq (i j : ℕ) : degreeThresholdLE i j = Nat.ble i j := by
  induction i generalizing j with
  | zero => simp [degreeThresholdLE, Nat.ble]
  | succ i ih =>
    cases j with
    | zero => simp [degreeThresholdLE, Nat.ble]
    | succ j => simpa [degreeThresholdLE, Nat.ble] using ih j

private def degreeThresholdDecision (low degree : ℕ) : Decidable (low < degree) :=
  @Decidable.intro (low < degree) (degreeThresholdLE low.succ degree) (by
    rw [degreeThresholdLE_eq]
    change (Nat.ble low.succ degree).Reflects (low.succ ≤ degree)
    match h : Nat.ble low.succ degree with
    | true => exact Nat.le_of_ble_eq_true h
    | false =>
      exact Nat.not_le_of_not_ble_eq_true (fun he => Bool.noConfusion (he ▸ h :)))

abbrev degreeSumArena : Arena where
  signature := degreeSumSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {low cap : ℕ}, (∀ v, G.degree v ≤ cap) →
    2 * R.readout () V G.edgeFinset ≤ Fintype.card V * low +
      (cap - low) *
        (@Finset.filter V (fun v => low < G.degree v)
          (fun v => degreeThresholdDecision low (G.degree v)) Finset.univ).card

private theorem degreeSumRejectedLaw : ¬ degreeSumArena.{u}.Law degreeSumRejected := by
  intro h
  let V := ULift.{u} Unit
  let G : SimpleGraph V := ⊥
  let : DecidableRel G.Adj := fun _ _ => isFalse (by simp [G])
  have hcap : ∀ v, G.degree v ≤ 0 := by intro v; simp [G, SimpleGraph.degree]
  have hbad := h G (low := 0) (cap := 0) hcap
  simp [degreeSumRejected, realize] at hbad

private theorem degreeSumDependence :
    ObservationalDependence degreeSumSignature.{u} degreeSumActual := by
  intro i
  let V := ULift.{u} Unit
  let v : V := ⟨()⟩
  exact ⟨V, ∅, {s(v, v)}, by simp [degreeSumActual, realize]⟩

private theorem degreeSumBridge :
    (type_of% @degree_sum_le_of_degree_le.{u}) ↔ degreeSumArena.{u}.Law degreeSumActual := by
  have decisionEquality {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (low : ℕ) :
      (fun v => degreeThresholdDecision low (G.degree v)) =
        (fun v => Nat.decLt low (G.degree v)) := funext fun _ => Subsingleton.elim _ _
  constructor
  · intro h V instF G instAdj low cap hcap
    change 2 * G.edgeFinset.card ≤ Fintype.card V * low + _
    rw [decisionEquality G low]
    exact h G hcap
  · intro h V instF G instAdj low cap hcap
    have hb := h G (low := low) hcap
    change 2 * G.edgeFinset.card ≤ Fintype.card V * low +
      (cap - low) *
        (@Finset.filter V (fun v => low < G.degree v)
          (fun v => degreeThresholdDecision low (G.degree v)) Finset.univ).card at hb
    rwa [decisionEquality G low] at hb

def degreeSumSource :
    Registration degreeSumArena.{u} (type_of% @degree_sum_le_of_degree_le.{u}) where
  actual := degreeSumActual
  bridge := degreeSumBridge
  variation := ⟨degreeSumBridge.mp (@degree_sum_le_of_degree_le.{u}),
    degreeSumRejected, degreeSumRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨degreeSumRejected, ?_, rfl, degreeSumRejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := degreeSumDependence

abbrev outsideNeighborhoodsSignature : Signature where
  Params := Type u
  State V := Finset V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def outsideNeighborhoodsActual : Realization outsideNeighborhoodsSignature.{u} :=
  realize outsideNeighborhoodsSignature (fun _ _ S => S.card) (fun e => nomatch e)

private def outsideNeighborhoodsRejected : Realization outsideNeighborhoodsSignature.{u} :=
  realize outsideNeighborhoodsSignature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev outsideNeighborhoodsArena : Arena where
  signature := outsideNeighborhoodsSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (a b : V), G.degree a + G.degree b + 2 < R.readout () V S →
    ∃ c ∈ S, a ≠ c ∧ b ≠ c ∧ ¬G.Adj a c ∧ ¬G.Adj b c

private theorem outsideNeighborhoodsRejectedLaw :
    ¬ outsideNeighborhoodsArena.{u}.Law outsideNeighborhoodsRejected := by
  intro h
  let V := ULift.{u} Unit
  let v : V := ⟨()⟩
  let G : SimpleGraph V := ⊥
  let : DecidableRel G.Adj := fun _ _ => isFalse (by simp [G])
  have hS : G.degree v + G.degree v + 2 < outsideNeighborhoodsRejected.readout () V ∅ := by
    simp [outsideNeighborhoodsRejected, realize]
  obtain ⟨c, hc, _⟩ := h G ∅ v v hS
  exact Finset.notMem_empty c hc

private theorem outsideNeighborhoodsDependence :
    ObservationalDependence outsideNeighborhoodsSignature.{u} outsideNeighborhoodsActual := by
  intro i
  let V := ULift.{u} Unit
  let v : V := ⟨()⟩
  exact ⟨V, ∅, {v}, by simp [outsideNeighborhoodsActual, realize]⟩

def outsideNeighborhoodsSource :
    Registration outsideNeighborhoodsArena.{u} (type_of% @exists_outside_neighborhoods.{u}) where
  actual := outsideNeighborhoodsActual
  bridge := Iff.rfl
  variation := ⟨@exists_outside_neighborhoods.{u}, outsideNeighborhoodsRejected,
    outsideNeighborhoodsRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨outsideNeighborhoodsRejected, ?_, rfl, outsideNeighborhoodsRejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := outsideNeighborhoodsDependence

def degreeSumRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@degree_sum_le_of_degree_le.{u}) (Realization degreeSumSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``degree_sum_le_of_degree_le "__information_unit"
  realizationName := ``degreeSumSource
  realizationSource := none
  generated := false
  arena := .source ⟨degreeSumArena.{u}⟩
  objectArena := .source ⟨degreeSumArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeSumArena.{u} ⟨degreeSumSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSumSignature.{u} (fun _ _ X => X.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outsideNeighborhoodsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_outside_neighborhoods.{u}) (Realization outsideNeighborhoodsSignature.{u})
      Unit Unit where
  unitName := Lean.Name.str ``exists_outside_neighborhoods "__information_unit"
  realizationName := ``outsideNeighborhoodsSource
  realizationSource := none
  generated := false
  arena := .source ⟨outsideNeighborhoodsArena.{u}⟩
  objectArena := .source ⟨outsideNeighborhoodsArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source outsideNeighborhoodsArena.{u} ⟨outsideNeighborhoodsSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outsideNeighborhoodsSignature.{u} (fun _ _ S => S.card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
