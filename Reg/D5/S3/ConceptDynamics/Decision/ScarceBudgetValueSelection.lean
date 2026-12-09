import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
import Reg.Support.SingleDependentReadout

/-! Owning-mirror registration attempt. Each registration observes one biconditional
of the source statement as a readout on two propositions and keeps every binder and
every other clause of the source telescope. The report classifies all four as
`declared_unresolved` (IE-C050 `ClosedTruthReadout`, `unclassified_form`); they are
not declared-validated registrations. -/

noncomputable section
universe u
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
open _root_.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- One observation comparing two propositions. -/
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Prop) (fun _ => Prop → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ left right => left ↔ right) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), True, False, ?_⟩
  intro he
  have h := congrFun he True
  simp [actual, realize] at h

abbrev maximal_arena : Arena where
  signature := signature
  Law R := ∀ {T : Type u} (Feasible : Finset T → Prop) (bundle : Finset T),
    R.readout () () (Maximal Feasible bundle)
        (UniqueBest Feasible (indicatorValue bundle) bundle) ∧
      (Maximal Feasible bundle ↔ ∃ value : T → ℕ, UniqueBest Feasible value bundle)

private theorem maximal_rejected_law : ¬ maximal_arena.{u}.Law rejected := by
  intro h
  exact (h (T := PUnit) (fun _ => True) ∅).1

def maximal_family :
    Registration maximal_arena.{u}
      (type_of% @maximal_iff_uniqueBest_indicatorValue.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@maximal_iff_uniqueBest_indicatorValue.{u}, rejected, maximal_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    maximal_arena.Law actual rejected maximal_rejected_law
  dependence := dependence

def maximal_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@maximal_iff_uniqueBest_indicatorValue.{u})
    (Realization signature) Type Unit where
  unitName :=
    .str (.str `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
      "maximal_iff_uniqueBest_indicatorValue") "__information_unit"
  realizationName := `Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection.maximal_family
  realizationSource := none
  generated := false
  arena := .source ⟨maximal_arena⟩
  objectArena := .source ⟨maximal_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maximal_arena ⟨maximal_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ left right => left ↔ right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some Prop
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms maximal_family
#print axioms maximal_audit

abbrev extension_arena : Arena where
  signature := signature
  Law R := ∀ {T : Type u} (cost : T → ℕ) (budget : ℕ),
    R.readout () () {target | cost target = 0}.Finite
      (∀ bundle : Finset T, Affordable cost budget bundle →
        ∃ (value : T → ℕ) (maximal : Finset T),
          bundle ⊆ maximal ∧ UniqueBest (Affordable cost budget) value maximal)

private theorem extension_rejected_law : ¬ extension_arena.{u}.Law rejected := by
  intro h
  exact h (T := PUnit) (fun _ => 0) 0

def extension_family :
    Registration extension_arena.{u}
      (type_of% @free_finite_iff_affordable_extends_to_uniqueBest.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@free_finite_iff_affordable_extends_to_uniqueBest.{u}, rejected, extension_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    extension_arena.Law actual rejected extension_rejected_law
  dependence := dependence

def extension_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@free_finite_iff_affordable_extends_to_uniqueBest.{u})
    (Realization signature) Type Unit where
  unitName :=
    .str (.str `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
      "free_finite_iff_affordable_extends_to_uniqueBest") "__information_unit"
  realizationName := `Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection.extension_family
  realizationSource := none
  generated := false
  arena := .source ⟨extension_arena⟩
  objectArena := .source ⟨extension_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extension_arena ⟨extension_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ left right => left ↔ right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some Prop
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms extension_family
#print axioms extension_audit

abbrev scarcePair_arena : Arena where
  signature := signature
  Law R := ∀ {T : Type u} (cost : T → ℕ) (budget : ℕ) {first second : T}
    (_distinct : first ≠ second),
    R.readout () () (budget < cost first + cost second)
        (∀ bundle : Finset T, Affordable cost budget bundle →
          ¬(first ∈ bundle ∧ second ∈ bundle)) ∧
      ({target | cost target = 0}.Finite → cost first ≤ budget → cost second ≤ budget →
        budget < cost first + cost second →
        ∃ (firstValue secondValue : T → ℕ) (firstBundle secondBundle : Finset T),
          UniqueBest (Affordable cost budget) firstValue firstBundle ∧
            UniqueBest (Affordable cost budget) secondValue secondBundle ∧
            first ∈ firstBundle ∧ second ∉ firstBundle ∧
            second ∈ secondBundle ∧ first ∉ secondBundle)

private theorem scarcePair_rejected_law : ¬ scarcePair_arena.{u}.Law rejected := by
  intro h
  exact (h (T := ULift.{u} Bool) (fun _ => 0) 0 (first := ⟨false⟩) (second := ⟨true⟩)
    (by simp)).1

def scarcePair_family :
    Registration scarcePair_arena.{u}
      (type_of% @scarce_pair_exclusion_and_opposite_uniqueBest.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@scarce_pair_exclusion_and_opposite_uniqueBest.{u}, rejected, scarcePair_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scarcePair_arena.Law actual rejected scarcePair_rejected_law
  dependence := dependence

def scarcePair_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@scarce_pair_exclusion_and_opposite_uniqueBest.{u})
    (Realization signature) Type Unit where
  unitName :=
    .str (.str `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
      "scarce_pair_exclusion_and_opposite_uniqueBest") "__information_unit"
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection.scarcePair_family
  realizationSource := none
  generated := false
  arena := .source ⟨scarcePair_arena⟩
  objectArena := .source ⟨scarcePair_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scarcePair_arena ⟨scarcePair_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ left right => left ↔ right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some Prop
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms scarcePair_family
#print axioms scarcePair_audit

abbrev miss_arena : Arena where
  signature := signature
  Law R := ∀ {T : Type u} (cost : T → ℕ) (budget : ℕ),
    R.readout () ()
      (∀ valuations : Set (T → ℕ), valuations.Finite →
        {bundle : Finset T |
          (∃ value, UniqueBest (Affordable cost budget) value bundle) ∧
            ∀ value ∈ valuations,
              ¬UniqueBest (Affordable cost budget) value bundle}.Infinite)
      ({target | cost target = 0}.Finite ∧ {target | cost target ≤ budget}.Infinite)

private theorem miss_rejected_law : ¬ miss_arena.{u}.Law rejected := by
  intro h
  exact h (T := PUnit) (fun _ => 0) 0

def miss_family :
    Registration miss_arena.{u}
      (type_of% @finite_valuations_miss_infinitely_many_uniqueBest_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@finite_valuations_miss_infinitely_many_uniqueBest_iff.{u}, rejected, miss_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    miss_arena.Law actual rejected miss_rejected_law
  dependence := dependence

def miss_audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@finite_valuations_miss_infinitely_many_uniqueBest_iff.{u})
    (Realization signature) Type Unit where
  unitName :=
    .str (.str `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
      "finite_valuations_miss_infinitely_many_uniqueBest_iff") "__information_unit"
  realizationName := `Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection.miss_family
  realizationSource := none
  generated := false
  arena := .source ⟨miss_arena⟩
  objectArena := .source ⟨miss_arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source miss_arena ⟨miss_family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ left right => left ↔ right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some Prop
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms miss_family
#print axioms miss_audit

end Reg.D5.S3.ConceptDynamics.Decision.ScarceBudgetValueSelection
