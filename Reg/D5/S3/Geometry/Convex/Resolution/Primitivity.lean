import D5.S3.Geometry.Convex.Resolution.Primitivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound registrations for pair generation, rule closure, and resolution exclusion. -/

namespace Reg.D5.S3.Geometry.Convex.Resolution.Primitivity

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.Geometry.Convex.PairClosure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
universe u

private abbrev GroundParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, Σ _ : DecidableEq E, Finset E

private abbrev signature : Signature where
  Params := GroundParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ : Unit) (p : GroundParams.{u}) (seed : Finset p.1) : Finset p.1 :=
  @hull p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 seed

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev primitiveArena : Arena where
  signature := signature.{u}
  Law readout :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X : Finset E),
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
        readout.readout () ⟨E, group, module, equality, X⟩ {a, b} = X) ↔
        ¬ ∃ (B : Type u) (_ : DecidableEq B) (R : Resolution X B) (b : B),
          b ∈ R.Y ∧ 1 < R.Y.card ∧ 1 < (fibre X R.p b).card

private theorem rejected_primitive : ¬ primitiveArena.{u}.Law rejected := by
  classical
  intro law
  let X : Finset (ULift.{u} ℝ) := {0, 1}
  have pairs : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → hull X {a, b} = X :=
    pair_test_of_card_le_two (by simp [X])
  have empty_eq := (law X).mpr ((pair_test_iff_primitive X).mp pairs)
    0 (by simp [X]) 1 (by simp [X]) zero_ne_one
  have hzero : 0 ∈ X := by simp [X]
  exact Finset.notMem_empty _ (empty_eq.symm ▸ hzero)

private theorem empty_closed {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (X : Finset E) : Closed X ∅ := by
  intro P q rule contained
  have emptyPremises : P = ∅ := Finset.subset_empty.mp contained
  cases rule <;> simp at emptyPremises

private theorem observation_varies : ObservationalDependence signature.{u} actual := by
  classical
  intro role
  let X : Finset (ULift.{u} ℝ) := {0}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, X⟩, ∅, X, ?_⟩
  change hull X ∅ ≠ hull X X
  intro equal
  have hzero : 0 ∈ hull X X := subset_hull X X (by simp [X])
  exact Finset.notMem_empty _
    (hull_minimal Finset.Subset.rfl (empty_closed X) (equal.symm ▸ hzero))

private theorem sensitivity {arena : Arena} (observation bad : Realization arena.signature)
    (roleUnique : Subsingleton arena.signature.Role) (noAnchor : IsEmpty arena.signature.Anchor)
    (anchors : observation.anchor = bad.anchor) (fails : ¬ arena.Law bad) :
    Sensitivity arena observation := by
  constructor
  · intro role
    refine ⟨bad, ?_, anchors, fails⟩
    intro other different
    exact (different (roleUnique.allEq other role)).elim
  · intro anchor
    exact (noAnchor.false anchor).elim

private def filled : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2.2.2) (fun e => nomatch e)

private def singletonZero : Realization signature.{u} :=
  realize signature (fun _ p _ => {p.2.1.toZero.zero}) (fun e => nomatch e)

private theorem zero_mem_ground {E : Type u} [AddCommGroup E] [One E] [DecidableEq E] :
    (0 : E) ∈ ({0, 1} : Finset E) := Finset.mem_insert_self _ _

private theorem size_two {E : Type u} [AddCommGroup E] [One E] [DecidableEq E] :
    ({0, 1} : Finset E).card ≤ 2 := by
  simpa using (Finset.card_insert_le (0 : E) ({1} : Finset E))

def primitive_source :
    Registration primitiveArena.{u} (type_of% (@pair_test_iff_primitive.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_test_iff_primitive.{u}, rejected, rejected_primitive⟩
  sensitivity := sensitivity (arena := primitiveArena) actual rejected
    inferInstance inferInstance rfl rejected_primitive
  dependence := observation_varies

def primitive_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_iff_primitive.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_iff_primitive.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.primitive_source
  realizationSource := none
  generated := false
  arena := .source ⟨primitiveArena.{u}⟩
  objectArena := .source ⟨primitiveArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primitiveArena ⟨primitive_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev no_proper_closed_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X : Finset E),
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
        O.readout () ⟨E, group, module, equality, X⟩ {a, b} = X) ↔
        ¬ ∃ S ⊆ X, 1 < S.card ∧ S.card < X.card ∧ Closed X S

private theorem no_proper_closed_fails : ¬ no_proper_closed_arena.{u}.Law rejected := by
  classical
  intro law
  have forced := (law ({0, 1} : Finset (ULift.{u} ℝ))).mpr (by
    rintro ⟨S, _, hbig, hproper, _⟩
    have hsize := size_two (E := ULift.{u} ℝ)
    omega)
  have eq := forced 0 zero_mem_ground 1 (by simp) zero_ne_one
  exact Finset.notMem_empty 0 (eq.symm ▸ zero_mem_ground)

def no_proper_closed_source :
    Registration no_proper_closed_arena.{u} (type_of% (@pair_test_iff_no_proper_closed.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_test_iff_no_proper_closed.{u}, rejected, no_proper_closed_fails⟩
  sensitivity := sensitivity (arena := no_proper_closed_arena) actual rejected
    inferInstance inferInstance rfl no_proper_closed_fails
  dependence := observation_varies

def no_proper_closed_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_iff_no_proper_closed.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_iff_no_proper_closed.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.no_proper_closed_source
  realizationSource := none
  generated := false
  arena := .source ⟨no_proper_closed_arena.{u}⟩
  objectArena := .source ⟨no_proper_closed_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source no_proper_closed_arena ⟨no_proper_closed_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev no_internal_t2_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X : Finset E),
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
        O.readout () ⟨E, group, module, equality, X⟩ {a, b} = X) ↔
        ¬ ∃ S ⊆ X, 1 < S.card ∧ S.card < X.card ∧ Internal X S ∧ T2 X S

private theorem no_internal_t2_fails : ¬ no_internal_t2_arena.{u}.Law rejected := by
  classical
  intro law
  have forced := (law ({0, 1} : Finset (ULift.{u} ℝ))).mpr (by
    rintro ⟨S, _, hbig, hproper, _⟩
    have hsize := size_two (E := ULift.{u} ℝ)
    omega)
  have eq := forced 0 zero_mem_ground 1 (by simp) zero_ne_one
  exact Finset.notMem_empty 0 (eq.symm ▸ zero_mem_ground)

def no_internal_t2_source :
    Registration no_internal_t2_arena.{u} (type_of% (@pair_test_iff_no_internal_t2.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_test_iff_no_internal_t2.{u}, rejected, no_internal_t2_fails⟩
  sensitivity := sensitivity (arena := no_internal_t2_arena) actual rejected
    inferInstance inferInstance rfl no_internal_t2_fails
  dependence := observation_varies

def no_internal_t2_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_iff_no_internal_t2.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_iff_no_internal_t2.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.no_internal_t2_source
  realizationSource := none
  generated := false
  arena := .source ⟨no_internal_t2_arena.{u}⟩
  objectArena := .source ⟨no_internal_t2_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source no_internal_t2_arena ⟨no_internal_t2_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev no_v1_v2_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X : Finset E),
      (∀ a ∈ X, ∀ b ∈ X, a ≠ b →
        O.readout () ⟨E, group, module, equality, X⟩ {a, b} = X) ↔
        ¬ ∃ S ⊆ X, 1 < S.card ∧ S.card < X.card ∧ V1 X S ∧ V2 X S

private theorem no_v1_v2_fails : ¬ no_v1_v2_arena.{u}.Law rejected := by
  classical
  intro law
  have forced := (law ({0, 1} : Finset (ULift.{u} ℝ))).mpr (by
    rintro ⟨S, _, hbig, hproper, _⟩
    have hsize := size_two (E := ULift.{u} ℝ)
    omega)
  have eq := forced 0 zero_mem_ground 1 (by simp) zero_ne_one
  exact Finset.notMem_empty 0 (eq.symm ▸ zero_mem_ground)

def no_v1_v2_source :
    Registration no_v1_v2_arena.{u} (type_of% (@pair_test_iff_no_v1_v2.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_test_iff_no_v1_v2.{u}, rejected, no_v1_v2_fails⟩
  sensitivity := sensitivity (arena := no_v1_v2_arena) actual rejected
    inferInstance inferInstance rfl no_v1_v2_fails
  dependence := observation_varies

def no_v1_v2_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_iff_no_v1_v2.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_iff_no_v1_v2.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.no_v1_v2_source
  realizationSource := none
  generated := false
  arena := .source ⟨no_v1_v2_arena.{u}⟩
  objectArena := .source ⟨no_v1_v2_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source no_v1_v2_arena ⟨no_v1_v2_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev proper_pair_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X : Finset E),
      (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧
        O.readout () ⟨E, group, module, equality, X⟩ {a, b} ≠ X) ↔
        ∃ S ⊆ X, 1 < S.card ∧ S.card < X.card ∧ Closed X S

private theorem proper_pair_fails : ¬ proper_pair_arena.{u}.Law rejected := by
  classical
  intro law
  obtain ⟨S, _, hbig, hproper, _⟩ := (law ({0, 1} : Finset (ULift.{u} ℝ))).mp
    ⟨0, zero_mem_ground, 1, by simp, zero_ne_one, fun eq =>
      Finset.notMem_empty 0 (eq.symm ▸ zero_mem_ground)⟩
  have hsize := size_two (E := ULift.{u} ℝ)
  omega

def proper_pair_source :
    Registration proper_pair_arena.{u} (type_of% (@exists_proper_pair_hull_iff.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_proper_pair_hull_iff.{u}, rejected, proper_pair_fails⟩
  sensitivity := sensitivity (arena := proper_pair_arena) actual rejected
    inferInstance inferInstance rfl proper_pair_fails
  dependence := observation_varies

def proper_pair_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_proper_pair_hull_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.exists_proper_pair_hull_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.proper_pair_source
  realizationSource := none
  generated := false
  arena := .source ⟨proper_pair_arena.{u}⟩
  objectArena := .source ⟨proper_pair_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source proper_pair_arena ⟨proper_pair_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg",
        "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev small_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X : Finset E} (_size : X.card ≤ 2),
      ∀ a ∈ X, ∀ b ∈ X, a ≠ b →
        O.readout () ⟨E, group, module, equality, X⟩ {a, b} = X

private theorem small_fails : ¬ small_arena.{u}.Law rejected := by
  classical
  intro law
  have eq := law (X := ({0, 1} : Finset (ULift.{u} ℝ))) size_two
    0 zero_mem_ground 1 (by simp) zero_ne_one
  exact Finset.notMem_empty 0 (eq.symm ▸ zero_mem_ground)

def small_source :
    Registration small_arena.{u} (type_of% (@pair_test_of_card_le_two.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pair_test_of_card_le_two.{u}, rejected, small_fails⟩
  sensitivity := sensitivity (arena := small_arena) actual rejected
    inferInstance inferInstance rfl small_fails
  dependence := observation_varies

def small_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_of_card_le_two.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_of_card_le_two.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.small_source
  realizationSource := none
  generated := false
  arena := .source ⟨small_arena.{u}⟩
  objectArena := .source ⟨small_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source small_arena ⟨small_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev extensive_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] (X U : Finset E),
      U ⊆ O.readout () ⟨E, group, module, equality, X⟩ U

private theorem extensive_fails : ¬ extensive_arena.{u}.Law rejected := by
  classical
  intro law
  exact Finset.notMem_empty 0 (law (∅ : Finset (ULift.{u} ℝ)) {0} (by simp))

def extensive_source :
    Registration extensive_arena.{u} (type_of% (@subset_hull.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subset_hull.{u}, rejected, extensive_fails⟩
  sensitivity := sensitivity (arena := extensive_arena) actual rejected
    inferInstance inferInstance rfl extensive_fails
  dependence := observation_varies

def extensive_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@subset_hull.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.subset_hull.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.extensive_source
  realizationSource := none
  generated := false
  arena := .source ⟨extensive_arena.{u}⟩
  objectArena := .source ⟨extensive_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extensive_arena ⟨extensive_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev minimal_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X U T : Finset E} (_sub : U ⊆ T) (_closed : Closed X T),
      O.readout () ⟨E, group, module, equality, X⟩ U ⊆ T

private theorem minimal_fails : ¬ minimal_arena.{u}.Law filled := by
  classical
  intro law
  have bound := law (X := ({0} : Finset (ULift.{u} ℝ))) (U := ∅) (T := ∅)
    Finset.Subset.rfl (empty_closed _)
  change ({0} : Finset (ULift.{u} ℝ)) ⊆ ∅ at bound
  exact Finset.notMem_empty 0 (bound (by simp))

def minimal_source :
    Registration minimal_arena.{u} (type_of% (@hull_minimal.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hull_minimal.{u}, filled, minimal_fails⟩
  sensitivity := sensitivity (arena := minimal_arena) actual filled
    inferInstance inferInstance rfl minimal_fails
  dependence := observation_varies

def minimal_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hull_minimal.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.hull_minimal.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.minimal_source
  realizationSource := none
  generated := false
  arena := .source ⟨minimal_arena.{u}⟩
  objectArena := .source ⟨minimal_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimal_arena ⟨minimal_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev in_ground_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X U : Finset E} (_sub : U ⊆ X),
      O.readout () ⟨E, group, module, equality, X⟩ U ⊆ X

private theorem in_ground_fails : ¬ in_ground_arena.{u}.Law singletonZero := by
  classical
  intro law
  have bound := law (X := (∅ : Finset (ULift.{u} ℝ))) (U := ∅) Finset.Subset.rfl
  change ({0} : Finset (ULift.{u} ℝ)) ⊆ ∅ at bound
  exact Finset.notMem_empty 0 (bound (by simp))

def in_ground_source :
    Registration in_ground_arena.{u} (type_of% (@hull_subset_ground.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hull_subset_ground.{u}, singletonZero, in_ground_fails⟩
  sensitivity := sensitivity (arena := in_ground_arena) actual singletonZero
    inferInstance inferInstance rfl in_ground_fails
  dependence := observation_varies

def in_ground_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hull_subset_ground.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.hull_subset_ground.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.in_ground_source
  realizationSource := none
  generated := false
  arena := .source ⟨in_ground_arena.{u}⟩
  objectArena := .source ⟨in_ground_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source in_ground_arena ⟨in_ground_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev LinePoint := ULift.{u} ℝ

private theorem centered_support {X : Finset LinePoint.{u}} (h0 : 0 ∈ X)
    (hn : (-1 : LinePoint.{u}) ∈ X) (hp : (1 : LinePoint.{u}) ∈ X) :
    RootedSimplex X 0 {-1, 1} := by
  classical
  have h0n : (0 : LinePoint.{u}) ≠ -1 := by
    intro h
    have same := congrArg ULift.down h
    change (0 : ℝ) = -1 at same
    norm_num at same
  have h0p : (0 : LinePoint.{u}) ≠ 1 := zero_ne_one
  have hnp : (-1 : LinePoint.{u}) ≠ 1 := by
    intro h
    have same := congrArg ULift.down h
    change (-1 : ℝ) = 1 at same
    norm_num at same
  refine ⟨h0, by simp [h0n, h0p],
    Finset.insert_subset_iff.mpr ⟨hn, Finset.singleton_subset_iff.mpr hp⟩, ?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [show (-1 : LinePoint.{u}) = -(1 : LinePoint.{u}) from rfl, smul_neg, neg_add_cancel]
  · intro c hc
    rcases Finset.mem_insert.mp hc with hc | hc
    · subst c
      simp [hnp, convexHull_singleton]
    · obtain rfl := Finset.mem_singleton.mp hc
      simp [hnp, convexHull_singleton]

private def centeredGround : Finset LinePoint.{u} := by
  classical
  exact {0, -1, 1}

private theorem centered_rule :
    Rule (centeredGround.{u}) {0} (-1) := by
  classical
  exact .unary (centered_support (by simp [centeredGround]) (by simp [centeredGround])
    (by simp [centeredGround])) (by simp)

private theorem center_not_closed : ¬ Closed centeredGround.{u} ({0} : Finset LinePoint.{u}) := by
  classical
  intro h
  have conflict : (-1 : LinePoint.{u}) ∈ ({0} : Finset LinePoint.{u}) :=
    h centered_rule Finset.Subset.rfl
  simp at conflict

private theorem reflects (P : Prop) : @decide P (Classical.propDecidable P) = true ↔ P := by
  classical
  exact ⟨of_decide_eq_true, decide_eq_true⟩

private abbrev closedSignature : Signature where
  Params := GroundParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def closedObserve (_ : Unit) (p : GroundParams.{u}) (S : Finset p.1) : Bool := by
  classical
  exact decide (@Closed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 S)

private def closedActual : Realization closedSignature.{u} :=
  realize closedSignature closedObserve (fun e => nomatch e)

private def closedRejected : Realization closedSignature.{u} :=
  realize closedSignature (fun _ _ _ => false) (fun e => nomatch e)

private theorem closed_observation_varies :
    ObservationalDependence closedSignature.{u} closedActual := by
  classical
  intro role
  refine ⟨⟨LinePoint, inferInstance, inferInstance, inferInstance, centeredGround⟩, ∅, {0}, ?_⟩
  change decide (Closed centeredGround ∅) ≠ decide (Closed centeredGround {0})
  intro eq
  exact center_not_closed (of_decide_eq_true (eq ▸ decide_eq_true (empty_closed _)))

private abbrev fixed_arena : Arena where
  signature := signature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X U : Finset E} (_sub : U ⊆ X),
      Closed X (O.readout () ⟨E, group, module, equality, X⟩ U)

private theorem fixed_fails : ¬ fixed_arena.{u}.Law singletonZero := by
  classical
  intro law
  have h := law (X := centeredGround.{u}) (U := ∅) (Finset.empty_subset _)
  exact center_not_closed h

def fixed_source :
    Registration fixed_arena.{u} (type_of% (@hull_closed.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hull_closed.{u}, singletonZero, fixed_fails⟩
  sensitivity := sensitivity (arena := fixed_arena) actual singletonZero
    inferInstance inferInstance rfl fixed_fails
  dependence := observation_varies

def fixed_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hull_closed.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.hull_closed.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.fixed_source
  realizationSource := none
  generated := false
  arena := .source ⟨fixed_arena.{u}⟩
  objectArena := .source ⟨fixed_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixed_arena ⟨fixed_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev closed_v1_v2_arena : Arena where
  signature := closedSignature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X S : Finset E} (_hSX : S ⊆ X),
      O.readout () ⟨E, group, module, equality, X⟩ S = true ↔ V1 X S ∧ V2 X S

private theorem closed_v1_v2_fails : ¬ closed_v1_v2_arena.{u}.Law closedRejected := by
  classical
  intro law
  let X : Finset LinePoint.{u} := ∅
  exact Bool.false_ne_true <| (law (X := X) (S := ∅) (Finset.empty_subset _)).mpr
    ((closed_iff_v1_v2 (Finset.empty_subset X)).mp (empty_closed X))

private theorem closed_v1_v2_bridge :
    (type_of% (@closed_iff_v1_v2.{u})) ↔ closed_v1_v2_arena.{u}.Law closedActual := by
  simp only [closedActual, realize, closedObserve, reflects]

def closed_v1_v2_source :
    Registration closed_v1_v2_arena.{u} (type_of% (@closed_iff_v1_v2.{u})) where
  actual := closedActual
  bridge := closed_v1_v2_bridge
  variation := ⟨closed_v1_v2_bridge.mp (@closed_iff_v1_v2.{u}), closedRejected, closed_v1_v2_fails⟩
  sensitivity := sensitivity (arena := closed_v1_v2_arena) closedActual closedRejected
    inferInstance inferInstance rfl closed_v1_v2_fails
  dependence := closed_observation_varies

def closed_v1_v2_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@closed_iff_v1_v2.{u}) (Realization closedSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.closed_iff_v1_v2.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.closed_v1_v2_source
  realizationSource := none
  generated := false
  arena := .source ⟨closed_v1_v2_arena.{u}⟩
  objectArena := .source ⟨closed_v1_v2_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closed_v1_v2_arena ⟨closed_v1_v2_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize closedSignature closedObserve (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev RuleParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, Σ _ : DecidableEq E, Σ _ : Finset E, Finset E

private abbrev ruleSignature : Signature where
  Params := RuleParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def ruleObserve (_ : Unit) (p : RuleParams.{u}) (q : p.1) : Bool := by
  classical
  exact decide (@Rule p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 q)

private def ruleActual : Realization ruleSignature.{u} :=
  realize ruleSignature ruleObserve (fun e => nomatch e)

private def noRules : Realization ruleSignature.{u} :=
  realize ruleSignature (fun _ _ _ => false) (fun e => nomatch e)

private theorem rule_observation_varies :
    ObservationalDependence ruleSignature.{u} ruleActual := by
  classical
  intro role
  refine ⟨⟨LinePoint, inferInstance, inferInstance, inferInstance, centeredGround, {0}⟩,
    -1, 2, ?_⟩
  change decide (Rule centeredGround {0} (-1 : LinePoint.{u})) ≠
    decide (Rule centeredGround {0} 2)
  intro eq
  have h : (2 : LinePoint.{u}) ∈ centeredGround :=
    Rule.conclusion_mem (of_decide_eq_true (eq ▸ decide_eq_true centered_rule))
  have h20 : (2 : LinePoint.{u}) ≠ 0 := by
    intro e
    have same := congrArg ULift.down e
    change (2 : ℝ) = 0 at same
    norm_num at same
  have h2n : (2 : LinePoint.{u}) ≠ -1 := by
    intro e
    have same := congrArg ULift.down e
    change (2 : ℝ) = -1 at same
    norm_num at same
  have h21 : (2 : LinePoint.{u}) ≠ 1 := by
    intro e
    have same := congrArg ULift.down e
    change (2 : ℝ) = 1 at same
    norm_num at same
  simp [centeredGround, h20, h2n, h21] at h

private abbrev ReplacementParams :=
  Σ E : Type u, Σ _ : DecidableEq E, Σ _ : Finset E, E

private abbrev replacementSignature : Signature where
  Params := ReplacementParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def replacementSet (_ : Unit) (p : ReplacementParams.{u}) (t : p.1) : Finset p.1 :=
  letI := p.2.1
  insert t (p.2.2.1.erase p.2.2.2)

private def replacementActual : Realization replacementSignature.{u} :=
  realize replacementSignature replacementSet (fun e => nomatch e)

private def noReplacement : Realization replacementSignature.{u} :=
  realize replacementSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem replacement_observation_varies :
    ObservationalDependence replacementSignature.{u} replacementActual := by
  classical
  intro role
  refine ⟨⟨LinePoint, inferInstance, ∅, 0⟩, 0, 1, ?_⟩
  change insert 0 ((∅ : Finset LinePoint.{u}).erase 0) ≠
    insert 1 ((∅ : Finset LinePoint.{u}).erase 0)
  intro h
  have h0 : (0 : LinePoint.{u}) ∈ insert 1 ((∅ : Finset LinePoint.{u}).erase 0) :=
    h ▸ Finset.mem_insert_self _ _
  simp at h0

private abbrev PairParams :=
  Σ E : Type u, Σ _ : DecidableEq E, E

private abbrev pairSignature : Signature where
  Params := PairParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def pairSet (_ : Unit) (p : PairParams.{u}) (s : p.1) : Finset p.1 :=
  letI := p.2.1
  {s, p.2.2}

private def pairActual : Realization pairSignature.{u} :=
  realize pairSignature pairSet (fun e => nomatch e)

private def noPair : Realization pairSignature.{u} :=
  realize pairSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem pair_observation_varies : ObservationalDependence pairSignature.{u} pairActual := by
  classical
  intro role
  refine ⟨⟨LinePoint, inferInstance, 0⟩, 0, 1, ?_⟩
  change ({0, 0} : Finset LinePoint.{u}) ≠ {1, 0}
  intro h
  have h1 : (1 : LinePoint.{u}) ∈ ({0, 0} : Finset LinePoint.{u}) :=
    h.symm ▸ Finset.mem_insert_self _ _
  simp at h1

private abbrev table_arena : Arena where
  signature := ruleSignature.{u}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X P : Finset E} {q : E},
      (P, q) ∈ rules X ↔ O.readout () ⟨E, group, module, equality, X, P⟩ q = true

private theorem table_fails : ¬ table_arena.{u}.Law noRules := by
  classical
  intro law
  exact Bool.false_ne_true <| (law (X := centeredGround.{u}) (P := {0}) (q := -1)).mp
    (mem_rules.mpr centered_rule)

private theorem table_bridge :
    (type_of% (@mem_rules.{u})) ↔ table_arena.{u}.Law ruleActual := by
  simp only [ruleActual, realize, ruleObserve, reflects]

def table_source :
    Registration table_arena.{u} (type_of% (@mem_rules.{u})) where
  actual := ruleActual
  bridge := table_bridge
  variation := ⟨table_bridge.mp (@mem_rules.{u}), noRules, table_fails⟩
  sensitivity := sensitivity (arena := table_arena) ruleActual noRules
    inferInstance inferInstance rfl table_fails
  dependence := rule_observation_varies

def table_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_rules.{u}) (Realization ruleSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.mem_rules.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.table_source
  realizationSource := none
  generated := false
  arena := .source ⟨table_arena.{u}⟩
  objectArena := .source ⟨table_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source table_arena ⟨table_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ruleSignature ruleObserve (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev geometric_rule_arena : Arena where
  signature := pairSignature.{u}
  Law O :=
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      [equality : DecidableEq E] {X P : Finset E} {q : E},
      Rule X P q ↔
        (∃ r C, RootedSimplex X r C ∧ q ∈ C ∧ P = {r}) ∨
        (∃ C s t, RootedSimplex X q C ∧ s ∈ C ∧ t ∈ X ∧
          ¬ InReplacementCone q (C.erase s) t ∧ P = O.readout () ⟨E, equality, t⟩ s)

private theorem rule_premises_nonempty {E : Type u} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {X P : Finset E} {q : E} (h : Rule X P q) : P.Nonempty := by
  cases h <;> simp

private theorem geometric_rule_fails : ¬ geometric_rule_arena.{u}.Law noPair := by
  classical
  intro law
  have rooted : RootedSimplex centeredGround (0 : LinePoint.{u}) {-1, 1} :=
    centered_support (by simp [centeredGround]) (by simp [centeredGround])
      (by simp [centeredGround])
  have outside : ¬ InReplacementCone 0 (({-1, 1} : Finset LinePoint.{u}).erase (-1)) 1 := by
    intro h
    have hHull := (replacement_iff_cone rooted (s := (-1 : LinePoint.{u})) (by simp)).mpr h
    have hnp : (-1 : LinePoint.{u}) ≠ 1 := by
      intro e
      have same := congrArg ULift.down e
      change (-1 : ℝ) = 1 at same
      norm_num at same
    simp [hnp, convexHull_singleton] at hHull
  have impossible := (law (X := centeredGround.{u}) (P := ∅) (q := 0)).mpr
    (Or.inr ⟨{-1, 1}, -1, 1, rooted, by simp, by simp [centeredGround], outside, rfl⟩)
  have h := rule_premises_nonempty impossible
  simp at h

def geometric_rule_source :
    Registration geometric_rule_arena.{u} (type_of% (@rule_iff_unary_or_outside_cone.{u})) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@rule_iff_unary_or_outside_cone.{u}, noPair, geometric_rule_fails⟩
  sensitivity := sensitivity (arena := geometric_rule_arena) pairActual noPair
    inferInstance inferInstance rfl geometric_rule_fails
  dependence := pair_observation_varies

private abbrev cone_arena : Arena where
  signature := replacementSignature.{u}
  Law O :=
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [equality : DecidableEq E]
      {X C : Finset E} {r s t : E} (_rooted : RootedSimplex X r C) (_vertex : s ∈ C),
      r ∈ convexHull ℝ (↑(O.readout () ⟨E, equality, C, s⟩ t) : Set E) ↔
        InReplacementCone r (C.erase s) t

private theorem cone_fails : ¬ cone_arena.{u}.Law noReplacement := by
  classical
  intro law
  have rooted : RootedSimplex centeredGround (0 : LinePoint.{u}) {-1, 1} :=
    centered_support (by simp [centeredGround]) (by simp [centeredGround])
      (by simp [centeredGround])
  have h := law (t := (0 : LinePoint.{u})) rooted (s := (-1 : LinePoint.{u})) (by simp)
  have origin :
      InReplacementCone 0 (({-1, 1} : Finset LinePoint.{u}).erase (-1)) 0 :=
    ⟨fun _ => 0, by simp, by simp⟩
  have conflict := h.mpr origin
  change (0 : LinePoint.{u}) ∈ convexHull ℝ (↑(∅ : Finset LinePoint.{u}) : Set _) at conflict
  simp at conflict

def cone_source : Registration cone_arena.{u} (type_of% (@replacement_iff_cone.{u})) where
  actual := replacementActual
  bridge := Iff.rfl
  variation := ⟨@replacement_iff_cone.{u}, noReplacement, cone_fails⟩
  sensitivity := sensitivity (arena := cone_arena) replacementActual noReplacement
    inferInstance inferInstance rfl cone_fails
  dependence := replacement_observation_varies

def geometric_rule_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rule_iff_unary_or_outside_cone.{u}) (Realization pairSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.rule_iff_unary_or_outside_cone.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.geometric_rule_source
  realizationSource := none
  generated := false
  arena := .source ⟨geometric_rule_arena.{u}⟩
  objectArena := .source ⟨geometric_rule_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source geometric_rule_arena ⟨geometric_rule_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature pairSet (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cone_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@replacement_iff_cone.{u}) (Realization replacementSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.replacement_iff_cone.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.cone_source
  realizationSource := none
  generated := false
  arena := .source ⟨cone_arena.{u}⟩
  objectArena := .source ⟨cone_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cone_arena ⟨cone_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize replacementSignature replacementSet (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

section ArbitraryBase

universe v

private def discreteGeometry {B : Type v} [DecidableEq B] (Y : Finset B) : Geometry Y where
  cl A := A ∩ Y
  bounded _ := Finset.inter_subset_right
  extensive h := Finset.subset_inter (by rfl) h
  mono h _ member := Finset.mem_inter.mpr
    ⟨h (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩
  idem _ := by simp [Finset.inter_assoc]
  empty := by simp
  antiExchange _ _ hy ne _ outside _ inClosure := by
    have inInsert := (Finset.mem_inter.mp inClosure).1
    have inOriginal : _ ∈ _ := (Finset.mem_insert.mp inInsert).resolve_left ne.symm
    exact outside (Finset.mem_inter.mpr ⟨inOriginal, hy⟩)

private abbrev BaseLabel := ULift.{v} Unit

private def oneLabel (X : Finset LinePoint.{u}) (inhabited : X.Nonempty) :
    Resolution X BaseLabel.{v} := by
  classical
  let label : BaseLabel.{v} := ⟨()⟩
  let project : LinePoint.{u} → BaseLabel.{v} := fun _ => label
  have hfibre (b : BaseLabel.{v}) : fibre X project b = X := by
    have hb : b = label := Subsingleton.elim _ _
    subst b
    simp [fibre, project]
  have himage (A : Finset LinePoint.{u}) : A.image project ⊆ {label} := by
    intro b _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  exact {
    Y := {label}
    p := project
    surj := by
      apply Finset.Subset.antisymm (himage X)
      obtain ⟨x, hx⟩ := inhabited
      exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    base := discreteGeometry {label}
    fibers := fun b => affineGeometry (fibre X project b)
    resolves := by
      intro A hA
      constructor
      · intro closed
        refine ⟨?_, ?_, ?_⟩
        · change A.image project ∩ {label} = A.image project
          exact Finset.inter_eq_left.mpr (himage A)
        · intro b _
          change close (fibre X project b) (A ∩ fibre X project b) = A ∩ fibre X project b
          rwa [hfibre, Finset.inter_eq_left.mpr hA]
        · intro b _ nonExtreme
          change b ∈ (A.image project).erase b ∩ {label} at nonExtreme
          exact (Finset.notMem_erase _ _ (Finset.mem_inter.mp nonExtreme).1).elim
      · rintro ⟨_, traces, _⟩
        rcases A.eq_empty_or_nonempty with h | ⟨a, ha⟩
        · simp [h, close_empty]
        · have atLabel := traces label (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          change close (fibre X project label) (A ∩ fibre X project label) =
            A ∩ fibre X project label at atLabel
          rwa [hfibre, Finset.inter_eq_left.mpr hA] at atLabel }

set_option linter.checkUnivs false in
private abbrev BaseParams :=
  Σ E : Type u, Σ group : AddCommGroup E, Σ _ : @Module ℝ E _ group.toAddCommMonoid,
    Σ _ : DecidableEq E, Σ _ : Finset E, Σ B : Type v, DecidableEq B

private abbrev baseSignature : Signature where
  Params := BaseParams.{u, v}
  State p := Finset p.2.2.2.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def baseSize (_ : Unit) (p : BaseParams.{u, v}) (Y : Finset p.2.2.2.2.2.1) : ℕ :=
  Y.card

private def baseActual : Realization baseSignature.{u, v} :=
  realize baseSignature baseSize (fun e => nomatch e)

private def baseTwo : Realization baseSignature.{u, v} :=
  realize baseSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev exclusionArena : Arena where
  signature := baseSignature.{u, v}
  Law O :=
    ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
      [equality : DecidableEq E] {X : Finset E}
      (_pair : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → hull X {a, b} = X)
      {B : Type v} [baseEq : DecidableEq B] (R : Resolution X B) {b : B}
      (_hb : b ∈ R.Y)
      (_largeBase : 1 < O.readout () ⟨E, group, module, equality, X, B, baseEq⟩ R.Y)
      (_largeFibre : 1 < (fibre X R.p b).card), False

private theorem exclusion_fails : ¬ exclusionArena.{u, v}.Law baseTwo := by
  classical
  intro law
  let X : Finset LinePoint.{u} := {0, 1}
  let R : Resolution X BaseLabel.{v} := oneLabel X ⟨0, zero_mem_ground⟩
  let label : BaseLabel.{v} := ⟨()⟩
  have occupied : label ∈ R.Y := by simp [R, oneLabel, label]
  have large : 1 < (fibre X R.p label).card := by
    have whole : fibre X R.p label = X := by simp [fibre, R, oneLabel, label]
    rw [whole, Finset.card_pair (zero_ne_one : (0 : LinePoint.{u}) ≠ 1)]
    decide
  exact law (pair_test_of_card_le_two size_two) R occupied (by decide) large

private theorem base_size_varies :
    ObservationalDependence baseSignature.{u, v} baseActual := by
  classical
  intro role
  refine ⟨⟨LinePoint, inferInstance, inferInstance, inferInstance, ∅,
    BaseLabel, inferInstance⟩, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Finset BaseLabel.{v}).card ≠ ({⟨()⟩} : Finset BaseLabel.{v}).card
  simp

def exclusion_source :
    Registration exclusionArena.{u, v} (type_of% (@pair_test_excludes_resolution.{u, v})) where
  actual := baseActual
  bridge := Iff.rfl
  variation := ⟨@pair_test_excludes_resolution.{u, v}, baseTwo, exclusion_fails⟩
  sensitivity := sensitivity (arena := exclusionArena) baseActual baseTwo
    inferInstance inferInstance rfl exclusion_fails
  dependence := base_size_varies

def exclusion_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_test_excludes_resolution.{u, v}) (Realization baseSignature.{u, v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.pair_test_excludes_resolution.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.exclusion_source
  realizationSource := none
  generated := false
  arena := .source ⟨exclusionArena.{u, v}⟩
  objectArena := .source ⟨exclusionArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exclusionArena ⟨exclusion_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize baseSignature baseSize (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ArbitraryBase

-- Observe the ground in the two rule conclusions and the candidate set in the closure test.
private abbrev setSignature : Signature where
  Params := Type u
  State E := Finset E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ E := Finset E
  Anchor := Empty
  finiteAnchor := inferInstance

private def setActual : Realization setSignature.{u} :=
  realize setSignature (fun _ _ S => S) (fun e => nomatch e)

private def emptySetReadout : Realization setSignature.{u} :=
  realize setSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem set_observation_varies :
    ObservationalDependence setSignature.{u} setActual := by
  intro _
  refine ⟨ULift.{u} Unit, ∅, {⟨()⟩}, ?_⟩
  change (∅ : Finset (ULift.{u} Unit)) ≠ {⟨()⟩}
  simp

private abbrev premises_arena : Arena where
  signature := setSignature.{u}
  Law O :=
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
      {X P : Finset E} {q : E} (_rule : Rule X P q),
      P ⊆ O.readout () E X

private theorem premises_fails : ¬ premises_arena.{u}.Law emptySetReadout := by
  classical
  intro law
  have contained := law centered_rule
  exact Finset.notMem_empty (0 : LinePoint.{u}) (contained (Finset.mem_singleton_self _))

def premises_source :
    Registration premises_arena.{u} (type_of% (@Rule.premises_subset.{u})) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@Rule.premises_subset.{u}, emptySetReadout, premises_fails⟩
  sensitivity := sensitivity (arena := premises_arena) setActual emptySetReadout
    inferInstance inferInstance rfl premises_fails
  dependence := set_observation_varies

def premises_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Rule.premises_subset.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.Rule.premises_subset.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.premises_source
  realizationSource := none
  generated := false
  arena := .source ⟨premises_arena.{u}⟩
  objectArena := .source ⟨premises_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source premises_arena ⟨premises_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev conclusion_arena : Arena where
  signature := setSignature.{u}
  Law O :=
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
      {X P : Finset E} {q : E} (_rule : Rule X P q),
      q ∈ O.readout () E X

private theorem conclusion_fails : ¬ conclusion_arena.{u}.Law emptySetReadout := by
  classical
  intro law
  exact Finset.notMem_empty (-1 : LinePoint.{u}) (law centered_rule)

def conclusion_source :
    Registration conclusion_arena.{u} (type_of% (@Rule.conclusion_mem.{u})) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@Rule.conclusion_mem.{u}, emptySetReadout, conclusion_fails⟩
  sensitivity := sensitivity (arena := conclusion_arena) setActual emptySetReadout
    inferInstance inferInstance rfl conclusion_fails
  dependence := set_observation_varies

def conclusion_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Rule.conclusion_mem.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.Rule.conclusion_mem.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.conclusion_source
  realizationSource := none
  generated := false
  arena := .source ⟨conclusion_arena.{u}⟩
  objectArena := .source ⟨conclusion_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source conclusion_arena ⟨conclusion_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev closed_replacement_arena : Arena where
  signature := setSignature.{u}
  Law O :=
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
      {X S : Finset E} (_contained : S ⊆ X),
      Closed X (O.readout () E S) ↔ Internal X S ∧ Replacement X S

private theorem closed_replacement_fails :
    ¬ closed_replacement_arena.{u}.Law emptySetReadout := by
  classical
  intro law
  have contained : ({0} : Finset LinePoint.{u}) ⊆ centeredGround :=
    Finset.singleton_subset_iff.mpr (by simp [centeredGround])
  exact center_not_closed ((closed_iff_internal_replacement contained).mpr
    ((law contained).mp (empty_closed centeredGround)))

def closed_replacement_source :
    Registration closed_replacement_arena.{u}
      (type_of% (@closed_iff_internal_replacement.{u})) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@closed_iff_internal_replacement.{u}, emptySetReadout, closed_replacement_fails⟩
  sensitivity := sensitivity (arena := closed_replacement_arena) setActual emptySetReadout
    inferInstance inferInstance rfl closed_replacement_fails
  dependence := set_observation_varies

def closed_replacement_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@closed_iff_internal_replacement.{u}) (Realization setSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.PairClosure.closed_iff_internal_replacement.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Primitivity.closed_replacement_source
  realizationSource := none
  generated := false
  arena := .source ⟨closed_replacement_arena.{u}⟩
  objectArena := .source ⟨closed_replacement_arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closed_replacement_arena ⟨closed_replacement_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Primitivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Convex.Resolution.Primitivity
