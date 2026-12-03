import D5.S3.Geometry.Convex.Resolution.Primitivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound registrations for hull containment and pair generation. -/

namespace Reg.D5.S3.Geometry.Convex.Resolution.Primitivity

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.Geometry.Convex.PairClosure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section
universe u

abbrev GroundParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, Σ _ : DecidableEq E, Finset E

abbrev signature : Signature where
  Params := GroundParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def observe (_ : Unit) (p : GroundParams.{u}) (seed : Finset p.1) : Finset p.1 :=
  @hull p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 seed

def actual : Realization signature.{u} :=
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

theorem empty_closed {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (X : Finset E) : Closed X ∅ := by
  intro P q rule contained
  have emptyPremises : P = ∅ := Finset.subset_empty.mp contained
  cases rule <;> simp at emptyPremises

theorem observation_varies : ObservationalDependence signature.{u} actual := by
  classical
  intro role
  let X : Finset (ULift.{u} ℝ) := {0}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, X⟩, ∅, X, ?_⟩
  change hull X ∅ ≠ hull X X
  intro equal
  have hzero : 0 ∈ hull X X := subset_hull X X (by simp [X])
  exact Finset.notMem_empty _
    (hull_minimal Finset.Subset.rfl (empty_closed X) (equal.symm ▸ hzero))

theorem sensitivity {arena : Arena} (observation bad : Realization arena.signature)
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

def singletonZero : Realization signature.{u} :=
  realize signature (fun _ p _ => {p.2.1.toZero.zero}) (fun e => nomatch e)

theorem zero_mem_ground {E : Type u} [AddCommGroup E] [One E] [DecidableEq E] :
    (0 : E) ∈ ({0, 1} : Finset E) := Finset.mem_insert_self _ _

theorem size_two {E : Type u} [AddCommGroup E] [One E] [DecidableEq E] :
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

end
end Reg.D5.S3.Geometry.Convex.Resolution.Primitivity
