import D5.S3.Geometry.Convex.Resolution.Shrinkability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

private abbrev Params :=
  Σ E : Type u, Σ _ : DecidableEq E, Σ _ : Finset E, E

private abbrev signature : Signature where
  Params := Params.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The observed image uses the canonical collapse map on the source ground. -/
private def observe (_ : Unit) (p : Params.{u}) (A : signature.State p) :
    signature.Output () p := by
  letI : DecidableEq p.1 := p.2.1
  exact A.image (collapse p.2.2.1 p.2.2.2)

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def emptyImage : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eqE : DecidableEq E]
    {X S : Finset E} {s : E}, S ⊆ X → s ∈ S →
    f.readout () ⟨E, eqE, S, s⟩ X = insert s (X \ S)

private theorem rejected_law : ¬ arena.{u}.Law emptyImage := by
  classical
  intro h
  let s : ULift.{u} ℝ := 0
  have he := h (X := {s}) (S := {s}) (s := s) Finset.Subset.rfl (by simp)
  change ∅ = insert s (({s} : Finset (ULift.{u} ℝ)) \ {s}) at he
  have hs : s ∈ insert s (({s} : Finset (ULift.{u} ℝ)) \ {s}) :=
    Finset.mem_insert_self _ _
  rw [← he] at hs
  exact Finset.notMem_empty _ hs

def canonical_projection_ground_source :
    Registration arena.{u} (type_of% (@canonical_projection_ground.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@canonical_projection_ground.{u}, emptyImage, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyImage, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    classical
    intro i
    let s : ULift.{u} ℝ := 0
    refine ⟨⟨ULift.{u} ℝ, inferInstance, {s}, s⟩, ∅, {s}, ?_⟩
    change (∅ : Finset (ULift.{u} ℝ)).image (collapse {s} s) ≠
      ({s} : Finset (ULift.{u} ℝ)).image (collapse {s} s)
    simp

def canonical_projection_ground_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@canonical_projection_ground.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.canonical_projection_ground.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.canonical_projection_ground_source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨canonical_projection_ground_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev sizeSignature : Signature where
  Params := Type u
  State E := Finset E
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def fibreSize : Realization sizeSignature.{u} :=
  realize sizeSignature (fun _ _ S => S.card) (fun e => nomatch e)

private def two : Realization sizeSignature.{u} :=
  realize sizeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev eligibleArena : Arena where
  signature := sizeSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {X S : Finset E}, S ⊆ X → 1 < f.readout () E S → S.card < X.card →
    (Shrinkable X S ↔ Internal X S ∧ Replacement X S)

private theorem two_fails : ¬ eligibleArena.{u}.Law two := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hI : Internal X ∅ := by simp [Internal]
  have hR : Replacement X ∅ := by simp [Replacement]
  have hbig : 1 < two.readout () (ULift.{u} ℝ) (∅ : Finset (ULift.{u} ℝ)) := by
    change 1 < 2
    decide
  have hproper : (∅ : Finset (ULift.{u} ℝ)).card < X.card := by simp [X]
  obtain ⟨_, _, _, _, _, _, _, hEmpty⟩ := (h (Finset.empty_subset X) hbig hproper).mpr ⟨hI, hR⟩
  simp at hEmpty

def shrinkable_iff_internal_replacement_source :
    Registration eligibleArena.{u} (type_of% (@shrinkable_iff_internal_replacement.{u})) where
  actual := fibreSize
  bridge := Iff.rfl
  variation := ⟨@shrinkable_iff_internal_replacement.{u}, two, two_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨two, ?_, rfl, two_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨ULift.{u} ℝ, ∅, {0}, ?_⟩
    change (∅ : Finset (ULift.{u} ℝ)).card ≠ ({0} : Finset (ULift.{u} ℝ)).card
    simp

def shrinkable_iff_internal_replacement_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shrinkable_iff_internal_replacement.{u}) (Realization sizeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.shrinkable_iff_internal_replacement.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.shrinkable_iff_internal_replacement_source
  realizationSource := none
  generated := false
  arena := .source ⟨eligibleArena.{u}⟩
  objectArena := .source ⟨eligibleArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source eligibleArena ⟨shrinkable_iff_internal_replacement_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sizeSignature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev characterizationArena : Arena where
  signature := sizeSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {X S : Finset E}, Shrinkable X S ↔ S ⊆ X ∧ 1 < f.readout () E S ∧
      S.card < X.card ∧ Internal X S ∧ Replacement X S

private theorem characterization_rejects_two : ¬ characterizationArena.{u}.Law two := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hI : Internal X ∅ := by simp [Internal]
  have hR : Replacement X ∅ := by simp [Replacement]
  have hbig : 1 < two.readout () (ULift.{u} ℝ) (∅ : Finset (ULift.{u} ℝ)) := by
    change 1 < 2
    decide
  have hproper : (∅ : Finset (ULift.{u} ℝ)).card < X.card := by simp [X]
  obtain ⟨_, _, _, _, _, _, _, hEmpty⟩ :=
    (h (X := X) (S := ∅)).mpr ⟨Finset.empty_subset X, hbig, hproper, hI, hR⟩
  simp at hEmpty

def shrinkable_iff_source :
    Registration characterizationArena.{u} (type_of% (@shrinkable_iff.{u})) where
  actual := fibreSize
  bridge := Iff.rfl
  variation := ⟨@shrinkable_iff.{u}, two, characterization_rejects_two⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨two, ?_, rfl, characterization_rejects_two⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := shrinkable_iff_internal_replacement_source.dependence

def shrinkable_iff_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@shrinkable_iff.{u}) (Realization sizeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.shrinkable_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.shrinkable_iff_source
  realizationSource := none
  generated := false
  arena := .source ⟨characterizationArena.{u}⟩
  objectArena := .source ⟨characterizationArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source characterizationArena ⟨shrinkable_iff_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sizeSignature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg",
        "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def projectionReadout (_ : Unit) (p : Params.{u}) (A : signature.State p) :
    signature.Output () p := @projection p.1 p.2.1 p.2.2.1 p.2.2.2 A

private abbrev projectionSignature := signature.{u}

private def actualProjection : Realization projectionSignature.{u} :=
  realize projectionSignature projectionReadout (fun e => nomatch e)

private def emptyProjection : Realization projectionSignature.{u} :=
  realize projectionSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def unchangedProjection : Realization projectionSignature.{u} :=
  realize projectionSignature (fun _ _ A => A) (fun e => nomatch e)

private theorem projection_depends : ObservationalDependence projectionSignature.{u} actualProjection :=
  canonical_projection_ground_source.dependence

private abbrev AffineParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, Finset E

private abbrev affineSignature : Signature where
  Params := AffineParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def affineReadout (_ : Unit) (p : AffineParams.{u}) (A : Finset p.1) : Finset p.1 :=
  @close p.1 p.2.1 p.2.2.1 p.2.2.2 A

private def affineActual : Realization affineSignature.{u} :=
  realize affineSignature affineReadout (fun e => nomatch e)

private def emptyClosure : Realization affineSignature.{u} :=
  realize affineSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem affine_depends : ObservationalDependence affineSignature.{u} affineActual := by
  classical
  intro i
  let X : Finset (ULift.{u} ℝ) := {0}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, X⟩, ∅, X, ?_⟩
  change close X ∅ ≠ close X X
  rw [close_empty]
  intro he
  have hz : 0 ∈ close X X := subset_close Finset.Subset.rfl (by simp [X])
  rw [← he] at hz
  exact Finset.notMem_empty _ hz

private abbrev projectionMembership : Arena where
  signature := projectionSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eq : DecidableEq E]
    {S A : Finset E} {s x : E}, s ∈ S →
    (x ∈ f.readout () ⟨E, eq, S, s⟩ A ↔ (x ∈ A ∧ x ∉ S) ∨ (x = s ∧ (A ∩ S).Nonempty))

private theorem mem_projection_rejects : ¬ projectionMembership.{u}.Law emptyProjection := by
  classical
  intro h
  let s : ULift.{u} ℝ := 0
  have hs : s ∈ ({s} : Finset (ULift.{u} ℝ)) := Finset.mem_singleton_self s
  have hne : (({s} : Finset (ULift.{u} ℝ)) ∩ {s}).Nonempty :=
    ⟨s, Finset.mem_inter.mpr ⟨hs, hs⟩⟩
  exact Finset.notMem_empty _ ((h (A := {s}) hs).mpr (Or.inr ⟨rfl, hne⟩))

def mem_projection_source :
    Registration projectionMembership.{u} (type_of% (@mem_projection.{u})) where
  actual := actualProjection
  bridge := Iff.rfl
  variation := ⟨@mem_projection.{u}, emptyProjection, mem_projection_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyProjection, ?_, rfl, mem_projection_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := projection_depends

def mem_projection_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_projection.{u}) (Realization projectionSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.mem_projection.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.mem_projection_source
  realizationSource := none
  generated := false
  arena := .source ⟨projectionMembership.{u}⟩
  objectArena := .source ⟨projectionMembership.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionMembership ⟨mem_projection_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature projectionReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev projectionBound : Arena where
  signature := projectionSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eq : DecidableEq E]
    {X S A : Finset E} {s : E}, s ∈ S → A ⊆ X →
    f.readout () ⟨E, eq, S, s⟩ A ⊆ insert s (X \ S)

private theorem projection_subset_rejects : ¬ projectionBound.{u}.Law unchangedProjection := by
  classical
  intro h
  let S : Finset (ULift.{u} ℝ) := {0, 1}
  have hz : 0 ∈ S := by simp [S]
  have ho : 1 ∈ S := by simp [S]
  have hin := h (X := S) (A := S) hz Finset.Subset.rfl ho
  change (1 : ULift.{u} ℝ) ∈ insert 0 (S \ S) at hin
  have hne : (1 : ULift.{u} ℝ) ≠ 0 := by
    intro he
    have hbase := congrArg ULift.down he
    change (1 : ℝ) = 0 at hbase
    exact one_ne_zero hbase
  simp [hne] at hin

def projection_subset_source :
    Registration projectionBound.{u} (type_of% (@projection_subset.{u})) where
  actual := actualProjection
  bridge := Iff.rfl
  variation := ⟨@projection_subset.{u}, unchangedProjection, projection_subset_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨unchangedProjection, ?_, rfl, projection_subset_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := projection_depends

def projection_subset_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@projection_subset.{u}) (Realization projectionSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.projection_subset.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.projection_subset_source
  realizationSource := none
  generated := false
  arena := .source ⟨projectionBound.{u}⟩
  objectArena := .source ⟨projectionBound.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionBound ⟨projection_subset_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature projectionReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev subsingletonClosure : Arena where
  signature := affineSignature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E] [DecidableEq E]
    {F A : Finset E} {b : E}, F ⊆ {b} → A ⊆ F →
    f.readout () ⟨E, group, module, F⟩ A = A

private theorem close_on_subsingleton_rejects : ¬ subsingletonClosure.{u}.Law emptyClosure := by
  classical
  intro h
  let F : Finset (ULift.{u} ℝ) := {0}
  have he : ∅ = F := h (F := F) (A := F) (b := 0) Finset.Subset.rfl Finset.Subset.rfl
  exact Finset.singleton_ne_empty _ he.symm

def close_on_subsingleton_source :
    Registration subsingletonClosure.{u} (type_of% (@close_on_subsingleton.{u})) where
  actual := affineActual
  bridge := Iff.rfl
  variation := ⟨@close_on_subsingleton.{u}, emptyClosure, close_on_subsingleton_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyClosure, ?_, rfl, close_on_subsingleton_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := affine_depends

def close_on_subsingleton_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@close_on_subsingleton.{u}) (Realization affineSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.close_on_subsingleton.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.close_on_subsingleton_source
  realizationSource := none
  generated := false
  arena := .source ⟨subsingletonClosure.{u}⟩
  objectArena := .source ⟨subsingletonClosure.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subsingletonClosure ⟨close_on_subsingleton_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineSignature affineReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev internalClosure : Arena where
  signature := affineSignature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E] [DecidableEq E]
    {X S A : Finset E}, S ⊆ X → A ⊆ X → Internal X S →
    f.readout () ⟨E, group, module, X⟩ A ∩ S = close S (A ∩ S)

private theorem internal_closure_identity_rejects : ¬ internalClosure.{u}.Law emptyClosure := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hI : Internal X X := by
    intro r C rooted hr
    exact rooted.support_subset
  have he : ∅ ∩ X = close X (X ∩ X) := h Finset.Subset.rfl Finset.Subset.rfl hI
  have hz : 0 ∈ close X (X ∩ X) := by
    rw [Finset.inter_self]
    exact subset_close Finset.Subset.rfl (by simp [X])
  rw [← he, Finset.empty_inter] at hz
  exact Finset.notMem_empty _ hz

def internal_closure_identity_source :
    Registration internalClosure.{u} (type_of% (@internal_closure_identity.{u})) where
  actual := affineActual
  bridge := Iff.rfl
  variation := ⟨@internal_closure_identity.{u}, emptyClosure, internal_closure_identity_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyClosure, ?_, rfl, internal_closure_identity_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := affine_depends

def internal_closure_identity_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@internal_closure_identity.{u}) (Realization affineSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.internal_closure_identity.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.internal_closure_identity_source
  realizationSource := none
  generated := false
  arena := .source ⟨internalClosure.{u}⟩
  objectArena := .source ⟨internalClosure.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source internalClosure ⟨internal_closure_identity_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineSignature affineReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem lifted_one_ne_zero : (1 : ULift.{u} ℝ) ≠ 0 := by
  intro he
  have h := congrArg ULift.down he
  change (1 : ℝ) = 0 at h
  exact one_ne_zero h

private abbrev CollapsedFibreParams :=
  Σ E : Type u, Σ _ : DecidableEq E, Σ _ : Finset E, Σ _ : Finset E, E

private abbrev collapsedFibreSignature : Signature where
  Params := CollapsedFibreParams.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeCollapsedFibre (_ : Unit) (p : CollapsedFibreParams.{u}) (b : p.1) : Finset p.1 := by
  letI : DecidableEq p.1 := p.2.1
  exact fibre p.2.2.1 (collapse p.2.2.2.1 p.2.2.2.2) b

private def actualCollapsedFibre : Realization collapsedFibreSignature.{u} :=
  realize collapsedFibreSignature observeCollapsedFibre (fun e => nomatch e)

private def emptyCollapsedFibre : Realization collapsedFibreSignature.{u} :=
  realize collapsedFibreSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def groundCollapsedFibre : Realization collapsedFibreSignature.{u} :=
  realize collapsedFibreSignature (fun _ p _ => p.2.2.1) (fun e => nomatch e)

private theorem collapsed_fibre_depends :
    ObservationalDependence collapsedFibreSignature.{u} actualCollapsedFibre := by
  classical
  intro i
  let X : Finset (ULift.{u} ℝ) := {0}
  have hz : 0 ∈ X := by simp [X]
  refine ⟨⟨ULift.{u} ℝ, inferInstance, X, X, 0⟩, 0, 1, ?_⟩
  change fibre X (collapse X 0) 0 ≠ fibre X (collapse X 0) 1
  rw [canonical_fibre Finset.Subset.rfl hz]
  intro he
  have h1 := canonical_other_fibre (X := X) hz lifted_one_ne_zero (he ▸ hz)
  exact lifted_one_ne_zero (Finset.mem_singleton.mp h1).symm

private def zeroClosure : Realization affineSignature.{u} :=
  realize affineSignature (fun _ p _ =>
    letI : AddCommGroup p.1 := p.2.1
    {0}) (fun e => nomatch e)

private abbrev canonicalFibreArena : Arena where
  signature := collapsedFibreSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eq : DecidableEq E]
    {X S : Finset E} {s : E}, S ⊆ X → s ∈ S → f.readout () ⟨E, eq, X, S, s⟩ s = S

private theorem canonical_fibre_rejects : ¬ canonicalFibreArena.{u}.Law emptyCollapsedFibre := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have he : ∅ = X := h Finset.Subset.rfl (by simp [X] : 0 ∈ X)
  exact Finset.singleton_ne_empty _ he.symm

def canonical_fibre_source :
    Registration canonicalFibreArena.{u} (type_of% (@canonical_fibre.{u})) where
  actual := actualCollapsedFibre
  bridge := Iff.rfl
  variation := ⟨@canonical_fibre.{u}, emptyCollapsedFibre, canonical_fibre_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyCollapsedFibre, ?_, rfl, canonical_fibre_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := collapsed_fibre_depends

def canonical_fibre_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@canonical_fibre.{u}) (Realization collapsedFibreSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.canonical_fibre.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.canonical_fibre_source
  realizationSource := none
  generated := false
  arena := .source ⟨canonicalFibreArena.{u}⟩
  objectArena := .source ⟨canonicalFibreArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source canonicalFibreArena ⟨canonical_fibre_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize collapsedFibreSignature observeCollapsedFibre (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev otherFibreArena : Arena where
  signature := collapsedFibreSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eq : DecidableEq E]
    {X S : Finset E} {s b : E}, s ∈ S → b ≠ s →
    f.readout () ⟨E, eq, X, S, s⟩ b ⊆ {b}

private theorem canonical_other_fibre_rejects : ¬ otherFibreArena.{u}.Law groundCollapsedFibre := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hz : 0 ∈ X := by simp [X]
  have he : (0 : ULift.{u} ℝ) ∈ ({1} : Finset (ULift.{u} ℝ)) :=
    h (X := X) hz lifted_one_ne_zero hz
  exact lifted_one_ne_zero (Finset.mem_singleton.mp he).symm

def canonical_other_fibre_source :
    Registration otherFibreArena.{u} (type_of% (@canonical_other_fibre.{u})) where
  actual := actualCollapsedFibre
  bridge := Iff.rfl
  variation := ⟨@canonical_other_fibre.{u}, groundCollapsedFibre, canonical_other_fibre_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨groundCollapsedFibre, ?_, rfl, canonical_other_fibre_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := collapsed_fibre_depends

def canonical_other_fibre_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@canonical_other_fibre.{u}) (Realization collapsedFibreSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.canonical_other_fibre.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.canonical_other_fibre_source
  realizationSource := none
  generated := false
  arena := .source ⟨otherFibreArena.{u}⟩
  objectArena := .source ⟨otherFibreArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source otherFibreArena ⟨canonical_other_fibre_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize collapsedFibreSignature observeCollapsedFibre (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev externalClosureArena : Arena where
  signature := affineSignature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E] [DecidableEq E]
    {X S A : Finset E} {s : E}, S ⊆ X → A ⊆ X → s ∈ S → Replacement X S →
    f.readout () ⟨E, group, module, X⟩ A \ S = close (X \ S) (projection S s A)

private theorem external_closure_identity_rejects : ¬ externalClosureArena.{u}.Law zeroClosure := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {1}
  have hs : 1 ∈ X := by simp [X]
  have hR : Replacement X X := by
    intro r C rooted hr hmeet
    exact (hr rooted.root_mem).elim
  have he : ({0} : Finset (ULift.{u} ℝ)) \ X = close (X \ X) (projection X 1 ∅) :=
    h Finset.Subset.rfl (Finset.empty_subset _) hs hR
  have hz : (0 : ULift.{u} ℝ) ∈ ({0} : Finset (ULift.{u} ℝ)) \ X := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by simp [X]⟩
  rw [he] at hz
  have hGround := Finset.mem_sdiff.mp (close_subset _ _ hz)
  exact hGround.2 hGround.1

def external_closure_identity_source :
    Registration externalClosureArena.{u} (type_of% (@external_closure_identity.{u})) where
  actual := affineActual
  bridge := Iff.rfl
  variation := ⟨@external_closure_identity.{u}, zeroClosure, external_closure_identity_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroClosure, ?_, rfl, external_closure_identity_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := affine_depends

def external_closure_identity_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@external_closure_identity.{u}) (Realization affineSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.external_closure_identity.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.external_closure_identity_source
  realizationSource := none
  generated := false
  arena := .source ⟨externalClosureArena.{u}⟩
  objectArena := .source ⟨externalClosureArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source externalClosureArena ⟨external_closure_identity_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize affineSignature affineReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev RepresentativeParams :=
  Σ E : Type u, Σ _ : DecidableEq E, E

private abbrev representativeSignature : Signature where
  Params := RepresentativeParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeBaseGround (_ : Unit) (p : RepresentativeParams.{u}) (A : Finset p.1) :
    Finset p.1 := by
  letI : DecidableEq p.1 := p.2.1
  exact insert p.2.2 A

private def actualBaseGround : Realization representativeSignature.{u} :=
  realize representativeSignature observeBaseGround (fun e => nomatch e)

private def emptyBaseGround : Realization representativeSignature.{u} :=
  realize representativeSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev representativeArena : Arena where
  signature := representativeSignature.{u}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [eq : DecidableEq E]
    {X S : Finset E} {s : E}, S ⊆ X → s ∈ S → Internal X S →
    extreme (f.readout () ⟨E, eq, s⟩ (X \ S)) s

private theorem empty_base_rejected : ¬ representativeArena.{u}.Law emptyBaseGround := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hI : Internal X X := by
    intro r C rooted _
    exact rooted.support_subset
  exact Finset.notMem_empty _ (h Finset.Subset.rfl (by simp [X] : 0 ∈ X) hI).1

def representative_extreme_source :
    Registration representativeArena.{u} (type_of% (@representative_extreme.{u})) where
  actual := actualBaseGround
  bridge := Iff.rfl
  variation := ⟨@representative_extreme.{u}, emptyBaseGround, empty_base_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyBaseGround, ?_, rfl, empty_base_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    classical
    intro i
    refine ⟨⟨ULift.{u} ℝ, inferInstance, 0⟩, ∅, {1}, ?_⟩
    change insert (0 : ULift.{u} ℝ) ∅ ≠ insert 0 {1}
    intro h
    have h1 : (1 : ULift.{u} ℝ) ∈ insert 0 ({1} : Finset (ULift.{u} ℝ)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [← h] at h1
    simp at h1

def representative_extreme_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@representative_extreme.{u}) (Realization representativeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.representative_extreme.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability.representative_extreme_source
  realizationSource := none
  generated := false
  arena := .source ⟨representativeArena.{u}⟩
  objectArena := .source ⟨representativeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source representativeArena ⟨representative_extreme_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize representativeSignature observeBaseGround (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Shrinkability
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Convex.Resolution.Shrinkability
