import D5.S3.Geometry.Convex.Resolution.Shrinkability
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Geometry.Convex.Resolution.Basic

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v

private abbrev Params :=
  Σ E : Type u, Σ B : Type v, Σ _ : DecidableEq B, Σ _ : Finset E, E → B

private abbrev signature : Signature where
  Params := Params.{u, v}
  State p := p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

/-- The observed fibre is the inverse image of a label within the given ground. -/
private def observe (_ : Unit) (p : Params.{u, v}) (A : signature.State p) :
    signature.Output () p := @fibre p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 A

private def actual : Realization signature.{u, v} :=
  realize signature observe (fun e => nomatch e)

private def emptyFibre : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law f := ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {B : Type v} [eqB : DecidableEq B] {X : Finset E} {p : E → B} {b : B} {x : E},
    x ∈ f.readout () ⟨E, B, eqB, X, p⟩ b ↔ x ∈ X ∧ p x = b

private theorem rejected_law : ¬ arena.{u, v}.Law emptyFibre := by
  classical
  intro h
  let x : ULift.{u} ℝ := 0
  let b : ULift.{v} Bool := ULift.up false
  have hLeft := (h (X := {x}) (p := fun _ => b) (b := b) (x := x)).mpr ⟨by simp, rfl⟩
  exact Finset.notMem_empty _ hLeft

def mem_fibre_source :
    Registration arena.{u, v} (type_of% (@mem_fibre.{u, v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_fibre.{u, v}, emptyFibre, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyFibre, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    classical
    intro i
    let x : ULift.{u} ℝ := 0
    let b : ULift.{v} Bool := ULift.up false
    let c : ULift.{v} Bool := ULift.up true
    refine ⟨⟨ULift.{u} ℝ, ULift.{v} Bool, inferInstance, {x}, fun _ => b⟩, b, c, ?_⟩
    change fibre {x} (fun _ => b) b ≠ fibre {x} (fun _ => b) c
    intro he
    have h : x ∈ fibre {x} (fun _ => b) b := mem_fibre.mpr ⟨by simp, rfl⟩
    rw [he] at h
    have hbc := (mem_fibre.mp h).2
    simp [b, c] at hbc

def mem_fibre_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_fibre.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.mem_fibre.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.mem_fibre_source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨mem_fibre_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def sampleLabel : ULift.{v} Bool := ULift.up false

private def discreteGeometry {α : Type*} [DecidableEq α] (Y : Finset α) : Geometry Y where
  cl A := A ∩ Y
  bounded _ := Finset.inter_subset_right
  extensive h := Finset.subset_inter Finset.Subset.rfl h
  mono h := Finset.inter_subset_inter h Finset.Subset.rfl
  idem A := by simp [Finset.inter_assoc]
  empty := Finset.empty_inter _
  antiExchange := by
    intro A x y hA hx hy hne hxNot hyNot hxy hyx
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hyx).1 with hyx' | hyA
    · exact hne hyx'.symm
    · exact hyNot (Finset.mem_inter.mpr ⟨hyA, hy⟩)

private def pointResolution :
    Resolution ({0} : Finset (ULift.{u} ℝ)) (ULift.{v} Bool) where
  Y := {sampleLabel}
  p := fun _ => sampleLabel
  surj := by simp
  base := discreteGeometry _
  fibers := fun b => discreteGeometry (fibre _ (fun _ => sampleLabel) b)
  resolves := by
    classical
    intro A hA
    constructor
    · intro hClose
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.inter_eq_left.mpr (by
          intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          simp)
      · intro b hb
        exact Finset.inter_eq_left.mpr Finset.inter_subset_right
      · intro b hb hGenerated
        exact (Finset.notMem_erase _ _ (Finset.mem_inter.mp hGenerated).1).elim
    · intro _
      exact close_on_subsingleton Finset.Subset.rfl hA

private abbrev ResolutionParams :=
  Σ E : Type u, Σ g : AddCommGroup E, Σ m : @Module ℝ E _ g.toAddCommMonoid,
    Σ eqE : DecidableEq E, Σ B : Type v, Σ eqB : DecidableEq B,
      Σ X : Finset E, @Resolution E g m eqE X B eqB

private abbrev pullbackSignature : Signature where
  Params := ResolutionParams.{u,v}
  State p := Finset p.2.2.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observePullback (_ : Unit) (p : ResolutionParams.{u,v}) (P : pullbackSignature.State p) :
    Finset p.1 := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2.1
  letI : DecidableEq p.1 := p.2.2.2.1
  letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
  exact p.2.2.2.2.2.2.2.pullback P

private def actualPullback : Realization pullbackSignature.{u,v} :=
  realize pullbackSignature observePullback (fun e => nomatch e)

private def emptyPullback : Realization pullbackSignature.{u,v} :=
  realize pullbackSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem pullback_depends : ObservationalDependence pullbackSignature.{u,v} actualPullback := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, ULift.{v} Bool,
    inferInstance, {0}, pointResolution⟩, ∅, {sampleLabel}, ?_⟩
  change pointResolution.{u,v}.pullback ∅ ≠ pointResolution.{u,v}.pullback {sampleLabel}
  intro he
  have hz : (0 : ULift.{u} ℝ) ∈ pointResolution.{u,v}.pullback {sampleLabel} :=
    pointResolution.{u,v}.mem_pullback.mpr ⟨by simp, by simp [pointResolution]⟩
  rw [← he] at hz
  exact Finset.notMem_empty _ (pointResolution.{u,v}.mem_pullback.mp hz).2

private theorem pullback_sensitivity (law : Realization pullbackSignature.{u,v} → Prop)
    (hBad : ¬ law emptyPullback) : Sensitivity ⟨pullbackSignature.{u,v}, law⟩ actualPullback := by
  constructor
  · intro i
    refine ⟨emptyPullback, ?_, rfl, hBad⟩
    intro j hj
    exact (hj (Subsingleton.elim _ _)).elim
  · intro i
    exact nomatch i

private abbrev pullbackMembership : Arena where
  signature := pullbackSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B} {x : E},
    x ∈ f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ P ↔ x ∈ X ∧ R.p x ∈ P

private theorem mem_pullback_rejects : ¬ pullbackMembership.{u,v}.Law emptyPullback := by
  classical
  intro h
  have hz := (h pointResolution (P := {sampleLabel}) (x := 0)).mpr ⟨by simp, by simp [pointResolution]⟩
  exact Finset.notMem_empty _ hz

def mem_pullback_source :
    Registration pullbackMembership.{u,v} (type_of% (@Resolution.mem_pullback.{u,v})) where
  actual := actualPullback
  bridge := Iff.rfl
  variation := ⟨@Resolution.mem_pullback.{u,v}, emptyPullback, mem_pullback_rejects⟩
  sensitivity := pullback_sensitivity _ mem_pullback_rejects
  dependence := pullback_depends

def mem_pullback_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.mem_pullback.{u,v}) (Realization pullbackSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.mem_pullback.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.mem_pullback_source
  realizationSource := none
  generated := false
  arena := .source ⟨pullbackMembership.{u,v}⟩
  objectArena := .source ⟨pullbackMembership.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pullbackMembership ⟨mem_pullback_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pullbackSignature observePullback (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pullbackImage : Arena where
  signature := pullbackSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B}, P ⊆ R.Y →
    (f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ P).image R.p = P

private theorem image_pullback_rejects : ¬ pullbackImage.{u,v}.Law emptyPullback := by
  classical
  intro h
  have he := h pointResolution (P := {sampleLabel}) Finset.Subset.rfl
  change (∅ : Finset (ULift.{u} ℝ)).image pointResolution.{u,v}.p = {sampleLabel.{v}} at he
  simp at he

def image_pullback_source :
    Registration pullbackImage.{u,v} (type_of% (@Resolution.image_pullback.{u,v})) where
  actual := actualPullback
  bridge := Iff.rfl
  variation := ⟨@Resolution.image_pullback.{u,v}, emptyPullback, image_pullback_rejects⟩
  sensitivity := pullback_sensitivity _ image_pullback_rejects
  dependence := pullback_depends

def image_pullback_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.image_pullback.{u,v}) (Realization pullbackSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.image_pullback.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.image_pullback_source
  realizationSource := none
  generated := false
  arena := .source ⟨pullbackImage.{u,v}⟩
  objectArena := .source ⟨pullbackImage.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pullbackImage ⟨image_pullback_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pullbackSignature observePullback (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pullbackTrace : Arena where
  signature := pullbackSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B} {b : B}, b ∈ P →
    f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ P ∩ fibre X R.p b = fibre X R.p b

private theorem pullback_trace_rejects : ¬ pullbackTrace.{u,v}.Law emptyPullback := by
  classical
  intro h
  have he := h pointResolution (P := {sampleLabel}) (Finset.mem_singleton_self sampleLabel)
  change ∅ ∩ fibre {0} pointResolution.{u,v}.p sampleLabel = fibre {0} pointResolution.{u,v}.p sampleLabel at he
  have hz : 0 ∈ fibre {0} pointResolution.{u,v}.p sampleLabel := mem_fibre.mpr ⟨by simp, rfl⟩
  rw [← he, Finset.empty_inter] at hz
  exact Finset.notMem_empty _ hz

def pullback_trace_source :
    Registration pullbackTrace.{u,v} (type_of% (@Resolution.pullback_trace.{u,v})) where
  actual := actualPullback
  bridge := Iff.rfl
  variation := ⟨@Resolution.pullback_trace.{u,v}, emptyPullback, pullback_trace_rejects⟩
  sensitivity := pullback_sensitivity _ pullback_trace_rejects
  dependence := pullback_depends

def pullback_trace_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.pullback_trace.{u,v}) (Realization pullbackSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.pullback_trace.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.pullback_trace_source
  realizationSource := none
  generated := false
  arena := .source ⟨pullbackTrace.{u,v}⟩
  objectArena := .source ⟨pullbackTrace.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pullbackTrace ⟨pullback_trace_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pullbackSignature observePullback (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pullbackClosed : Arena where
  signature := pullbackSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B}, R.base.Closed P →
    close X (R.pullback P) = f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ P

private theorem pullback_closed_rejects : ¬ pullbackClosed.{u,v}.Law emptyPullback := by
  classical
  intro h
  have he := h pointResolution.{u,v} pointResolution.{u,v}.base.closed_ground
  have hz : (0 : ULift.{u} ℝ) ∈ pointResolution.{u,v}.pullback pointResolution.{u,v}.Y :=
    pointResolution.{u,v}.mem_pullback.mpr ⟨by simp, by simp [pointResolution]⟩
  have hClose := subset_close (fun _ hm => (pointResolution.{u,v}.mem_pullback.mp hm).1) hz
  rw [he] at hClose
  exact Finset.notMem_empty _ hClose

def pullback_closed_source :
    Registration pullbackClosed.{u,v} (type_of% (@Resolution.pullback_closed.{u,v})) where
  actual := actualPullback
  bridge := Iff.rfl
  variation := ⟨@Resolution.pullback_closed.{u,v}, emptyPullback, pullback_closed_rejects⟩
  sensitivity := pullback_sensitivity _ pullback_closed_rejects
  dependence := pullback_depends

def pullback_closed_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.pullback_closed.{u,v}) (Realization pullbackSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.pullback_closed.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.pullback_closed_source
  realizationSource := none
  generated := false
  arena := .source ⟨pullbackClosed.{u,v}⟩
  objectArena := .source ⟨pullbackClosed.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pullbackClosed ⟨pullback_closed_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pullbackSignature observePullback (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev imageSignature : Signature where
  Params := ResolutionParams.{u,v}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.2.2.2.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeImage (_ : Unit) (p : ResolutionParams.{u,v}) (A : imageSignature.State p) :
    imageSignature.Output () p := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2.1
  letI : DecidableEq p.1 := p.2.2.2.1
  letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
  exact A.image p.2.2.2.2.2.2.2.p

private def actualImage : Realization imageSignature.{u,v} :=
  realize imageSignature observeImage (fun e => nomatch e)

private def emptyImage : Realization imageSignature.{u,v} :=
  realize imageSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def outsideLabels {B : Type*} (Y : Finset B) : Finset B := by
  classical
  exact if h : ∃ b, b ∉ Y then {Classical.choose h} else ∅

private def outsideImage : Realization imageSignature.{u,v} :=
  realize imageSignature (fun _ p _ => by
    letI : AddCommGroup p.1 := p.2.1
    letI : Module ℝ p.1 := p.2.2.1
    letI : DecidableEq p.1 := p.2.2.2.1
    letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
    exact outsideLabels p.2.2.2.2.2.2.2.Y)
    (fun e => nomatch e)

private theorem image_depends : ObservationalDependence imageSignature.{u,v} actualImage := by
  intro i
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, ULift.{v} Bool,
    inferInstance, {0}, pointResolution⟩, ∅, {0}, ?_⟩
  change (∅ : Finset (ULift.{u} ℝ)).image pointResolution.{u,v}.p ≠
    ({0} : Finset (ULift.{u} ℝ)).image pointResolution.{u,v}.p
  simp

private abbrev baseSignature : Signature where
  Params := ResolutionParams.{u,v}
  State p := Finset p.2.2.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.2.2.2.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeBase (_ : Unit) (p : ResolutionParams.{u,v}) (P : baseSignature.State p) :
    baseSignature.Output () p := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2.1
  letI : DecidableEq p.1 := p.2.2.2.1
  letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
  exact p.2.2.2.2.2.2.2.base.cl P

private def actualBase : Realization baseSignature.{u,v} :=
  realize baseSignature observeBase (fun e => nomatch e)

private def wholeBase : Realization baseSignature.{u,v} :=
  realize baseSignature (fun _ p _ => by
    letI : AddCommGroup p.1 := p.2.1
    letI : Module ℝ p.1 := p.2.2.1
    letI : DecidableEq p.1 := p.2.2.2.1
    letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
    exact p.2.2.2.2.2.2.2.Y) (fun e => nomatch e)

private theorem base_depends : ObservationalDependence baseSignature.{u,v} actualBase := by
  intro i
  let R := pointResolution.{u,v}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, ULift.{v} Bool,
    inferInstance, {0}, R⟩, ∅, R.Y, ?_⟩
  change R.base.cl ∅ ≠ R.base.cl R.Y
  have hy : R.base.cl R.Y = R.Y := R.base.closed_ground
  rw [R.base.empty, hy]
  exact Ne.symm (Finset.singleton_ne_empty _)

private abbrev projectionClosureArena : Arena where
  signature := imageSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {A : Finset E}, A ⊆ X →
    f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ (close X A) = R.base.cl (A.image R.p)

private theorem projection_closure_rejects : ¬ projectionClosureArena.{u,v}.Law emptyImage := by
  classical
  intro h
  have he := h pointResolution.{u,v} (A := {0}) Finset.Subset.rfl
  change (∅ : Finset (ULift.{v} Bool)) =
    pointResolution.{u,v}.base.cl (({0} : Finset (ULift.{u} ℝ)).image pointResolution.{u,v}.p) at he
  have him : ({0} : Finset (ULift.{u} ℝ)).image pointResolution.{u,v}.p = pointResolution.{u,v}.Y :=
    pointResolution.{u,v}.surj
  rw [him] at he
  have hy : pointResolution.{u,v}.base.cl pointResolution.{u,v}.Y = pointResolution.{u,v}.Y :=
    pointResolution.{u,v}.base.closed_ground
  rw [hy] at he
  exact Finset.singleton_ne_empty _ he.symm

def projection_closure_source :
    Registration projectionClosureArena.{u,v} (type_of% (@Resolution.projection_closure.{u,v})) where
  actual := actualImage
  bridge := Iff.rfl
  variation := ⟨@Resolution.projection_closure.{u,v}, emptyImage, projection_closure_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyImage, ?_, rfl, projection_closure_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := image_depends

def projection_closure_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.projection_closure.{u,v}) (Realization imageSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.projection_closure.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.projection_closure_source
  realizationSource := none
  generated := false
  arena := .source ⟨projectionClosureArena.{u,v}⟩
  objectArena := .source ⟨projectionClosureArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionClosureArena ⟨projection_closure_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature observeImage (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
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

private abbrev generationArena : Arena where
  signature := baseSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {A : Finset E}, A ⊆ X → ∀ {b : B},
    b ∈ f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ (A.image R.p) → b ∉ A.image R.p →
    fibre X R.p b ⊆ close X A

private theorem whole_fibre_of_generated_rejects : ¬ generationArena.{u,v}.Law wholeBase := by
  classical
  intro h
  have hF := h pointResolution.{u,v} (A := ∅) (Finset.empty_subset _) (b := sampleLabel)
    (Finset.mem_singleton_self sampleLabel) (by simp)
  have h0 : 0 ∈ fibre {0} pointResolution.{u,v}.p sampleLabel := mem_fibre.mpr ⟨by simp, rfl⟩
  have hz := hF h0
  rw [close_empty] at hz
  exact Finset.notMem_empty _ hz

def whole_fibre_of_generated_source :
    Registration generationArena.{u,v} (type_of% (@Resolution.whole_fibre_of_generated.{u,v})) where
  actual := actualBase
  bridge := Iff.rfl
  variation := ⟨@Resolution.whole_fibre_of_generated.{u,v}, wholeBase, whole_fibre_of_generated_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨wholeBase, ?_, rfl, whole_fibre_of_generated_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := base_depends

def whole_fibre_of_generated_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.whole_fibre_of_generated.{u,v}) (Realization baseSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.whole_fibre_of_generated.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.whole_fibre_of_generated_source
  realizationSource := none
  generated := false
  arena := .source ⟨generationArena.{u,v}⟩
  objectArena := .source ⟨generationArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source generationArena ⟨whole_fibre_of_generated_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize baseSignature observeBase (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev imageSubsetArena : Arena where
  signature := imageSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {A : Finset E}, A ⊆ X → f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ A ⊆ R.Y

private theorem image_subset_rejects : ¬ imageSubsetArena.{u,v}.Law outsideImage := by
  classical
  intro h
  let Y := pointResolution.{u,v}.Y
  have hOut : ∃ b, b ∉ Y := ⟨ULift.up true, by simp [Y, pointResolution, sampleLabel]⟩
  have hsub : outsideLabels Y ⊆ Y :=
    h pointResolution.{u,v} (A := ∅) (Finset.empty_subset _)
  rw [outsideLabels, dite_eq_left hOut] at hsub
  exact Classical.choose_spec hOut (hsub (Finset.mem_singleton_self _))

def image_subset_source :
    Registration imageSubsetArena.{u,v} (type_of% (@Resolution.image_subset.{u,v})) where
  actual := actualImage
  bridge := Iff.rfl
  variation := ⟨@Resolution.image_subset.{u,v}, outsideImage, image_subset_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨outsideImage, ?_, rfl, image_subset_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := image_depends

def image_subset_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.image_subset.{u,v}) (Realization imageSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.image_subset.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.image_subset_source
  realizationSource := none
  generated := false
  arena := .source ⟨imageSubsetArena.{u,v}⟩
  objectArena := .source ⟨imageSubsetArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source imageSubsetArena ⟨image_subset_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize imageSignature observeImage (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev TraceParams :=
  Σ E : Type u, Σ g : AddCommGroup E, Σ m : @Module ℝ E _ g.toAddCommMonoid,
    Σ eqE : DecidableEq E, Σ B : Type v, Σ eqB : DecidableEq B,
      Σ X : Finset E, Σ _ : @Resolution E g m eqE X B eqB, Σ _ : Finset B, B

private abbrev traceSignature : Signature where
  Params := TraceParams.{u,v}
  State q := Finset q.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ q := Finset q.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeTrace (_ : Unit) (q : TraceParams.{u,v}) (D : Finset q.1) : Finset q.1 :=
  @Resolution.withTrace q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
    q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2 D

private def actualTrace : Realization traceSignature.{u,v} :=
  realize traceSignature observeTrace (fun e => nomatch e)

private def emptyTrace : Realization traceSignature.{u,v} :=
  realize traceSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem trace_depends : ObservationalDependence traceSignature.{u,v} actualTrace := by
  intro i
  let R := pointResolution.{u,v}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, ULift.{v} Bool,
    inferInstance, {0}, R, ∅, sampleLabel⟩, ∅, {0}, ?_⟩
  change R.withTrace ∅ sampleLabel ∅ ≠ R.withTrace ∅ sampleLabel {0}
  intro he
  have hz : (0 : ULift.{u} ℝ) ∈ R.withTrace ∅ sampleLabel {0} :=
    R.mem_withTrace.mpr (Or.inr (Finset.mem_singleton_self 0))
  rw [← he] at hz
  rcases R.mem_withTrace.mp hz with h | h
  · exact Finset.notMem_empty _ h.2.1
  · exact Finset.notMem_empty _ h

private abbrev resolvedFibreSignature : Signature where
  Params := ResolutionParams.{u,v}
  State p := p.2.2.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeResolvedFibre (_ : Unit) (p : ResolutionParams.{u,v}) (b : resolvedFibreSignature.State p) :
    Finset p.1 := by
  letI : AddCommGroup p.1 := p.2.1
  letI : Module ℝ p.1 := p.2.2.1
  letI : DecidableEq p.1 := p.2.2.2.1
  letI : DecidableEq p.2.2.2.2.1 := p.2.2.2.2.2.1
  exact fibre p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.p b

private def actualResolvedFibre : Realization resolvedFibreSignature.{u,v} :=
  realize resolvedFibreSignature observeResolvedFibre (fun e => nomatch e)

private def outsideFibre : Realization resolvedFibreSignature.{u,v} :=
  realize resolvedFibreSignature (fun _ p _ => outsideLabels p.2.2.2.2.2.2.1) (fun e => nomatch e)

private theorem resolved_fibre_depends :
    ObservationalDependence resolvedFibreSignature.{u,v} actualResolvedFibre := by
  intro i
  let R := pointResolution.{u,v}
  refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, inferInstance, ULift.{v} Bool,
    inferInstance, {0}, R⟩, sampleLabel, ULift.up true, ?_⟩
  change fibre {0} R.p sampleLabel ≠ fibre {0} R.p (ULift.up true)
  intro he
  have hz : 0 ∈ fibre {0} R.p sampleLabel := mem_fibre.mpr ⟨by simp, rfl⟩
  rw [he] at hz
  have hd := (mem_fibre.mp hz).2
  simp [R, pointResolution, sampleLabel] at hd

private abbrev traceMembershipArena : Arena where
  signature := traceSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B} {b : B} {D : Finset E} {x : E},
    x ∈ f.readout () ⟨E, g, m, eqE, B, eqB, X, R, P, b⟩ D ↔
      (x ∈ X ∧ R.p x ∈ P ∧ R.p x ≠ b) ∨ x ∈ D

private theorem mem_withTrace_rejects : ¬ traceMembershipArena.{u,v}.Law emptyTrace := by
  classical
  intro h
  have hz := (h pointResolution.{u,v} (P := ∅) (b := sampleLabel)
    (D := {0}) (x := 0)).mpr (Or.inr (Finset.mem_singleton_self _))
  exact Finset.notMem_empty _ hz

def mem_withTrace_source :
    Registration traceMembershipArena.{u,v} (type_of% (@Resolution.mem_withTrace.{u,v})) where
  actual := actualTrace
  bridge := Iff.rfl
  variation := ⟨@Resolution.mem_withTrace.{u,v}, emptyTrace, mem_withTrace_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyTrace, ?_, rfl, mem_withTrace_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := trace_depends

def mem_withTrace_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.mem_withTrace.{u,v}) (Realization traceSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.mem_withTrace.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.mem_withTrace_source
  realizationSource := none
  generated := false
  arena := .source ⟨traceMembershipArena.{u,v}⟩
  objectArena := .source ⟨traceMembershipArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceMembershipArena ⟨mem_withTrace_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature observeTrace (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev traceClosedArena : Arena where
  signature := traceSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) {P : Finset B} {b : B} {D : Finset E}, R.base.Closed P → b ∈ P → b ∉ R.base.cl (P.erase b) →
    (R.fibers b).Closed D → D.Nonempty →
    close X (R.withTrace P b D) = f.readout () ⟨E, g, m, eqE, B, eqB, X, R, P, b⟩ D

private theorem withTrace_closed_rejects : ¬ traceClosedArena.{u,v}.Law emptyTrace := by
  classical
  intro h
  let R := pointResolution.{u,v}
  let D := fibre ({0} : Finset (ULift.{u} ℝ)) R.p sampleLabel
  have hz : 0 ∈ D := mem_fibre.mpr ⟨Finset.mem_singleton_self 0, rfl⟩
  have hb : sampleLabel.{v} ∈ R.Y := Finset.mem_singleton_self _
  have he : sampleLabel.{v} ∉ R.base.cl (R.Y.erase sampleLabel) := by
    rw [show R.Y.erase sampleLabel = ∅ by simp [R, pointResolution], R.base.empty]
    exact Finset.notMem_empty _
  have heq : close {0} (R.withTrace R.Y sampleLabel D) = ∅ :=
    h R R.base.closed_ground hb he (R.fibers sampleLabel).closed_ground ⟨0, hz⟩
  have ht : 0 ∈ R.withTrace R.Y sampleLabel D := R.mem_withTrace.mpr (Or.inr hz)
  have hc := mem_close.mpr ⟨Finset.mem_singleton_self 0, subset_convexHull ℝ _ ht⟩
  rw [heq] at hc
  exact Finset.notMem_empty _ hc

def withTrace_closed_source :
    Registration traceClosedArena.{u,v} (type_of% (@Resolution.withTrace_closed.{u,v})) where
  actual := actualTrace
  bridge := Iff.rfl
  variation := ⟨@Resolution.withTrace_closed.{u,v}, emptyTrace, withTrace_closed_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨emptyTrace, ?_, rfl, withTrace_closed_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := trace_depends

def withTrace_closed_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.withTrace_closed.{u,v}) (Realization traceSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.withTrace_closed.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.withTrace_closed_source
  realizationSource := none
  generated := false
  arena := .source ⟨traceClosedArena.{u,v}⟩
  objectArena := .source ⟨traceClosedArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceClosedArena ⟨withTrace_closed_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature observeTrace (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev fibreBoundArena : Arena where
  signature := resolvedFibreSignature.{u,v}
  Law f := ∀ {E : Type u} [g : AddCommGroup E] [m : Module ℝ E] [eqE : DecidableEq E]
      {B : Type v} [eqB : DecidableEq B] {X : Finset E} (R : Resolution X B) (b : B), f.readout () ⟨E, g, m, eqE, B, eqB, X, R⟩ b ⊆ X

private theorem fibre_subset_rejects : ¬ fibreBoundArena.{u,v}.Law outsideFibre := by
  classical
  intro h
  have hOut : ∃ x : ULift.{u} ℝ, x ∉ ({0} : Finset (ULift.{u} ℝ)) := by
    refine ⟨ULift.up 1, ?_⟩
    intro hz
    have he : (1 : ℝ) = 0 := congrArg ULift.down (Finset.mem_singleton.mp hz)
    exact one_ne_zero he
  have hSub : outsideLabels ({0} : Finset (ULift.{u} ℝ)) ⊆ {0} :=
    h pointResolution.{u,v} sampleLabel
  rw [outsideLabels, dite_eq_left hOut] at hSub
  exact Classical.choose_spec hOut (hSub (Finset.mem_singleton_self _))

def fibre_subset_source :
    Registration fibreBoundArena.{u,v} (type_of% (@Resolution.fibre_subset.{u,v})) where
  actual := actualResolvedFibre
  bridge := Iff.rfl
  variation := ⟨@Resolution.fibre_subset.{u,v}, outsideFibre, fibre_subset_rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨outsideFibre, ?_, rfl, fibre_subset_rejects⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := resolved_fibre_depends

def fibre_subset_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Resolution.fibre_subset.{u,v}) (Realization resolvedFibreSignature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Resolution.fibre_subset.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Basic.fibre_subset_source
  realizationSource := none
  generated := false
  arena := .source ⟨fibreBoundArena.{u,v}⟩
  objectArena := .source ⟨fibreBoundArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fibreBoundArena ⟨fibre_subset_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize resolvedFibreSignature observeResolvedFibre (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Basic
    definition := none
    coordinates := #[0, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Convex.Resolution.Basic
