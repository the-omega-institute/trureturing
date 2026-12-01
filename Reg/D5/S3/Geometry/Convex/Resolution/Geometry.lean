import D5.S3.Geometry.Convex.Resolution.Geometry
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Geometry.Convex.Resolution.Geometry

open _root_.D5.S3.Geometry.Convex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

private abbrev ClosureParams :=
  Σ E : Type u, Σ group : AddCommGroup E,
    Σ _ : @Module ℝ E _ group.toAddCommMonoid, Finset E

private abbrev signature : Signature where
  Params := ClosureParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ : Unit) (p : ClosureParams.{u}) (A : Finset p.1) : Finset p.1 :=
  @close p.1 p.2.1 p.2.2.1 p.2.2.2 A

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def filled : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] (X : Finset E),
    r.readout () ⟨E, group, module, X⟩ ∅ = ∅

private theorem filled_fails : ¬ arena.{u}.Law filled := by
  classical
  intro h
  have h' := h ({0} : Finset (ULift.{u} ℝ))
  change ({0} : Finset (ULift.{u} ℝ)) = ∅ at h'
  exact Finset.singleton_ne_empty _ h'

def close_empty_source :
    Registration arena.{u} (type_of% (@close_empty.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@close_empty.{u}, filled, filled_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨filled, ?_, rfl, filled_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro i
      exact nomatch i
  dependence := by
    classical
    intro i
    let X : Finset (ULift.{u} ℝ) := {0}
    refine ⟨⟨ULift.{u} ℝ, inferInstance, inferInstance, X⟩, ∅, X, ?_⟩
    change close X ∅ ≠ close X X
    rw [close_empty]
    intro he
    have hzero : 0 ∈ close X X := subset_close Finset.Subset.rfl (by simp [X])
    rw [← he] at hzero
    exact Finset.notMem_empty _ hzero

def close_empty_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@close_empty.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.close_empty.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.close_empty_source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨close_empty_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def emptyOutput : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private def sameInput : Realization signature.{u} :=
  realize signature (fun _ _ A => A) (fun e => nomatch e)

private def zeroOutput : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : AddCommGroup p.1 := p.2.1
    {0}) (fun e => nomatch e)

private theorem closure_sensitivity (law : Realization signature.{u} → Prop)
    (bad : Realization signature.{u}) (hBad : ¬ law bad) :
    Sensitivity ⟨signature.{u}, law⟩ actual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hBad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro i
    exact nomatch i

private abbrev mem_closeArena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] {X A : Finset E} {r : E}, r ∈ f.readout () ⟨E, group, module, X⟩ A ↔
      r ∈ X ∧ r ∈ convexHull ℝ (A : Set E)

private theorem mem_close_rejects : ¬ mem_closeArena.{u}.Law emptyOutput := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hz : 0 ∈ X := by simp [X]
  exact Finset.notMem_empty _ ((h (X := X) (A := X)).mpr ⟨hz, subset_convexHull ℝ _ hz⟩)

def mem_close_source :
    Registration mem_closeArena.{u} (type_of% (@mem_close.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_close.{u}, emptyOutput, mem_close_rejects⟩
  sensitivity := closure_sensitivity _ emptyOutput mem_close_rejects
  dependence := close_empty_source.dependence

def mem_close_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mem_close.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.mem_close.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.mem_close_source
  realizationSource := none
  generated := false
  arena := .source ⟨mem_closeArena.{u}⟩
  objectArena := .source ⟨mem_closeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mem_closeArena ⟨mem_close_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev close_subsetArena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] (X A : Finset E), f.readout () ⟨E, group, module, X⟩ A ⊆ X

private theorem close_subset_rejects : ¬ close_subsetArena.{u}.Law sameInput := by
  classical
  intro h
  have h' := h (∅ : Finset (ULift.{u} ℝ)) {0}
  exact Finset.notMem_empty _ (h' (Finset.mem_singleton_self 0))

def close_subset_source :
    Registration close_subsetArena.{u} (type_of% (@close_subset.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@close_subset.{u}, sameInput, close_subset_rejects⟩
  sensitivity := closure_sensitivity _ sameInput close_subset_rejects
  dependence := close_empty_source.dependence

def close_subset_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@close_subset.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.close_subset.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.close_subset_source
  realizationSource := none
  generated := false
  arena := .source ⟨close_subsetArena.{u}⟩
  objectArena := .source ⟨close_subsetArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source close_subsetArena ⟨close_subset_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        ]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev subset_closeArena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] {X A : Finset E}, A ⊆ X → A ⊆ f.readout () ⟨E, group, module, X⟩ A

private theorem subset_close_rejects : ¬ subset_closeArena.{u}.Law emptyOutput := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := {0}
  have hz : 0 ∈ X := by simp [X]
  exact Finset.notMem_empty _ (h (X := X) Finset.Subset.rfl hz)

def subset_close_source :
    Registration subset_closeArena.{u} (type_of% (@subset_close.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subset_close.{u}, emptyOutput, subset_close_rejects⟩
  sensitivity := closure_sensitivity _ emptyOutput subset_close_rejects
  dependence := close_empty_source.dependence

def subset_close_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@subset_close.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.subset_close.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.subset_close_source
  realizationSource := none
  generated := false
  arena := .source ⟨subset_closeArena.{u}⟩
  objectArena := .source ⟨subset_closeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subset_closeArena ⟨subset_close_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        ]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev close_monoArena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] (X : Finset E) {A B : Finset E}, A ⊆ B →
      f.readout () ⟨E, group, module, X⟩ A ⊆ close X B

private theorem close_mono_rejects : ¬ close_monoArena.{u}.Law zeroOutput := by
  classical
  intro h
  let X : Finset (ULift.{u} ℝ) := ∅
  have hz := h X (A := ∅) (B := ∅) Finset.Subset.rfl (Finset.mem_singleton_self 0)
  rw [close_empty] at hz
  exact Finset.notMem_empty _ hz

def close_mono_source :
    Registration close_monoArena.{u} (type_of% (@close_mono.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@close_mono.{u}, zeroOutput, close_mono_rejects⟩
  sensitivity := closure_sensitivity _ zeroOutput close_mono_rejects
  dependence := close_empty_source.dependence

def close_mono_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@close_mono.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.close_mono.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.close_mono_source
  realizationSource := none
  generated := false
  arena := .source ⟨close_monoArena.{u}⟩
  objectArena := .source ⟨close_monoArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source close_monoArena ⟨close_mono_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev close_idemArena : Arena where
  signature := signature.{u}
  Law f := ∀ {E : Type u} [group : AddCommGroup E] [module : Module ℝ E]
    [DecidableEq E] (X A : Finset E), f.readout () ⟨E, group, module, X⟩ (close X A) = close X A

private theorem close_idem_rejects : ¬ close_idemArena.{u}.Law zeroOutput := by
  classical
  intro h
  have h' := h (∅ : Finset (ULift.{u} ℝ)) ∅
  change ({0} : Finset (ULift.{u} ℝ)) = close ∅ ∅ at h'
  rw [close_empty] at h'
  exact Finset.singleton_ne_empty _ h'

def close_idem_source :
    Registration close_idemArena.{u} (type_of% (@close_idem.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@close_idem.{u}, zeroOutput, close_idem_rejects⟩
  sensitivity := closure_sensitivity _ zeroOutput close_idem_rejects
  dependence := close_empty_source.dependence

def close_idem_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@close_idem.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.close_idem.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.close_idem_source
  realizationSource := none
  generated := false
  arena := .source ⟨close_idemArena.{u}⟩
  objectArena := .source ⟨close_idemArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source close_idemArena ⟨close_idem_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg",
        ]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev AbstractParams :=
  Σ α : Type u, Σ eq : DecidableEq α, Σ Y : Finset α, @Geometry α eq Y

private abbrev abstractSignature : Signature where
  Params := AbstractParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def observeAbstract (_ : Unit) (p : AbstractParams.{u}) (A : Finset p.1) : Finset p.1 := by
  letI : DecidableEq p.1 := p.2.1
  exact p.2.2.2.cl A

private def abstractActual : Realization abstractSignature.{u} :=
  realize abstractSignature observeAbstract (fun e => nomatch e)

private def abstractInput : Realization abstractSignature.{u} :=
  realize abstractSignature (fun _ _ A => A) (fun e => nomatch e)

private def abstractGround : Realization abstractSignature.{u} :=
  realize abstractSignature (fun _ p _ => p.2.2.1) (fun e => nomatch e)

private def abstractEmpty : Realization abstractSignature.{u} :=
  realize abstractSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem abstract_sensitivity (law : Realization abstractSignature.{u} → Prop)
    (bad : Realization abstractSignature.{u}) (hBad : ¬ law bad) :
    Sensitivity ⟨abstractSignature.{u}, law⟩ abstractActual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hBad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro i
    exact nomatch i

private theorem abstract_dependence : ObservationalDependence abstractSignature.{u} abstractActual := by
  classical
  intro i
  let Y : Finset (ULift.{u} ℝ) := {0}
  let G := affineGeometry Y
  refine ⟨⟨ULift.{u} ℝ, inferInstance, Y, G⟩, ∅, Y, ?_⟩
  change G.cl ∅ ≠ G.cl Y
  have hY : G.cl Y = Y := G.closed_ground
  rw [G.empty, hY]
  exact Ne.symm (Finset.singleton_ne_empty _)

private abbrev closed_clArena : Arena where
  signature := abstractSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    (A : Finset α), G.Closed (f.readout () ⟨α, eq, Y, G⟩ A)

private theorem closed_cl_rejects : ¬ closed_clArena.{u}.Law abstractInput := by
  classical
  intro h
  let A : Finset (ULift.{u} ℝ) := {0}
  have hc : (affineGeometry (∅ : Finset (ULift.{u} ℝ))).Closed A := h (affineGeometry ∅) A
  have hz := (affineGeometry (∅ : Finset (ULift.{u} ℝ))).closed_bounds hc (by simp [A] : 0 ∈ A)
  exact Finset.notMem_empty _ hz

def closed_cl_source :
    Registration closed_clArena.{u} (type_of% (@Geometry.closed_cl.{u})) where
  actual := abstractActual
  bridge := Iff.rfl
  variation := ⟨@Geometry.closed_cl.{u}, abstractInput, closed_cl_rejects⟩
  sensitivity := abstract_sensitivity _ abstractInput closed_cl_rejects
  dependence := abstract_dependence

def closed_cl_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.closed_cl.{u}) (Realization abstractSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.closed_cl.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.closed_cl_source
  realizationSource := none
  generated := false
  arena := .source ⟨closed_clArena.{u}⟩
  objectArena := .source ⟨closed_clArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closed_clArena ⟨closed_cl_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize abstractSignature observeAbstract (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cl_le_closedArena : Arena where
  signature := abstractSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    {A C : Finset α}, A ⊆ C → G.Closed C → f.readout () ⟨α, eq, Y, G⟩ A ⊆ C

private theorem cl_le_closed_rejects : ¬ cl_le_closedArena.{u}.Law abstractGround := by
  classical
  intro h
  let Y : Finset (ULift.{u} ℝ) := {0}
  have hc : (affineGeometry Y).Closed ∅ := (affineGeometry Y).empty
  have hz := h (affineGeometry Y) (A := ∅) (C := ∅) (Finset.empty_subset _) hc (by simp [Y] : 0 ∈ Y)
  exact Finset.notMem_empty _ hz

def cl_le_closed_source :
    Registration cl_le_closedArena.{u} (type_of% (@Geometry.cl_le_closed.{u})) where
  actual := abstractActual
  bridge := Iff.rfl
  variation := ⟨@Geometry.cl_le_closed.{u}, abstractGround, cl_le_closed_rejects⟩
  sensitivity := abstract_sensitivity _ abstractGround cl_le_closed_rejects
  dependence := abstract_dependence

def cl_le_closed_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.cl_le_closed.{u}) (Realization abstractSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.cl_le_closed.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.cl_le_closed_source
  realizationSource := none
  generated := false
  arena := .source ⟨cl_le_closedArena.{u}⟩
  objectArena := .source ⟨cl_le_closedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cl_le_closedArena ⟨cl_le_closed_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize abstractSignature observeAbstract (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev close_insert_of_memArena : Arena where
  signature := abstractSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    {A : Finset α} {y : α}, y ∈ G.cl A → A ⊆ Y →
      f.readout () ⟨α, eq, Y, G⟩ (insert y A) = G.cl A

private theorem close_insert_of_mem_rejects : ¬ close_insert_of_memArena.{u}.Law abstractEmpty := by
  classical
  intro h
  let Y : Finset (ULift.{u} ℝ) := {0}
  have hY := (affineGeometry Y).closed_ground
  have hz : 0 ∈ (affineGeometry Y).cl Y := (affineGeometry Y).extensive Finset.Subset.rfl (by simp [Y])
  have he : ∅ = (affineGeometry Y).cl Y := h (affineGeometry Y) (y := 0) hz Finset.Subset.rfl
  change (affineGeometry Y).cl Y = Y at hY
  rw [hY] at he
  exact Finset.singleton_ne_empty _ he.symm

def close_insert_of_mem_source :
    Registration close_insert_of_memArena.{u} (type_of% (@Geometry.close_insert_of_mem.{u})) where
  actual := abstractActual
  bridge := Iff.rfl
  variation := ⟨@Geometry.close_insert_of_mem.{u}, abstractEmpty, close_insert_of_mem_rejects⟩
  sensitivity := abstract_sensitivity _ abstractEmpty close_insert_of_mem_rejects
  dependence := abstract_dependence

def close_insert_of_mem_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.close_insert_of_mem.{u}) (Realization abstractSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.close_insert_of_mem.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.close_insert_of_mem_source
  realizationSource := none
  generated := false
  arena := .source ⟨close_insert_of_memArena.{u}⟩
  objectArena := .source ⟨close_insert_of_memArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source close_insert_of_memArena ⟨close_insert_of_mem_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize abstractSignature observeAbstract (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev extreme_stableArena : Arena where
  signature := abstractSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    {A : Finset α} {x : α}, A ⊆ Y → x ∈ A → x ∉ G.cl (A.erase x) →
      x ∉ f.readout () ⟨α, eq, Y, G⟩ ((G.cl A).erase x)

private theorem extreme_stable_rejects : ¬ extreme_stableArena.{u}.Law abstractGround := by
  classical
  intro h
  let Y : Finset (ULift.{u} ℝ) := {0}
  have hz : 0 ∈ Y := by simp [Y]
  have he : (0 : ULift.{u} ℝ) ∉ (affineGeometry Y).cl (Y.erase 0) := by
    rw [show Y.erase 0 = ∅ by simp [Y], (affineGeometry Y).empty]
    exact Finset.notMem_empty _
  exact h (affineGeometry Y) Finset.Subset.rfl hz he hz

def extreme_stable_source :
    Registration extreme_stableArena.{u} (type_of% (@Geometry.extreme_stable.{u})) where
  actual := abstractActual
  bridge := Iff.rfl
  variation := ⟨@Geometry.extreme_stable.{u}, abstractGround, extreme_stable_rejects⟩
  sensitivity := abstract_sensitivity _ abstractGround extreme_stable_rejects
  dependence := abstract_dependence

def extreme_stable_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.extreme_stable.{u}) (Realization abstractSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.extreme_stable.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.extreme_stable_source
  realizationSource := none
  generated := false
  arena := .source ⟨extreme_stableArena.{u}⟩
  objectArena := .source ⟨extreme_stableArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extreme_stableArena ⟨extreme_stable_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize abstractSignature observeAbstract (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev BinarySetParams := Σ α : Type u, Σ _ : DecidableEq α, Finset α

private abbrev binarySetSignature : Signature where
  Params := BinarySetParams.{u}
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def intersectionReadout (_ : Unit) (p : BinarySetParams.{u}) (D : Finset p.1) :
    Finset p.1 := by
  letI : DecidableEq p.1 := p.2.1
  exact p.2.2 ∩ D

private def differenceReadout (_ : Unit) (p : BinarySetParams.{u}) (C : Finset p.1) :
    Finset p.1 := by
  letI : DecidableEq p.1 := p.2.1
  exact p.2.2 \ C

private def singletonOutput (_ : Unit) (p : BinarySetParams.{u}) (_ : Finset p.1) : Finset p.1 := by
  classical
  exact if h : Nonempty p.1 then {Classical.choice h} else ∅

private def emptySetOutput (_ : Unit) (p : BinarySetParams.{u}) (_ : Finset p.1) : Finset p.1 := ∅

private theorem binary_set_sensitivity (law : Realization binarySetSignature.{u} → Prop)
    (actual bad : Realization binarySetSignature.{u}) (hBad : ¬ law bad) :
    Sensitivity ⟨binarySetSignature.{u}, law⟩ actual := by
  constructor
  · intro i
    refine ⟨bad, ?_, ?_, hBad⟩
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro i
    exact nomatch i

private abbrev closed_interArena : Arena where
  signature := binarySetSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    {C D : Finset α}, G.Closed C → G.Closed D → G.Closed (f.readout () ⟨α, eq, C⟩ D)

private theorem closed_inter_rejects : ¬ closed_interArena.{u}.Law
    (realize binarySetSignature singletonOutput (fun e => nomatch e)) := by
  classical
  intro h
  let G := affineGeometry (∅ : Finset (ULift.{u} ℝ))
  have h0 : G.Closed ∅ := G.empty
  have hc := h G h0 h0
  have impossible := G.closed_bounds hc
  change singletonOutput () ⟨ULift.{u} ℝ, inferInstance, ∅⟩ ∅ ⊆ ∅ at impossible
  have hne : Nonempty (ULift.{u} ℝ) := ⟨0⟩
  unfold singletonOutput at impossible
  rw [dite_eq_left hne] at impossible
  exact Finset.notMem_empty _ (impossible (Finset.mem_singleton_self _))

def closed_inter_source :
    Registration closed_interArena.{u} (type_of% (@Geometry.closed_inter.{u})) where
  actual := realize binarySetSignature intersectionReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@Geometry.closed_inter.{u}, _, closed_inter_rejects⟩
  sensitivity := binary_set_sensitivity _ _ _ closed_inter_rejects
  dependence := by
    classical
    intro i
    let Y : Finset (ULift.{u} ℝ) := {0}
    refine ⟨⟨ULift.{u} ℝ, inferInstance, Y⟩, ∅, Y, ?_⟩
    change Y ∩ ∅ ≠ Y ∩ Y
    simp [Y]

def closed_inter_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.closed_inter.{u}) (Realization binarySetSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.closed_inter.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.closed_inter_source
  realizationSource := none
  generated := false
  arena := .source ⟨closed_interArena.{u}⟩
  objectArena := .source ⟨closed_interArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closed_interArena ⟨closed_inter_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize binarySetSignature intersectionReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev closed_upgradeArena : Arena where
  signature := binarySetSignature.{u}
  Law f := ∀ {α : Type u} [eq : DecidableEq α] {Y : Finset α} (G : Geometry Y)
    {C : Finset α}, G.Closed C → C ≠ Y → ∃ x ∈ f.readout () ⟨α, eq, Y⟩ C, G.Closed (insert x C)

private theorem closed_upgrade_rejects : ¬ closed_upgradeArena.{u}.Law
    (realize binarySetSignature emptySetOutput (fun e => nomatch e)) := by
  classical
  intro h
  let Y : Finset (ULift.{u} ℝ) := {0}
  let G := affineGeometry Y
  have hc : G.Closed ∅ := G.empty
  have hn : (∅ : Finset (ULift.{u} ℝ)) ≠ Y := Ne.symm (Finset.singleton_ne_empty _)
  obtain ⟨x, hx, _⟩ := h G hc hn
  exact Finset.notMem_empty x hx

def closed_upgrade_source :
    Registration closed_upgradeArena.{u} (type_of% (@Geometry.closed_upgrade.{u})) where
  actual := realize binarySetSignature differenceReadout (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@Geometry.closed_upgrade.{u}, _, closed_upgrade_rejects⟩
  sensitivity := binary_set_sensitivity _ _ _ closed_upgrade_rejects
  dependence := by
    classical
    intro i
    let Y : Finset (ULift.{u} ℝ) := {0}
    refine ⟨⟨ULift.{u} ℝ, inferInstance, Y⟩, ∅, Y, ?_⟩
    change Y \ ∅ ≠ Y \ Y
    simp [Y]

def closed_upgrade_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Geometry.closed_upgrade.{u}) (Realization binarySetSignature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Convex.Geometry.closed_upgrade.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Convex.Resolution.Geometry.closed_upgrade_source
  realizationSource := none
  generated := false
  arena := .source ⟨closed_upgradeArena.{u}⟩
  objectArena := .source ⟨closed_upgradeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source closed_upgradeArena ⟨closed_upgrade_source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize binarySetSignature differenceReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.Resolution.Geometry
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.Convex.Resolution.Geometry
