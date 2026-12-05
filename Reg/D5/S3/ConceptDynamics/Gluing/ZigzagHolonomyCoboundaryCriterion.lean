import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! Source-bound observations of zigzag holonomy and of component factors. -/

namespace Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open Quiver

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v w

/-- A group with an element different from one, in every universe. -/
abbrev Witness : Type v := ULift.{v} (Multiplicative ℤ)

def generator : Witness.{v} := ULift.up (Multiplicative.ofAdd 1)

theorem generator_ne_one : generator.{v} ≠ 1 := by
  intro h
  have h' := congrArg (fun x : Witness.{v} => Multiplicative.toAdd x.down) h
  exact absurd h' (by decide)

/-- One vertex carrying one loop arrow. -/
abbrev loopQuiver : Quiver.{w} PUnit.{u+1} := ⟨fun _ _ => PUnit.{w+1}⟩

/-- One vertex and no arrows. -/
abbrev emptyQuiver : Quiver.{w} PUnit.{u+1} := ⟨fun _ _ => PEmpty.{w+1}⟩

/-- Two vertices with one arrow for every ordered pair. -/
abbrev completeQuiver : Quiver.{w} (ULift.{u} Bool) := ⟨fun _ _ => PUnit.{w+1}⟩

namespace Telescope

set_option linter.checkUnivs false in
abbrev Params :=
  Σ V : Type u, Σ q : Quiver.{w} V, Σ G : Type v, Σ _g : Group G,
    Σ _gain : (∀ {a b : V}, @Quiver.Hom V q a b → G), Σ _a : V, V

set_option linter.checkUnivs false in
abbrev sig := signature Params.{u,v,w}
  (fun ⟨V, q, _, _, _, a, b⟩ => @Path (Symmetrify V) (@Quiver.symmetrifyQuiver V q) a b)
  (fun ⟨_, _, G, _, _, _, _⟩ => G)

def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, gain, _, _⟩ p => p.weight (signedGain gain))
    (fun e => nomatch e)

def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The source telescope is unchanged; only the holonomy of a zigzag varies. -/
abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law r := ∀ {V : Type u} [q : Quiver.{w} V] {G : Type v} [g : Group G]
      (gain : ∀ {a b : V}, (a ⟶ b) → G) (f : V → G),
    (∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ {a b : V} (p : @Path (Symmetrify V) _ a b),
        r.readout () ⟨V, q, G, g, @gain, a, b⟩ p = (f a)⁻¹ * f b

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let q : Quiver.{w} (ULift.{u} Bool) := completeQuiver
  let f : ULift.{u} Bool → Witness.{v} := fun x => if x.down then generator else 1
  let e : @Quiver.Hom (Symmetrify (ULift.{u} Bool)) (@Quiver.symmetrifyQuiver _ q)
      ⟨false⟩ ⟨true⟩ :=
    Sum.inl PUnit.unit
  have h₁ := (h (V := ULift.{u} Bool) (G := Witness.{v}) (fun {a b} _ => (f a)⁻¹ * f b) f).mp
    (fun _ => rfl) (Path.cons Path.nil e)
  change (1 : Witness.{v}) = (1 : Witness.{v})⁻¹ * generator at h₁
  rw [inv_one, one_mul] at h₁
  exact generator_ne_one h₁.symm

theorem dependence : ObservationalDependence sig.{u,v,w} actual := by
  intro _
  let q : Quiver.{w} PUnit.{u+1} := loopQuiver
  let loop : @Path (Symmetrify PUnit.{u+1}) (@Quiver.symmetrifyQuiver _ q)
      PUnit.unit PUnit.unit :=
    Path.cons Path.nil (Sum.inl PUnit.unit)
  refine ⟨⟨PUnit.{u+1}, q, Witness.{v}, inferInstance, fun _ => generator, PUnit.unit,
    PUnit.unit⟩, Path.nil, loop, fun h => generator_ne_one ?_⟩
  let wt := @signedGain PUnit.{u+1} q Witness.{v} _ fun _ => generator
  let e : @Quiver.Hom (Symmetrify PUnit.{u+1}) (@Quiver.symmetrifyQuiver _ q)
      PUnit.unit PUnit.unit :=
    Sum.inl PUnit.unit
  have h0 := Path.weight_nil wt PUnit.unit
  have h1 := Path.weight_cons wt Path.nil e
  have h2 : Path.weight wt Path.nil * wt e = 1 := h1.symm.trans (h.symm.trans h0)
  exact (one_mul _).symm.trans ((congrArg (· * wt e) h0).symm.trans h2)

def source_registration :
    Registration arena.{u,v,w}
      (type_of% (@potential_iff_forall_weight_eq_inv_mul.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@potential_iff_forall_weight_eq_inv_mul.{u,v,w}, rejected, rejected_law⟩
  sensitivity := sensitivity _ actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@potential_iff_forall_weight_eq_inv_mul.{u,v,w})
      (Realization sig.{u,v,w}) Type Unit where
  unitName :=
    ((`D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion).str
      "potential_iff_forall_weight_eq_inv_mul").str "__information_unit"
  realizationName :=
    (`Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.Telescope).str
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
    definition := none
    coordinates := #[0, 2, 4, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Telescope

namespace Criterion

set_option linter.checkUnivs false in
abbrev Params :=
  Σ V : Type u, Σ q : Quiver.{w} V, Σ G : Type v, Σ _g : Group G,
    Σ _gain : (∀ {a b : V}, @Quiver.Hom V q a b → G), V

set_option linter.checkUnivs false in
abbrev sig := signature Params.{u,v,w}
  (fun ⟨V, q, _, _, _, a⟩ => @Path (Symmetrify V) (@Quiver.symmetrifyQuiver V q) a a)
  (fun ⟨_, _, G, _, _, _⟩ => G)

def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, gain, _⟩ p => p.weight (signedGain gain))
    (fun e => nomatch e)

def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The source telescope is unchanged; only the holonomy of a closed zigzag varies. -/
abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law r := ∀ {V : Type u} [q : Quiver.{w} V] {G : Type v} [g : Group G]
      (gain : ∀ {a b : V}, (a ⟶ b) → G),
    (∃ f : V → G, ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ (a : V) (p : @Path (Symmetrify V) _ a a), r.readout () ⟨V, q, G, g, @gain, a⟩ p = 1

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let _ : Quiver.{w} PUnit.{u+1} := loopQuiver
  obtain ⟨f, hf⟩ :=
    (h (V := PUnit.{u+1}) (G := Witness.{v}) (fun _ => generator)).mpr (fun _ _ => rfl)
  exact generator_ne_one
    ((hf (a := PUnit.unit) (b := PUnit.unit) PUnit.unit).trans (inv_mul_cancel _))

theorem dependence : ObservationalDependence sig.{u,v,w} actual := by
  intro _
  let q : Quiver.{w} PUnit.{u+1} := loopQuiver
  let loop : @Path (Symmetrify PUnit.{u+1}) (@Quiver.symmetrifyQuiver _ q)
      PUnit.unit PUnit.unit :=
    Path.cons Path.nil (Sum.inl PUnit.unit)
  refine ⟨⟨PUnit.{u+1}, q, Witness.{v}, inferInstance, fun _ => generator, PUnit.unit⟩,
    Path.nil, loop, fun h => generator_ne_one ?_⟩
  let wt := @signedGain PUnit.{u+1} q Witness.{v} _ fun _ => generator
  let e : @Quiver.Hom (Symmetrify PUnit.{u+1}) (@Quiver.symmetrifyQuiver _ q)
      PUnit.unit PUnit.unit :=
    Sum.inl PUnit.unit
  have h0 := Path.weight_nil wt PUnit.unit
  have h1 := Path.weight_cons wt Path.nil e
  have h2 : Path.weight wt Path.nil * wt e = 1 := h1.symm.trans (h.symm.trans h0)
  exact (one_mul _).symm.trans ((congrArg (· * wt e) h0).symm.trans h2)

def source_registration :
    Registration arena.{u,v,w}
      (type_of% (@exists_potential_iff_closed_zigzag_holonomy_eq_one.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_potential_iff_closed_zigzag_holonomy_eq_one.{u,v,w}, rejected,
    rejected_law⟩
  sensitivity := sensitivity _ actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@exists_potential_iff_closed_zigzag_holonomy_eq_one.{u,v,w})
      (Realization sig.{u,v,w}) Type Unit where
  unitName :=
    ((`D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion).str
      "exists_potential_iff_closed_zigzag_holonomy_eq_one").str "__information_unit"
  realizationName :=
    (`Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.Criterion).str
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
    definition := none
    coordinates := #[0, 2, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Criterion

namespace BaseCriterion

open Criterion (sig actual rejected dependence)

set_option linter.checkUnivs false in
/-- The source telescope is unchanged; only the holonomy of a closed zigzag at a base point
varies. -/
abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law r := ∀ {V : Type u} [q : Quiver.{w} V] {G : Type v} [g : Group G]
      (gain : ∀ {a b : V}, (a ⟶ b) → G),
    (∃ f : V → G, ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ K : WeaklyConnectedComponent V, ∃ r₀ : V, WeaklyConnectedComponent.mk r₀ = K ∧
        ∀ p : @Path (Symmetrify V) _ r₀ r₀, r.readout () ⟨V, q, G, g, @gain, r₀⟩ p = 1

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let _ : Quiver.{w} PUnit.{u+1} := loopQuiver
  obtain ⟨f, hf⟩ :=
    (h (V := PUnit.{u+1}) (G := Witness.{v}) (fun _ => generator)).mpr
      (fun K => ⟨PUnit.unit, Quotient.inductionOn K (fun _ => rfl), fun _ => rfl⟩)
  exact generator_ne_one
    ((hf (a := PUnit.unit) (b := PUnit.unit) PUnit.unit).trans (inv_mul_cancel _))

def source_registration :
    Registration arena.{u,v,w}
      (type_of% (@exists_potential_iff_component_base_holonomy_eq_one.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_potential_iff_component_base_holonomy_eq_one.{u,v,w}, rejected,
    rejected_law⟩
  sensitivity := sensitivity _ actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@exists_potential_iff_component_base_holonomy_eq_one.{u,v,w})
      (Realization sig.{u,v,w}) Type Unit where
  unitName :=
    ((`D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion).str
      "exists_potential_iff_component_base_holonomy_eq_one").str "__information_unit"
  realizationName :=
    (`Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.BaseCriterion).str
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
    definition := none
    coordinates := #[0, 2, 4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BaseCriterion

namespace Classification

set_option linter.checkUnivs false in
abbrev Params :=
  Σ V : Type u, Σ _q : Quiver.{w} V, Σ G : Type v, Σ _g : Group G, Σ _f : V → G, V

set_option linter.checkUnivs false in
abbrev sig := signature Params.{u,v,w}
  (fun ⟨V, q, G, _, _, _⟩ => @WeaklyConnectedComponent V q → G)
  (fun ⟨_, _, G, _, _, _⟩ => G)

def actual : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, f, a⟩ c => c (WeaklyConnectedComponent.mk a) * f a)
    (fun e => nomatch e)

def rejected : Realization sig.{u,v,w} :=
  realize sig (fun _ ⟨_, _, _, _, _, _⟩ _ => 1) (fun e => nomatch e)

set_option linter.checkUnivs false in
/-- The source telescope is unchanged; only the component-factor observation varies. -/
abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law r := ∀ {V : Type u} [q : Quiver.{w} V] {G : Type v} [g : Group G]
      (gain : ∀ {a b : V}, (a ⟶ b) → G) (f : V → G)
      (_hf : ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b),
    {f' : V → G | ∀ {a b : V} (e : a ⟶ b), gain e = (f' a)⁻¹ * f' b} =
        Set.range (fun (c : WeaklyConnectedComponent V → G) (a : V) =>
          r.readout () ⟨V, q, G, g, f, a⟩ c) ∧
      Function.Injective (fun (c : WeaklyConnectedComponent V → G) (a : V) =>
        c (WeaklyConnectedComponent.mk a) * f a)

theorem rejected_law : ¬ arena.{u,v,w}.Law rejected := by
  intro h
  let _ : Quiver.{w} PUnit.{u+1} := emptyQuiver
  have hmem := (congrArg (fun S => (fun _ => generator : PUnit.{u+1} → Witness.{v}) ∈ S)
    (h (V := PUnit.{u+1}) (G := Witness.{v}) (fun e => PEmpty.elim e) (fun _ => 1)
      (fun e => PEmpty.elim e)).1).mp (by intro _ _ e; exact PEmpty.elim e)
  obtain ⟨c, hc⟩ := hmem
  exact generator_ne_one (congrFun hc PUnit.unit).symm

theorem dependence : ObservationalDependence sig.{u,v,w} actual := by
  intro _
  let q : Quiver.{w} PUnit.{u+1} := emptyQuiver
  refine ⟨⟨PUnit.{u+1}, q, Witness.{v}, inferInstance, fun _ => 1, PUnit.unit⟩,
    fun _ => 1, fun _ => generator, ?_⟩
  change (1 : Witness.{v}) * 1 ≠ generator * 1
  rw [mul_one, mul_one]
  exact generator_ne_one.symm

def source_registration :
    Registration arena.{u,v,w}
      (type_of% (@potentials_eq_range_component_mul_and_injective.{u,v,w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@potentials_eq_range_component_mul_and_injective.{u,v,w}, rejected, rejected_law⟩
  sensitivity := sensitivity _ actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@potentials_eq_range_component_mul_and_injective.{u,v,w})
      (Realization sig.{u,v,w}) Type Unit where
  unitName :=
    ((`D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion).str
      "potentials_eq_range_component_mul_and_injective").str "__information_unit"
  realizationName :=
    (`Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.Classification).str
      "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
    definition := none
    coordinates := #[0, 2, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg",
        "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Classification

end

end Reg.D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
