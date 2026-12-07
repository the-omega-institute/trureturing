import D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Algebra.Pi

/-! The universal input-coordinate realization cannot provide law variation.
This is an obstruction for this realization, not a completed four-slot audit.
The source-owner issue is trureturing #40748. -/

set_option autoImplicit false
noncomputable section
universe u

namespace Reg.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
open _root_.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

structure Inputs where
  A : Type u
  [ring : Ring A]
  [algebra : Algebra ℂ A]
  [starRing : StarRing A]
  [starModule : StarModule ℂ A]

attribute [instance] Inputs.ring Inputs.algebra Inputs.starRing Inputs.starModule

abbrev signature : Signature where
  Params := Inputs.{u}
  State p := p.A
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.A
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

namespace Spectral

abbrev sourceScope : Prop := type_of% (@spectralProjection_spec.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x : p.A) (lam : ℂ),
    let X := r.readout () p x
    X ^ 3 = 1 → X ∈ unitary p.A → lam ^ 3 = 1 →
    IsStarProjection (spectralProjection X lam) ∧
    X * spectralProjection X lam = lam • spectralProjection X lam ∧
    spectralProjection X lam * X = lam • spectralProjection X lam ∧
    ∀ a : p.A, spectralProjection X lam * a = a ↔ X * a = lam • a

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x lam
    exact @h p.A p.ring p.algebra p.starRing p.starModule x lam
  · intro h A ring algebra starRing starModule X lam
    exact h (@Inputs.mk A ring algebra starRing starModule) X lam

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x lam
  exact spectralProjection_spec (r.readout () p x) lam

/-- No hypothetical whole-input intervention can falsify this universal law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Spectral

namespace Contact

abbrev sourceScope : Prop := type_of% (@contact.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A) (ζ lam ν : ℂ),
    let X := r.readout () p x
    let Y := r.readout () p y
    X ^ 3 = 1 → Y ^ 3 = 1 → X ∈ unitary p.A → Y ∈ unitary p.A →
    IsPrimitiveRoot ζ 3 → X * Y = ζ • (Y * X) → lam ^ 3 = 1 → ν ^ 3 = 1 →
    let E := spectralProjection X lam
    let F := spectralProjection Y ν
    let P := polarContact X Y lam ν
    IsStarProjection E ∧ IsStarProjection F ∧
    (∀ a : p.A, E * a = a ↔ X * a = lam • a) ∧
    (∀ a : p.A, F * a = a ↔ Y * a = ν • a) ∧
    E * F * E = (1 / 3 : ℂ) • E ∧ F * E * F = (1 / 3 : ℂ) • F ∧
    star P * P = E ∧ P * star P = F

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y ζ lam ν
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y ζ lam ν
  · intro h A ring algebra starRing starModule X Y ζ lam ν
    exact h (@Inputs.mk A ring algebra starRing starModule) X Y ζ lam ν

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y ζ lam ν
  exact contact (r.readout () p x) (r.readout () p y) ζ lam ν

/-- The normalized-contact theorem also survives every whole-input intervention. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Contact
namespace Resolution

abbrev sourceScope : Prop := type_of% (@spectral_resolution.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x : p.A),
    type_of% (@spectral_resolution p.A p.ring p.algebra p.starRing p.starModule (r.readout () p x))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x
    exact @h p.A p.ring p.algebra p.starRing p.starModule x
  · intro h A ring algebra starRing starModule X
    exact h (@Inputs.mk A ring algebra starRing starModule) X

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x
  exact spectral_resolution (r.readout () p x)

/-- Whole-input intervention cannot falsify this universally quantified law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Resolution

namespace Frame

abbrev sourceScope : Prop := type_of% (@contact_frame.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A),
    type_of% (@contact_frame p.A p.ring p.algebra p.starRing p.starModule (r.readout () p x) (r.readout () p y))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y
  · intro h A ring algebra starRing starModule X Y
    exact h (@Inputs.mk A ring algebra starRing starModule) X Y

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y
  exact contact_frame (r.readout () p x) (r.readout () p y)

/-- Whole-input intervention cannot falsify this universally quantified law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Frame

namespace MatrixUnits

abbrev sourceScope : Prop := type_of% (@matrix_unit_spec.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A),
    type_of% (@matrix_unit_spec p.A p.ring p.algebra p.starRing p.starModule (r.readout () p x) (r.readout () p y))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y
  · intro h A ring algebra starRing starModule X Y
    exact h (@Inputs.mk A ring algebra starRing starModule) X Y

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y
  exact matrix_unit_spec (r.readout () p x) (r.readout () p y)

/-- Whole-input intervention cannot falsify this universally quantified law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end MatrixUnits

namespace Coordinates

abbrev sourceScope : Prop := type_of% (@operator_coordinates.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A),
    type_of% (@operator_coordinates p.A p.ring p.algebra p.starRing p.starModule (r.readout () p x) (r.readout () p y))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y
  · intro h A ring algebra starRing starModule X Y
    exact h (@Inputs.mk A ring algebra starRing starModule) X Y

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y
  exact operator_coordinates (r.readout () p x) (r.readout () p y)

/-- Whole-input intervention cannot falsify this universally quantified law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Coordinates

namespace Decomposition

abbrev sourceScope : Prop := type_of% (@weyl_decomposition.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A),
    type_of% (@weyl_decomposition p.A p.ring p.algebra p.starRing p.starModule (r.readout () p x) (r.readout () p y))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y
  · intro h A ring algebra starRing starModule X Y
    exact h (@Inputs.mk A ring algebra starRing starModule) X Y

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y
  exact weyl_decomposition (r.readout () p x) (r.readout () p y)

/-- Whole-input intervention cannot falsify this universally quantified law. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end Decomposition

namespace JointInvariantDefect

abbrev sourceScope : Prop := type_of% (@joint_invariant_defect_spec.{u})

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ (p : Inputs.{u}) (x y : p.A),
    type_of% (@joint_invariant_defect_spec p.A p.ring p.algebra p.starRing p.starModule
      (r.readout () p x) (r.readout () p y))

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  constructor
  · intro h p x y
    exact @h p.A p.ring p.algebra p.starRing p.starModule x y
  · intro h A ring algebra starRing starModule U V
    exact h (@Inputs.mk A ring algebra starRing starModule) U V

theorem every_readout (r : Realization signature.{u}) : arena.Law r := by
  intro p x y
  exact joint_invariant_defect_spec (r.readout () p x) (r.readout () p y)

/-- The whole-input template cannot supply a law-falsifying intervention. This
obstructs this realization, without claiming a completed four-slot registration. -/
theorem input_registration_obstruction :
    ¬ Nonempty (Registration arena.{u} sourceScope.{u}) := by
  rintro ⟨r⟩
  obtain ⟨bad, hbad⟩ := r.variation.2
  exact hbad (every_readout bad)

end JointInvariantDefect

namespace JointFixedObservation
open LeanInformationAudit

/-- Canonical source packing: A, its two required background dictionaries, U, V.
The star dictionaries remain universally quantified in the complete Law. -/
abbrev Parameters :=
  Σ A : Type u, Σ _ : Ring A, Σ _ : Algebra ℂ A, Σ _U : A, A

abbrev signature : Signature.{u+1,u,0,u,0} where
  Params := Parameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature
    (fun _ p a =>
      letI := p.2.1
      letI := p.2.2.1
      (spectralProjection p.2.2.2.1 1 * spectralProjection p.2.2.2.2 1) * a)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2.1; 0) (fun e => nomatch e)

abbrev sourceScope : Prop := type_of% (@joint_invariant_defect_spec.{u})

/-- All original binders, hypotheses, lets and conclusion clauses remain. Only
the left-hand `P * a` in the first fixed-vector equivalence is intervenable. -/
abbrev arena : Arena.{u+1,u,0,u,0} where
  signature := signature.{u}
  Law r := ∀ {A : Type u} [ring : Ring A] [algebra : Algebra ℂ A]
    [starRing : StarRing A] [starModule : StarModule ℂ A] (U V : A)
    (hU : U ^ 3 = 1) (hV : V ^ 3 = 1)
    (uU : U ∈ unitary A) (uV : V ∈ unitary A) (hUV : Commute U V),
    let E := spectralProjection U 1
    let F := spectralProjection V 1
    let P := E * F
    let Q := (1 - E) * F + E * (1 - F)
    let R := (1 - E) * (1 - F)
    let D := star (1 - U) * (1 - U) + star (1 - V) * (1 - V)
    Commute E F ∧
    IsStarProjection P ∧ IsStarProjection Q ∧ IsStarProjection R ∧
    P * Q = 0 ∧ P * R = 0 ∧ Q * R = 0 ∧ P + Q + R = 1 ∧
    star (1 - U) * (1 - U) = (3 : ℂ) • (1 - E) ∧
    star (1 - V) * (1 - V) = (3 : ℂ) • (1 - F) ∧
    D = (3 : ℂ) • Q + (6 : ℂ) • R ∧
    D ^ 2 = (9 : ℂ) • Q + (36 : ℂ) • R ∧
    P = 1 - (1 / 2 : ℂ) • D + (1 / 18 : ℂ) • D ^ 2 ∧
    D - (3 : ℂ) • (1 - P) = (3 : ℂ) • R ∧
    (6 : ℂ) • (1 - P) - D = (3 : ℂ) • Q ∧
    D - (3 : ℂ) • (1 - P) =
      star ((Real.sqrt 3 : ℂ) • R) * ((Real.sqrt 3 : ℂ) • R) ∧
    (6 : ℂ) • (1 - P) - D =
      star ((Real.sqrt 3 : ℂ) • Q) * ((Real.sqrt 3 : ℂ) • Q) ∧
    D * P = 0 ∧ D * Q = (3 : ℂ) • Q ∧ D * R = (6 : ℂ) • R ∧
    (∀ a : A, r.readout () ⟨A, ring, algebra, U, V⟩ a = a ↔
      U * a = a ∧ V * a = a) ∧
    (∀ a : A, D * a = 0 ↔ P * a = a) ∧
    (∀ a : A, P * a = a → D * a = 0) ∧
    (∀ a : A, Q * a = a → D * a = (3 : ℂ) • a) ∧
    (∀ a : A, R * a = a → D * a = (6 : ℂ) • a)

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := Iff.rfl

theorem actual_law : arena.{u}.Law actual.{u} :=
  @joint_invariant_defect_spec.{u}

/-- Projection of clause 21 from the complete intervened law. -/
private theorem fixed_clause (r : Realization signature.{u}) (h : arena.{u}.Law r)
    {A : Type u} [ring : Ring A] [algebra : Algebra ℂ A]
    [starRing : StarRing A] [starModule : StarModule ℂ A] (U V : A)
    (hU : U ^ 3 = 1) (hV : V ^ 3 = 1)
    (uU : U ∈ unitary A) (uV : V ∈ unitary A) (hUV : Commute U V)
    (a : A) : r.readout () ⟨A, ring, algebra, U, V⟩ a = a ↔ U * a = a ∧ V * a = a := by
  have hs := @h A ring algebra starRing starModule U V hU hV uU uV hUV
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hfixed, _, _, _, _⟩
  exact hfixed a

-- The index lift puts this nontrivial complex star algebra in exactly Type u.
-- All four dictionaries are existing pointwise instances; no star is invented.
private abbrev Witness : Type u := ULift.{u} Unit → ℂ

private def witness : Parameters.{u} :=
  ⟨Witness.{u}, inferInstance, inferInstance, 1, 1⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hf := fixed_clause rejected h (A := Witness.{u}) 1 1 (by simp) (by simp)
    (unitary (Witness.{u})).one_mem (unitary (Witness.{u})).one_mem (Commute.refl _) 1
  have hz : (0 : Witness.{u}) = 1 := hf.mpr ⟨one_mul _, one_mul _⟩
  exact zero_ne_one (congrFun hz (ULift.up ()))

theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro role
  refine ⟨witness.{u}, (0 : Witness.{u}), (1 : Witness.{u}), ?_⟩
  have hz : actual.readout role witness (0 : Witness.{u}) = (0 : Witness.{u}) := by
    simp only [actual, realize, witness, mul_zero]
  have ho : actual.readout role witness (1 : Witness.{u}) = (1 : Witness.{u}) := by
    have hf := fixed_clause actual actual_law (A := Witness.{u}) 1 1 (by simp) (by simp)
      (unitary (Witness.{u})).one_mem (unitary (Witness.{u})).one_mem (Commute.refl _) 1
    exact hf.mpr ⟨one_mul _, one_mul _⟩
  intro he
  have h01 : (0 : Witness.{u}) = 1 := hz.symm.trans (he.trans ho)
  exact zero_ne_one (congrFun h01 (ULift.up ()))

/-- Mathematical family obligations; compiled source binding is a separate obligation. -/
def family : Registration arena.{u} sourceScope.{u} where
  actual := actual.{u}
  bridge := source_bridge
  variation := ⟨actual_law, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration_1 :
    Contract.Registration.{u+1,0,1,0,0,0,u+1,u,0,u,0,0}
      (@joint_invariant_defect_spec.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact.joint_invariant_defect_spec.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact.JointFixedObservation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
    definition := none
    coordinates := #[0, 5, 6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "arg", "arg", "arg", "arg",
        "arg", "arg", "fn", "arg", "body", "fn",
        "arg", "fn", "arg"]
      stateBinder := 18
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration_1

end JointFixedObservation

end Reg.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
