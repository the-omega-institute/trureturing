import D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
import Reg.Support.DependentFamily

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

end Reg.D5.S3.Quantum.Algebra.Weyl.CubicWeylProjectionContact
