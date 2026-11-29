import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation

/-! # The full quantitative Seymour endpoint-goodness family -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.Graph.SeymourSharpness
open Omega.Combinatorics.Graph.SeymourSharpness

universe u

structure Inputs where
  V : Type u
  R : V → V → Prop
  c : ℕ

def signature : DependentFamily.Signature where
  Params := Inputs.{u}
  State := fun P => P.V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def goodReadout (P : Inputs.{u}) (x : P.V) : Bool := by
  classical
  exact decide (Good P.R x)

noncomputable def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ P x => goodReadout P x) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature.{u}
  Law := fun r => ∀ P : Inputs.{u}, ∀ [Finite P.V],
    (∀ S : Set P.V, S.Nonempty →
      ∃ x : S, Good (fun a b : S => P.R a.1 b.1) x) →
    (∀ x : P.V, ¬ Good P.R x → secondDegree P.R x + P.c ≤ outDegree P.R x) →
    ∀ v : P.V, ∃ w : P.V, ∃ k : ℕ,
      P.c * k ≤ outDegree P.R v ∧ Walk P.R k v w ∧ r.readout () P w = true

abbrev sourceScope := type_of% (@gap_location.{u})

theorem source_bridge : sourceScope.{u} ↔ arena.{u}.Law actual.{u} := by
  classical
  constructor
  · intro h P hfinite hereditary deficit v
    obtain ⟨w, k, hk, hw, hg⟩ := @h P.V hfinite P.R P.c hereditary deficit v
    exact ⟨w, k, hk, hw, by
      change decide (Good P.R w) = true
      exact decide_eq_true hg⟩
  · intro h V hfinite R c hereditary deficit v
    obtain ⟨w, k, hk, hw, hg⟩ := h ⟨V, R, c⟩ hereditary deficit v
    exact ⟨w, k, hk, hw, by
      change decide (Good R w) = true at hg
      exact of_decide_eq_true hg⟩

theorem actual_positive : arena.{u}.Law actual.{u} := source_bridge.mp (@gap_location.{u})

def rejected : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ _ _ => false) (fun a => nomatch a)

def edgeless : Inputs.{u} := ⟨ULift.{u} Unit, fun _ _ => False, 0⟩

private theorem edgeless_good {W : Type*} (x : W) : Good (fun _ _ : W => False) x := by
  haveI : IsEmpty {y : W // False} := ⟨fun y => y.2.elim⟩
  change Nat.card {y : W // False} ≤ _
  rw [Nat.card_of_isEmpty]
  exact Nat.zero_le _

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hh : ∀ S : Set edgeless.{u}.V, S.Nonempty →
      ∃ x : S, Good (fun a b : S => edgeless.R a.1 b.1) x := by
    intro S hS
    obtain ⟨x, hx⟩ := hS
    exact ⟨⟨x, hx⟩, edgeless_good _⟩
  have hd : ∀ x : edgeless.{u}.V, ¬ Good edgeless.R x →
      secondDegree edgeless.R x + edgeless.c ≤ outDegree edgeless.R x := by
    intro x hx
    exact (hx (edgeless_good x)).elim
  letI : Finite edgeless.{u}.V := inferInstanceAs (Finite (ULift.{u} Unit))
  obtain ⟨w, k, hk, hw, hg⟩ := h edgeless hh hd (ULift.up ())
  cases hg

def edge : Inputs.{u} :=
  ⟨ULift.{u} Bool, fun x y => x.down = false ∧ y.down = true, 1⟩

private theorem edge_good : Good edge.{u}.R (ULift.up true) := by
  haveI : IsEmpty {y : edge.{u}.V // edge.R (ULift.up true) y} :=
    ⟨fun y => Bool.noConfusion y.2.1⟩
  change Nat.card {y : edge.{u}.V // edge.R (ULift.up true) y} ≤ _
  rw [Nat.card_of_isEmpty]
  exact Nat.zero_le _

private theorem edge_bad : ¬ Good edge.{u}.R (ULift.up false) := by
  letI : Finite edge.{u}.V := inferInstanceAs (Finite (ULift.{u} Bool))
  haveI : IsEmpty {z : edge.{u}.V // ExactSecond edge.R (ULift.up false) z} := by
    constructor
    rintro ⟨z, _, _, y, hxy, hyz⟩
    exact Bool.noConfusion (hxy.2.symm.trans hyz.1)
  have hz : secondDegree edge.{u}.R (ULift.up false) = 0 := Nat.card_of_isEmpty
  have hp : 1 ≤ outDegree edge.{u}.R (ULift.up false) := by
    have hh := Nat.card_le_card_of_injective
      (fun _ : Unit => (⟨ULift.up true, rfl, rfl⟩ :
        {y : edge.{u}.V // edge.R (ULift.up false) y}))
      (by intro a b _; exact Subsingleton.elim a b)
    simpa only [Nat.card_unique, outDegree] using hh
  unfold Good
  rw [hz]
  omega

noncomputable def familyRegistration : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨actual_positive, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro a
      exact nomatch a
  dependence := by
    classical
    intro i
    cases i
    refine ⟨edge, ULift.up true, ULift.up false, ?_⟩
    have hg : actual.readout () edge (ULift.up true) = true := by
      change decide (Good edge.R (ULift.up true)) = true
      exact decide_eq_true edge_good.{u}
    have hb : actual.readout () edge (ULift.up false) = false := by
      change decide (Good edge.R (ULift.up false)) = false
      exact decide_eq_false edge_bad.{u}
    rw [hg, hb]
    exact Bool.noConfusion

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@gap_location.{u}) (DependentFamily.Realization signature.{u})
      (type_of% (@Good.{u})) Unit where
  unitName := `D5.S3.Combinatorics.Graph.SeymourSharpness.gap_location.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature.{u}
    (fun _ P x => goodReadout P x) (fun a => nomatch a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some (@Good.{u})
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.SeymourSharpness.GapLocation
