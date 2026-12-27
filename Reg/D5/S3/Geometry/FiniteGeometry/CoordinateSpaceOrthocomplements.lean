import D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FiniteRings.TwoElementRing
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the subspaces that contain a given one, in the statement on lines in images.
The rejected family is refuted by the usual orthocomplement of three-bit vectors. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements

open _root_.D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteIndex RingOps)
open Omega.FiniteCount (HasNumbering)
open Omega.FiniteGeometry Omega.FiniteGeometry.Subspace
open Reg.Support.FiniteRings.TwoElementRing

noncomputable section

universe u

/-- A ring and a dimension. -/
private abbrev Params :=
  Σ A : Type u, Σ relation : A → A → Prop, Σ _ : RingOps A relation, Nat

/-- The vector with three given bits. -/
private def vec (a b c : Bool) : Vec Bit.{u} 3 := fun i => match i with
  | .zero => ⟨a⟩
  | .succ .zero => ⟨b⟩
  | .succ (.succ .zero) => ⟨c⟩

private theorem eq_vec (v : Vec Bit.{u} 3) :
    v = vec (v .zero).down (v (.succ .zero)).down (v (.succ (.succ .zero))).down := by
  funext i
  match i with
  | .zero => rfl
  | .succ .zero => rfl
  | .succ (.succ .zero) => rfl

/-- All eight vectors of three bits pass the test. -/
private def all (test : Bool → Bool → Bool → Bool) : Bool :=
  test false false false && test false false true && test false true false &&
    test false true true && test true false false && test true false true && test true true false &&
    test true true true

private theorem all_iff (test : Bool → Bool → Bool → Bool) :
    all test = true ↔ ∀ a b c, test a b c = true := by
  constructor
  · intro h a b c
    simp only [all, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    cases a <;> cases b <;> cases c <;> assumption
  · intro h
    simp only [all, h, Bool.and_self]

/-- The vectors orthogonal to all vectors of a set. -/
private def orthogonal (f : Bool → Bool → Bool → Bool) (x y z : Bool) : Bool :=
  all fun a b c => !f a b c || !Bool.xor (Bool.xor (a && x) (b && y)) (c && z)

/-- The set contains zero and all sums of two of its vectors. -/
private def closed (f : Bool → Bool → Bool → Bool) : Bool :=
  f false false false && all fun a b c => all fun x y z =>
    !f a b c || !f x y z || f (Bool.xor a x) (Bool.xor b y) (Bool.xor c z)

/-- The set with eight given memberships. -/
private def table (p q r s t w x y : Bool) (a b c : Bool) : Bool :=
  bif a then (bif b then (bif c then y else x) else (bif c then w else t))
  else (bif b then (bif c then s else r) else (bif c then q else p))

private theorem table_checks : ∀ p q r s t w x y : Bool,
    (!closed (table p q r s t w x y) || (closed (orthogonal (table p q r s t w x y)) &&
      all fun a b c => orthogonal (orthogonal (table p q r s t w x y)) a b c ==
        table p q r s t w x y a b c)) = true := by
  decide

private theorem eq_table (f : Bool → Bool → Bool → Bool) :
    f = table (f false false false) (f false false true) (f false true false) (f false true true)
      (f true false false) (f true false true) (f true true false) (f true true true) := by
  funext a b c
  cases a <;> cases b <;> cases c <;> rfl

private theorem closed_checks {f : Bool → Bool → Bool → Bool} (h : closed f = true) :
    closed (orthogonal f) = true ∧ ∀ a b c, orthogonal (orthogonal f) a b c = f a b c := by
  have checks := table_checks (f false false false) (f false false true) (f false true false)
    (f false true true) (f true false false) (f true false true) (f true true false)
    (f true true true)
  rw [← eq_table f, h] at checks
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at checks
  exact ⟨checks.1, fun a b c => beq_iff_eq.1 ((all_iff _).1 checks.2 a b c)⟩

/-- The membership function of a subspace in terms of three bits. -/
private def memberBits (U : Subspace ring.{u} 3) (a b c : Bool) : Bool := U.member (vec a b c)

private theorem memberBits_closed (U : Subspace ring.{u} 3) : closed (memberBits U) = true := by
  obtain ⟨congr, zero, add, _⟩ := U.linear
  refine Bool.and_eq_true_iff.2 ⟨?_, (all_iff _).2 fun a b c => (all_iff _).2 fun x y z => ?_⟩
  · refine congr _ _ (fun i => ?_) zero
    match i with
    | .zero => rfl
    | .succ .zero => rfl
    | .succ (.succ .zero) => rfl
  · cases h : memberBits U a b c
    · rfl
    cases g : memberBits U x y z
    · rfl
    refine congr _ _ (fun i => ?_) (add _ _ h g)
    match i with
    | .zero => rfl
    | .succ .zero => rfl
    | .succ (.succ .zero) => rfl

/-- The subspace of three-bit vectors given by a closed set. -/
private def ofClosed (f : Bool → Bool → Bool → Bool) (h : closed f = true) :
    Subspace ring.{u} 3 where
  member v := f (v .zero).down (v (.succ .zero)).down (v (.succ (.succ .zero))).down
  linear := by
    obtain ⟨zero, sums⟩ := Bool.and_eq_true_iff.1 h
    refine ⟨fun v w e m => (funext e : v = w) ▸ m, zero, fun v w hv hw => ?_, fun a v hv => ?_⟩
    · have sum := (all_iff _).1 ((all_iff _).1 sums (v .zero).down (v (.succ .zero)).down
        (v (.succ (.succ .zero))).down) (w .zero).down (w (.succ .zero)).down
        (w (.succ (.succ .zero))).down
      rw [hv, hw] at sum
      exact sum
    · obtain ⟨a⟩ := a
      cases a
      · exact zero
      · exact hv

/-- The usual orthocomplement of three-bit vectors. -/
private def usual (U : Subspace ring.{u} 3) : Subspace ring.{u} 3 :=
  ofClosed (orthogonal (memberBits U)) (closed_checks (memberBits_closed U)).1

private theorem usual_usual (U : Subspace ring.{u} 3) : Same (usual (usual U)) U := fun v => by
  have twice := (closed_checks (memberBits_closed U)).2 (v .zero).down (v (.succ .zero)).down
    (v (.succ (.succ .zero))).down
  have member : (usual (usual U)).member v = U.member v :=
    twice.trans (congrArg U.member (eq_vec v).symm)
  exact iff_of_eq (congrArg (· = true) member)

private theorem usual_reversing : Reversing usual.{u} := fun U W h v m => by
  show orthogonal (memberBits U) _ _ _ = true
  refine (all_iff _).2 fun a b c => ?_
  have m : orthogonal (memberBits W) _ _ _ = true := m
  have test := (all_iff _).1 m a b c
  cases member : memberBits U a b c
  · rfl
  · rw [show memberBits W a b c = true from h _ member] at test
    exact test

/-- The zero subspace in dimension one. -/
private def nothing : Subspace ring.{u} 1 where
  member v := !(v .zero).down
  linear := by
    refine ⟨fun v w e m => (funext e : v = w) ▸ m, rfl, fun v w hv hw => ?_, fun a v hv => ?_⟩
    · show (!Bool.xor (v .zero).down (w .zero).down) = true
      change (!(v .zero).down) = true at hv
      change (!(w .zero).down) = true at hw
      rw [Bool.not_eq_true'] at hv hw
      rw [hv, hw]; rfl
    · show (!(a.down && (v .zero).down)) = true
      change (!(v .zero).down) = true at hv
      rw [Bool.not_eq_true'] at hv
      rw [hv, Bool.and_false]; rfl

namespace SelfOrthogonal

private abbrev sig : Signature :=
  signature Params.{u} (fun p => Subspace p.2.2.1 p.2.2.2)
    (fun p => Subspace p.2.2.1 p.2.2.2 → Prop)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ U => Le U) (fun e => nomatch e)

/-- No subspace lies in another one. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} {r : RingOps A relation} {d q : Nat}
      (_ : r.Laws) (_ : r.IsDivision) (_ : HasNumbering r.eqv q)
      (_ : Nat.le Nat.zero.succ.succ.succ d) (perp inverse : Subspace r d → Subspace r d)
      (_ : Reversing perp) (_ : Reversing inverse)
      (_ : ∀ U, Same (inverse (perp U)) U) (_ : ∀ U, Same (perp (inverse U)) U),
    ∃ U : Subspace r d, U.IsLine ∧ R.readout () ⟨A, relation, r, d⟩ U (perp U)

private theorem rejected_law : ¬ arena.{u}.Law rejected := fun h =>
  let ⟨_, _, impossible⟩ := h laws.{u} division numbering (Nat.le_refl 3) usual usual
    usual_reversing usual_reversing usual_usual usual_usual
  impossible

private theorem dependence : ObservationalDependence sig.{u} actual :=
  fun _ => ⟨⟨Bit, Eq, ring, 1⟩, nothing, top ring 1, fun h =>
    have all_in : Le (top ring.{u} 1) nothing := (congrFun h nothing).mp fun _ m => m
    have e : false = true := all_in (fun _ => ⟨true⟩) rfl
    Bool.noConfusion e⟩

def source : Registration arena.{u} (type_of% @self_orthogonal_line.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@self_orthogonal_line.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@self_orthogonal_line.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``self_orthogonal_line "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u} (fun _ _ U => Le U)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "body", "arg", "fn"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SelfOrthogonal

end

end Reg.D5.S3.Geometry.FiniteGeometry.CoordinateSpaceOrthocomplements
