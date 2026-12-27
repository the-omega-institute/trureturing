import D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the divided-power derivative in the substitution formulas and of the product of
second-order jets. The statement on the semiring of jets is not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution

open _root_.D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (CommSemiringOps CommRingOps RingJet2)
open Omega.CoeffList (aeval eval coeff hasse)
open Omega.SemiringJet (jets const eta truncate)

noncomputable section

universe u

private abbrev Bit : Type u := ULift.{u} Bool

private abbrev low : Bit.{u} := ⟨false⟩

private abbrev high : Bit.{u} := ⟨true⟩

/-- The field with two elements. -/
private def bits : CommSemiringOps Bit.{u} (@Omega.Eq Bit.{u}) :=
  ⟨fun b => ⟨b⟩, fun a b => ⟨a.down ^^ b.down⟩, fun a b => ⟨a.down && b.down⟩⟩

private theorem bit_eq {a b : Bit.{u}} (h : a.down = b.down) : a = b := congrArg ULift.up h

private theorem bit_laws : bits.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩,
    ⟨fun _ _ _ _ h g => congrArg₂ bits.add h g, fun _ _ _ _ h g => congrArg₂ bits.mul h g⟩,
    ⟨fun a b => bit_eq (Bool.xor_comm a.down b.down),
      fun a b c => bit_eq (Bool.xor_assoc a.down b.down c.down),
      fun a => bit_eq (Bool.xor_false a.down)⟩,
    ⟨fun a b => bit_eq (Bool.and_comm a.down b.down),
      fun a b c => bit_eq (Bool.and_assoc a.down b.down c.down),
      fun a => bit_eq (Bool.and_true a.down)⟩,
    fun a => bit_eq (Bool.and_false a.down),
    fun a b c => bit_eq (Bool.and_xor_distrib_left a.down b.down c.down)⟩

private theorem bit_ne : ¬ low.{u} = high := fun h => Bool.noConfusion (congrArg ULift.down h)

/-- The polynomial `X`. -/
private abbrev line : List Bit.{u} := [low, high]

private abbrev sigDerivative : Signature :=
  signature (Σ A : Type u, Σ relation : A → A → Prop, Σ _ : CommSemiringOps A relation, Nat)
    (fun p => List p.1) (fun p => List p.1)

private def actualDerivative : Realization sigDerivative.{u} :=
  realize sigDerivative (fun _ p q => hasse p.2.2.1 p.2.2.2 q) (fun e => nomatch e)

/-- Every derivative is replaced by the polynomial itself. -/
private def rejectedDerivative : Realization sigDerivative.{u} :=
  realize sigDerivative (fun _ _ q => q) (fun e => nomatch e)

private theorem dependenceDerivative : ObservationalDependence sigDerivative.{u} actualDerivative
    := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit, bits, 1⟩, [], line, fun h =>
    nomatch (h : ([] : List Bit.{u}) = [high])⟩

private abbrev sigSecond : Signature :=
  signature (Σ A : Type u, Σ relation : A → A → Prop, CommSemiringOps A relation)
    (fun p => List p.1) (fun p => List p.1)

private def actualSecond : Realization sigSecond.{u} :=
  realize sigSecond (fun _ p q => hasse p.2.2 2 q) (fun e => nomatch e)

/-- Every second derivative is replaced by the polynomial itself. -/
private def rejectedSecond : Realization sigSecond.{u} :=
  realize sigSecond (fun _ _ q => q) (fun e => nomatch e)

private theorem dependenceSecond : ObservationalDependence sigSecond.{u} actualSecond := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit, bits⟩, [], [low, low, high], fun h =>
    nomatch (h : ([] : List Bit.{u}) = [high])⟩

private abbrev sigProduct : Signature :=
  signature (Σ A : Type, Σ relation : A → A → Prop, Σ _ : CommRingOps A relation, Omega.Nat → A)
    (fun p => Omega.Nat → p.1) (fun p => RingJet2 p.1)

private def actualProduct : Realization sigProduct :=
  realize sigProduct (fun _ p b => RingJet2.mul p.2.2.1 (truncate p.2.2.2) (truncate b)) (fun e =>
      nomatch e)

/-- Every product is replaced by the sum. -/
private def rejectedProduct : Realization sigProduct :=
  realize sigProduct
    (fun _ p b => RingJet2.add p.2.2.1 (truncate p.2.2.2) (truncate b))
    (fun e => nomatch e)

private theorem dependenceProduct : ObservationalDependence sigProduct actualProduct := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int, Omega.intRing, fun _ => 1⟩, fun _ => 0, fun _ => 1, fun h =>
    absurd (show (0 : Int) = 1 from congrArg RingJet2.j0 h) (by decide)⟩

namespace IncrementSubstitution

private abbrev arena : Arena where
  signature := sigDerivative.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
      (_ : R.Laws) (n : Omega.Nat) (p : Omega.List A),
      Omega.And
        ((jets R n).eqv (aeval (jets R n) (const R) p (eta R)) (coeff R p))
        (∀ x : A,
          (jets R n).eqv (aeval (jets R n) (const R) p ((jets R n).add (const R x) (eta R)))
            (fun k => eval R (observed.readout () ⟨A, relation, R, k⟩ p) x))

private theorem rejected_law : ¬ arena.{u}.Law rejectedDerivative.{u} := fun h =>
  bit_ne ((h bit_laws 1 line.{u}).2 low 1 (Nat.le_refl 1)).symm

def source : Registration arena.{u} (type_of% @increment_substitution.{u}) where
  actual := actualDerivative
  bridge := Iff.rfl
  variation := ⟨@increment_substitution, rejectedDerivative, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualDerivative rejectedDerivative rejected_law
  dependence := dependenceDerivative

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@increment_substitution.{u}) (Realization sigDerivative.{u}) Unit Unit where
  unitName := .str ``increment_substitution "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigDerivative (fun _ p q => hasse p.2.2.1 p.2.2.2 q) (fun e => nomatch
      e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
    definition := none
    coordinates := #[0, 1, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IncrementSubstitution

namespace JetSubstitutionIff

private abbrev arena : Arena where
  signature := sigDerivative.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
      (_ : R.Laws) (n : Omega.Nat) (d : Omega.Nat → A),
      Omega.Iff
        (∀ (p : Omega.List A) (r : A),
          (jets R n).eqv (aeval (jets R n) (const R) p ((jets R n).add (const R r) d))
            (fun k => R.sum (fun j => R.mul (eval R (observed.readout () ⟨A, relation, R, j⟩ p) r)
                ((jets R n).pow d j k))
              k.succ))
        (R.eqv (d 0) R.zero)

private theorem rejected_law : ¬ arena.{u}.Law rejectedDerivative.{u} := fun h =>
  bit_ne (((h bit_laws.{u} 1 (eta bits)).mpr rfl line low) 1 (Nat.le_refl 1)).symm

def source : Registration arena.{u} (type_of% @jet_substitution_iff.{u}) where
  actual := actualDerivative
  bridge := Iff.rfl
  variation := ⟨@jet_substitution_iff, rejectedDerivative, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualDerivative rejectedDerivative rejected_law
  dependence := dependenceDerivative

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@jet_substitution_iff.{u}) (Realization sigDerivative.{u}) Unit Unit where
  unitName := .str ``jet_substitution_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigDerivative (fun _ p q => hasse p.2.2.1 p.2.2.2 q) (fun e => nomatch
      e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
    definition := none
    coordinates := #[0, 1, 2, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body",
        "arg", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end JetSubstitutionIff

namespace OrderTwoSubstitution

private abbrev arena : Arena where
  signature := sigSecond.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
      (_ : R.Laws) (p : Omega.List A) (r : A) {d : Omega.Nat → A} (_ : R.eqv (d 0) R.zero),
      Omega.And
        (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 0) (eval R p r))
        (Omega.And
          (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 1)
            (R.mul (eval R (hasse R 1 p) r) (d 1)))
          (R.eqv (aeval (jets R 2) (const R) p ((jets R 2).add (const R r) d) 2)
            (R.add (R.mul (eval R (hasse R 1 p) r) (d 2))
              (R.mul (eval R (observed.readout () ⟨A, relation, R⟩ p) r) (R.mul (d 1) (d 1))))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedSecond.{u} := fun h =>
  bit_ne (h bit_laws.{u} [low, low, high] low (d := eta bits) rfl).2.2.symm

def source : Registration arena.{u} (type_of% @order_two_substitution.{u}) where
  actual := actualSecond
  bridge := Iff.rfl
  variation := ⟨@order_two_substitution, rejectedSecond, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualSecond rejectedSecond rejected_law
  dependence := dependenceSecond

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_two_substitution.{u}) (Realization sigSecond.{u}) Unit Unit where
  unitName := .str ``order_two_substitution "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigSecond (fun _ p q => hasse p.2.2 2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderTwoSubstitution

namespace OrderTwoJets

private abbrev arena : Arena where
  signature := sigProduct
  Law observed := ∀ {B : Type} {relationB : B → B → Prop} {r : CommRingOps B relationB}
      (_ : r.Laws),
      Omega.And
        (∀ a b : Omega.Nat → B, Omega.Iff ((jets r.toCommSemiringOps 2).eqv a b)
          (RingJet2.Equivalent r (truncate a) (truncate b)))
        (Omega.And
          (∀ a : RingJet2 B, Omega.Exists fun b : Omega.Nat → B => Omega.Eq (truncate b) a)
          (Omega.And
            (∀ c : B, Omega.Eq (truncate (const r.toCommSemiringOps c)) (RingJet2.const r c))
            (Omega.And
              (Omega.Eq (truncate (eta r.toCommSemiringOps)) (RingJet2.eta r))
              (Omega.And
                (∀ a b : Omega.Nat → B,
                  Omega.Eq (truncate ((jets r.toCommSemiringOps 2).add a b))
                    (RingJet2.add r (truncate a) (truncate b)))
                (∀ a b : Omega.Nat → B,
                  RingJet2.Equivalent r (truncate ((jets r.toCommSemiringOps 2).mul a b))
                    (observed.readout () ⟨B, relationB, r, a⟩ b))))))

private theorem rejected_law : ¬ arena.Law rejectedProduct := fun h =>
  absurd (show (0 : Int) = 1 from
    ((h Omega.intRingLaws).2.2.2.2.2 (fun _ => 0) (fun _ => 1)).1) (by decide)

def source : Registration arena (type_of% @order_two_jets_are_second_order_jets) where
  actual := actualProduct
  bridge := Iff.rfl
  variation := ⟨@order_two_jets_are_second_order_jets, rejectedProduct, rejected_law⟩
  sensitivity := sensitivity arena.Law actualProduct rejectedProduct rejected_law
  dependence := dependenceProduct

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_two_jets_are_second_order_jets) (Realization sigProduct) Unit Unit where
  unitName := .str ``order_two_jets_are_second_order_jets "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sigProduct (fun _ p b => RingJet2.mul p.2.2.1 (truncate p.2.2.2)
      (truncate b)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "body",
        "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderTwoJets

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.SemiringJetSubstitution
