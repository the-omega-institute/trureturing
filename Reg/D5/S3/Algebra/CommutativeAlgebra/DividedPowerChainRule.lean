import D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the composite of two polynomials in the chain rules. The statement on the
coefficients
of a derivative is not registered here. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule

open _root_.D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (CommSemiringOps)
open Omega.CoeffList (Same coeff add mul poly comp hasse increment)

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

private abbrev sigComposite : Signature :=
  signature (Σ A : Type u, Σ relation : A → A → Prop, Σ _ : CommSemiringOps A relation, List A)
    (fun p => List p.1) (fun p => List p.1)

private def actualComposite : Realization sigComposite.{u} :=
  realize sigComposite (fun _ p q => comp p.2.2.1 p.2.2.2 q) (fun e => nomatch e)

/-- Every composite is replaced by its outer polynomial. -/
private def rejectedComposite : Realization sigComposite.{u} :=
  realize sigComposite (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private theorem dependenceComposite : ObservationalDependence sigComposite.{u} actualComposite := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit, bits, line⟩, [], [high], fun h =>
    nomatch (congrArg (fun q => coeff bits q 0) h : low.{u} = high)⟩

namespace ChainRule

private abbrev arena : Arena where
  signature := sigComposite.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
      (_ : R.Laws) (p q : Omega.List A) (k : Omega.Nat),
      Same R (hasse R k (observed.readout () ⟨A, relation, R, p⟩ q))
        ((poly R).sum
          (fun j => mul R (comp R (hasse R j p) q)
            (coeff (poly R)
              ((poly (poly R)).pow (increment (poly R) (fun i => hasse R i q) k) j) k))
          k.succ)

private theorem rejected_law : ¬ arena.{u}.Law rejectedComposite.{u} := fun h =>
  bit_ne (h bit_laws.{u} line [] 0 1).symm

def source : Registration arena.{u} (type_of% @chain_rule.{u}) where
  actual := actualComposite
  bridge := Iff.rfl
  variation := ⟨@chain_rule, rejectedComposite, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualComposite rejectedComposite rejected_law
  dependence := dependenceComposite

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_rule.{u}) (Realization sigComposite.{u}) Unit Unit where
  unitName := .str ``chain_rule "audit"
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
  readout := some (realize sigComposite (fun _ p q => comp p.2.2.1 p.2.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainRule

namespace ChainRuleLowOrders

private abbrev arena : Arena where
  signature := sigComposite.{u}
  Law observed := ∀ {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
      (_ : R.Laws) (p q : Omega.List A),
      Omega.And
        (Same R (hasse R 1 (observed.readout () ⟨A, relation, R, p⟩ q)) (mul R (comp R (hasse R 1
            p) q) (hasse R 1 q)))
        (Omega.And
          (Same R (hasse R 2 (comp R p q))
            (add R (mul R (comp R (hasse R 1 p) q) (hasse R 2 q))
              (mul R (comp R (hasse R 2 p) q) (mul R (hasse R 1 q) (hasse R 1 q)))))
          (Same R (hasse R 3 (comp R p q))
            (add R
              (add R (mul R (comp R (hasse R 1 p) q) (hasse R 3 q))
                ((poly R).nsmul 2
                  (mul R (comp R (hasse R 2 p) q) (mul R (hasse R 1 q) (hasse R 2 q)))))
              (mul R (comp R (hasse R 3 p) q)
                (mul R (hasse R 1 q) (mul R (hasse R 1 q) (hasse R 1 q)))))))

private theorem rejected_law : ¬ arena.{u}.Law rejectedComposite.{u} := fun h =>
  bit_ne ((h bit_laws.{u} line []).1 0).symm

def source : Registration arena.{u} (type_of% @chain_rule_low_orders.{u}) where
  actual := actualComposite
  bridge := Iff.rfl
  variation := ⟨@chain_rule_low_orders, rejectedComposite, rejected_law⟩
  sensitivity := sensitivity arena.{u}.Law actualComposite rejectedComposite rejected_law
  dependence := dependenceComposite

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_rule_low_orders.{u}) (Realization sigComposite.{u}) Unit Unit where
  unitName := .str ``chain_rule_low_orders "audit"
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
  readout := some (realize sigComposite (fun _ p q => comp p.2.2.1 p.2.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainRuleLowOrders

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.DividedPowerChainRule
