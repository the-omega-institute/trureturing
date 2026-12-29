import D5.S3.Algebra.Heap.ReflectionAndFolding
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the ternary operation, or of the group, in the laws for reflection sequences and
folds. Each rejected realization replaces one occurrence by an operation that breaks the law. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Algebra.Heap.ReflectionAndFolding

open _root_.D5.S3.Algebra.Heap.ReflectionAndFolding
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u

private abbrev Bit : Type u := ULift.{u} Bool

/-- The two-element group, with product `x · y⁻¹ · z` equal to the sum of the three entries. -/
private def bitGroup : Omega.GroupOps Bit.{u} (@Omega.Eq Bit.{u}) :=
  ⟨fun _ => ⟨false⟩, fun a b => ⟨a.down.xor b.down⟩, id⟩

private theorem bit_laws : bitGroup.{u}.Laws := by
  refine ⟨⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h g => h.trans g⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b c d ⟨⟩ ⟨⟩; rfl
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl
  · rintro ⟨a⟩; cases a <;> rfl

private theorem bit_ne : ¬ (⟨false⟩ : Bit.{u}) = ⟨true⟩ := fun h =>
  Bool.noConfusion (congrArg ULift.down h)

private abbrev Params := Σ A : Type u, A → A → Prop

private abbrev sig : Signature :=
  signature Params.{u} (fun p => Omega.Heap p.1 p.2) (fun p => Omega.Heap p.1 p.2)

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

/-- The ternary operation is replaced by its third argument. -/
private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => ⟨fun _ _ z => z⟩) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit⟩, ⟨fun _ _ z => z⟩, ⟨fun x _ _ => x⟩, fun h =>
    bit_ne (congrArg (fun H => H.tri ⟨true⟩ ⟨true⟩ ⟨false⟩) h)⟩

namespace ReflectionIffPowers

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (a b : A) (x : Omega.Nat → A),
      Omega.Iff (Omega.And (H.eqv (x Omega.Nat.zero) a)
          (Omega.And (H.eqv (x Omega.Nat.zero.succ) b)
            (∀ n, H.eqv (x n.succ.succ)
              ((R.readout () ⟨A, relation⟩ H).tri (x n.succ) (x n) (x n.succ)))))
        (∀ n, H.eqv (x n) ((H.groupAt a).pow b n))

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne (((h bitGroup.heap bit_laws.heap_laws ⟨false⟩ ⟨true⟩
    (fun n => (bitGroup.heap.groupAt ⟨false⟩).pow ⟨true⟩ n)).2 (fun _ => rfl)).2.2 0)

def source : Registration arena.{u} (type_of% @reflection_iff_powers.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflection_iff_powers, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflection_iff_powers.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``reflection_iff_powers "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.ReflectionAndFolding
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "arg", "body", "arg", "fn", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReflectionIffPowers

namespace ChainFoldEqEnds

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (x : Omega.Nat → A) (c : A) (n : Omega.Nat),
      H.eqv (H.chainFold x c n)
        ((R.readout () ⟨A, relation⟩ H).tri (x n) (x Omega.Nat.zero) c)

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne (h bitGroup.heap bit_laws.heap_laws
    (fun n => (bitGroup.heap.groupAt ⟨false⟩).pow ⟨true⟩ n) ⟨false⟩ 1).symm

def source : Registration arena.{u} (type_of% @chain_fold_eq_ends.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chain_fold_eq_ends, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_fold_eq_ends.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``chain_fold_eq_ends "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.ReflectionAndFolding
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainFoldEqEnds

namespace ChainFoldEqLast

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation) (_ : H.Laws)
      (x : Omega.Nat → A) (n : Omega.Nat),
      H.eqv ((R.readout () ⟨A, relation⟩ H).chainFold x (x Omega.Nat.zero) n) (x n)

private theorem rejected_law : ¬ arena.Law rejected.{u} := fun h =>
  bit_ne (h bitGroup.heap bit_laws.heap_laws
    (fun n => (bitGroup.heap.groupAt ⟨false⟩).pow ⟨true⟩ n) 1)

def source : Registration arena.{u} (type_of% @chain_fold_eq_last.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@chain_fold_eq_last, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_fold_eq_last.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``chain_fold_eq_last "audit"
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
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.ReflectionAndFolding
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainFoldEqLast

namespace ChainStepsTelescope

private abbrev groupSig : Signature :=
  signature Params.{u} (fun p => Omega.GroupOps p.1 p.2) (fun p => Omega.GroupOps p.1 p.2)

private def groupActual : Realization groupSig.{u} :=
  realize groupSig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by the unit. -/
private def groupRejected : Realization groupSig.{u} :=
  realize groupSig (fun _ _ G => ⟨G.oneAt, fun _ _ => G.one, G.inv⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := groupSig.{u}
  Law R := ∀ {A : Type u} {relation : A → A → Prop} (G : Omega.GroupOps A relation) (_ : G.Laws)
      (x : Omega.Nat → A) (n : Omega.Nat),
      G.eqv ((R.readout () ⟨A, relation⟩ G).increments x n)
        (G.mul (x n) (G.inv (x Omega.Nat.zero)))

private theorem rejected_law : ¬ arena.Law groupRejected.{u} := fun h =>
  bit_ne (h bitGroup bit_laws (fun n => bitGroup.pow ⟨true⟩ n) 1)

private theorem group_dependence : ObservationalDependence groupSig.{u} groupActual := by
  intro _
  exact ⟨⟨Bit, @Omega.Eq Bit⟩, bitGroup, ⟨fun _ => ⟨true⟩, fun a _ => a, id⟩, fun h =>
    bit_ne (congrArg Omega.GroupOps.one h)⟩

def source : Registration arena.{u} (type_of% @chain_steps_telescope.{u}) where
  actual := groupActual
  bridge := Iff.rfl
  variation := ⟨@chain_steps_telescope, groupRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law groupActual groupRejected rejected_law
  dependence := group_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@chain_steps_telescope.{u}) (Realization groupSig.{u}) Unit Unit where
  unitName := .str ``chain_steps_telescope "audit"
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
  readout := some (realize groupSig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.Heap.ReflectionAndFolding
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChainStepsTelescope

end

end Reg.D5.S3.Algebra.Heap.ReflectionAndFolding
