import D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Reg.Support.FiniteRings.TwoElementRing
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observations of the family of idempotent maps that fix a point. The rejected families are empty.
They are refuted on one axis over the ring with two elements, whose identity map is idempotent. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies

open _root_.D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (AxisAffine AxisChoice RingOps)
open Omega.FiniteCount (HasCount HasNumbering)
open Reg.Support.FiniteRings.TwoElementRing

noncomputable section

universe u v

set_option linter.checkUnivs false in
/-- A type of axes and a ring. -/
private abbrev Params := Σ _ : Type v, Σ A : Type u, Σ relation : A → A → Prop, RingOps A relation

/-- One axis and the ring with two elements. -/
private abbrev small : Params.{u, v} := ⟨Point, Bit, Eq, ring⟩

/-- The identity map. -/
private def identity : AxisAffine Point.{v} Bit.{u} := ⟨fun _ => ⟨true⟩, fun _ => ⟨false⟩⟩

private theorem identity_idempotent : AxisAffine.Idempotent ring.{u} identity.{u, v} :=
  fun _ => ⟨rfl, rfl⟩

/-- The constant map with value zero. -/
private def zeroMap : AxisAffine Point.{v} Bit.{u} := ⟨fun _ => ⟨false⟩, fun _ => ⟨false⟩⟩

private theorem fixing_zero : AxisAffine.Fixing ring.{u} (fun _ => ⟨false⟩) zeroMap.{u, v} :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

private theorem not_fixing_one :
    ¬ AxisAffine.Fixing ring.{u} (fun _ => ⟨true⟩) zeroMap.{u, v} :=
  fun h => zero_ne_one.{u} (h.2 ⟨⟩)

namespace LocatedFamilies

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v} (fun p => p.1 → p.2.1)
    (fun p => AxisAffine p.1 p.2.1 → Prop)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p c => AxisAffine.Fixing p.2.2.2 c) (fun e => nomatch e)

/-- The family of every point is empty. -/
private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law R := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {r : RingOps A relation}
      (_ : r.Laws) (_ : Nonempty ι) (_ : AxisChoice ι A) {m : Nat}
      (_ : HasCount r.eqv r.IsIdempotent m),
    ((∀ c : ι → A, AxisAffine.MaximalCommuting r (R.readout () ⟨ι, A, relation, r⟩ c) ∧
          AxisAffine.Located r (AxisAffine.Fixing r c)) ∧
        (∀ c d : ι → A, (∀ P, AxisAffine.Fixing r c P ↔ AxisAffine.Fixing r d P) ↔
            AxisAffine.SamePoint r c d) ∧
        ∀ C : AxisAffine ι A → Prop, AxisAffine.MaximalCommuting r C → AxisAffine.Located r C →
          ∃ c : ι → A, ∀ P, C P ↔ AxisAffine.Fixing r c P) ↔
      r.CentralIdempotents

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  (((h laws ⟨⟨⟩⟩ point_choice idempotent_count).2 central).1 (fun _ => ⟨false⟩)).1.2
    (fun P => P = identity) ⟨fun _ e => e ▸ identity_idempotent, fun _ _ e e' => by
      rw [e, e']; exact fun _ => ⟨rfl, rfl⟩⟩ (fun _ none => none.elim) identity rfl

private theorem dependence : ObservationalDependence sig.{u, v} actual :=
  fun _ => ⟨small, fun _ => ⟨false⟩, fun _ => ⟨true⟩, fun h =>
    not_fixing_one.{u, v} ((congrFun h zeroMap).mp fixing_zero)⟩

def source : Registration arena.{u, v} (type_of% @located_maximal_families_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@located_maximal_families_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@located_maximal_families_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``located_maximal_families_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p c => AxisAffine.Fixing p.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LocatedFamilies

namespace BooleanFamilies

set_option linter.checkUnivs false in
private abbrev sig : Signature :=
  signature Params.{u, v} (fun p => p.1 → p.2.1)
    (fun p => AxisAffine p.1 p.2.1 → Prop)

private def actual : Realization sig.{u, v} :=
  realize sig (fun _ p c => AxisAffine.Fixing p.2.2.2 c) (fun e => nomatch e)

/-- The family of every point is empty. -/
private def rejected : Realization sig.{u, v} :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u, v}
  Law R := ∀ {ι : Type v} {A : Type u} {relation : A → A → Prop} {r : RingOps A relation}
      (_ : r.Laws) {n m : Nat} (_ : HasNumbering (@Eq ι) n) (_ : Nonempty ι)
      (_ : HasNumbering r.eqv m),
    ((∀ c : ι → A, ∃ C : AxisAffine ι A → Bool, AxisAffine.MaximalBooleanCommuting r C ∧
          ∀ P, C P = true ↔ R.readout () ⟨ι, A, relation, r⟩ c P) ∧
        (∀ c d : ι → A, (∀ P, AxisAffine.Fixing r c P ↔ AxisAffine.Fixing r d P) ↔
            AxisAffine.SamePoint r c d) ∧
        ∀ C : AxisAffine ι A → Bool, AxisAffine.MaximalBooleanCommuting r C →
          ∃ c : ι → A, ∀ P, C P = true ↔ AxisAffine.Fixing r c P) ↔
      r.CentralIdempotents

/-- The test for the identity map. -/
private def isIdentity (P : AxisAffine Point.{v} Bit.{u}) : Bool :=
  (P.mult ⟨⟩).down && !(P.shift ⟨⟩).down

private theorem eq_identity {P : AxisAffine Point.{v} Bit.{u}} (h : isIdentity P = true) :
    P = identity := by
  obtain ⟨m, s⟩ := P
  have hm : m = fun _ => ⟨(m ⟨⟩).down⟩ := rfl
  have hs : s = fun _ => ⟨(s ⟨⟩).down⟩ := rfl
  unfold isIdentity at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [hm, hs, h.1, h.2]
  rfl

private theorem isIdentity_commuting :
    AxisAffine.BooleanCommuting ring.{u} isIdentity.{u, v} := by
  refine ⟨⟨fun P e => ?_, fun P Q e e' => ?_⟩, fun P Q same => ?_⟩
  · rw [eq_identity e]; exact identity_idempotent
  · rw [eq_identity e, eq_identity e']; exact fun _ => ⟨rfl, rfl⟩
  · unfold isIdentity; rw [(same ⟨⟩).1, (same ⟨⟩).2]

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := fun h =>
  let ⟨_, maximal, empty⟩ := ((h laws point_numbering ⟨⟨⟩⟩ numbering).2 central).1
    (fun _ => ⟨false⟩)
  (empty identity).1 (maximal.2 isIdentity isIdentity_commuting
    (fun P e => ((empty P).1 e).elim) identity rfl)

private theorem dependence : ObservationalDependence sig.{u, v} actual :=
  fun _ => ⟨small, fun _ => ⟨false⟩, fun _ => ⟨true⟩, fun h =>
    not_fixing_one.{u, v} ((congrFun h zeroMap).mp fixing_zero)⟩

def source : Registration arena.{u, v} (type_of% @boolean_maximal_families_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@boolean_maximal_families_iff.{u, v}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.{u, v}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@boolean_maximal_families_iff.{u, v}) (Realization sig.{u, v}) Unit Unit where
  unitName := .str ``boolean_maximal_families_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u, v} (fun _ p c => AxisAffine.Fixing p.2.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "body", "arg", "body", "arg", "body", "arg", "fn"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BooleanFamilies

end

end Reg.D5.S3.Algebra.AxisAffineMaps.MaximalCommutingFamilies
