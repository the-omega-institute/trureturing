import D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registrations for the index involution, the values of the sign, the sign comparison count and
the associator count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns

open _root_.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

open CayleyDicksonRank (sign)

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

private theorem two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  norm_num at h'

namespace Partner

private abbrev sig : Signature :=
  signature (Σ n : ℕ, Σ _ : Fin (2 ^ n), Fin (2 ^ n))
    (fun p => Fin (2 ^ p.1)) (fun p => Fin (2 ^ p.1))

private def actual : Realization sig :=
  realize sig (fun _ p k =>
    partner p.2.1 p.2.2 (partner p.2.1 p.2.2 k))
      (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ p _ => ⟨0, by positivity⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n : ℕ} {a b : Fin (2 ^ n)}, a ≠ b →
    (∀ k, r.readout () ⟨n, a, b⟩ k = k) ∧ ∀ k, partner a b k ≠ k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := (h (n := 1) (a := 0) (b := 1) (by decide)).1 1
  exact absurd (congrArg Fin.val h0) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 0, 1⟩, (0 : Fin (2 ^ 1)), (1 : Fin (2 ^ 1)), ?_⟩
  have h := (partner_involution (n := 1) (a := 0) (b := 1) (by decide)).1
  exact fun h' => absurd (((h 0).symm.trans h').trans (h 1)) (by decide)

def source : Registration arena (type_of% @partner_involution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@partner_involution, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partner_involution) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.partner_involution.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.Partner.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p k =>
    partner p.2.1 p.2.2 (partner p.2.1 p.2.2 k))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Partner

namespace SignValues

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ p b => sign p.1 p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ n a b : ℕ, r.readout () ⟨n, a⟩ b = 1 ∨ sign n a b = -1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0 0 0
  change (2 : ℤ) = 1 ∨ (1 : ℤ) = -1 at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change sign 1 1 0 ≠ sign 1 1 1
  decide

def source : Registration arena (type_of% @sign_cases) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sign_cases, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sign_cases) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.sign_cases.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.SignValues.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => sign p.1 p.2 b)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SignValues

namespace Agreement

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => ((Finset.range (2 ^ p.1)).filter (Agree p.1 p.2 b)).card)
    (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {n a b : ℕ}, a < 2 ^ n → b < 2 ^ n → a ≠ b → r.readout () ⟨n, a⟩ b = 2 * nu n a b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (n := 1) (a := 0) (b := 1) (by decide) (by decide) (by decide)
  change (1 : ℕ) = 2 * _ at h0
  omega

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  have h1 := card_sign_agreement (n := 4) (a := 1) (b := 10) (by decide) (by decide) (by decide)
  have h2 := card_sign_agreement (n := 4) (a := 1) (b := 0) (by decide) (by decide) (by decide)
  exact fun h => absurd ((h1.symm.trans h).trans h2) (by decide)

def source : Registration arena (type_of% @card_sign_agreement) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_sign_agreement, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_sign_agreement) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.card_sign_agreement.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.Agreement.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig
    (fun _ p b => ((Finset.range (2 ^ p.1)).filter (Agree p.1 p.2 b)).card)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Agreement

namespace Associators

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p j => nu (p.1 + 1) p.2 (2 ^ p.1 + j)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {F : Type u} [Field F] {m i j : ℕ}, (2 : F) ≠ 0 → i < 2 ^ m → j < 2 ^ m →
    r.readout () ⟨m, i⟩ j = {k | k < 2 ^ m ∧
      e (std F) m i * e (std F) m k * e (std F) m j ≠
        e (std F) m i * (e (std F) m k * e (std F) m j)}.ncard

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := h (F := Q.{u}) (m := 0) (i := 0) (j := 0) two_ne one_pos one_pos
  rw [← nu_eq_ncard_associator (F := Q.{u}) (m := 0) (i := 0) (j := 0) two_ne one_pos one_pos]
    at h0
  change 1 = nu 1 0 1 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨3, 1⟩, 2, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 8
  decide

def source : Registration arena.{u} (type_of% @nu_eq_ncard_associator.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nu_eq_ncard_associator.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nu_eq_ncard_associator.{u}) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.nu_eq_ncard_associator.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns.Associators.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p j => nu (p.1 + 1) p.2 (2 ^ p.1 + j)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Associators

end Reg.D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns
