import D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registrations for the nullity of two-term multiplications. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank

open _root_.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
open _root_.D5.S3.Algebra.CayleyDicksonNullity.PairNullity
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

private theorem two_ne : (2 : Q.{u}) ≠ 0 := by
  intro h
  have h' := congrArg ULift.down h
  norm_num at h'

private theorem ne_zero (n : ℕ) : ∀ t < n, std Q.{u} t ≠ 0 := fun _ _ => by simp [std]

namespace General

private abbrev sig : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r := ∀ {F : Type u} [Field F] {g : ℕ → F} {n a b : ℕ} (_ : ∀ t < n, g t ≠ 0)
      (_ : (2 : F) ≠ 0)
    (_ : a < 2 ^ n) (_ : b < 2 ^ n) (_ : a ≠ b) {α β : F} (_ : α ≠ 0 ∨ β ≠ 0)
    {L : CD g n →ₗ[F] CD g n} (_ : IsMulBy (α • e g n a + β • e g n b) L),
    (α ^ 2 * nrm g n a = β ^ 2 * nrm g n b →
      Module.finrank F (LinearMap.ker L) = r.readout () ⟨n, a⟩ b) ∧
    (α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b) →
      Module.finrank F (LinearMap.ker L) + nu n a b = 2 ^ (n - 1)) ∧
    (α ^ 2 * nrm g n a ≠ β ^ 2 * nrm g n b → α ^ 2 * nrm g n a ≠ -(β ^ 2 * nrm g n b) →
      Module.finrank F (LinearMap.ker L) = 0)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (n := 1) (a := 0) (b := 1) (α := 1) (β := 1) (ne_zero.{u} 1) two_ne (by decide)
    (by decide) (by decide) (.inl one_ne_zero) (.inl rfl)).1 (by simp [nrm, std])
  have h1 := (finrank_ker_two_term (n := 1) (a := 0) (b := 1) (α := 1) (β := 1) (ne_zero.{u} 1)
    two_ne (by decide) (by decide) (by decide) (.inl one_ne_zero) (.inl rfl)).1
    (by simp [nrm, std])
  exact absurd (h1.symm.trans h0) (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨⟨4, 1⟩, 10, 0, ?_⟩
  change nu 4 1 10 ≠ nu 4 1 0
  decide

def source : Registration arena.{u} (type_of% @finrank_ker_two_term.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_ker_two_term.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_ker_two_term.{u}) (Realization sig) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank.finrank_ker_two_term.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank.General.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p b => nu p.1 p.2 b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
    definition := none
    coordinates := #[3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end General

namespace Standard

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ _ : ℕ, Σ _ : ℕ, ℕ)
    (fun p => p.1) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p s =>
    letI := p.2.1
    Module.finrank p.1 (LinearMap.ker (LinearMap.mulLeft p.1
      (e (std p.1) p.2.2.1 p.2.2.2.1 + s • e (std p.1) p.2.2.1 p.2.2.2.2)))) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] {n a b : ℕ} (_ : (2 : F) ≠ 0) (_ : a < 2 ^ n)
      (_ : b < 2 ^ n)
    (_ : a ≠ b) {s : F} (_ : s = 1 ∨ s = -1),
    r.readout () ⟨F, field, n, a, b⟩ s = nu n a b ∧
    Module.finrank F
      (LinearMap.ker (LinearMap.mulRight F (e (std F) n a + s • e (std F) n b))) = nu n a b

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have h0 := (h (F := Q.{u}) (n := 1) (a := 0) (b := 1) two_ne (by decide) (by decide) (by decide)
    (.inl rfl)).1
  change 1 = nu 1 0 1 at h0
  exact absurd h0 (by decide)

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, 4, 1, 10⟩, 1, 0, ?_⟩
  have h1 := (finrank_ker_standard (F := Q.{u}) (n := 4) (a := 1) (b := 10) two_ne (by decide)
    (by decide) (by decide) (.inl rfl)).1
  have h2 := (finrank_ker_two_term (n := 4) (a := 1) (b := 10) (α := 1) (β := 0) (ne_zero.{u} 4)
    two_ne (by decide) (by decide) (by decide) (.inl one_ne_zero) (.inl rfl)).2.2
    (by simp [nrm, std]) (by simp [nrm, std])
  rw [one_smul] at h2
  exact fun h => absurd ((h1.symm.trans h).trans h2) (by decide)

def source : Registration arena.{u} (type_of% @finrank_ker_standard.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finrank_ker_standard.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finrank_ker_standard.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank.finrank_ker_standard.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank.Standard.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p s =>
    letI := p.2.1
    Module.finrank p.1 (LinearMap.ker (LinearMap.mulLeft p.1
      (e (std p.1) p.2.2.1 p.2.2.2.1 + s • e (std p.1) p.2.2.1 p.2.2.2.2)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
          "body", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Standard

end Reg.D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
