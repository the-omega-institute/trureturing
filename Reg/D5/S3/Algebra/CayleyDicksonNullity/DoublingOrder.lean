import D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Reg.Support.UniverseSingleReadout

/-! Registration for the isomorphism between the two doubling conventions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder

open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
open _root_.D5.S3.Algebra.CayleyDicksonNullity.DoublingAlgebra
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

/-- The rational field in an arbitrary universe. -/
private abbrev Q := ULift.{u} ℚ

private theorem one_ne {x : CD (std Q.{u}) 0} (hx : x = 1) : (0 : CD (std Q.{u}) 0) ≠ x := by
  rw [hx]
  exact (zero_ne_one : (0 : Q.{u}) ≠ 1)

namespace Equivalence

private abbrev sig : Signature :=
  signature (Σ F : Type u, Σ _ : Field F, Σ g : ℕ → F, Σ n : ℕ, CD g n)
    (fun p => letI := p.2.1; CD p.2.2.1 p.2.2.2.1) (fun p => letI := p.2.1; CD p.2.2.1 p.2.2.2.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ p y => letI := p.2.1; p.2.2.2.2 * y) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ p _ => letI := p.2.1; (0 : CD p.2.2.1 p.2.2.2.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {F : Type u} [field : Field F] (g : ℕ → F) (n : ℕ), ∃ Φ : CD g n ≃ₗ[F] CD g n,
    (∀ x y, Φ (r.readout () ⟨F, field, g, n, x⟩ y) = altMul g n (Φ x) (Φ y)) ∧
      (∀ x, Φ (star x) = star (Φ x)) ∧ Φ 1 = 1 ∧
      ∀ a < 2 ^ n, Φ (e g n a) = e g n a ∨ Φ (e g n a) = - e g n a

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨Φ, h1, -, h2, -⟩ := h (std Q.{u}) 0
  have h3 := h1 1 1
  change Φ (0 : CD (std Q.{u}) 0) = _ at h3
  rw [map_zero, h2] at h3
  have h4 : altMul (std Q.{u}) 0 1 1 = (1 : CD (std Q.{u}) 0) := one_mul (1 : Q.{u})
  exact one_ne h4 h3

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance, std Q.{u}, 0, 1⟩, 0, 1, ?_⟩
  change (1 : CD (std Q.{u}) 0) * 0 ≠ 1 * 1
  rw [one_mul, one_mul]
  exact fun h => one_ne rfl h

def source : Registration arena.{u} (type_of% @exists_doubling_equiv.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_doubling_equiv.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_doubling_equiv.{u}) (Realization sig.{u}) Unit Unit where
  unitName :=
    `D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder.exists_doubling_equiv.__information_unit
  realizationName :=
    `Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder.Equivalence.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p y => letI := p.2.1; p.2.2.2.2 * y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
    definition := none
    coordinates := #[0, 2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "body", "body", "fn",
          "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Equivalence

end Reg.D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
