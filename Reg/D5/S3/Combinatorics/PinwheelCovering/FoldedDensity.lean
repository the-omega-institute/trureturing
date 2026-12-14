import D5.S3.Combinatorics.PinwheelCovering.FoldedDensity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the original density and the affine ceiling by varying their input periods. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.FoldedDensity

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

namespace densityBound

abbrev signature : Signature.{u + 1, u, 0, 0, 0} where
  Params := (β : Type u) × (_ : Fintype β) × (_ : ℕ) × ℕ
  State p := p.1 → ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} := realize signature
  (fun _ p periods =>
    letI := p.2.1
    density (Sum.elim (fun _ : Fin p.2.2.2 => p.2.2.1) periods))
  (fun e => nomatch e)

def rejected : Realization signature.{u} := realize signature (fun _ _ _ => 3)
  (fun e => nomatch e)

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {β : Type u} [inst : Fintype β] {a x b : ℕ},
    0 < x → x < a → 0 < b → ∀ (p : β → ℕ), (∀ i, b ≤ p i) →
    let τ : ℚ := ((a - x : ℕ) : ℚ) / a
    R.readout () ⟨β, inst, a, x⟩ p ≤
      1 - τ + (τ + 1 / (b : ℚ)) * density (fun i => (p i * (a - x)) ⌈/⌉ a)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hbad := @h (ULift.{u} (Fin 1)) _ 2 1 2 (by decide) (by decide) (by decide)
    (fun _ => 2) (fun _ => le_rfl)
  have hden : density (fun _ : ULift.{u} (Fin 1) => 1) = 1 := by simp [density]
  change (3 : ℚ) ≤ 1 - 1 / 2 + (1 / 2 + 1 / 2) *
    density (fun _ : ULift.{u} (Fin 1) => 1) at hbad
  norm_num [hden] at hbad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨ULift.{u} (Fin 1), inferInstance, 2, 1⟩, fun _ => 2, fun _ => 4, ?_⟩
  change density (Sum.elim (fun _ : Fin 1 => 2) (fun _ : ULift.{u} (Fin 1) => 2)) ≠
    density (Sum.elim (fun _ : Fin 1 => 2) (fun _ : ULift.{u} (Fin 1) => 4))
  norm_num [density, Fintype.sum_sum_type]

def family : Registration arena.{u} (type_of% @density_le_folded.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨density_le_folded, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@density_le_folded.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.density_le_folded.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FoldedDensity.densityBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FoldedDensity
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end densityBound

namespace ceilingBound

open _root_.Reg.Support

private abbrev Params := (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ

abbrev signature := SingleDependentReadout.signature Params (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature := realize signature
  (fun _ ⟨r, s, t, a, c, f⟩ n =>
    (n * r * s * t + (a - 1) * s * t + a * (c - 1) * t) ⌈/⌉ (a * c * f))
  (fun e => nomatch e)

def rejected : Realization signature := realize signature (fun _ _ _ => 0)
  (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (r s t : ℕ) {a c f : ℕ}, 0 < a → 0 < c → 0 < f → ∀ (n : ℕ),
    let q₁ := (n * r) ⌈/⌉ a
    let q₂ := (q₁ * s) ⌈/⌉ c
    (q₂ * t) ⌈/⌉ f ≤ R.readout () ⟨r, s, t, a, c, f⟩ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) (h 1 1 1 (by decide : 0 < 1) (by decide : 0 < 1)
    (by decide : 0 < 1) 1)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1, 1, 1, 1, 1⟩, 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

def family : Registration arena (type_of% @ceilDiv_three_folds_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ceilDiv_three_folds_le, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ceilDiv_three_folds_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.ceilDiv_three_folds_le.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.PinwheelCovering.FoldedDensity.ceilingBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.FoldedDensity
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ceilingBound
end Reg.D5.S3.Combinatorics.PinwheelCovering.FoldedDensity
