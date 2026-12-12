import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.AnisotropicCHSHArcCount
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.QuantumBounds.AnisotropicCHSHArcCount

open _root_.D5.S3.QuantumBounds.AnisotropicCHSHArcCount
open _root_.D5.S3.QuantumBounds.AnisotropicCHSHRotation (amplitudeSq arc violationSet)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Real Set

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev Parameters := Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℝ)
    (fun _ => ℝ × ℝ × ℝ)

open Classical in
private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {a b : ℝ} (_ : 0 ≤ b) (_ : b ≤ a) (_ : a ≤ 1) (α t β : ℝ),
    let frequencies := r.readout () ⟨a, b, α, t⟩ β
    frequencies = arcCountFormula a b α β ∧
    ∀ γ : ℝ,
      let p := diagonalDirection a b γ
      let q := diagonalDirection a b (γ + α)
      let U := amplitudeSq p q β
      let V := amplitudeSq q p β
      let m := (a ^ 2 + b ^ 2) / 2 + a * b * |sin α * sin β|
      let d := (a ^ 2 - b ^ 2) / 2
      let x := 2 * γ + α
      (U, V) = (m + d * (cos α * cos x + sin α * cos β * sin x),
                m + d * (cos α * cos x - sin α * cos β * sin x)) ∧
      violationSet p q β = arc p q β ∪ arc q p β ∧
      Disjoint (arc p q β) (arc q p β) ∧
      ((arc p q β).Nonempty ↔ 1 < U) ∧
      ((arc q p β).Nonempty ↔ 1 < V) ∧
      arcCount a b α β γ =
        (if (arc p q β).Nonempty then 1 else 0) +
          (if (arc q p β).Nonempty then 1 else 0)

private def actual : Realization signature :=
  realize signature (fun _ p β => arcCountDistribution p.1 p.2.1 p.2.2.1 β p.2.2.2)
    (fun e => nomatch e)

private theorem rejected :
    ¬ arena.Law (realize signature (fun _ _ _ => (0, 0, 0)) (fun e => nomatch e)) := by
  intro h
  have h₀ := (h (a := 0) (b := 0) (by norm_num) (by norm_num) (by norm_num) 0 0 0).1
  change (0, 0, 0) = arcCountFormula 0 0 0 0 at h₀
  norm_num [arcCountFormula] at h₀

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1, π / 2, 0⟩, 0, π / 2, ?_⟩
  change arcCountDistribution 1 1 (π / 2) 0 0 ≠ arcCountDistribution 1 1 (π / 2) (π / 2) 0
  rw [(arc_count_law (a := 1) (b := 1) zero_le_one le_rfl le_rfl (π / 2) 0 0).1,
    (arc_count_law (a := 1) (b := 1) zero_le_one le_rfl le_rfl (π / 2) 0 (π / 2)).1]
  norm_num [arcCountFormula, sin_pi_div_two]

def evidence : Registration arena (type_of% @arc_count_law) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@arc_count_law, _, rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual _ rejected
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@arc_count_law) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHArcCount.unit
  realizationName := `Reg.D5.S3.QuantumBounds.AnisotropicCHSHArcCount.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p β => arcCountDistribution p.1 p.2.1 p.2.2.1 β p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.AnisotropicCHSHArcCount
    definition := none
    coordinates := #[0, 1, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.QuantumBounds.AnisotropicCHSHArcCount
