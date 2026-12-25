import D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observe the actual translation coefficients and the amplitude of the two-map superposition. -/

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section
universe u_1

namespace CoefficientCollision

private abbrev Params := Σ K : Type u_1, Field K

private abbrev coefficientSignature : Signature :=
  signature Params.{u_1} (fun _ => Cell × Cell) (fun p => p.1)

private def actual : Realization coefficientSignature.{u_1} :=
  realize _ (fun _ p pair => letI : Field p.1 := p.2
    if pair.1 = (1,1,1) then 1 else 0) (fun e => nomatch e)

private def erased : Realization coefficientSignature.{u_1} :=
  realize _ (fun _ p pair => letI : Field p.1 := p.2
    if pair.1 = (0,0,0) then 1 else 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := coefficientSignature.{u_1}
  Law O := ∀ (K : Type u_1) [F : Field K] [CharZero K],
    let constants : Cell × Cell → K := fun p => if p.1 = (0,0,0) then 1 else 0
    let translations := O.readout () ⟨K, F⟩
    constants ≠ translations ∧
      affineCoefficients K constants = Matrix.of (fun _ _ => 1) ∧
      affineCoefficients K translations = Matrix.of (fun _ _ => 1)

private theorem probeCharZero : CharZero (ULift.{u_1} ℚ) :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg ULift.down h : (_ : ℚ) = _)⟩

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro h
  let K := ULift.{u_1} ℚ
  let : CharZero K := probeCharZero
  exact (h K).1 rfl

private theorem actual_dependence : ObservationalDependence coefficientSignature.{u_1} actual := by
  intro _
  let K := ULift.{u_1} ℚ
  refine ⟨⟨K, inferInstance⟩, ((1,1,1), (0,0,0)), ((0,0,0), (0,0,0)), ?_⟩
  exact (one_ne_zero : (1 : K) ≠ 0)

def family : Registration arena.{u_1}
    (type_of% @constants_translations_coefficient_collision.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@constants_translations_coefficient_collision.{u_1}, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@constants_translations_coefficient_collision.{u_1})
    (Realization coefficientSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.constants_translations_coefficient_collision.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses.CoefficientCollision.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientCollision

namespace Superposition

private abbrev Params := Σ _ : Affine, Σ _ : Affine, Σ _ : Cell, Σ _ : ℂ, ℂ

private abbrev amplitudeSignature : Signature :=
  signature Params (fun _ => Cell) (fun _ => ℂ)

private def actual : Realization amplitudeSignature :=
  realize _ (fun _ p y =>
    let f := p.1
    let g := p.2.1
    let x := p.2.2.1
    let α := p.2.2.2.1
    let β := p.2.2.2.2
    α * (forwardAffine f.scale f.shift y x : ℂ) +
      β * (forwardAffine g.scale g.shift y x : ℂ)) (fun e => nomatch e)

private def erased : Realization amplitudeSignature :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := amplitudeSignature
  Law O := ∀ (f g : Affine) (x : Cell) (α β : ℂ), α ≠ 0 → β ≠ 0 →
    (eval f x).1 ≠ (eval g x).1 →
    (eval f x).2.1 ≠ (eval g x).2.1 →
    (eval f x).2.2 = (eval g x).2.2 →
    let amp := O.readout () ⟨f, g, x, α, β⟩
    ¬ ∃ u v : Fin 4 → ℂ, ∀ a b, amp (a, b, (eval f x).2.2) = u a * v b

private abbrev leftMap := constant (0, 0, 0)
private abbrev rightMap := constant (1, 1, 0)
private abbrev input : Cell := (0, 0, 0)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact h leftMap rightMap input 1 1 one_ne_zero one_ne_zero (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨0, 0, fun _ _ => by change (0 : ℂ) = 0 * 0; simp⟩

private theorem actual_dependence : ObservationalDependence amplitudeSignature actual := by
  intro _
  refine ⟨⟨leftMap, rightMap, input, 1, 1⟩, (0, 0, 0), (0, 1, 0), ?_⟩
  have h00 : forwardAffine leftMap.scale leftMap.shift (0, 0, 0) input = 1 := by decide +kernel
  have h10 : forwardAffine rightMap.scale rightMap.shift (0, 0, 0) input = 0 := by decide +kernel
  have h01 : forwardAffine leftMap.scale leftMap.shift (0, 1, 0) input = 0 := by decide +kernel
  have h11 : forwardAffine rightMap.scale rightMap.shift (0, 1, 0) input = 0 := by decide +kernel
  change (1 : ℂ) * ↑(forwardAffine leftMap.scale leftMap.shift (0, 0, 0) input) +
      1 * ↑(forwardAffine rightMap.scale rightMap.shift (0, 0, 0) input) ≠
    (1 : ℂ) * ↑(forwardAffine leftMap.scale leftMap.shift (0, 1, 0) input) +
      1 * ↑(forwardAffine rightMap.scale rightMap.shift (0, 1, 0) input)
  simp [h00, h10, h01, h11]

def family : Registration arena (type_of% affine_superposition_slice_nonfactorization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨affine_superposition_slice_nonfactorization, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    affine_superposition_slice_nonfactorization (Realization amplitudeSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.affine_superposition_slice_nonfactorization.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses.Superposition.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize amplitudeSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Superposition

end
end Reg.D5.S3.Quantum.Algebra.AffineWalsh.AffineCoefficientWitnesses
