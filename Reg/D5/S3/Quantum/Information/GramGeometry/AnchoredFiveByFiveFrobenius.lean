import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.RealFiveByFiveAnchor.Factor
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

open Matrix
open scoped Classical Matrix.Norms.Frobenius Kronecker

namespace Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.Reg.Support
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity)
open _root_.Reg.Support.RealFiveByFiveAnchor (Gram Factor exists_maximal_factor)
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius

noncomputable section
universe u

private abbrev Parameters := Σ ρ : Type u, Fintype ρ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Parameters.{u} (fun _ => Gram) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => -1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Unit, inferInstance⟩, 1, 0, ?_⟩
  change ‖(1 : Gram)‖ ^ 2 ≠ ‖(0 : Gram)‖ ^ 2
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr one_ne_zero)

private theorem raw_value_ne_negative (R : Gram) (hR : R.IsHermitian) :
    (2 / 3 : ℝ) * (19 - leadingFive R hR) ^ 2 ≠ -1 := by
  have h : 0 ≤ (2 / 3 : ℝ) * (19 - leadingFive R hR) ^ 2 := by positivity
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) h)

private theorem normalized_value_ne_negative (R : Gram) (hR : R.IsHermitian) :
    2 * (19 - leadingFive R hR) ^ 2 / 1875 ≠ -1 := by
  have h : 0 ≤ 2 * (19 - leadingFive R hR) ^ 2 / 1875 := by positivity
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) h)

namespace RawMinimum

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ) (v : Joint → ℝ)
    (_hv : v ⬝ᵥ v = 1) (_heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (_hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ B, IsMaximizer B ∧ d = model.readout () ⟨ρ, ft⟩ (Gᵀ * G - (25 : ℝ) • B)}
      ((2 / 3 : ℝ) * (19 - leadingFive (Gᵀ * G) hR)^2)

private theorem rejects_negative : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨_, ρ, ft, G, v, _, _, _, _, _, hv, heigen, hflat⟩ := exists_maximal_factor.{u}
  obtain ⟨_, _, h⟩ := (@law ρ ft G v hv heigen hflat).1
  exact raw_value_ne_negative _ _ h

def source : Registration arena.{u} (type_of% @anchored_maximizer_distance.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_maximizer_distance.{u}, rejected, rejects_negative⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_negative
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_maximizer_distance.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.anchored_maximizer_distance.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.RawMinimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      stateOperand := some #["fn", "arg", "arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RawMinimum

namespace NormalizedMinimum

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ) (v : Joint → ℝ)
    (_hv : v ⬝ᵥ v = 1) (_heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (_hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ B, IsMaximizer B ∧ d = model.readout () ⟨ρ, ft⟩ ((25 : ℝ)⁻¹ • (Gᵀ * G) - B)}
      (2 * (19 - leadingFive (Gᵀ * G) hR)^2 / 1875)

private theorem rejects_negative : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨_, ρ, ft, G, v, _, _, _, _, _, hv, heigen, hflat⟩ := exists_maximal_factor.{u}
  obtain ⟨_, _, h⟩ := (@law ρ ft G v hv heigen hflat).1
  exact normalized_value_ne_negative _ _ h

def source : Registration arena.{u} (type_of% @anchored_normalized_maximizer_distance.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_normalized_maximizer_distance.{u}, rejected, rejects_negative⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_negative
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_normalized_maximizer_distance.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.anchored_normalized_maximizer_distance.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.NormalizedMinimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 0
      stateOperand := some #["fn", "arg", "arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedMinimum

namespace OrbitMinimum

abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ρ : Type u} [ft : Fintype ρ] (G : Factor ρ) (v : Joint → ℝ)
    (_hv : v ⬝ᵥ v = 1) (_heigen : (Gᵀ * G) *ᵥ v = (5 : ℝ) • v)
    (_hflat : ∀ x y : Coord, let z := G *ᵥ productVector x y
      z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (C : Gram) (_hC : IsMaximizer C),
    let hR : (Gᵀ * G).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self G
    IsLeast {d : ℝ | ∃ P Q : Rotation, Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      d = model.readout () ⟨ρ, ft⟩ ((25 : ℝ)⁻¹ • (Gᵀ * G) - (P ⊗ₖ Q)ᵀ * C * (P ⊗ₖ Q))}
      (2 * (19 - leadingFive (Gᵀ * G) hR)^2 / 1875)

private theorem rejects_negative : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨C, ρ, ft, G, v, hPSD, htrace, hflatC, hpurity, _, hv, heigen, hflat⟩ :=
    exists_maximal_factor.{u}
  have hC : IsMaximizer C := by
    refine ⟨hPSD, htrace, hflatC, ?_⟩
    intro D hD htr hfl
    rw [hpurity]
    exact sharp_normalized_flat_five_by_five_purity.2 ⟨D, hD, htr, hfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, h⟩ := (@law ρ ft G v hv heigen hflat C hC).1
  exact normalized_value_ne_negative _ _ h

def source : Registration arena.{u} (type_of% @anchored_normalized_productOrbit_distance.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_normalized_productOrbit_distance.{u}, rejected, rejects_negative⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects_negative
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_normalized_productOrbit_distance.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.anchored_normalized_productOrbit_distance.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius.OrbitMinimum.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      stateOperand := some #["fn", "arg", "arg"]
      functionOperand := false
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrbitMinimum

#print axioms RawMinimum.audit
#print axioms NormalizedMinimum.audit
#print axioms OrbitMinimum.audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius
