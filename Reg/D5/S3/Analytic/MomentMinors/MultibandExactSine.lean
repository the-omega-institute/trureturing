import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.MultibandExactSine
import Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the exact-weight finite-probe symbol bound. -/

namespace Reg.D5.S3.Analytic.MomentMinors.MultibandExactSine

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.MultibandExactSine
open _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity (gram)
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity (normalization)
open _root_.Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbePositivity
  (box box_memLp box_normalization box_support)
open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ → ℂ)
    (fun n => ℝ → ℕ → (ℤ → ℂ) → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ)

private def actual : Realization signature :=
  realize signature (fun _ n u => @gram n u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law reading := ∀ {n q : ℕ} (_hnq : q < n) {u : ℝ → ℂ}
    (_hu : MemLp u 2 volume) (_hU : 0 < normalization u)
    {L w b : ℝ} (_hL : 0 < L) (_hw : w < L)
    (_hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0)
    (a : ℤ → ℂ) (_ha : ∀ d, (q : ℤ) < |d| → a d = 0)
    (_hc : ∀ d, a (-d) = conj (a d)),
    (∀ t : Fin n → ℝ, (reading.readout () n u L q a t).PosSemidef) →
      ∀ (z : ℂ) (_hz : ‖z‖ = 1),
        -2 * (∑ j ∈ Finset.Icc 1 q, (1 - sineLagWeight n j) * ‖a j‖) ≤
          (a 0).re + 2 * ∑ j ∈ Finset.Icc 1 q, (a j * z ^ j).re

private def negativeCenter (j : ℤ) : ℂ := if j = 0 then -1 else 0

private theorem negativeCenter_support (d : ℤ) (hd : (0 : ℤ) < |d|) :
    negativeCenter d = 0 := by
  rw [abs_pos] at hd
  simp [negativeCenter, hd]

private theorem negativeCenter_symmetry (d : ℤ) :
    negativeCenter (-d) = conj (negativeCenter d) := by
  by_cases h : d = 0 <;> simp [negativeCenter, h]

private theorem no_positive_family (reading : Realization signature) (h : arena.Law reading) :
    ¬ ∀ t : Fin 1 → ℝ, (reading.readout () 1 box 2 0 negativeCenter t).PosSemidef := by
  intro hall
  have hbox : 0 < normalization box := by rw [box_normalization]; norm_num
  have hbad := @h 1 0 (by decide) box box_memLp hbox 2 1 0 (by norm_num) (by norm_num)
    box_support negativeCenter negativeCenter_support negativeCenter_symmetry hall 1 (by simp)
  norm_num [negativeCenter, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)] at hbad

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact no_positive_family rejected h (fun _ => Matrix.PosSemidef.zero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, fun _ => 0, box, ?_⟩
  intro h
  apply no_positive_family actual @symbol_lower_exact
  intro t
  have he := congrFun (congrFun (congrFun (congrFun h 2) 0) negativeCenter) t
  change gram (fun _ => 0) 2 0 negativeCenter t = gram box 2 0 negativeCenter t at he
  change (gram box 2 0 negativeCenter t).PosSemidef
  rw [← he]
  have hzero : gram (fun _ => 0) 2 0 negativeCenter t = 0 := by
    ext i j
    simp [gram, _root_.D5.S3.Analytic.MomentMinors.MultibandProbePositivity.kernel, normalization]
  rw [hzero]
  exact Matrix.PosSemidef.zero

def source : Registration arena (type_of% @symbol_lower_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@symbol_lower_exact, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@symbol_lower_exact) (Realization signature) Unit Unit where
  unitName := `MultibandExactSine.lower.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.MultibandExactSine.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n u => @gram n u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.MultibandExactSine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "domain", "body",
        "arg", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev weightSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℝ)

private def actualWeight : Realization weightSignature :=
  realize weightSignature (fun _ n => sineLagWeight n) (fun e => nomatch e)

private def rejectedWeight : Realization weightSignature :=
  realize weightSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev weightArena : Arena where
  signature := weightSignature
  Law reading := ∀ {n q : ℕ} (_hnq : q < n) (a : ℤ → ℂ),
    let exactError := 2 * ∑ j ∈ Finset.Icc 1 q, (1 - reading.readout () n j) * ‖a j‖
    let quadraticError :=
      2 * (1 - Real.cos (Real.pi / ((n : ℝ) + 1))) * ∑ j ∈ Finset.Icc 1 q, (j : ℝ)^2 * ‖a j‖
    0 ≤ exactError ∧ exactError ≤ quadraticError ∧
      (exactError < quadraticError ↔ ∃ j ∈ Finset.Icc 2 q, a j ≠ 0)

private theorem rejectedWeight_law : ¬ weightArena.Law rejectedWeight := by
  intro h
  have hbad := (@h 2 1 (by decide) (fun _ => 1)).1
  change (0 : ℝ) ≤ 2 * ∑ j ∈ Finset.Icc 1 1, (1 - 2) * ‖(1 : ℂ)‖ at hbad
  simp at hbad

private theorem weight_dependence : ObservationalDependence weightSignature actualWeight := by
  intro i
  refine ⟨1, 0, 1, ?_⟩
  intro h
  change sineLagWeight 1 0 = sineLagWeight 1 1 at h
  norm_num [sineLagWeight] at h
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi] at h
  norm_num at h

def weightSource : Registration weightArena (type_of% @exact_error_comparison) where
  actual := actualWeight
  bridge := Iff.rfl
  variation := ⟨@exact_error_comparison, rejectedWeight, rejectedWeight_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    weightArena.Law actualWeight rejectedWeight rejectedWeight_law
  dependence := weight_dependence

def weightRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_error_comparison) (Realization weightSignature) Unit Unit where
  unitName := `MultibandExactSine.weight.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.MultibandExactSine.weightSource
  realizationSource := none
  generated := false
  arena := .source ⟨weightArena⟩
  objectArena := .source ⟨weightArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source weightArena ⟨weightSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature (fun _ n => sineLagWeight n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.MultibandExactSine
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "arg", "arg", "body",
        "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.MultibandExactSine
