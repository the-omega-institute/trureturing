import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.KleinGap
import D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the two angles that determine the gap on the Klein-bottle grid. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.LatticeGauge.KleinGrid.KleinGap

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open _root_.D5.S3.LatticeGauge.KleinGrid.GaugeForm
open _root_.D5.S3.LatticeGauge.KleinGrid.WeightClasses
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinZeroModes
open _root_.D5.S3.LatticeGauge.KleinGrid.KleinGap
open private exists_klein_weight from D5.S3.LatticeGauge.KleinGrid.WeightClasses
open scoped Real

namespace KleinGapLaw

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : ℕ, ℕ) (fun p => KleinFluxWeight p.1 p.2) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ ⟨n, _⟩ s => gapA n (rowHol n s.hor 0)) (fun e => nomatch e)

/-- The least absolute cosine of an angle is replaced by two. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (_ : Even (n * m)) {α : ℝ}
    (_ : colHol m s.ver = Complex.exp (α * Complex.I)),
    IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
      (if (n = 1 ∨ n = 2 ∧ rowHol n s.hor 0 = 1) ∧ Even m
        then 2 * √(1 + Real.sin (phaseDist (m / 2) (α / 2) / (m / 2 : ℕ)) ^ 2)
        else 2 * √(R.readout () ⟨n, m⟩ s ^ 2 + Real.sin (phaseDist m α / m) ^ 2))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have hα : colHol 1 (refWeight 4 1 (by decide)).ver = Complex.exp ((0 : ℝ) * Complex.I) := by
    simp [colHol, refWeight, refVer]
  have h := (law (refWeight 4 1 (by decide)) (by decide) hα).unique
    (klein_gap (refWeight 4 1 (by decide)) (by decide) hα)
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at h
  have h1 := (Real.sqrt_inj (by positivity) (by positivity)).mp
    (mul_left_cancel₀ (two_ne_zero' ℝ) h)
  have h2 : gapA 4 (rowHol 4 (refWeight 4 1 (by decide)).hor 0) ^ 2 ≤ 1 := by
    unfold gapA
    split_ifs
    · exact Real.sin_sq_le_one _
    · norm_num
    · exact Real.sin_sq_le_one _
  simp only [rejected, realize] at h1
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨s, h1, -⟩ := exists_klein_weight (n := 4) (m := 1) (S := signs) inferInstance
    (h := 1) (κ := 1) (Or.inl rfl) (by norm_num) (Or.inl rfl)
  obtain ⟨t, h2, -⟩ := exists_klein_weight (n := 4) (m := 1) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  refine ⟨⟨4, 1⟩, s, t, ?_⟩
  change gapA 4 (rowHol 4 s.hor 0) ≠ gapA 4 (rowHol 4 t.hor 0)
  rw [h1, h2]
  have h3 : gapA 4 1 = 0 := by
    unfold gapA
    rw [ite_eq_right (by decide), ite_eq_left (by norm_num)]
  have h4 : gapA 4 (-1) = Real.sin (π / 4) := by
    unfold gapA
    rw [ite_eq_right (by decide), ite_eq_right (by norm_num)]
    norm_num
  rw [h3, h4, Real.sin_pi_div_four]
  positivity

noncomputable def source : Registration arena (type_of% @klein_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_gap, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_gap)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_gap "__information_unit"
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
  readout := some
    (realize signature (fun _ ⟨n, _⟩ s => gapA n (rowHol n s.hor 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinGap
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinGapLaw

namespace KleinRealGap

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Unit) (fun _ => ℕ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ n => Real.sin (π / n)) (fun e => nomatch e)

/-- The factor `sin (π/n)` in the gap is replaced by zero. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n m : ℕ} [NeZero n] [NeZero m] (s : KleinFluxWeight n m) (_ : IsRealSign s.hor s.ver)
    (_ : Even n) (_ : Even m) (_ : LinearMap.ker s.D = ⊥),
    (4 ≤ n → IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖} (2 * R.readout () () n) ∧
      Module.finrank ℂ (s.D.eigenspace ((2 * Real.sin (π / n) : ℝ) : ℂ)) = 2 ∧
      Module.finrank ℂ (s.D.eigenspace ((-(2 * Real.sin (π / n)) : ℝ) : ℂ)) = 2) ∧
    (n = 2 → IsLeast {r : ℝ | ∃ ν : ℂ, s.D.HasEigenvalue ν ∧ r = ‖ν‖}
      (if colHol m s.ver = (-1) ^ (m / 2) then 2 else 2 * √(1 + Real.sin (π / m) ^ 2)))

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  obtain ⟨s, h1, -, h2⟩ := exists_klein_weight (n := 4) (m := 2) (S := signs) inferInstance
    (h := -1) (κ := 1) (Or.inr rfl) (by norm_num) (Or.inl rfl)
  have hs : LinearMap.ker s.D = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [(klein_nullity s (by decide)).1, h1]
    norm_num
  obtain ⟨ν, h3, h4⟩ := ((law s h2 (by decide) (by decide) hs).1 le_rfl).1.1
  have h5 : ν = 0 := by
    apply norm_eq_zero.mp
    rw [← h4]
    exact mul_zero 2
  rw [h5] at h3
  obtain ⟨x, hx⟩ := h3.exists_hasEigenvector
  have h6 : x ∈ LinearMap.ker s.D := by rw [LinearMap.mem_ker, hx.apply_eq_smul, zero_smul]
  rw [hs] at h6
  exact hx.2 ((Submodule.mem_bot ℂ).mp h6)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), (1 : ℕ), (2 : ℕ), ?_⟩
  norm_num [actual, realize]

noncomputable def source : Registration arena (type_of% @klein_real_gap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@klein_real_gap, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@klein_real_gap)
    (Realization signature) Unit Unit where
  unitName := .str ``klein_real_gap "__information_unit"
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
  readout := some
    (realize signature (fun _ _ n => Real.sin (π / n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LatticeGauge.KleinGrid.KleinGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KleinRealGap

end Reg.D5.S3.LatticeGauge.KleinGrid.KleinGap
