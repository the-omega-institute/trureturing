import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron

/-! Source-bound observations for the separable Bell octahedron. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Filter Set MeasureTheory

open scoped Topology ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev scalarSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)
private abbrev volumeSignature := signature Unit (fun _ => Set Triple) (fun _ => ℝ≥0∞)

private def actualCDF : Realization scalarSignature :=
  realize scalarSignature (fun _ _ b => octahedronCDF b) (fun e => nomatch e)

private def actualAdjacent : Realization scalarSignature :=
  realize scalarSignature (fun _ _ b => adjacentVolume b) (fun e => nomatch e)

private def constantScalar (c : ℝ) : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => c) (fun e => nomatch e)

private def actualVolume : Realization volumeSignature :=
  realize volumeSignature (fun _ _ s => volume s) (fun e => nomatch e)

private def zeroVolume : Realization volumeSignature :=
  realize volumeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem cdf_dependence : ObservationalDependence scalarSignature actualCDF := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  change octahedronCDF 0 ≠ octahedronCDF 1
  rw [(octahedronCDF_outside 0).1 le_rfl, (octahedronCDF_outside 1).2 le_rfl]
  norm_num

private theorem adjacent_zero : adjacentVolume 0 = 0 := by
  have h : 0 ≤ cutoff 1 := by unfold cutoff; positivity
  rw [adjacentVolume_exact le_rfl zero_le_one, ite_eq_left h]

private theorem adjacent_one_pos : 0 < adjacentVolume 1 := by
  have hn : 0 ≤ cutoff 1 := by unfold cutoff; positivity
  have hsq := cutoff_sq 1
  have hβ : cutoff 1 < 3/4 := by
    by_contra! h
    have h' := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/4) hn).2 h
    norm_num at hsq h'
    linarith
  have hb : cutoff 1 < 1 := hβ.trans (by norm_num)
  rw [adjacentVolume_exact zero_le_one le_rfl, ite_eq_right hb.not_ge]
  apply mul_pos (by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hcut (u : ℝ) (hu : cutoff 1 ≤ u) : 0 ≤ Real.sqrt 2 * u - 1 := by
    have h := (div_le_iff₀ hs).1 hu
    linarith [mul_comm u (Real.sqrt 2)]
  apply intervalIntegral.integral_pos hb (by fun_prop)
    (fun u hu => mul_nonneg (hcut u hu.1.le) (Real.sqrt_nonneg _))
  refine ⟨3/4, ⟨hβ.le,by norm_num⟩, mul_pos ?_ (Real.sqrt_pos.2 (by norm_num))⟩
  have h := (div_lt_iff₀ hs).1 hβ
  linarith [mul_comm (3/4 : ℝ) (Real.sqrt 2)]

private theorem adjacent_dependence : ObservationalDependence scalarSignature actualAdjacent := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 1, 0, ?_⟩
  change adjacentVolume 1 ≠ adjacentVolume 0
  rw [adjacent_zero]
  exact adjacent_one_pos.ne'

private theorem volume_dependence : ObservationalDependence volumeSignature actualVolume := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), octahedron, ∅, ?_⟩
  change volume octahedron ≠ volume ∅
  rw [volume_octahedron, measure_empty]
  simp

abbrev volumeArena : Arena where
  signature := volumeSignature
  Law R := R.readout () () octahedron = ENNReal.ofReal (4/3 : ℝ)

private theorem zero_fails_volume : ¬ volumeArena.Law zeroVolume := by
  change ¬ ((0 : ℝ≥0∞) = ENNReal.ofReal (4/3 : ℝ))
  simp

abbrev outsideArena : Arena where
  signature := scalarSignature
  Law R := ∀ b : ℝ, (b ≤ 0 → octahedronCDF b = 0) ∧ (1 ≤ b → R.readout () () b = 1)

private theorem zero_fails_outside : ¬ outsideArena.Law (constantScalar 0) := by
  intro h
  have hn : (0 : ℝ) = 1 := (h 1).2 le_rfl
  norm_num at hn

abbrev adjacentArena : Arena where
  signature := scalarSignature
  Law R := ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 →
    R.readout () () b = if b ≤ cutoff 1 then 0 else
      4 * ∫ u in cutoff 1..b, (Real.sqrt 2 * u - 1) * Real.sqrt (b^2-u^2)

private theorem one_fails_adjacent : ¬ adjacentArena.Law (constantScalar 1) := by
  intro h
  have hβ : 0 ≤ cutoff 1 := by unfold cutoff; positivity
  have hn : (1 : ℝ) = if (0 : ℝ) ≤ cutoff 1 then 0 else _ := h le_rfl zero_le_one
  simp [hβ] at hn

abbrev balanceArena : Arena where
  signature := scalarSignature
  Law R := ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 →
    R.readout () () b = 6*(2-Real.sqrt 2)*b^3 - 4*clippingLoss b + 9*adjacentVolume b

private theorem one_fails_balance : ¬ balanceArena.Law (constantScalar 1) := by
  intro h
  have hn := (octahedronCDF_balance (b := 0) le_rfl zero_le_one).trans
    ((h le_rfl zero_le_one).symm)
  rw [(octahedronCDF_outside 0).1 le_rfl] at hn
  change (0 : ℝ) = 1 at hn
  norm_num at hn

abbrev limitArena : Arena where
  signature := scalarSignature
  Law R := Tendsto (fun b => (1-R.readout () () b)/(1-b)^3) (𝓝[<] (1 : ℝ)) (𝓝 3)

private theorem one_fails_limit : ¬ limitArena.Law (constantScalar 1) := by
  intro h
  change Tendsto (fun b : ℝ => (1-1)/(1-b)^3) (𝓝[<] (1 : ℝ)) (𝓝 3) at h
  simp only [sub_self, zero_div] at h
  have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds
  have he := tendsto_nhds_unique h hz
  norm_num at he

def volumeSource : Registration volumeArena (type_of% @volume_octahedron) where
  actual := actualVolume
  bridge := Iff.rfl
  variation := ⟨volume_octahedron, zeroVolume, zero_fails_volume⟩
  sensitivity := sensitivity volumeArena.Law actualVolume zeroVolume zero_fails_volume
  dependence := volume_dependence

def volumeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volume_octahedron) (Realization volumeSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.volumeUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.volumeSource
  realizationSource := none
  generated := false
  arena := .source ⟨volumeArena⟩
  objectArena := .source ⟨volumeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source volumeArena ⟨volumeSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize volumeSignature (fun _ _ s => volume s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outsideSource : Registration outsideArena (type_of% @octahedronCDF_outside) where
  actual := actualCDF
  bridge := Iff.rfl
  variation := ⟨octahedronCDF_outside, (constantScalar 0), zero_fails_outside⟩
  sensitivity := sensitivity outsideArena.Law actualCDF (constantScalar 0) zero_fails_outside
  dependence := cdf_dependence

def outsideAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octahedronCDF_outside) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.outsideUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.outsideSource
  realizationSource := none
  generated := false
  arena := .source ⟨outsideArena⟩
  objectArena := .source ⟨outsideArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outsideArena ⟨outsideSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => octahedronCDF b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def adjacentSource : Registration adjacentArena (type_of% @adjacentVolume_exact) where
  actual := actualAdjacent
  bridge := Iff.rfl
  variation := ⟨adjacentVolume_exact, (constantScalar 1), one_fails_adjacent⟩
  sensitivity := sensitivity adjacentArena.Law actualAdjacent (constantScalar 1) one_fails_adjacent
  dependence := adjacent_dependence

def adjacentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjacentVolume_exact) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.adjacentUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.adjacentSource
  realizationSource := none
  generated := false
  arena := .source ⟨adjacentArena⟩
  objectArena := .source ⟨adjacentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source adjacentArena ⟨adjacentSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => adjacentVolume b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def balanceSource : Registration balanceArena (type_of% @octahedronCDF_balance) where
  actual := actualCDF
  bridge := Iff.rfl
  variation := ⟨octahedronCDF_balance, (constantScalar 1), one_fails_balance⟩
  sensitivity := sensitivity balanceArena.Law actualCDF (constantScalar 1) one_fails_balance
  dependence := cdf_dependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octahedronCDF_balance) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.balanceUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.balanceSource
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => octahedronCDF b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitSource : Registration limitArena (type_of% @octahedronCDF_cubic_limit) where
  actual := actualCDF
  bridge := Iff.rfl
  variation := ⟨octahedronCDF_cubic_limit, (constantScalar 1), one_fails_limit⟩
  sensitivity := sensitivity limitArena.Law actualCDF (constantScalar 1) one_fails_limit
  dependence := cdf_dependence

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@octahedronCDF_cubic_limit) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.limitUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron.limitSource
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => octahedronCDF b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Octahedron
