import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower

open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout
open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Matrix
open scoped BigOperators ComplexOrder

set_option autoImplicit false

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ D => 1 / (96 * (D : ℝ)^2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (Y : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) ℂ),
    Y.PosSemidef → Y.trace = 1 →
    ∀ (G : Matrix (CellLabel × Fin 1) (CellLabel × Fin 1) GaussianInt)
      (d D : ℕ), 0 < d → d ≤ D →
      Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex →
      R.readout () () D ≤ totalVariation (parameterTable 0) (densityReading Y)

private theorem variation_le_one (p q : CellLabel → CellLabel → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (mp : ∑ i, ∑ j, p i j = 1) (mq : ∑ i, ∑ j, q i j = 1) :
    totalVariation p q ≤ 1 := by
  unfold totalVariation
  have bound : (∑ i, ∑ j, |p i j - q i j|) ≤ ∑ i, ∑ j, (p i j + q i j) := by
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      abs_le.mpr ⟨by linarith [hp i j], by linarith [hq i j]⟩
  simp_rw [Finset.sum_add_distrib] at bound
  rw [mp, mq] at bound
  linarith

private theorem rejects : ¬ arena.Law rejected := by
  intro law
  let J := CellLabel × Fin 1
  let pick : J := ((0, false), 0)
  let G : Matrix J J GaussianInt := diagonal fun i => if i = pick then 1 else 0
  let Y : Matrix J J ℂ := diagonal fun i => if i = pick then 1 else 0
  have hY : Y.PosSemidef := PosSemidef.diagonal fun i => by split <;> simp
  have hT : Y.trace = 1 := by simp [Y, trace_diagonal]
  have hR : Y = (1 / (1 : ℝ) : ℝ) • G.map GaussianInt.toComplex := by
    simp only [div_one, one_smul]
    rw [show Y = diagonal (fun i => if i = pick then 1 else 0) from rfl]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases c : i = pick <;> simp [G, c]
    · simp [G, h]
  have hp : ∀ i j : CellLabel, 0 ≤ parameterTable 0 i j := by
    intro i j
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    by_cases same : i = j <;> cases a <;> cases b <;> norm_num [parameterTable, same]
  have hq : ∀ i j, 0 ≤ densityReading Y i j := by
    intro i j
    have energy : 0 ≤ (Y * Y).trace.re := by
      have h := (Matrix.posSemidef_self_mul_conjTranspose Y).trace_nonneg
      rw [hY.isHermitian.eq] at h
      exact (RCLike.nonneg_iff.mp h).1
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) energy
  have mp : ∑ i : CellLabel, ∑ j : CellLabel, parameterTable 0 i j = 1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four]
    norm_num [parameterTable]
  have mq := density_reading_total (H := Fin 1) (p := densityReading Y)
    ⟨Y, hY, hT, fun _ _ => rfl⟩
  have upper := variation_le_one _ _ hp hq mp mq
  have impossible := law Y hY hT G 1 1 (by decide) (by decide) (by simpa using hR)
  change 2 ≤ _ at impossible
  linarith

noncomputable def source : Registration arena (type_of% (@gaussian_density_error_lower)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨gaussian_density_error_lower, rejected, rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, 2, ?_⟩
    norm_num [actual, realize]

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@gaussian_density_error_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.gaussian_density_error_lower.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ D => 1 / (96 * (D : ℝ)^2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.GaussianTetrahedralLower
