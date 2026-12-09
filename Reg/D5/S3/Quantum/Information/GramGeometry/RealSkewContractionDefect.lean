import D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect
  (skew_trace_defect_lower)
open _root_.Reg.Support

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Fintype ι
private abbrev State (p : Params.{u}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} State (fun _ => ℝ)

private def read (p : Params.{u}) (K : State p) : ℝ :=
  let := p.2
  (Fintype.card p.1 : ℝ) - (Kᵀ * K).trace

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ),
    ((1 : Matrix ι ι ℝ) - Kᵀ * K).PosSemidef → Kᵀ = -K →
    let readout := fun A : Matrix ι ι ℝ => R.readout () ⟨ι, fi⟩ A
    (Odd (Fintype.card ι) → 1 ≤ readout K) ∧
      (Even (Fintype.card ι) → K.det = 0 → 2 ≤ readout K)

private abbrev Site := ULift.{u} (Fin 2)
private abbrev params : Params.{u} := ⟨Site.{u}, inferInstance⟩

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro h
  have hdef : ((1 : Matrix Site.{u} Site.{u} ℝ) - 0ᵀ * 0).PosSemidef := by simpa using Matrix.PosSemidef.one (n := Site.{u}) (R := ℝ)
  have hskew : (0 : Matrix Site.{u} Site.{u} ℝ)ᵀ = -0 := by simp
  have heven : Even (Fintype.card Site.{u}) := by simp [Site]
  have hsing : (0 : Matrix Site.{u} Site.{u} ℝ).det = 0 := Matrix.det_zero
  have hz := (h (ι := Site.{u}) 0 hdef hskew).2 heven hsing
  norm_num [rejected, realize] at hz

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private abbrev coordinates : Site.{u} ≃ Fin 2 := Equiv.ulift

private def turned : State params.{u} := rotation.submatrix coordinates coordinates

private theorem turned_skew : turned.{u}ᵀ = -turned.{u} := by
  have h : rotationᵀ = -rotation := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation]
  ext i j
  exact congr_fun (congr_fun h (coordinates i)) (coordinates j)

private theorem turned_gram : turned.{u}ᵀ * turned.{u} = 1 := by
  have h : rotationᵀ * rotation = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  change rotationᵀ.submatrix coordinates coordinates *
    rotation.submatrix coordinates coordinates = _
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let legal (K : State params.{u}) :=
    Kᵀ = -K ∧ ((1 : State params.{u}) - Kᵀ * K).PosSemidef
  have different : ∃ K L : State params.{u}, legal K ∧ legal L ∧
      read params K ≠ read params L := by
    refine ⟨0, turned.{u}, ?_, ?_, ?_⟩
    · simp [legal, Matrix.PosSemidef.one]
    · exact ⟨turned_skew, by rw [turned_gram, sub_self]; exact Matrix.PosSemidef.zero⟩
    · dsimp only [read]
      rw [turned_gram]
      norm_num [Site]
  obtain ⟨K, L, _, _, h⟩ := different
  exact ⟨params.{u}, K, L, h⟩

def source : Registration arena.{u} (type_of% @skew_trace_defect_lower.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@skew_trace_defect_lower.{u}, rejected, rejects_zero⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.{u}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@skew_trace_defect_lower.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect.skew_trace_defect_lower.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealSkewContractionDefect
