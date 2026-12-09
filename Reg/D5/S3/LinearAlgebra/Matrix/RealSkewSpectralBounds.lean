import D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
  (det_skew_odd trace_le_rank_of_complement_posSemidef skew_trace_defect_lower
    even_singular_skew_defect_rank_lower)
open _root_.Reg.Support

noncomputable section

universe u

namespace FrobeniusDefect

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
  unitName := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.skew_trace_defect_lower.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.FrobeniusDefect.source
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
    owner := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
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

end FrobeniusDefect

namespace Determinant

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι
private abbrev State (p : Params.{u}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} State (fun _ => ℝ)

private def read (p : Params.{u}) (K : State p) : ℝ :=
  letI := p.2.1
  letI := p.2.2
  K.det

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι] (K : Matrix ι ι ℝ)
    (_hskew : Kᵀ = -K) (_hodd : Odd (Fintype.card ι)),
    model.readout () ⟨ι, fi, de⟩ K = 0

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hb := h (ι := ι) 0 (by simp) (by simp [ι])
  exact one_ne_zero hb

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Matrix ι ι ℝ).det ≠ (1 : Matrix ι ι ℝ).det
  simp

def source : Registration arena.{u} (type_of% @det_skew_odd.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_skew_odd.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_skew_odd.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.det_skew_odd.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.Determinant.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Determinant

namespace TraceRank

private abbrev Params := Σ ι : Type u, Fintype ι
private abbrev State (p : Params.{u}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} State (fun _ => ℝ)

private def read (p : Params.{u}) (A : State p) : ℝ :=
  letI := p.2
  A.trace

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (_h : ((1 : Matrix ι ι ℝ) - A).PosSemidef),
    model.readout () ⟨ι, fi⟩ A ≤ A.rank

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} Unit
  have hs : ((1 : Matrix ι ι ℝ) - 0).PosSemidef := by simp [Matrix.PosSemidef.one]
  have bad := h (ι := ι) 0 hs
  norm_num [rejected, realize] at bad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance⟩, 0, 1, ?_⟩
  change (0 : Matrix ι ι ℝ).trace ≠ (1 : Matrix ι ι ℝ).trace
  simp [ι]

def source : Registration arena.{u} (type_of% @trace_le_rank_of_complement_posSemidef.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_le_rank_of_complement_posSemidef.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@trace_le_rank_of_complement_posSemidef.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.trace_le_rank_of_complement_posSemidef.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.TraceRank.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceRank

namespace DefectRank

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι
private abbrev State (p : Params.{u}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} State (fun _ => ℕ)

private def read (p : Params.{u}) (K : State p) : ℕ :=
  letI := p.2.1
  letI := p.2.2
  ((1 : State p) - Kᵀ * K).rank

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law model := ∀ {ι : Type u} [fi : Fintype ι] [de : DecidableEq ι] (K : Matrix ι ι ℝ)
    (_hskew : Kᵀ = -K) (_heven : Even (Fintype.card ι)) (_hsing : K.det = 0),
    2 ≤ model.readout () ⟨ι, fi, de⟩ K

private theorem rejects : ¬ arena.{u}.Law rejected := by
  intro h
  let ι := ULift.{u} (Fin 2)
  have heven : Even (Fintype.card ι) := by simp [ι]
  have bad := h (ι := ι) 0 (by simp) heven Matrix.det_zero
  norm_num [rejected, realize] at bad

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  let ι := ULift.{u} Unit
  refine ⟨⟨ι, inferInstance, inferInstance⟩, 0, 1, ?_⟩
  change ((1 : Matrix ι ι ℝ) - 0ᵀ * 0).rank ≠
    ((1 : Matrix ι ι ℝ) - 1ᵀ * 1).rank
  simp [ι]

def source : Registration arena.{u} (type_of% @even_singular_skew_defect_rank_lower.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@even_singular_skew_defect_rank_lower.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@even_singular_skew_defect_rank_lower.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.even_singular_skew_defect_rank_lower.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds.DefectRank.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DefectRank

end
end Reg.D5.S3.LinearAlgebra.Matrix.RealSkewSpectralBounds
