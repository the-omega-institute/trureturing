import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Register the squaring readout of the closed-family classification. -/
namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Axis Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open scoped Matrix

set_option autoImplicit false

namespace Squaring

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat) (fun _ => Mat)

private def actual : Realization signature :=
  realize signature (fun _ _ Y => Y * Y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => square 0 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ (r : Fin 3 → Axis → Axis → Prop) (c : ℚ),
      (∀ Y ∈ family r, Yᵀ = Y) ∧ (1 : Mat) ∈ family r ∧
        ∀ a, ∀ Y ∈ family r, frameDephase c a Y ∈ family r) ∧
    ∀ (U : Submodule ℚ Mat) (a b : Fin 3) (ca cb : ℚ), a ≠ b → ca ≠ 1 → cb ≠ 1 →
      (((∀ Y ∈ U, Yᵀ = Y) ∧ U ≠ ⊥ ∧ (∀ Y ∈ U, R.readout () () Y ∈ U) ∧
          (∀ Y ∈ U, frameDephase ca a Y ∈ U) ∧ ∀ Y ∈ U, frameDephase cb b Y ∈ U) ↔
        ∃! r : Fin 3 → Axis → Axis → Prop, (∀ a, Equivalence (r a)) ∧ U = family r ∧
          ∀ Y ∈ family r, Y * Y ∈ family r)

/-- The rational multiples of the identity. -/
private abbrev scalars : Submodule ℚ Mat := ℚ ∙ (1 : Mat)

private theorem frameDephase_smul_one (c : ℚ) (a : Fin 3) (s : ℚ) :
    frameDephase c a (s • (1 : Mat)) = s • (1 : Mat) := by
  have hP : ∀ k, (square a k).trace = 0 := by
    intro k; fin_cases a <;> fin_cases k <;> decide +kernel
  have hp : frameProj a (s • (1 : Mat)) = s • (1 : Mat) := by
    simp only [frameProj, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hP, smul_zero,
      zero_div, zero_smul, Finset.sum_const_zero, add_zero, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, smul_smul]
    congr 1
    norm_num
  rw [frameDephase_eq, hp, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

private theorem scalars_closed (c : ℚ) :
    (∀ Y ∈ scalars, Yᵀ = Y) ∧ scalars ≠ ⊥ ∧ (∀ Y ∈ scalars, Y * Y ∈ scalars) ∧
      ∀ a, ∀ Y ∈ scalars, frameDephase c a Y ∈ scalars := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y hY
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hY
    simp
  · intro h
    have h1 : (1 : Mat) ∈ scalars := Submodule.mem_span_singleton_self _
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · intro Y hY
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hY
    rw [smul_mul_smul_comm, Matrix.one_mul]
    exact Submodule.mem_span_singleton.mpr ⟨s * s, rfl⟩
  · intro a Y hY
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hY
    rw [frameDephase_smul_one]
    exact Submodule.mem_span_singleton.mpr ⟨s, rfl⟩

private theorem square_not_scalar : square 0 0 ∉ scalars := by
  intro h
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
  have h0 := congrFun (congrFun hs 0) 0
  have h1 := congrFun (congrFun hs 1) 1
  simp [square] at h0 h1
  rw [h0] at h1
  norm_num at h1

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨hsym, hne, hsq, hst⟩ := scalars_closed 0
  have hr := (closed_family_iff.2 scalars 0 1 0 0 (by decide) (by norm_num) (by norm_num)).mp
    ⟨hsym, hne, hsq, hst 0, hst 1⟩
  have hl := ((h.2 scalars 0 1 0 0 (by decide) (by norm_num) (by norm_num)).mpr hr).2.2.1
  exact square_not_scalar (hl 1 (Submodule.mem_span_singleton_self _))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change (0 : Mat) * 0 ≠ 1 * 1
  decide +kernel

def source : Registration arena (type_of% @closed_family_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨closed_family_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@closed_family_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies.closed_family_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies.Squaring.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Y => Y * Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg", "arg", "fn", "arg", "body", "body", "arg"], stateBinder := 8,
      functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Squaring

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64ClosedFamilies
