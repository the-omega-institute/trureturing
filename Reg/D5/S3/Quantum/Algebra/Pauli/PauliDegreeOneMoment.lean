import D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
import Mathlib.LinearAlgebra.Matrix.PosDef
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
open _root_.D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open _root_.D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix BigOperators ComplexOrder
noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℝ)
private def actual : Realization signature :=
  realize signature (fun _ _ n => 3*(n : ℝ)+1) (fun e => nomatch e)
private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)
private theorem depends : ObservationalDependence signature actual := by
  intro role
  refine ⟨(),0,1,?_⟩
  change (3*(0 : ℝ)+1) ≠ 3*(1 : ℝ)+1
  norm_num

private abbrev boundArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (B : RegisterMatrix n), HasDegree 1 B →
    (2 : ℝ)^n * ((n : ℝ)+1) * Complex.re (Matrix.trace ((Bᴴ*B)^2)) ≤
      R.readout () () n * (Complex.re (Matrix.trace (Bᴴ*B)))^2

private abbrev sharpArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), ∃ B : RegisterMatrix n,
    HasDegree 1 B ∧ B ≠ 0 ∧
    (2 : ℝ)^n * ((n : ℝ)+1) * Complex.re (Matrix.trace ((Bᴴ*B)^2)) =
      R.readout () () n * (Complex.re (Matrix.trace (Bᴴ*B)))^2

private theorem trace_square_nonneg {n : ℕ} (B : RegisterMatrix n) :
    0 ≤ Complex.re (Matrix.trace ((Bᴴ*B)^2)) := by
  have h := ((Matrix.posSemidef_conjTranspose_mul_self B).pow 2).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

private theorem trace_second_pos {n : ℕ} (B : RegisterMatrix n) (hne : B ≠ 0) :
    0 < Complex.re (Matrix.trace (Bᴴ*B)) := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self B).trace_nonneg
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
  apply lt_of_le_of_ne hr
  intro hz
  apply hne
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply Complex.ext
  · exact hz.symm
  · exact hi.symm

private theorem trace_fourth_pos {n : ℕ} (B : RegisterMatrix n) (hne : B ≠ 0) :
    0 < Complex.re (Matrix.trace ((Bᴴ*B)^2)) := by
  let A := Bᴴ * B
  have hA : A ≠ 0 := by
    intro hz
    apply hne
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    change Matrix.trace A = 0
    rw [hz,Matrix.trace_zero]
  have hherm : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have h := trace_second_pos A hA
  simpa only [hherm.eq,pow_two,A] using h

private theorem zero_rejected : ¬ boundArena.Law zeroReadout := by
  intro h
  obtain ⟨B,hB,hne,_⟩ := degree_one_fourth_moment_sharp 2
  have ht := trace_fourth_pos B hne
  have hb := h 2 B hB
  change (2 : ℝ)^2 * ((2 : ℝ)+1) *
      Complex.re (Matrix.trace ((Bᴴ*B)^2)) ≤
      0 * (Complex.re (Matrix.trace (Bᴴ*B)))^2 at hb
  norm_num at hb
  linarith

private theorem sharp_zero_rejected : ¬ sharpArena.Law zeroReadout := by
  intro h
  obtain ⟨B,hB,hne,heq⟩ := h 0
  have ht := trace_fourth_pos B hne
  change (2 : ℝ)^0 * ((0 : ℝ)+1) *
      Complex.re (Matrix.trace ((Bᴴ*B)^2)) =
      0 * (Complex.re (Matrix.trace (Bᴴ*B)))^2 at heq
  norm_num at heq
  linarith

def boundFamily : Registration boundArena (type_of% @degree_one_fourth_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degree_one_fourth_moment,zeroReadout,zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ zero_rejected
  dependence := depends

def sharpFamily : Registration sharpArena (type_of% @degree_one_fourth_moment_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@degree_one_fourth_moment_sharp,zeroReadout,sharp_zero_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ sharp_zero_rejected
  dependence := depends

def boundAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@degree_one_fourth_moment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment.degree_one_fourth_moment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => 3*(n : ℝ)+1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg","arg","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpAudit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@degree_one_fourth_moment_sharp) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment.degree_one_fourth_moment_sharp.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment.sharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => 3*(n : ℝ)+1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg","body","arg","arg","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn","arg","arg","arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Algebra.Pauli.PauliDegreeOneMoment
