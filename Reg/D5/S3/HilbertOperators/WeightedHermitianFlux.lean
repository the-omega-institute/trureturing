import D5.S3.HilbertOperators.WeightedHermitianFlux
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Registration of the exact weighted probability current. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators ComplexConjugate

namespace Reg.D5.S3.HilbertOperators.WeightedHermitianFlux

open _root_.D5.S3.HilbertOperators.WeightedHermitianFlux
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature.{u+1,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p t => readout p t) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,0,0} where
  signature := signature
  Law R :=
    let observe := R.readout ()
    ∀ (p : Problem.{u}) (t : ℝ),
      letI := p.finite
      letI := p.decEq
      p.A.IsHermitian →
      (∀ i, HasDerivAt (fun r => p.state r i)
        (-Complex.I * ∑ j, p.A i j * p.state t j) t) →
      ∀ (s : Finset p.I) (C : ℝ),
        (∀ i, ∑ j, |p.w i - p.w j| * ‖p.A i j‖ ≤
          if i ∈ s then C else 0) →
        HasDerivAt (fun r => ∑ i, p.w i * ‖p.state r i‖ ^ 2) (observe p t) t ∧
          |observe p t| ≤ C * ∑ i ∈ s, ‖p.state t i‖ ^ 2

private abbrev index := ULift.{u} (Fin 2)

private abbrev sample : Problem.{u} where
  I := index.{u}
  A i j := if i.down = j.down then 0 else 1
  w i := if i.down = 0 then 1 else 0
  state t i := if i.down = 0 then 1 + (t : ℂ) else Complex.I - (t : ℂ) * Complex.I

private theorem sum_two {R : Type*} [AddCommMonoid R] (f : index.{u} → R) :
    (∑ i, f i) = f ⟨0⟩ + f ⟨1⟩ := by
  rw [← Equiv.ulift.symm.sum_comp f, Fin.sum_univ_two]
  rfl

private theorem sample_hermitian : sample.{u}.A.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change (conj (if j.down = i.down then 0 else (1 : ℂ))) =
    if i.down = j.down then 0 else 1
  by_cases h : i.down = j.down
  · simp [h]
  · simp [h, Ne.symm h]

private theorem sample_derivative (i : index.{u}) :
    HasDerivAt (fun r => sample.{u}.state r i)
      (-Complex.I * ∑ j, sample.{u}.A i j * sample.{u}.state 0 j) 0 := by
  rw [sum_two]
  obtain ⟨i⟩ := i
  fin_cases i
  · have h := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt).const_add 1
    convert h using 1 <;> norm_num [Complex.I_mul_I]
  · have h := (((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt).mul_const Complex.I).const_sub Complex.I
    convert h using 1 <;> norm_num [Complex.I_mul_I]

private theorem sample_row (i : index.{u}) :
    (∑ j, |sample.{u}.w i - sample.{u}.w j| * ‖sample.{u}.A i j‖) ≤
      if i ∈ (Finset.univ : Finset index.{u}) then (1 : ℝ) else 0 := by
  rw [sum_two]
  obtain ⟨i⟩ := i
  fin_cases i <;> norm_num [sample]

private theorem current_zero : readout sample.{u} 0 = 2 := by
  unfold readout
  simp only [sum_two]
  norm_num [sample, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private theorem current_one : readout sample.{u} 1 = 0 := by
  unfold readout
  simp only [sum_two]
  norm_num [sample, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hbad := h sample.{u} 0 sample_hermitian sample_derivative Finset.univ 1 sample_row
  have hgood := weighted_probability_derivative sample.{u} 0 sample_hermitian
    sample_derivative Finset.univ 1 sample_row
  have hzero := hbad.1
  change HasDerivAt _ 0 0 at hzero
  have hreal := hgood.1
  rw [current_zero] at hreal
  have he := hzero.unique hreal
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, 0, 1, ?_⟩
  change readout sample.{u} 0 ≠ readout sample.{u} 1
  rw [current_zero, current_one]
  norm_num

def source : Registration arena.{u} (type_of% @weighted_probability_derivative.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_probability_derivative.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_probability_derivative.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.WeightedHermitianFlux.weighted_probability_derivative.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.WeightedHermitianFlux.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => readout p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.WeightedHermitianFlux
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.WeightedHermitianFlux
