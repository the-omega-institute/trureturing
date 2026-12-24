import D5.S3.Quantum.Tomography.UnbiasedPurityEquality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.Tomography.UnbiasedPurityEquality

open _root_.D5.S3.Quantum.Tomography.RankOneContextCommutator
open _root_.D5.S3.Quantum.Tomography.UnbiasedPurityEquality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Matrix
open scoped BigOperators ComplexOrder Matrix

set_option autoImplicit false

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

/-- Reading every dimension as three removes the exclusion of dimension two. -/
private def three : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev purityArena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (B C : RankOneContext d)
    (_hBC : ∀ j k, overlap B C j k = (d : ℝ)⁻¹)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (_hρ : ρ.IsHermitian) (_htr : trace ρ = 1),
    ∑ j, (trace (B.projector j * ρ)).re ^ 2 + ∑ k, (trace (C.projector k * ρ)).re ^ 2 ≤
        (trace (ρ * ρ)).re + (d : ℝ)⁻¹ ∧
      (ρ.PosSemidef → (trace (ρ * ρ)).re + (d : ℝ)⁻¹ ≤ 1 + (d : ℝ)⁻¹ ∧
      (R.readout () () d ≠ 2 →
        (∑ j, (trace (B.projector j * ρ)).re ^ 2 + ∑ k, (trace (C.projector k * ρ)).re ^ 2 =
            1 + (d : ℝ)⁻¹ ↔
          (∃ j, ρ = B.projector j) ∨ ∃ k, ρ = C.projector k)))

/-- The symmetric trace-one matrix with diagonal `a, 1 - a` and off-diagonal entry `b`. -/
private def qubit (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; b, 1 - a]

private theorem qubit_rankOne {a b : ℂ} (ha : star a = a) (hb : star b = b)
    (h : a * (1 - a) = b * b) : IsNormalizedRankOneProjection (qubit a b) := by
  refine ⟨?_, ?_, ?_, fun X => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp_all [qubit]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [qubit, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -h
    · ring
    · ring
    · linear_combination -h
  · simp [qubit, Matrix.trace, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubit, Matrix.mul_apply, Matrix.vecMul, Matrix.trace, Matrix.vecHead, Matrix.vecTail,
        Fin.sum_univ_two]
    · linear_combination -X 1 1 * h
    · linear_combination X 0 1 * h
    · linear_combination X 1 0 * h
    · linear_combination -X 0 0 * h

private def standardBasis : RankOneContext 2 where
  projector := ![qubit 1 0, qubit 0 0]
  rankOne j := by
    fin_cases j <;> exact qubit_rankOne (by simp) (by simp) (by simp)
  resolvesIdentity := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubit, Fin.sum_univ_two]

private def hadamardBasis : RankOneContext 2 where
  projector := ![qubit (1 / 2) (1 / 2), qubit (1 / 2) (-1 / 2)]
  rankOne j := by
    fin_cases j <;> exact qubit_rankOne (by simp) (by simp) (by norm_num)
  resolvesIdentity := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qubit, Fin.sum_univ_two]

/-- The pure qubit state with amplitudes `3/5, 4/5` attains the bound for the standard and the
Hadamard basis but is none of their four projectors, so dimension two must stay excluded. -/
private theorem purity_rejected : ¬ purityArena.Law three := by
  intro h
  have hP := qubit_rankOne (a := 9 / 25) (b := 12 / 25) (by simp) (by simp) (by norm_num)
  have hpos : (qubit (9 / 25) (12 / 25)).PosSemidef := by
    rw [← hP.2.1]
    nth_rw 1 [← hP.1]
    exact posSemidef_conjTranspose_mul_self _
  have hover : ∀ j k, overlap standardBasis hadamardBasis j k = ((2 : ℕ) : ℝ)⁻¹ := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      norm_num [overlap, standardBasis, hadamardBasis, qubit, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hattain := ((h standardBasis hadamardBasis hover _ hpos.isHermitian hP.2.2.1).2 hpos).2 (by
    change (3 : ℕ) ≠ 2
    decide)
  have hsum := hattain.mp (by
    norm_num [standardBasis, hadamardBasis, qubit, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two])
  rcases hsum with ⟨j, hj⟩ | ⟨j, hj⟩ <;> fin_cases j <;>
    · have h00 := congrFun (congrFun hj 0) 0
      norm_num [standardBasis, hadamardBasis, qubit] at h00

def purityFamily : Registration purityArena (type_of% @unbiased_purity_sum_equality) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unbiased_purity_sum_equality, three, purity_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ purity_rejected
  dependence := depends

def purityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unbiased_purity_sum_equality) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Tomography.UnbiasedPurityEquality.unbiased_purity_sum_equality.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Tomography.UnbiasedPurityEquality.purityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨purityArena⟩
  objectArena := .source ⟨purityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source purityArena ⟨purityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Tomography.UnbiasedPurityEquality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg",
        "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Tomography.UnbiasedPurityEquality
