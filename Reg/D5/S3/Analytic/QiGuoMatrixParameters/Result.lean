import D5.S3.Analytic.QiGuoMatrixParameters.Result
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.QiGuoMatrixParameters.Result (result summand)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.D5.S3.Analytic.QiGuoMatrixParameters.Result

noncomputable section

abbrev Parameters := Σ m : ℕ, Σ n : ℕ, Matrix (Fin m) (Fin n) ℝ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun p => Fin p.2.1) (fun _ => ℝ)

def columnTotal (_ : Unit) (p : Parameters) (j : Fin p.2.1) : ℝ :=
  ∑ i : Fin p.1, p.2.2 i j

def actual : Realization signature :=
  realize signature columnTotal (fun e => nomatch e)

def law (R : Realization signature) : Prop :=
  ∀ (α ρ : ℝ),
    (∀ (m n : ℕ), 0 < m → 0 < n →
      ∀ (a : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < a i j) →
      ∀ (x : ℝ), 0 < x →
        ρ * (∑ i, ∑ j, summand α x (a i j)) ≤
          (∑ i, summand α x (∑ j, a i j)) +
            (∑ j, summand α x (R.readout () ⟨m, n, a⟩ j))) ↔
      ρ ≤ 0 ∨ (0 ≤ α ∧ ρ ≤ 2)

def arena : Arena where
  signature := signature
  Law := law

abbrev sourceStatement : Prop := type_of% result

theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1 / 2) actual.anchor

theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have hforall := (h 0 2).mpr (Or.inr ⟨le_refl 0, le_refl 2⟩)
  let a : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
  have hineq := hforall 1 1 (by decide) (by decide) a (fun _ _ => zero_lt_one) 1 zero_lt_one
  change 2 * (∑ _ : Fin 1, ∑ _ : Fin 1, summand 0 1 1) ≤
    (∑ _ : Fin 1, summand 0 1 (∑ _ : Fin 1, (1 : ℝ))) +
      (∑ _ : Fin 1, summand 0 1 (1 / 2)) at hineq
  simp only [Fin.sum_univ_one] at hineq
  have hstrict : summand 0 1 (1 / 2) < summand 0 1 1 := by
    simp only [summand, Real.rpow_zero, div_one]
    apply one_div_lt_one_div_of_lt (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos))
    apply sub_lt_sub_right
    apply Real.exp_lt_exp.mpr
    norm_num
  linarith

theorem dependence : ObservationalDependence signature actual := by
  intro role
  let a : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 2
  refine ⟨⟨1, 2, a⟩, 0, 1, ?_⟩
  change (∑ i : Fin 1, a i 0) ≠ ∑ i : Fin 1, a i 1
  simp only [Fin.sum_univ_one]
  have h : (1 : Fin 2) ≠ 0 := by decide
  norm_num [a, h]

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp result, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejectedLaw
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    _root_.D5.S3.Analytic.QiGuoMatrixParameters.Result.result (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Analytic.QiGuoMatrixParameters.Result.unit
  realizationName := `Reg.D5.S3.Analytic.QiGuoMatrixParameters.Result.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature columnTotal (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.QiGuoMatrixParameters.Result
    definition := none
    coordinates := #[2, 3, 6]
    readouts := #[{
      path := #["body", "body", "fn", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Analytic.QiGuoMatrixParameters.Result
