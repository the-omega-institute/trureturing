import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.LinearAlgebra.Eigenspace.Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
  (top_eigenvalue_le_five second_eigenvalue_le_four fifth_eigenvalue_bound
    fifth_eigenvalue_squared_trace_bound)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section
universe u

private abbrev Input := Fin 5
private abbrev Factor (ρ : Type u) := Matrix ρ (Input × Input) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

/-- The order relation is applied to the actual covariance eigenvalues
and bounds written in the source proposition. -/
private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

/-- Dot product and the ten exterior coordinates form a real norm composition. -/
private def first : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
private def second : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

private abbrev Witness := ULift.{u} (Unit ⊕ Fin 10)

private def factor : Matrix Witness.{u} (Fin 5 × Fin 5) ℝ :=
  fun k ij => match k.down with
    | .inl _ => if ij.1 = ij.2 then 1 else 0
    | .inr i =>
      (if ij = (first i, second i) then 1 else 0) -
        (if ij = (second i, first i) then 1 else 0)

private theorem entry_head (x y : Fin 5 → ℝ) :
    (factor.{u} *ᵥ productVector x y) (ULift.up (Sum.inl ())) = x ⬝ᵥ y := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, factor, productVector, ite_mul]

private theorem entry_wedge (x y : Fin 5 → ℝ) (i : Fin 10) :
    (factor.{u} *ᵥ productVector x y) (ULift.up (Sum.inr i)) =
      x (first i) * y (second i) - x (second i) * y (first i) := by
  simp [Matrix.mulVec, dotProduct, factor, productVector, sub_mul, Finset.sum_sub_distrib]

private theorem preserves_product (x y : Fin 5 → ℝ) :
    let z := factor.{u} *ᵥ productVector x y
    z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  dsimp only
  rw [show (factor.{u} *ᵥ productVector x y) ⬝ᵥ (factor.{u} *ᵥ productVector x y) =
      (x ⬝ᵥ y)^2 + ∑ i : Fin 10,
        (x (first i) * y (second i) - x (second i) * y (first i))^2 by
    rw [dotProduct, ← (Equiv.ulift : Witness.{u} ≃ Unit ⊕ Fin 10).symm.sum_comp]
    simp [Fintype.sum_sum_type, entry_head, entry_wedge, pow_two]]
  simp [dotProduct, Fin.sum_univ_succ, first, second]
  ring

private theorem witness_card : Fintype.card Witness.{u} = 11 := by
  simp [Witness]

private theorem factor_covariance_hermitian : (factor.{u} * factorᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self factor.{u}

private theorem factor_leading_at_least_four :
    4 ≤ factor_covariance_hermitian.{u}.eigenvalues₀ ⟨0, by rw [witness_card]; decide⟩ := by
  let e : Witness.{u} → ℝ := Pi.single (ULift.up (Sum.inl ())) 1
  have he : (factor.{u} * factorᵀ) *ᵥ e = (5 : ℝ) • e := by
    rw [show e = Pi.single (ULift.up (Sum.inl ())) 1 from rfl, Matrix.mulVec_single_one]
    funext k
    rcases k with ⟨k⟩
    cases k with
    | inl j =>
      cases j
      simp [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, factor,
        Fintype.sum_prod_type, mul_ite]
    | inr i =>
      simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, factor,
        mul_ite, mul_one, mul_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      have hneLift : (ULift.up (Sum.inr i) : Witness.{u}) ≠ ULift.up (Sum.inl ()) := by simp
      rw [ite_eq_right hneLift]
      apply Finset.sum_eq_zero
      intro ij _
      have hne : first i ≠ second i := by fin_cases i <;> decide
      by_cases h₁ : ij = (first i, second i)
      · simp [h₁, hne]
      by_cases h₂ : ij = (second i, first i)
      · simp [h₂, Ne.symm hne]
      simp [h₁, h₂]
  have hne : e ≠ 0 := by
    intro h
    have h' := congrFun h (ULift.up (Sum.inl ()))
    norm_num [e] at h'
  have hspec : (5 : ℝ) ∈ spectrum ℝ (factor.{u} * factorᵀ) := by
    rw [← Matrix.spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr he, hne⟩).mem_spectrum
  rw [factor_covariance_hermitian.{u}.spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  have hge : (5 : ℝ) ≤ factor_covariance_hermitian.{u}.eigenvalues₀ ⟨0, by rw [witness_card]; decide⟩ := by
    rw [← hi]
    exact factor_covariance_hermitian.{u}.eigenvalues₀_antitone (Nat.zero_le _)
  exact (by norm_num : (4 : ℝ) ≤ 5).trans hge

namespace First

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (hC : (G * Gᵀ).IsHermitian)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 0 < Fintype.card ρ),
    R.readout () () (hC.eigenvalues₀ ⟨0, hk⟩) 5

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h factor.{u} factor_covariance_hermitian.{u} preserves_product.{u} (by rw [witness_card]; decide)

def source : Registration arena (type_of% @top_eigenvalue_le_five.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@top_eigenvalue_le_five.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@top_eigenvalue_le_five.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.top_eigenvalue_le_five.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.First.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end First

namespace Second

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (hC : (G * Gᵀ).IsHermitian) (hk : 2 ≤ Fintype.card ρ),
    R.readout () () (hC.eigenvalues₀ ⟨1, by omega⟩) 4

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h factor.{u} preserves_product.{u} factor_covariance_hermitian.{u} (by rw [witness_card]; decide)

def source : Registration arena (type_of% @second_eigenvalue_le_four.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@second_eigenvalue_le_four.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@second_eigenvalue_le_four.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.second_eigenvalue_le_four.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Second.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Second

namespace Fifth

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card ρ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_ha : 4 ≤ hC.eigenvalues₀ ⟨0, by omega⟩),
    R.readout () () (hC.eigenvalues₀ ⟨4, by omega⟩)
      (4 - 2 * Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h factor.{u} factor_covariance_hermitian.{u} (by rw [witness_card]; decide)
    preserves_product.{u} factor_leading_at_least_four.{u}

def source : Registration arena (type_of% @fifth_eigenvalue_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fifth_eigenvalue_bound.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fifth_eigenvalue_bound.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_bound.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Fifth.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Fifth

namespace SquaredTraceFifth

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card ρ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_ha : 4 ≤ hC.eigenvalues₀ ⟨0, by omega⟩),
    R.readout () () (hC.eigenvalues₀ ⟨4, by omega⟩)
      (7 - (4 + Real.sqrt (hC.eigenvalues₀ ⟨0, by omega⟩ - 4)) ^ 2 / 5)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact h factor.{u} factor_covariance_hermitian.{u} (by rw [witness_card]; decide)
    preserves_product.{u} factor_leading_at_least_four.{u}

def source : Registration arena (type_of% @fifth_eigenvalue_squared_trace_bound.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fifth_eigenvalue_squared_trace_bound.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fifth_eigenvalue_squared_trace_bound.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.fifth_eigenvalue_squared_trace_bound.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.SquaredTraceFifth.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end SquaredTraceFifth

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
