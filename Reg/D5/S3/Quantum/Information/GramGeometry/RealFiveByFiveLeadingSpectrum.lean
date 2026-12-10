import Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.OperatorRank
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
    fifth_eigenvalue_squared_trace_bound contraction_slice_covariance_trace_le)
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

open scoped BigOperators RealInnerProductSpace
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal

private abbrev EqR : ℝ → ℝ → Prop := Eq
private abbrev LeR : ℝ → ℝ → Prop := LE.le
private abbrev Coeff := Matrix (Fin 5) (Fin 5) ℝ
private abbrev hermSig := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Coeff) (fun _ => Coeff)

private theorem eq_dep :
    ObservationalDependence signature (realize signature (fun _ _ => EqR) (fun e => nomatch e)) := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact zero_ne_one (Eq.mp (congrFun h 0) rfl).symm

private def asymmetric : Coeff := fun i j => if i = 0 ∧ j = 1 then 1 else 0

private theorem asymmetric_notHermitian : ¬ asymmetric.IsHermitian := by
  intro hB
  have h := congrFun (congrFun hB.eq 0) 1
  change star (asymmetric 1 0) = asymmetric 0 1 at h
  norm_num [asymmetric] at h

private theorem herm_dep :
    ObservationalDependence hermSig
      (realize hermSig (fun _ _ => symmetricPart) (fun e => nomatch e)) := by
  intro i
  refine ⟨(), 0, asymmetric, ?_⟩
  intro he
  have h := congrFun (congrFun he 0) 1
  change symmetricPart (0 : Coeff) 0 1 = symmetricPart asymmetric 0 1 at h
  norm_num [symmetricPart, asymmetric, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply] at h

private theorem one_basis_norm :
    ‖EuclideanSpace.basisFun Witness.{u} ℝ (ULift.up (.inl ()))‖ = 1 :=
  (EuclideanSpace.basisFun Witness.{u} ℝ).orthonormal.norm_eq_one _

private def twoIndices : Fin 2 → Witness.{u} :=
  ![ULift.up (.inl ()), ULift.up (.inr 0)]

private theorem twoIndices_injective : Function.Injective twoIndices.{u} := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [twoIndices]

private def e0 : Fin 5 → ℝ := Pi.single 0 1
private theorem e0_norm : e0 ⬝ᵥ e0 = 1 := by
  simp [e0, dotProduct, Fin.sum_univ_succ]

private def changedScalar (op : ℝ → ℝ → Prop) : Realization signature :=
  realize signature (fun _ _ => op) (fun e => nomatch e)

private theorem oneRole {S Y : Unit → Type}
    (law : Realization (_root_.Reg.Support.SingleDependentReadout.signature Unit S Y) → Prop)
    (actual bad : Realization (_root_.Reg.Support.SingleDependentReadout.signature Unit S Y))
    (hbad : ¬ law bad) :
    Sensitivity ⟨_root_.Reg.Support.SingleDependentReadout.signature Unit S Y, law⟩ actual :=
  _root_.Reg.Support.SingleDependentReadout.sensitivity law actual bad hbad

namespace DiagonalHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (d : Fin n → ℝ)
    (P : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))),
    R.readout () () (∑ j, (P j).ofLp ⬝ᵥ (diagonal d *ᵥ (P j).ofLp)) (∑ i, d i)

private theorem rejects : ¬ arena.Law (changedScalar (· < ·)) := by
  intro h
  let P := EuclideanSpace.basisFun (Fin 2) ℝ
  let d : Fin 2 → ℝ := ![2, -3]
  have bad := h d P
  change (∑ j, (P j).ofLp ⬝ᵥ (diagonal d *ᵥ (P j).ofLp)) < ∑ i, d i at bad
  rw [diag_on_basis d P] at bad
  exact (lt_irrefl _) bad

def helperSource : Registration arena (type_of% @diag_on_basis) where
  actual := realize signature (fun _ _ => EqR) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@diag_on_basis, changedScalar (· < ·), rejects⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ => EqR) (fun e => nomatch e)) (changedScalar (· < ·)) rejects
  dependence := eq_dep

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diag_on_basis) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.diag_on_basis.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.DiagonalHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end DiagonalHelper

namespace QuadraticHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (B : Coeff) (v : Fin 5 → ℝ),
    R.readout () () (v ⬝ᵥ (symmetricPart B *ᵥ v)) (v ⬝ᵥ (B *ᵥ v))

private theorem rejects : ¬ arena.Law (changedScalar (· ≠ ·)) := by
  intro h
  let B : Coeff := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  exact h B e0 (quadratic_symmetricPart B e0)

def helperSource : Registration arena (type_of% @quadratic_symmetricPart) where
  actual := realize signature (fun _ _ => EqR) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@quadratic_symmetricPart, changedScalar (· ≠ ·), rejects⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ => EqR) (fun e => nomatch e)) (changedScalar (· ≠ ·)) rejects
  dependence := eq_dep

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_symmetricPart) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.quadratic_symmetricPart.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.QuadraticHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end QuadraticHelper

namespace HermitianHelper
private abbrev arena : Arena where
  signature := hermSig
  Law R := ∀ B : Coeff, (R.readout () () B).IsHermitian

private def rejected : Realization hermSig :=
  realize hermSig (fun _ _ B => B) (fun e => nomatch e)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact asymmetric_notHermitian (h asymmetric)

def helperSource : Registration arena (type_of% @symmetricPart_hermitian) where
  actual := realize hermSig (fun _ _ => symmetricPart) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@symmetricPart_hermitian, rejected, rejects⟩
  sensitivity := oneRole arena.Law (realize hermSig (fun _ _ => symmetricPart) (fun e => nomatch e)) (rejected) rejects
  dependence := herm_dep

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symmetricPart_hermitian) (Realization hermSig) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.symmetricPart_hermitian.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.HermitianHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hermSig (fun _ _ => symmetricPart) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end HermitianHelper

namespace PairingHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] (G : Factor κ)
    (w : EuclideanSpace ℝ κ) (x y : Fin 5 → ℝ),
    R.readout () () (x ⬝ᵥ (gramSlice G w *ᵥ y))
      ⟪w, WithLp.toLp 2 (G *ᵥ productVector x y)⟫

private theorem rejects : ¬ arena.{u}.Law (changedScalar (· > ·)) := by
  intro h
  let w := EuclideanSpace.basisFun Witness.{u} ℝ (ULift.up (.inl ()))
  have bad := h factor.{u} w e0 e0
  change ⟪w, WithLp.toLp 2 (factor.{u} *ᵥ productVector e0 e0)⟫ <
    e0 ⬝ᵥ (gramSlice factor.{u} w *ᵥ e0) at bad
  rw [slice_pairing] at bad
  exact (lt_irrefl _) bad

def helperSource : Registration arena (type_of% @slice_pairing.{u}) where
  actual := realize signature (fun _ _ => EqR) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@slice_pairing.{u}, changedScalar (· > ·), rejects.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ => EqR) (fun e => nomatch e)) (changedScalar (· > ·)) rejects.{u}
  dependence := eq_dep

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@slice_pairing.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.slice_pairing.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.PairingHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end PairingHelper

namespace FlatHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] (G : Factor κ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (x y : Fin 5 → ℝ),
    R.readout () () (‖WithLp.toLp 2 (G *ᵥ productVector x y)‖^2) ((x ⬝ᵥ x)*(y ⬝ᵥ y))

private theorem rejects : ¬ arena.{u}.Law (changedScalar (fun x y => x = y + 1)) := by
  intro h
  have bad := h factor.{u} preserves_product.{u} e0 e0
  change ‖WithLp.toLp 2 (factor.{u} *ᵥ productVector e0 e0)‖^2 =
    (e0 ⬝ᵥ e0)*(e0 ⬝ᵥ e0) + 1 at bad
  rw [flat_norm_lp factor.{u} preserves_product.{u}, e0_norm] at bad
  norm_num at bad

def helperSource : Registration arena (type_of% @flat_norm_lp.{u}) where
  actual := realize signature (fun _ _ => EqR) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@flat_norm_lp.{u}, changedScalar (fun x y => x = y + 1), rejects.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ => EqR) (fun e => nomatch e)) (changedScalar (fun x y => x = y + 1)) rejects.{u}
  dependence := eq_dep

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@flat_norm_lp.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.flat_norm_lp.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.FlatHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => EqR) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end FlatHelper

namespace SquaredHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] (G : Factor κ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (w : EuclideanSpace ℝ κ) (_hw : ‖w‖ = 1)
    (x y : Fin 5 → ℝ),
    R.readout () () ((x ⬝ᵥ (gramSlice G w *ᵥ y)) ^ 2) ((x ⬝ᵥ x) * (y ⬝ᵥ y))

private theorem rejects : ¬ arena.{u}.Law (changedScalar (· < ·)) := by
  intro h
  let w := EuclideanSpace.basisFun Witness.{u} ℝ (ULift.up (.inl ()))
  have bad := h factor.{u} preserves_product.{u} w one_basis_norm.{u} 0 e0
  change ((0 : Fin 5 → ℝ) ⬝ᵥ (gramSlice factor.{u} w *ᵥ e0))^2 <
    ((0 : Fin 5 → ℝ) ⬝ᵥ 0) * (e0 ⬝ᵥ e0) at bad
  norm_num at bad

def helperSource : Registration arena (type_of% @squared_slice_pairing.{u}) where
  actual := realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@squared_slice_pairing.{u}, changedScalar (· < ·), rejects.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)) (changedScalar (· < ·)) rejects.{u}
  dependence := dependence

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squared_slice_pairing.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.squared_slice_pairing.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.SquaredHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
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

#print axioms helperAudit

end SquaredHelper

namespace BesselHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] (G : Factor κ)
    (w : Fin 2 → EuclideanSpace ℝ κ) (_hw : Orthonormal ℝ w)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x)*(y ⬝ᵥ y)) (v : Fin 5 → ℝ) (_hv : v ⬝ᵥ v = 1),
    R.readout () () ((v ⬝ᵥ (gramSlice G (w 0) *ᵥ v))^2 +
      (v ⬝ᵥ (gramSlice G (w 1) *ᵥ v))^2) 1

private theorem rejects : ¬ arena.{u}.Law (changedScalar (· > ·)) := by
  intro h
  let w := EuclideanSpace.basisFun Witness.{u} ℝ ∘ twoIndices.{u}
  have hw : Orthonormal ℝ w :=
    (EuclideanSpace.basisFun Witness.{u} ℝ).orthonormal.comp _ twoIndices_injective.{u}
  exact (not_lt_of_ge (bessel_slice factor.{u} w hw preserves_product.{u} e0 e0_norm))
    (h factor.{u} w hw preserves_product.{u} e0 e0_norm)

def helperSource : Registration arena (type_of% @bessel_slice.{u}) where
  actual := realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@bessel_slice.{u}, changedScalar (· > ·), rejects.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)) (changedScalar (· > ·)) rejects.{u}
  dependence := dependence

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bessel_slice.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.bessel_slice.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.BesselHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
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

#print axioms helperAudit

end BesselHelper

namespace AlignedHelper
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (G : Factor κ)
    (hC : (G * Gᵀ).IsHermitian) (hk : 5 ≤ Fintype.card κ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    ∃ (H : Factor κ) (u v y : EuclideanSpace ℝ κ) (α β : ℝ) (d : Fin 5 → ℝ),
      let w := α • u + β • v
      (∀ x z, (H *ᵥ productVector x z) ⬝ᵥ (H *ᵥ productVector x z) =
        (x ⬝ᵥ x) * (z ⬝ᵥ z)) ∧
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      (H * Hᵀ).toEuclideanLin u = hC.eigenvalues₀ ⟨0, by omega⟩ • u ∧
      (H * Hᵀ).toEuclideanLin v = hC.eigenvalues₀ ⟨1, by omega⟩ • v ∧
      ‖w‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪w, y⟫ = 0 ∧
      gramSlice H w = diagonal d ∧ (∀ j, 0 ≤ d j) ∧ d (Fin.last 4) = 0 ∧
      R.readout () () (hC.eigenvalues₀ ⟨4, by omega⟩)
        (2 + energy (symmetricPart (gramSlice H y)))

private theorem rejects : ¬ arena.{u}.Law (changedScalar (fun _ y => y < 2)) := by
  intro h
  obtain ⟨H, _, _, y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bad⟩ :=
    h factor.{u} factor_covariance_hermitian.{u} (by rw [witness_card]; decide)
      preserves_product.{u}
  change 2 + energy (symmetricPart (gramSlice H y)) < 2 at bad
  have hnonneg : 0 ≤ energy (symmetricPart (gramSlice H y)) := by
    unfold energy
    positivity
  linarith

def helperSource : Registration arena (type_of% @exists_aligned_fifth_border_data.{u}) where
  actual := realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@exists_aligned_fifth_border_data.{u}, changedScalar (fun _ y => y < 2), rejects.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)) (changedScalar (fun _ y => y < 2)) rejects.{u}
  dependence := dependence

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_aligned_fifth_border_data.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.Internal.exists_aligned_fifth_border_data.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.AlignedHelper.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms helperAudit

end AlignedHelper

namespace ContractingTrace

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] (T : Factor κ)
    (_hpair : ∀ (w : EuclideanSpace ℝ κ), ‖w‖ = 1 → ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (gramSlice T w *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (_hk : 2 ≤ Fintype.card κ),
    R.readout () () (T * Tᵀ).trace (4 * (Fintype.card κ : ℝ) + 1)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hpair (w : EuclideanSpace ℝ (ULift.{u} (Fin 2))) (_hw : ‖w‖ = 1)
      (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ (gramSlice (0 : Factor (ULift.{u} (Fin 2))) w *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
    have hzero : gramSlice (0 : Factor (ULift.{u} (Fin 2))) w =
        (0 : Matrix (Fin 5) (Fin 5) ℝ) := by
      ext i j
      change (∑ k : ULift.{u} (Fin 2), w k * (0 : ℝ)) = 0
      simp
    simpa [hzero] using mul_nonneg hx hy
  exact h (0 : Factor (ULift.{u} (Fin 2))) hpair (by simp)

def helperSource : Registration arena (type_of% @contraction_slice_covariance_trace_le.{u}) where
  actual := realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@contraction_slice_covariance_trace_le.{u}, rejected, rejected_law.{u}⟩
  sensitivity := oneRole arena.Law (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)) (rejected) rejected_law.{u}
  dependence := dependence

def helperAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@contraction_slice_covariance_trace_le.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.contraction_slice_covariance_trace_le.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum.ContractingTrace.helperSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨helperSource.{u}⟩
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
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ContractingTrace

end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLeadingSpectrum
