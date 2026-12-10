import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
  (exists_fifth_eigenvalue_cell_deficits)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
noncomputable section
universe u

private abbrev J := Fin 5 × Fin 5

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ a => Real.sqrt a) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -10) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ J ℝ) (hC : (G * Gᵀ).IsHermitian)
    (hk : 5 ≤ Fintype.card κ)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)),
    let l₁ := hC.eigenvalues₀ ⟨0, by omega⟩
    let l₂ := hC.eigenvalues₀ ⟨1, by omega⟩
    let l₅ := hC.eigenvalues₀ ⟨4, by omega⟩
    ∃ a D : ℝ, 0 ≤ a ∧ a ≤ D ∧ D ≤ 4 - l₂ ∧
      l₁ * a ≤ (3 + l₁ - l₂) * (4 - l₂) ∧
      l₅ ≤ 3 + R.readout () () a + 2 * D / (1 + Real.sqrt (1 - a))

-- The same identity factor supplies an exact input in each universe.
private abbrev Index := ULift.{u} J

private def identityFactor : Matrix Index J ℝ :=
  fun i j => if i.down = j then 1 else 0

private theorem identity_mulVec (z : J → ℝ) :
    identityFactor.{u} *ᵥ z = fun i => z i.down := by
  ext i
  simp [identityFactor, Matrix.mulVec, dotProduct, ite_mul]

private theorem identity_flat (x y : Fin 5 → ℝ) :
    (identityFactor.{u} *ᵥ productVector x y) ⬝ᵥ (identityFactor.{u} *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [identity_mulVec]
  simp only [dotProduct, productVector]
  rw [Fintype.sum_equiv Equiv.ulift
    (fun i : Index.{u} => x i.down.1 * y i.down.2 * (x i.down.1 * y i.down.2))
    (fun i : J => x i.1 * y i.2 * (x i.1 * y i.2)) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem identity_covariance : identityFactor.{u} * identityFactorᵀ = (1 : Matrix Index Index ℝ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [identityFactor, Matrix.mul_apply]
  · simp [identityFactor, Matrix.mul_apply, h]

private theorem identity_hermitian : (identityFactor.{u} * identityFactorᵀ).IsHermitian := by
  rw [identity_covariance]
  exact Matrix.isHermitian_one

private theorem identity_card : 5 ≤ Fintype.card Index.{u} := by
  simp [Index, J, Fintype.card_prod]

private theorem one_eigenvalue {C : Matrix Index.{u} Index ℝ}
    (h : C.IsHermitian) (hOne : C = 1) (i : Fin (Fintype.card Index.{u})) :
    h.eigenvalues₀ i = 1 := by
  subst C
  have hx := h.roots_charpoly_eq_eigenvalues₀
  rw [Matrix.charpoly_one, Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C] at hx
  have hi : (RCLike.ofReal (h.eigenvalues₀ i) : ℝ)
      ∈ Multiset.map (RCLike.ofReal ∘ h.eigenvalues₀) Finset.univ.val :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [← hx] at hi
  simpa using hi

private theorem identity_eigenvalue (i : Fin (Fintype.card Index.{u})) :
    identity_hermitian.{u}.eigenvalues₀ i = 1 :=
  one_eigenvalue identity_hermitian identity_covariance i

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨a, D, _, _, hD, _, h₅⟩ :=
    h identityFactor.{u} identity_hermitian identity_card identity_flat
  change D ≤ 4 - identity_hermitian.{u}.eigenvalues₀ _ at hD
  change identity_hermitian.{u}.eigenvalues₀ _ ≤
    3 + (-10) + 2 * D / (1 + Real.sqrt (1 - a)) at h₅
  rw [identity_eigenvalue] at hD h₅
  have hden : 0 < 1 + Real.sqrt (1 - a) := by positivity
  have hfrac : 2 * D / (1 + Real.sqrt (1 - a)) ≤ 6 := by
    apply (div_le_iff₀ hden).2
    linarith [Real.sqrt_nonneg (1 - a)]
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 / 4 : ℝ), ?_⟩
  change Real.sqrt 0 ≠ Real.sqrt (1 / 4)
  rw [Real.sqrt_zero]
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 4)).ne

def source : Registration arena.{u} (type_of% @exists_fifth_eigenvalue_cell_deficits.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_fifth_eigenvalue_cell_deficits.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_fifth_eigenvalue_cell_deficits.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder.exists_fifth_eigenvalue_cell_deficits.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a => Real.sqrt a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private theorem identity_admits (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    let l₁ := identity_hermitian.{u}.eigenvalues₀ ⟨0, by simp [Index, J]⟩
    let l₂ := identity_hermitian.{u}.eigenvalues₀ ⟨1, by simp [Index, J]⟩
    let l₅ := identity_hermitian.{u}.eigenvalues₀ ⟨4, by simp [Index, J]⟩
    0 ≤ a ∧ a ≤ a ∧ a ≤ 4 - l₂ ∧
      l₁ * a ≤ (3 + l₁ - l₂) * (4 - l₂) ∧
      l₅ ≤ 3 + actual.readout () () a + 2 * a / (1 + Real.sqrt (1 - a)) := by
  dsimp only
  simp only [identity_eigenvalue, actual, realize]
  refine ⟨ha, le_rfl, by linarith, by linarith, ?_⟩
  have hfrac : 0 ≤ 2 * a / (1 + Real.sqrt (1 - a)) :=
    div_nonneg (by positivity) (by positivity)
  linarith [Real.sqrt_nonneg a]

example : actual.readout () () 0 = 0 := Real.sqrt_zero
example : actual.readout () () (1 / 4) = 1 / 2 := by
  change Real.sqrt (1 / 4) = 1 / 2
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

example := identity_admits.{0} 0 (by norm_num) (by norm_num)
example := identity_admits.{0} (1 / 4) (by norm_num) (by norm_num)

#print axioms audit
end
end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveFifthBorder
