import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
  (five_by_five_tail_prefix_bounds raw_flat_five_by_five_prefix_six_improved)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section
universe u

private abbrev Input := Fin 5
private abbrev Factor (ρ : Type u) := Matrix ρ (Input × Input) ℝ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

/-- The order relation is applied to the actual covariance prefix sums
and the two bounds written in the source proposition. -/
def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) le_rfl
  norm_num at hbad

/-- The joint-coordinate identity has the full product norm law. -/
private abbrev Witness := ULift.{u} (Input × Input)

private def factor : Factor Witness.{u} :=
  fun i j => (1 : Matrix (Input × Input) (Input × Input) ℝ) i.down j

private theorem factor_mulVec (z : Input × Input → ℝ) (i : Witness.{u}) :
    (factor.{u} *ᵥ z) i = z i.down := by
  simp [factor, Matrix.mulVec, dotProduct, Matrix.one_apply]

private theorem preserves_product (x y : Input → ℝ) :
    let z := factor.{u} *ᵥ productVector x y
    z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  dsimp only
  rw [dotProduct, ← (Equiv.ulift : Witness.{u} ≃ Input × Input).symm.sum_comp]
  simp only [factor_mulVec, Equiv.ulift_symm_apply, productVector,
    Fintype.sum_prod_type, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem witness_card : 7 ≤ Fintype.card Witness.{u} := by
  simp [Witness]

private theorem factor_covariance_hermitian : (factor.{u} * factorᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self factor.{u}

namespace Prefix6

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (hC : (G * Gᵀ).IsHermitian)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card ρ),
    R.readout () () (∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (show 6 ≤ Fintype.card ρ by omega) i)) 22 ∧
    (∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)) ≤ 23

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact (h factor.{u} factor_covariance_hermitian.{u} preserves_product.{u} witness_card.{u}).1

def source : Registration arena (type_of% @five_by_five_tail_prefix_bounds.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@five_by_five_tail_prefix_bounds.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_by_five_tail_prefix_bounds.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds.prefix6_audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.Prefix6.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Prefix6

namespace Prefix7

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ρ : Type u} [Fintype ρ] [DecidableEq ρ] (G : Factor ρ)
    (hC : (G * Gᵀ).IsHermitian)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card ρ),
    (∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (show 6 ≤ Fintype.card ρ by omega) i)) ≤ 22 ∧
    R.readout () () (∑ i : Fin 7, hC.eigenvalues₀ (Fin.castLE hk i)) 23

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact (h factor.{u} factor_covariance_hermitian.{u} preserves_product.{u} witness_card.{u}).2

def source : Registration arena (type_of% @five_by_five_tail_prefix_bounds.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@five_by_five_tail_prefix_bounds.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_by_five_tail_prefix_bounds.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.five_by_five_tail_prefix_bounds.prefix7_audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.Prefix7.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Prefix7

end

namespace ImprovedRawPrefix6

private abbrev RawGram := Matrix (Input × Input) (Input × Input) ℝ

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (C : RawGram) (hC : C.PosSemidef),
    (∀ x y, productVector x y ⬝ᵥ (C *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) →
    R.readout () () (∑ i : Fin 6, hC.isHermitian.eigenvalues₀ (Fin.castLE (by decide) i))
      (12 + 4 * Real.sqrt 6) ∧ 12 + 4 * Real.sqrt 6 < 22

/-- The identity Gram has exact product readouts. -/
theorem identity_flat (x y : Input → ℝ) :
    productVector x y ⬝ᵥ ((1 : RawGram) *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h 1 Matrix.PosSemidef.one identity_flat).1

def source : Registration arena (type_of% @raw_flat_five_by_five_prefix_six_improved) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨raw_flat_five_by_five_prefix_six_improved, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_flat_five_by_five_prefix_six_improved) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.raw_flat_five_by_five_prefix_six_improved.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.ImprovedRawPrefix6.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ImprovedRawPrefix6

namespace SixthTailOperatorCap

universe u

open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
  (five_by_five_sixth_tail_compression_data)

noncomputable section

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {κ : Type u} [Fintype κ] [DecidableEq κ]
    (G : Factor κ) (hC : (G * Gᵀ).IsHermitian)
    (_hflat : ∀ x y, (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) =
      (x ⬝ᵥ x) * (y ⬝ᵥ y)) (hk : 7 ≤ Fintype.card κ)
    (t : ℝ) (_ht : 0 ≤ t) (_hfrom7 : hC.eigenvalues₀ (Fin.castLE hk (Fin.last 6)) ≤ t),
    let p₆ := ∑ i : Fin 6, hC.eigenvalues₀ (Fin.castLE (by omega) i)
    ∃ (M : Factor κ) (w : Fin 3 → EuclideanSpace ℝ (Input × Input))
      (z : EuclideanSpace ℝ (Input × Input)),
      Orthonormal ℝ w ∧ ‖z‖ = 1 ∧ (∀ i, ‖M.toEuclideanLin (w i)‖ = 1) ∧
      ‖M.toEuclideanLin z‖ = 1 ∧ (M * Mᵀ).trace ≤ 3 + (22 - p₆) ∧
      R.readout () () (‖M‖ ^ 2) t ∧ (∑ i, ⟪w i, z⟫_ℝ ^ 2) ≤ 1 / 3

private def tightened : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y / 2) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.{u}.Law tightened := by
  intro h
  classical
  let j : Fin (Fintype.card Witness.{u}) := Fin.castLE witness_card.{u} (Fin.last 6)
  let e : Fin (Fintype.card Witness.{u}) ≃ Witness.{u} := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hId : factor.{u} * factorᵀ = 1 := by
    ext i j
    change (factor.{u} *ᵥ (fun k => factor.{u} j k)) i =
      (1 : Matrix Witness.{u} Witness.{u} ℝ) i j
    rw [factor_mulVec]
    change (1 : Matrix (Input × Input) (Input × Input) ℝ) j.down i.down =
      (1 : Matrix Witness.{u} Witness.{u} ℝ) i j
    simp [Matrix.one_apply, eq_comm]
  have hSpectrum : spectrum ℝ (factor.{u} * factorᵀ) = ({1} : Set ℝ) := by
    rw [hId, spectrum.one_eq]
  have hEig := factor_covariance_hermitian.{u}.eigenvalues_mem_spectrum_real (e j)
  rw [hSpectrum, Set.mem_singleton_iff] at hEig
  have hFrom : factor_covariance_hermitian.{u}.eigenvalues₀ j ≤ 1 := by
    have heq : factor_covariance_hermitian.{u}.eigenvalues₀ (e.symm (e j)) = 1 := hEig
    simpa only [Equiv.symm_apply_apply] using le_of_eq heq
  obtain ⟨M, w, z, _, hz, _, hzM, _, hOp, _⟩ :=
    h factor.{u} factor_covariance_hermitian.{u} preserves_product.{u}
      witness_card.{u} 1 zero_le_one hFrom
  change ‖M‖ ^ 2 ≤ (1 : ℝ) / 2 at hOp
  have hm : ‖M.toEuclideanLin z‖ ≤ ‖M‖ * ‖z‖ := M.l2_opNorm_mulVec z
  rw [hzM, hz, mul_one] at hm
  nlinarith only [hm, hOp, sq_nonneg (‖M‖ - 1)]

def source : Registration arena (type_of% @five_by_five_sixth_tail_compression_data.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@five_by_five_sixth_tail_compression_data.{u}, tightened, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual tightened rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@five_by_five_sixth_tail_compression_data.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.five_by_five_sixth_tail_compression_data.operatorCap_audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum.SixthTailOperatorCap.source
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
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end SixthTailOperatorCap

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveTailSpectrum
