import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix LeanInformationAudit
open scoped BigOperators Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
  (Direction direction average_quadratic_mul retained_energy_estimate_of_skewProjection
    pointwise_gram_with_test_defect_of_aligned_pencil retained_energy_estimate_with_test_defect
    retained_energy_estimate_with_trace_deficit_of_aligned_pencil)

namespace Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment

noncomputable section

private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature M4 (fun _ => M4) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ A B => (∑ d : Direction, (direction d ⬝ᵥ (A *ᵥ direction d)) *
      (direction d ⬝ᵥ (B *ᵥ direction d))) / 12)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ A B : M4, R.readout () A B =
    (A.trace * B.trace + (∑ i, ∑ j, A i j * B i j) +
      (∑ i, ∑ j, A i j * B j i)) / 24

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 0 0
  norm_num [rejected, realize] at hz

private theorem state_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(1 : M4), (0 : M4), (1 : M4), ?_⟩
  intro he
  change actual.readout () 1 0 = actual.readout () 1 1 at he
  have h0 := average_quadratic_mul (1 : M4) 0
  have h1 := average_quadratic_mul (1 : M4) 1
  change actual.readout () 1 0 = _ at h0
  change actual.readout () 1 1 = _ at h1
  rw [h0, h1] at he
  norm_num [Matrix.one_apply, Fin.sum_univ_four] at he

def source : Registration arena (type_of% @average_quadratic_mul) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@average_quadratic_mul, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := state_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@average_quadratic_mul) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.average_quadratic_mul.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ A B => (∑ d : Direction, (direction d ⬝ᵥ (A *ᵥ direction d)) *
      (direction d ⬝ᵥ (B *ᵥ direction d))) / 12)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

local notation "F[" A "]" => Matrix.trace (Matrix.transpose A * A)
local notation "K[" A "]" => ((1 / 2 : ℝ) • (A - Matrix.transpose A))
local notation "Q[" A "," d "]" => ((A *ᵥ direction d) ⬝ᵥ (A *ᵥ direction d))
local notation "R[" A "," T "," d "]" => ((A *ᵥ direction d) ⬝ᵥ (T *ᵥ direction d))

private abbrev estimateSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => M4) (fun _ => ℝ)

private def estimateActual : Realization estimateSignature :=
  realize estimateSignature (fun _ _ T => F[T]) (fun e => nomatch e)

private def estimateRejected : Realization estimateSignature :=
  realize estimateSignature (fun _ _ _ => -10) (fun e => nomatch e)

private abbrev estimateArena : Arena where
  signature := estimateSignature
  Law r := ∀ (D U J T : M4) (ε q t : ℝ),
    0 < t → Jᵀ = -J → Jᵀ * J = 1 →
    (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0 →
    8 - F[D] - F[U] ≤ ε →
    (∀ d, R[D,T,d] ^ 2 + R[U,T,d] ^ 2 ≤ 2 - Q[D,d] - Q[U,d]) →
    (∀ d,
      ((direction d - D *ᵥ direction d) ⬝ᵥ (direction d - D *ᵥ direction d)) +
        ((J *ᵥ direction d - U *ᵥ direction d) ⬝ᵥ
          (J *ᵥ direction d - U *ᵥ direction d)) ≤ q) →
    (1 - 3 * (1 + 1 / t) * q) * r.readout () () T +
      (T.trace ^ 2 + (Jᵀ * T).trace ^ 2) / 2 ≤ 3 * (1 + t) * ε

private def witnessJ : M4 :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private theorem estimate_rejected_law : ¬ estimateArena.Law estimateRejected := by
  intro h
  have hJ : witnessJᵀ = -witnessJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [witnessJ]
  have hIso : witnessJᵀ * witnessJ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessJ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  let error (d : Direction) : ℝ :=
    (direction d ⬝ᵥ direction d) + Q[witnessJ,d]
  have hNonneg (d : Direction) : 0 ≤ error d := by
    unfold error dotProduct
    exact add_nonneg
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (direction d i))
      (Finset.sum_nonneg fun i _ => mul_self_nonneg ((witnessJ *ᵥ direction d) i))
  let q : ℝ := 1 + ∑ d, error d
  have hq : 1 ≤ q := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => hNonneg d)
  have hBound (d : Direction) : error d ≤ q := by
    calc
      error d ≤ ∑ e, error e :=
        Finset.single_le_sum (fun e _ => hNonneg e) (Finset.mem_univ d)
      _ ≤ q := by dsimp [q]; linarith
  -- The zero blocks satisfy the Gram premises, and q bounds their errors.
  have hFalse := h 0 0 witnessJ 0 8 q 1 (by norm_num) hJ hIso
    (by simp) (by norm_num) (by intro d; norm_num)
    (by intro d; simpa only [Matrix.zero_mulVec, sub_zero] using hBound d)
  change (1 - 3 * (1 + 1 / (1 : ℝ)) * q) * (-10) +
    ((0 : M4).trace ^ 2 + (witnessJᵀ * (0 : M4)).trace ^ 2) / 2 ≤
      3 * (1 + (1 : ℝ)) * 8 at hFalse
  norm_num at hFalse
  linarith only [hq, hFalse]

private theorem estimate_dependence : ObservationalDependence estimateSignature estimateActual := by
  intro role
  cases role
  refine ⟨(), (0 : M4), (1 : M4), ?_⟩
  change F[(0 : M4)] ≠ F[(1 : M4)]
  norm_num [Matrix.trace_one]

private def estimateSource :
    Registration estimateArena (type_of% @retained_energy_estimate_of_skewProjection) where
  actual := estimateActual
  bridge := Iff.rfl
  variation :=
    ⟨@retained_energy_estimate_of_skewProjection, estimateRejected, estimate_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    estimateArena.Law estimateActual estimateRejected estimate_rejected_law
  dependence := estimate_dependence

/-- The retained energy of the fourth matrix is the observed operand of the estimate. -/
def estimateAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retained_energy_estimate_of_skewProjection) (Realization estimateSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.retained_energy_estimate_of_skewProjection.audit
  realizationName := ``estimateSource
  realizationSource := none
  generated := false
  arena := .source ⟨estimateArena⟩
  objectArena := .source ⟨estimateArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source estimateArena ⟨estimateSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize estimateSignature (fun _ _ T => F[T]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Cross the seven inputs and seven hypotheses, then select the energy factor.
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev Coeff := Fin 5 → ℝ
private abbrev BlockIndex := Fin 4 ⊕ Unit
private abbrev Pencil := Coeff →ₗ[ℝ] Matrix BlockIndex BlockIndex ℝ

local notation "block[" A "," z "]" => Matrix.toBlocks₁₁ (A z)
local notation "δ[" D "," U "," d "]" => (2 - Q[D,d] - Q[U,d])

private abbrev gramSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Direction, Coeff)
    (fun _ => Pencil) (fun _ => ℝ)

private def gramActual : Realization gramSignature :=
  realize gramSignature (fun _ p A => Q[block[A,p.2],p.1]) (fun e => nomatch e)

private def gramRejected : Realization gramSignature :=
  realize gramSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev gramArena : Arena where
  signature := gramSignature
  Law r := ∀ (d : Direction) (c : Coeff) (A : Pencil),
    (∀ z y, (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y)) →
    ∀ (a b : Coeff), a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → c ⬝ᵥ c = 1 →
    a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 →
    R[block[A,a],block[A,c],d] ^ 2 + R[block[A,b],block[A,c],d] ^ 2 ≤
      δ[block[A,a],block[A,b],d] * (1 - r.readout () ⟨d, c⟩ A)

private def testDirection : Direction := (⟨(0, 1), by decide⟩, true)
private def testCoeff : Coeff := ![1, 0, 0, 0, 0]
private def sourceCoeff : Coeff := ![0, 1, 0, 0, 0]

private theorem test_unit : testCoeff ⬝ᵥ testCoeff = 1 := by
  norm_num [dotProduct, testCoeff, Fin.sum_univ_succ]

private theorem source_unit : sourceCoeff ⬝ᵥ sourceCoeff = 1 := by
  norm_num [dotProduct, sourceCoeff, Fin.sum_univ_succ]

private theorem source_test_orthogonal : sourceCoeff ⬝ᵥ testCoeff = 0 := by
  norm_num [dotProduct, sourceCoeff, testCoeff, Fin.sum_univ_succ]

private theorem zero_cap (z : Coeff) (y : BlockIndex → ℝ) :
    ((0 : Pencil) z *ᵥ y) ⬝ᵥ ((0 : Pencil) z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y) := by
  simp only [LinearMap.zero_apply, Matrix.zero_mulVec, zero_dotProduct]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem zero_block : Matrix.toBlocks₁₁ (0 : Matrix BlockIndex BlockIndex ℝ) = (0 : M4) := by
  ext i j
  rfl

private def testPencil : Pencil where
  toFun z := z 0 • 1
  map_add' z w := by simp [add_smul]
  map_smul' r z := by simp [mul_smul]

private theorem test_block : block[testPencil,testCoeff] = (1 : M4) := by
  have h : testPencil testCoeff = 1 := by
    change (1 : ℝ) • (1 : Matrix BlockIndex BlockIndex ℝ) = 1
    exact one_smul _ _
  rw [h]
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

private theorem gram_rejected_law : ¬ gramArena.Law gramRejected := by
  intro h
  have bad := h testDirection testCoeff 0 zero_cap sourceCoeff sourceCoeff
    source_unit source_unit test_unit source_test_orthogonal source_test_orthogonal
  norm_num [zero_block, gramRejected, realize] at bad

private theorem gram_dependence : ObservationalDependence gramSignature gramActual := by
  intro role
  cases role
  refine ⟨⟨testDirection, testCoeff⟩, 0, testPencil, ?_⟩
  change Q[block[(0 : Pencil),testCoeff],testDirection] ≠
    Q[block[testPencil,testCoeff],testDirection]
  rw [LinearMap.zero_apply, zero_block, test_block, zero_mulVec, one_mulVec, zero_dotProduct]
  have h : direction testDirection (0 : Fin 4) = 1 / Real.sqrt 2 := by
    change (((1 : ℤ) : ℝ) / Real.sqrt 2) = _
    norm_num
  have hn : direction testDirection 0 ≠ 0 := by rw [h]; positivity
  apply ne_of_lt
  exact (mul_self_pos.mpr hn).trans_le
    (Finset.single_le_sum (fun i _ => mul_self_nonneg (direction testDirection i))
      (Finset.mem_univ (0 : Fin 4)))

private abbrev mixedArena : Arena where
  signature := estimateSignature
  Law r := ∀ (D U J T : M4) (ε q t : ℝ),
    0 < t → Jᵀ = -J → Jᵀ * J = 1 →
    (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0 →
    8 - F[D] - F[U] ≤ ε →
    (∀ d, R[D,T,d] ^ 2 + R[U,T,d] ^ 2 ≤ δ[D,U,d] * (1 - Q[T,d])) →
    (∀ d,
      ((direction d - D *ᵥ direction d) ⬝ᵥ (direction d - D *ᵥ direction d)) +
        ((J *ᵥ direction d - U *ᵥ direction d) ⬝ᵥ
          (J *ᵥ direction d - U *ᵥ direction d)) ≤ q) →
    (1 - 3 * (1 + 1 / t) * q) * r.readout () () T +
      (T.trace ^ 2 + (Jᵀ * T).trace ^ 2) / 2 +
      (1 + t) * (∑ d : Direction, δ[D,U,d] * Q[T,d]) ≤ 3 * (1 + t) * ε

private theorem witness_skew : witnessJᵀ = -witnessJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessJ]

private theorem witness_iso : witnessJᵀ * witnessJ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witnessJ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

private def witnessError (d : Direction) : ℝ :=
  (direction d ⬝ᵥ direction d) + Q[witnessJ,d]

private def witnessQ : ℝ := 3 + ∑ d, witnessError d

private theorem witness_error_nonneg (d : Direction) : 0 ≤ witnessError d :=
  add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private theorem witness_q_ge : 3 ≤ witnessQ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun d _ => witness_error_nonneg d)

private theorem witness_error_le (d : Direction) : witnessError d ≤ witnessQ := by
  have h := Finset.single_le_sum (fun e _ => witness_error_nonneg e) (Finset.mem_univ d)
  unfold witnessQ
  linarith only [h]

private theorem mixed_rejected_law : ¬ mixedArena.Law estimateRejected := by
  intro h
  have bad := h 0 0 witnessJ 0 8 witnessQ 1 (by norm_num) witness_skew witness_iso
    (by simp) (by norm_num) (by intro d; norm_num)
    (by intro d; simpa only [Matrix.zero_mulVec, sub_zero, witnessError] using witness_error_le d)
  norm_num [estimateRejected, realize] at bad
  linarith only [bad, witness_q_ge]

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Coeff (fun _ => Pencil) (fun _ => ℝ)

private def scalarActual : Realization scalarSignature :=
  realize scalarSignature (fun _ c A => F[block[A,c]]) (fun e => nomatch e)

private def scalarRejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => -10) (fun e => nomatch e)

private abbrev scalarArena : Arena where
  signature := scalarSignature
  Law r := ∀ (c : Coeff) (A : Pencil),
    (∀ z y, (A z *ᵥ y) ⬝ᵥ (A z *ᵥ y) ≤ (z ⬝ᵥ z) * (y ⬝ᵥ y)) →
    ∀ (a b : Coeff), a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → c ⬝ᵥ c = 1 →
    a ⬝ᵥ c = 0 → b ⬝ᵥ c = 0 →
    ∀ (J : M4) (ε q t : ℝ), 0 < t → Jᵀ = -J → Jᵀ * J = 1 →
    (let T := block[A,c]; (1 / 2 : ℝ) • (K[T] + J * K[T] * J) = 0) →
    8 - F[block[A,a]] - F[block[A,b]] ≤ ε →
    (∀ d,
      ((direction d - block[A,a] *ᵥ direction d) ⬝ᵥ
        (direction d - block[A,a] *ᵥ direction d)) +
      ((J *ᵥ direction d - block[A,b] *ᵥ direction d) ⬝ᵥ
        (J *ᵥ direction d - block[A,b] *ᵥ direction d)) ≤ q) →
    (1 - 3 * (1 + 1 / t) * q + (1 + t) * (8 - F[block[A,a]] - F[block[A,b]]) / 2) *
      r.readout () c A +
      ((block[A,c]).trace ^ 2 + (Jᵀ * block[A,c]).trace ^ 2) / 2 ≤ 3 * (1 + t) * ε

private theorem scalar_rejected_law : ¬ scalarArena.Law scalarRejected := by
  intro h
  have bad := h testCoeff 0 zero_cap sourceCoeff sourceCoeff source_unit source_unit test_unit
    source_test_orthogonal source_test_orthogonal witnessJ 8 witnessQ 1 (by norm_num)
    witness_skew witness_iso (by simp [zero_block]) (by norm_num [zero_block])
    (by intro d; simpa only [LinearMap.zero_apply, zero_block, Matrix.zero_mulVec, sub_zero, witnessError]
          using witness_error_le d)
  norm_num [scalarRejected, realize, zero_block] at bad
  linarith only [bad, witness_q_ge]

private theorem scalar_dependence : ObservationalDependence scalarSignature scalarActual := by
  intro role
  cases role
  refine ⟨testCoeff, 0, testPencil, ?_⟩
  change F[block[(0 : Pencil),testCoeff]] ≠ F[block[testPencil,testCoeff]]
  norm_num [zero_block, test_block, Matrix.trace_one]

private def gramSource : Registration gramArena (type_of% @pointwise_gram_with_test_defect_of_aligned_pencil) where
  actual := gramActual
  bridge := Iff.rfl
  variation := ⟨@pointwise_gram_with_test_defect_of_aligned_pencil, gramRejected, gram_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    gramArena.Law gramActual gramRejected gram_rejected_law
  dependence := gram_dependence

def gramAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pointwise_gram_with_test_defect_of_aligned_pencil) (Realization gramSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.pointwise_gram_with_test_defect_of_aligned_pencil.audit
  realizationName := ``gramSource
  realizationSource := none
  generated := false
  arena := .source ⟨gramArena⟩
  objectArena := .source ⟨gramArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gramArena ⟨gramSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gramSignature (fun _ p A => Q[block[A,p.2],p.1]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def mixedSource : Registration mixedArena (type_of% @retained_energy_estimate_with_test_defect) where
  actual := estimateActual
  bridge := Iff.rfl
  variation := ⟨@retained_energy_estimate_with_test_defect, estimateRejected, mixed_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    mixedArena.Law estimateActual estimateRejected mixed_rejected_law
  dependence := estimate_dependence

def mixedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retained_energy_estimate_with_test_defect) (Realization estimateSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.retained_energy_estimate_with_test_defect.audit
  realizationName := ``mixedSource
  realizationSource := none
  generated := false
  arena := .source ⟨mixedArena⟩
  objectArena := .source ⟨mixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mixedArena ⟨mixedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize estimateSignature (fun _ _ T => F[T]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn",
        "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def scalarSource : Registration scalarArena (type_of% @retained_energy_estimate_with_trace_deficit_of_aligned_pencil) where
  actual := scalarActual
  bridge := Iff.rfl
  variation := ⟨@retained_energy_estimate_with_trace_deficit_of_aligned_pencil, scalarRejected, scalar_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scalarArena.Law scalarActual scalarRejected scalar_rejected_law
  dependence := scalar_dependence

def scalarAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@retained_energy_estimate_with_trace_deficit_of_aligned_pencil) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.retained_energy_estimate_with_trace_deficit_of_aligned_pencil.audit
  realizationName := ``scalarSource
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena⟩
  objectArena := .source ⟨scalarArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarArena ⟨scalarSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ c A => F[block[A,c]]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
  (signed_fourth_moment_projector)
section

private abbrev SignedMatrix := Matrix (Fin 5) (Fin 5) ℝ
private abbrev SignedFrame := Matrix (Fin 5) (Fin 4) ℝ
private abbrev SignedCoordinates := Σ _ : SignedMatrix, Σ _ : SignedMatrix, SignedMatrix

private abbrev signedSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature SignedCoordinates
    (fun _ => SignedFrame) (fun _ => ℝ)

private def signedReadout (p : SignedCoordinates) (V : SignedFrame) : ℝ :=
  let P := p.1
  let H := p.2.1
  let K := p.2.2
  let R := V * Vᵀ
  let B := fun A C : SignedMatrix =>
    (R * A * R).trace * (R * C * R).trace + 2 * (R * A * R * C * R).trace
  let L := 1 - P * P
  let T := H * K - K * H
  let M := (1 / 2 : ℝ) • (P * H + H * P)
  let N := (1 / 2 : ℝ) • (P * K - K * P)
  2 * B M N + B L T

private def signedActual : Realization signedSignature :=
  realize signedSignature (fun _ => signedReadout) (fun e => nomatch e)

private def signedRejected : Realization signedSignature :=
  realize signedSignature (fun _ _ _ => 25) (fun e => nomatch e)

private abbrev signedArena : Arena where
  signature := signedSignature
  Law r := ∀ (P H K : SignedMatrix) (_ : Pᵀ = P) (_ : Hᵀ = H) (_ : Kᵀ = -K)
    (_ : ∀ x y : Fin 5 → ℝ,
      (x ⬝ᵥ (P *ᵥ y)) ^ 2 + (x ⬝ᵥ ((H + K) *ᵥ y)) ^ 2 ≤
        (x ⬝ᵥ x) * (y ⬝ᵥ y))
    (V : SignedFrame) (_ : Vᵀ * V = 1),
    let R := V * Vᵀ
    let B := fun A C : SignedMatrix =>
      (R * A * R).trace * (R * C * R).trace + 2 * (R * A * R * C * R).trace
    let L := 1 - P * P
    let S := 1 - H * H - Kᵀ * K
    -- Keep the source let for structural reconstruction of the law.
    let _T := H * K - K * H
    let M := (1 / 2 : ℝ) • (P * H + H * P)
    let N := (1 / 2 : ℝ) • (P * K - K * P)
    B M M + B N N + |r.readout () ⟨P, H, K⟩ V| ≤ B L S

private def signedWitnessFrame : SignedFrame :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

private def signedWitnessDiagonal : Fin 5 → ℝ := ![1, 1, 1, 1, 0]

private theorem signedWitnessFrame_iso : signedWitnessFrameᵀ * signedWitnessFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedWitnessFrame, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]

private theorem signedWitnessFrame_proj :
    signedWitnessFrame * signedWitnessFrameᵀ = diagonal signedWitnessDiagonal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedWitnessFrame, signedWitnessDiagonal, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.diagonal_apply]

private theorem signed_rejected_law : ¬ signedArena.Law signedRejected := by
  intro h
  have hcap (x y : Fin 5 → ℝ) :
      (x ⬝ᵥ ((0 : SignedMatrix) *ᵥ y)) ^ 2 +
        (x ⬝ᵥ (((0 : SignedMatrix) + 0) *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [add_zero, Matrix.zero_mulVec, dotProduct_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hz := h 0 0 0 (by simp) (by simp) (by simp) hcap
    signedWitnessFrame signedWitnessFrame_iso
  norm_num [signedRejected, realize, signedWitnessFrame_proj, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, signedWitnessDiagonal, Fin.sum_univ_five] at hz

private def signedWitnessH : SignedMatrix :=
  !![0, 0, 0, 0, 1 / 2;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     1 / 2, 0, 0, 0, 0]

private def signedWitnessK : SignedMatrix :=
  !![0, 0, 0, 0, -(1 / 2);
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     1 / 2, 0, 0, 0, 0]

private theorem signedWitness_commutator :
    signedWitnessH * signedWitnessK - signedWitnessK * signedWitnessH =
      diagonal ![1 / 2, 0, 0, 0, -(1 / 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedWitnessH, signedWitnessK, Matrix.mul_apply, Fin.sum_univ_five,
      Matrix.diagonal_apply]

private def signedOtherFrame : SignedFrame :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private theorem signedOtherFrame_proj :
    signedOtherFrame * signedOtherFrameᵀ = diagonal ![0, 1, 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedOtherFrame, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]

private theorem signed_dependence : ObservationalDependence signedSignature signedActual := by
  intro role
  cases role
  refine ⟨⟨0, signedWitnessH, signedWitnessK⟩, signedWitnessFrame, signedOtherFrame, ?_⟩
  change signedReadout ⟨0, signedWitnessH, signedWitnessK⟩ signedWitnessFrame ≠
    signedReadout ⟨0, signedWitnessH, signedWitnessK⟩ signedOtherFrame
  norm_num [signedReadout, signedWitness_commutator, signedWitnessFrame_proj,
    signedOtherFrame_proj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    signedWitnessDiagonal, Fin.sum_univ_five]

private def signedSource :
    Registration signedArena (type_of% @signed_fourth_moment_projector) where
  actual := signedActual
  bridge := Iff.rfl
  variation := ⟨@signed_fourth_moment_projector, signedRejected, signed_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    signedArena.Law signedActual signedRejected signed_rejected_law
  dependence := signed_dependence

def signedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_fourth_moment_projector) (Realization signedSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.signed_fourth_moment_projector.audit
  realizationName := ``signedSource
  realizationSource := none
  generated := false
  arena := .source ⟨signedArena⟩
  objectArena := .source ⟨signedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signedArena ⟨signedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signedSignature (fun _ => signedReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- Cross the nine binders and seven lets to select the operand of abs.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment

#print axioms Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.audit
