import D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix LeanInformationAudit
open scoped BigOperators Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment
  (Direction direction average_quadratic_mul retained_energy_estimate_of_skewProjection)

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

end

end Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment

#print axioms Reg.D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveRetainedMoment.audit
