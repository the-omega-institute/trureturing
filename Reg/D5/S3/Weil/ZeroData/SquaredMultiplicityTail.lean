import D5.S3.Weil.ZeroData.SquaredMultiplicityTail
import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-!
# A cutoff-dependent squared-multiplicity bound

The explicit tail bound gives a nonconstant upper readout. A zero upper
readout fails because the actual zeta-zero tail has positive mass.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Weil.ZeroData.SquaredMultiplicityTail

open scoped ENNReal

open _root_.D5.S3.Weil.ZeroSum
open _root_.D5.S3.Weil.ZeroData.SquaredMultiplicityTail
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ZeroData
    (fun _ => ℝ) (fun _ => ℝ≥0∞)

private def actual : Realization signature :=
  realize signature (fun _ _ K => ENNReal.ofReal (tailBound K)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (Z : ZeroData) (K : ℝ) (_hK : 4 ≤ K),
    squareTail Z K ≤ R.readout () Z K

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem positive_tail (Z : ZeroData) : 0 < squareTail Z 4 := by
  obtain ⟨k, hk⟩ := (Z.symmetricIndices 6).exists_notMem
  have hi : 4 < |(Z.zero k).im| := by
    by_contra h
    have him : |(Z.zero k).im| ≤ 4 := le_of_not_gt h
    have hre : |(Z.zero k).re - 1/2| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [(Z.zero_isNontrivial k).2.1, (Z.zero_isNontrivial k).2.2]
    apply hk
    rw [Z.mem_symmetricIndices]
    unfold ZeroData.gamma spectralParameter
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hn : ‖Z.zero k - ((1/2 : ℝ) : ℂ)‖ ≤
        |(Z.zero k).re - 1/2| + |(Z.zero k).im| := by
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero] using
        Complex.norm_le_abs_re_add_abs_im (Z.zero k - ((1/2 : ℝ) : ℂ))
    change ‖Z.zero k - ((1/2 : ℝ) : ℂ)‖ ≤ 6
    linarith
  have hz : Z.zero k ≠ 0 := by
    intro he
    have hp := (Z.zero_isNontrivial k).2.1
    simp [he] at hp
  have hp : 0 < squareTerm Z k :=
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (Z.multiplicity_pos k)))
      (Complex.normSq_pos.mpr hz)
  have hs : ENNReal.ofReal (squareTerm Z k) ≤ squareTail Z 4 := by
    have h := ENNReal.le_tsum (f := fun j =>
      ENNReal.ofReal (if (4:ℝ) < |(Z.zero j).im| then squareTerm Z j else 0)) k
    simpa only [squareTail, if_pos hi] using h
  exact (ENNReal.ofReal_pos.mpr hp).trans_le hs

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h zetaZeroData 4 le_rfl
  change squareTail zetaZeroData 4 ≤ 0 at hh
  exact (not_le_of_gt (positive_tail zetaZeroData)) hh

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨zetaZeroData, 4, 64, ?_⟩
  have hL : 1 ≤ Real.log (7:ℝ) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_three]
  have hM : Real.log (67:ℝ) ≤ 7 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 67)
      (by norm_num : (67:ℝ) ≤ 2^7)
    rw [Real.log_pow] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h h2
    linarith
  have hM0 : 0 ≤ Real.log (67:ℝ) := Real.log_nonneg (by norm_num)
  have hlo : 20480 ≤ tailBound 4 := by
    norm_num [tailBound]
    nlinarith [sq_nonneg (Real.log (7:ℝ)-1)]
  have hhi : tailBound 64 ≤ 16836 := by
    have hs : (Real.log (67:ℝ))^2 ≤ 49 := by
      calc
        (Real.log (67:ℝ))^2 ≤ (7:ℝ)^2 :=
          (sq_le_sq₀ hM0 (by norm_num : (0:ℝ) ≤ 7)).mpr hM
        _ = 49 := by norm_num
    norm_num [tailBound]
    nlinarith
  have hn : 0 ≤ tailBound 64 := by
    norm_num [tailBound]
    positivity
  intro he
  have hh := congrArg ENNReal.toReal he
  change (ENNReal.ofReal (tailBound 4)).toReal =
    (ENNReal.ofReal (tailBound 64)).toReal at hh
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hn] at hh
  linarith

def family : Registration arena (type_of% @actual_squared_multiplicity_tail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_squared_multiplicity_tail, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_squared_multiplicity_tail) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.ZeroData.SquaredMultiplicityTail.actual_squared_multiplicity_tail.__information_unit
  realizationName :=
    `Reg.D5.S3.Weil.ZeroData.SquaredMultiplicityTail.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ K => ENNReal.ofReal (tailBound K)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZeroData.SquaredMultiplicityTail
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Weil.ZeroData.SquaredMultiplicityTail
