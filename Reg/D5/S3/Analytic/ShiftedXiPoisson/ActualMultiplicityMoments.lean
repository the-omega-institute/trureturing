import D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The moment sum depends on the Cauchy-weighted mass in each multiplicity fiber. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments

open _root_.D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
open LeanInformationAudit ProbabilityTheory Set

private abbrev momentSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => NNReal)
    (fun _ => ℕ → ℝ)

private def momentActual : Realization momentSignature :=
  realize momentSignature (fun _ _ a => actualMultiplicityWeight a) (fun e => nomatch e)

private def momentRejected : Realization momentSignature :=
  realize momentSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def momentArena : Arena where
  signature := momentSignature
  Law R := ∀ (a : NNReal) (q : ℕ), 1 ≤ q →
    Summable (fun k : ℕ => (zetaZeroData.multiplicity k : ℝ) ^ q *
      cauchyPDFReal 0 a (zetaZeroData.zero k).im) ∧
    HasSum (fun j : ℕ => (j + 1 : ℝ) ^ q * R.readout () () a j)
      (∑' k : ℕ, (zetaZeroData.multiplicity k : ℝ) ^ q *
        cauchyPDFReal 0 a (zetaZeroData.zero k).im)

private theorem moment_rejected_law : ¬ momentArena.Law momentRejected := by
  intro h
  have hs := (h 0 1 le_rfl).2.summable
  change Summable (fun j : ℕ => (j + 1 : ℝ) ^ 1 * 1) at hs
  have hone : Summable (fun _ : ℕ => (1 : ℝ)) :=
    hs.of_nonneg_of_le (fun _ => zero_le_one) (fun j => by simp)
  have hfinite : Finite ℕ := Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hone
  exact @not_finite ℕ inferInstance hfinite

private theorem moment_dependence : ObservationalDependence momentSignature momentActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  let j := zetaZeroData.multiplicity 0 - 1
  have hj := congrFun heq j
  change actualMultiplicityWeight 0 j = actualMultiplicityWeight 1 j at hj
  unfold actualMultiplicityWeight at hj
  change (∑' k : {k : ℕ // zetaZeroData.multiplicity k - 1 = j},
      cauchyPDFReal 0 0 (zetaZeroData.zero k).im) =
    (∑' k : {k : ℕ // zetaZeroData.multiplicity k - 1 = j},
      cauchyPDFReal 0 1 (zetaZeroData.zero k).im) at hj
  have hs : Summable (fun k : ℕ => cauchyPDFReal 0 1 (zetaZeroData.zero k).im) := by
    refine (actual_multiplicity_moment 1 1 le_rfl).1.of_nonneg_of_le ?_ ?_
    · intro k
      rw [cauchyPDFReal_def]
      positivity
    · intro k
      have hm : (1 : ℝ) ≤ zetaZeroData.multiplicity k := by
        exact_mod_cast zetaZeroData_multiplicity_pos k
      have hp : 0 ≤ cauchyPDFReal 0 1 (zetaZeroData.zero k).im := by
        rw [cauchyPDFReal_def]
        positivity
      simpa only [one_mul, pow_one] using mul_le_mul_of_nonneg_right hm hp
  let k₀ : {k : ℕ // zetaZeroData.multiplicity k - 1 = j} := ⟨0, rfl⟩
  have hpos : 0 < cauchyPDFReal 0 1 (zetaZeroData.zero k₀).im := by
    rw [cauchyPDFReal_def]
    positivity
  have hle := (hs.subtype {k : ℕ | zetaZeroData.multiplicity k - 1 = j}).le_tsum k₀
    (fun k _ => by
      change 0 ≤ cauchyPDFReal 0 1 (zetaZeroData.zero k.val).im
      rw [cauchyPDFReal_def]
      positivity)
  have hsum : 0 < ∑' k : {k : ℕ // zetaZeroData.multiplicity k - 1 = j},
      cauchyPDFReal 0 1 (zetaZeroData.zero k).im := hpos.trans_le hle
  rw [← hj] at hsum
  simp [cauchyPDFReal_def] at hsum

def momentFamily : Registration momentArena (type_of% @actual_multiplicity_moment) where
  actual := momentActual
  bridge := Iff.rfl
  variation := ⟨@actual_multiplicity_moment, momentRejected, moment_rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    momentArena.Law momentActual momentRejected moment_rejected_law
  dependence := moment_dependence

def momentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_multiplicity_moment) (Realization momentSignature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments.actual_multiplicity_moment.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments.momentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨momentArena⟩
  objectArena := .source ⟨momentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source momentArena ⟨momentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize momentSignature (fun _ _ a => actualMultiplicityWeight a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "fn", "arg", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.ActualMultiplicityMoments
