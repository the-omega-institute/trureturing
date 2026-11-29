import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran
import Reg.Support.SingleDependentReadout

/-! The observation is the value of the defining integral at the central parameter. -/

open _root_.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhConcavity (arcsinh)
open _root_.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

namespace Reg.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x => arcsinh p x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (p x : ℝ), 1 < p → 0 < x → x < 1 →
    arcsinh (p - 1) x * arcsinh (p + 1) x < R.readout () p x ^ 2

private lemma arcsinh_nonneg (p : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ arcsinh p x := by
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  exact Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ht.1 p)) _

private lemma rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hbad := h 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hx : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hn := mul_nonneg (arcsinh_nonneg (2 - 1) hx) (arcsinh_nonneg (2 + 1) hx)
  exact (not_lt_of_ge hn) (by simpa [rejected, realize] using hbad)

private lemma actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨2, 0, 1 / 2, ?_⟩
  change arcsinh 2 0 ≠ arcsinh 2 (1 / 2)
  have hx : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : ContinuousOn (fun t : ℝ => (1 + t ^ (2 : ℝ)) ^ (-1 / 2 : ℝ))
      (Icc 0 (1 / 2)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hb : 0 < (1 + t ^ (2 : ℝ)) := by positivity
    have hi : Continuous (fun s : ℝ => 1 + s ^ (2 : ℝ)) :=
      continuous_const.add (continuous_id.rpow_const fun _ => Or.inr (by norm_num))
    exact (hi.continuousAt.rpow continuousAt_const (Or.inl hb.ne')).continuousWithinAt
  have hpos : 0 < arcsinh 2 (1 / 2) := by
    apply intervalIntegral.integral_pos hx hcont
    · intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      positivity
    · refine ⟨0, ⟨le_rfl, hx.le⟩, ?_⟩
      norm_num
  simpa [arcsinh] using hpos.ne'.symm

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran.auditUnit
  realizationName := `Reg.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => arcsinh p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran
