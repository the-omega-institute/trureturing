import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution

/-! Registration of the conditional CDF as an observation of the score threshold. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ c r => cdf c r) (fun e => nomatch e)

def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {c : ℝ}, 0 < c → c < 1 → ∀ r : ℝ,
    R.readout () c r =
      if r ≤ lower c then 0 else if upper c ≤ r then 1 else
        let k := (9*lower c + Real.sqrt (10*r^2-9*(lower c)^2))/10
        let m := min (right c) r
        12 * (3/2 * (k - lower c)^2 + arcPrimitive r m - arcPrimitive r k) / (1-c)^2

private theorem upper_not_below_lower : lower (1/2) < upper (1/2) := by
  unfold lower upper
  apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, mul_pow, sqrt_two_sq, Real.sq_sqrt (by positivity)]
  norm_num

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  intro h
  have hfalse := h (c := 1/2) (by norm_num) (by norm_num) (upper (1/2))
  change (0 : ℝ) = _ at hfalse
  rw [ite_eq_right (not_le.mpr upper_not_below_lower), ite_eq_left le_rfl] at hfalse
  norm_num at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨1/2, lower (1/2), upper (1/2), ?_⟩
  change cdf (1/2) (lower (1/2)) ≠ cdf (1/2) (upper (1/2))
  rw [cdf_exact (by norm_num : (0 : ℝ) < 1/2) (by norm_num),
    cdf_exact (by norm_num : (0 : ℝ) < 1/2) (by norm_num)]
  rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr upper_not_below_lower), ite_eq_left le_rfl]
  norm_num

def source_registration : Registration arena (type_of% @cdf_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cdf_exact, zeroReadout, zeroReadout_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout zeroReadout_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cdf_exact) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution.unit
  realizationName :=
    `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c r => cdf c r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Distribution
