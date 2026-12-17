import D5.S3.Analysis.SphereAxialLaw
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration of the axial surface measure and a cap separated from the zero projection. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Metric
open scoped ENNReal Real InnerProductSpace

namespace Reg.D5.S3.Analysis.SphereAxialLaw

open _root_.D5.S3.Analysis.SphereAxialLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Space := WithLp 2 (ℝ × ℂ)

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Space)
    (fun _ => Measure ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ q => axialLaw q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (q : Space) (_hq : q ≠ 0),
    R.readout () () q = (ENNReal.ofReal (2 * ‖q‖))⁻¹ •
      (volume : Measure ℝ).restrict (Ioo (-‖q‖) ‖q‖)

private def axis : Space := WithLp.toLp 2 (1, 0)

private theorem axis_norm : ‖axis‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 axis
  change ‖axis‖ ^ 2 = ‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg axis]

private theorem axis_nonzero : axis ≠ 0 := by
  intro hz
  have h := axis_norm
  rw [hz, norm_zero] at h
  exact zero_ne_one h

private abbrev band : Set ℝ := Ioo (1 / 2) 1

private theorem band_mass :
    ((ENNReal.ofReal (2 * ‖axis‖))⁻¹ •
      (volume : Measure ℝ).restrict (Ioo (-‖axis‖) ‖axis‖)) band ≠ 0 := by
  have hs : band ∩ Ioo (-1 : ℝ) 1 = band :=
    inter_eq_left.mpr (Ioo_subset_Ioo_left (by norm_num))
  rw [axis_norm, mul_one, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo, hs, Real.volume_Ioo]
  norm_num

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hcap := congrArg (fun m : Measure ℝ => m band) (h axis axis_nonzero).symm
  apply band_mass
  exact hcap

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), axis, 0, ?_⟩
  change axialLaw axis ≠ axialLaw 0
  intro h
  have h0 : axialLaw 0 band = 0 := by
    rw [axialLaw, Measure.map_apply (by fun_prop) measurableSet_Ioo]
    have hs : (fun x : sphere (0 : Space) 1 => ⟪(0 : Space), x.1⟫_ℝ) ⁻¹' band = ∅ := by
      ext x
      simp [band]
    rw [hs, measure_empty]
  exact band_mass (by rw [← axialLaw_eq axis axis_nonzero, h, h0])

def source : Registration arena (type_of% @axialLaw_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@axialLaw_eq, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@axialLaw_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analysis.SphereAxialLaw.axialLaw_eq.__information_unit
  realizationName := `Reg.D5.S3.Analysis.SphereAxialLaw.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.SphereAxialLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analysis.SphereAxialLaw
