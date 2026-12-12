import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping

/-! Source-bound threshold observations for first clipping in the Bell tetrahedron. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Filter Set

open scoped Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev scalarSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)
private abbrev solidSignature := signature Unit (fun _ => ℝ) (fun _ => Set Triple)

private def actualSolid : Realization solidSignature :=
  realize solidSignature (fun _ _ b => cylinderSolid b) (fun e => nomatch e)

private def emptySolid : Realization solidSignature :=
  realize solidSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def actualCDF : Realization scalarSignature :=
  realize scalarSignature (fun _ _ b => volumeCDF b) (fun e => nomatch e)

private def actualLoss : Realization scalarSignature :=
  realize scalarSignature (fun _ _ b => clippingLoss b) (fun e => nomatch e)

private def zeroReadout : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem contact_pos : 0 < Real.sqrt 2 / 3 := by positivity

private theorem contact_lt_one : Real.sqrt 2 / 3 < 1 := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

private theorem solid_dependence : ObservationalDependence solidSignature actualSolid := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, fun h => ?_⟩
  change cylinderSolid 0 = cylinderSolid 1 at h
  have h₀ := (cylinderSolid_subset_tetrahedron_iff (b := 0) le_rfl).2 contact_pos.le
  rw [h] at h₀
  exact contact_lt_one.not_ge ((cylinderSolid_subset_tetrahedron_iff (by norm_num)).1 h₀)

private theorem cdf_contact_pos : 0 < volumeCDF (Real.sqrt 2 / 3) := by
  rw [(volumeCDF_through_contact contact_pos.le).2 le_rfl]
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  positivity

private theorem cdf_dependence : ObservationalDependence scalarSignature actualCDF := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), Real.sqrt 2 / 3, 0, ?_⟩
  change volumeCDF (Real.sqrt 2 / 3) ≠ volumeCDF 0
  rw [(volumeCDF_through_contact le_rfl).2 contact_pos.le]
  simpa using cdf_contact_pos.ne'

private theorem loss_at_contact : clippingLoss (Real.sqrt 2 / 3) = 0 := by
  linarith [volumeCDF_eq_uncut_sub_loss contact_pos.le,
    (volumeCDF_through_contact contact_pos.le).2 le_rfl]

private theorem loss_at_one_pos : 0 < clippingLoss 1 := by
  have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hroot : 0 < Real.sqrt 2 := by positivity
  have hc : 1/3 < cutoff 1 := (lt_div_iff₀ hroot).2 (by linarith)
  have hc' : cutoff 1 ≤ 1 := (div_le_one hroot).2
    ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))
  rw [clippingLoss_exact contact_lt_one.le le_rfl]
  have hu : (1+2*Real.sqrt (5*(1:ℝ)^2-1))/5 = 1 := by norm_num
  rw [hu]
  have hi : 0 < ∫ x in (1/3:ℝ)..cutoff 1, (x-(1-x)/2)^2 := by
    apply intervalIntegral.integral_pos hc (by fun_prop) (fun _ _ => sq_nonneg _)
    refine ⟨cutoff 1,⟨hc.le,le_rfl⟩,?_⟩
    exact sq_pos_of_pos (by linarith)
  have hj : 0 ≤ ∫ x in cutoff 1..1, (arc 1 x-(1-x)/2)^2 :=
    intervalIntegral.integral_nonneg hc' (fun _ _ => sq_nonneg _)
  linarith

private theorem loss_dependence : ObservationalDependence scalarSignature actualLoss := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 1, Real.sqrt 2 / 3, ?_⟩
  change clippingLoss 1 ≠ clippingLoss (Real.sqrt 2 / 3)
  rw [loss_at_contact]
  exact loss_at_one_pos.ne'

abbrev containmentArena : Arena where
  signature := solidSignature
  Law R := ∀ {b : ℝ}, 0 ≤ b → (R.readout () () b ⊆ tetrahedron ↔ b ≤ Real.sqrt 2 / 3)

private theorem empty_fails_containment : ¬ containmentArena.Law emptySolid := by
  intro h
  have hh := (h (b := 1) (by norm_num)).1 (Set.empty_subset _)
  exact contact_lt_one.not_ge hh

abbrev balanceArena : Arena where
  signature := scalarSignature
  Law R := ∀ {b : ℝ}, 0 ≤ b →
    R.readout () () b = 3*(2-Real.sqrt 2)*b^3 - clippingLoss b

private theorem zero_fails_balance : ¬ balanceArena.Law zeroReadout := by
  intro h
  exact cdf_contact_pos.ne' ((volumeCDF_eq_uncut_sub_loss contact_pos.le).trans
    (h contact_pos.le).symm)

abbrev contactArena : Arena where
  signature := scalarSignature
  Law R := ∀ {b : ℝ}, 0 ≤ b →
    (R.readout () () b = 3*(2-Real.sqrt 2)*b^3 ↔ b ≤ Real.sqrt 2 / 3)

private theorem zero_fails_contact : ¬ contactArena.Law zeroReadout := by
  intro h
  exact cdf_contact_pos.ne' (((volumeCDF_through_contact contact_pos.le).2 le_rfl).trans
    ((h contact_pos.le).2 le_rfl).symm)

abbrev exactArena : Arena where
  signature := scalarSignature
  Law R := ∀ {b : ℝ}, Real.sqrt 2 / 3 ≤ b → b ≤ 1 →
    R.readout () () b =
      9 * (∫ x in (1/3:ℝ)..cutoff b, (x-(1-x)/2)^2) +
      9 * (∫ x in cutoff b..(1+2*Real.sqrt (5*b^2-1))/5, (arc b x-(1-x)/2)^2)

private theorem zero_fails_exact : ¬ exactArena.Law zeroReadout := by
  intro h
  exact loss_at_one_pos.ne' ((clippingLoss_exact contact_lt_one.le le_rfl).trans
    (h contact_lt_one.le le_rfl).symm)

abbrev cubicArena : Arena where
  signature := scalarSignature
  Law R := Tendsto (fun b => R.readout () () b / (3*cutoff b-1)^3)
    (𝓝[>] (Real.sqrt 2 / 3)) (𝓝 1)

private theorem zero_fails_cubic : ¬ cubicArena.Law zeroReadout := by
  intro h
  change Tendsto (fun b : ℝ => (0 : ℝ) / (3*cutoff b-1)^3) (𝓝[>] (Real.sqrt 2 / 3)) (𝓝 1) at h
  simp only [zero_div] at h
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (Real.sqrt 2 / 3)) (𝓝 0) :=
    tendsto_const_nhds
  have he := tendsto_nhds_unique h hzero
  norm_num at he

def containmentSource : Registration containmentArena (type_of% @cylinderSolid_subset_tetrahedron_iff) where
  actual := actualSolid
  bridge := Iff.rfl
  variation := ⟨cylinderSolid_subset_tetrahedron_iff, emptySolid, empty_fails_containment⟩
  sensitivity := sensitivity containmentArena.Law actualSolid emptySolid empty_fails_containment
  dependence := solid_dependence

def containmentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cylinderSolid_subset_tetrahedron_iff) (Realization solidSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.containmentUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.containmentSource
  realizationSource := none
  generated := false
  arena := .source ⟨containmentArena⟩
  objectArena := .source ⟨containmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source containmentArena ⟨containmentSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize solidSignature (fun _ _ b => cylinderSolid b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def balanceSource : Registration balanceArena (type_of% @volumeCDF_eq_uncut_sub_loss) where
  actual := actualCDF
  bridge := Iff.rfl
  variation := ⟨volumeCDF_eq_uncut_sub_loss, zeroReadout, zero_fails_balance⟩
  sensitivity := sensitivity balanceArena.Law actualCDF zeroReadout zero_fails_balance
  dependence := cdf_dependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volumeCDF_eq_uncut_sub_loss) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.balanceUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.balanceSource
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => volumeCDF b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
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

def contactSource : Registration contactArena (type_of% @volumeCDF_through_contact) where
  actual := actualCDF
  bridge := Iff.rfl
  variation := ⟨volumeCDF_through_contact, zeroReadout, zero_fails_contact⟩
  sensitivity := sensitivity contactArena.Law actualCDF zeroReadout zero_fails_contact
  dependence := cdf_dependence

def contactAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@volumeCDF_through_contact) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.contactUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.contactSource
  realizationSource := none
  generated := false
  arena := .source ⟨contactArena⟩
  objectArena := .source ⟨contactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source contactArena ⟨contactSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => volumeCDF b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def exactSource : Registration exactArena (type_of% @clippingLoss_exact) where
  actual := actualLoss
  bridge := Iff.rfl
  variation := ⟨clippingLoss_exact, zeroReadout, zero_fails_exact⟩
  sensitivity := sensitivity exactArena.Law actualLoss zeroReadout zero_fails_exact
  dependence := loss_dependence

def exactAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clippingLoss_exact) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.exactUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.exactSource
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => clippingLoss b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cubicSource : Registration cubicArena (type_of% @clippingLoss_cubic_limit) where
  actual := actualLoss
  bridge := Iff.rfl
  variation := ⟨clippingLoss_cubic_limit, zeroReadout, zero_fails_cubic⟩
  sensitivity := sensitivity cubicArena.Law actualLoss zeroReadout zero_fails_cubic
  dependence := loss_dependence

def cubicAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@clippingLoss_cubic_limit) (Realization scalarSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.cubicUnit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping.cubicSource
  realizationSource := none
  generated := false
  arena := .source ⟨cubicArena⟩
  objectArena := .source ⟨cubicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubicArena ⟨cubicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ b => clippingLoss b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.FirstClipping
