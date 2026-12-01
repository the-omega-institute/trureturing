import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
open MeasureTheory
open _root_.D5.S3.Estimation.DecisionRisk.OctaveSelectorMoments
open _root_.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

abbrev sig := signature Unit (fun _ => Selector) (fun _ => ℝ)

def actual : Realization sig := realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e)

/-- A quartic instrument whose zero is shifted by one unit. -/
def shifted : Realization sig := realize sig (fun _ _ t => moment 4 t-1) (fun e => nomatch e)

/-- A calibrated but insensitive instrument that always returns the reference-band reading. -/
def stuck : Realization sig := realize sig (fun _ _ _ => moment 4 (band (25/44) (9/11))) (fun e => nomatch e)


private theorem varies : ObservationalDependence sig actual := by
  intro _
  obtain ⟨t,_,_,_,_,w⟩ := quadratic_order_attained (e:=1/32) (by norm_num) (by norm_num)
  refine ⟨(),t,band (25/44) (9/11),?_⟩
  change moment 4 t ≠ moment 4 (band (25/44) (9/11))
  intro eq
  rw [eq] at w
  norm_num at w

abbrev stability : Arena where
  signature := sig
  Law R := ∀ {a b : ℝ}, ∀ {t : Selector}, Admissible t →
    moment 0 t=moment 0 (band a b) → moment 2 t=moment 2 (band a b) →
    stabilityWeight a b*discrepancy a b t^2/8 ≤ R.readout () () t - moment 4 (band a b)

abbrev uniqueness : Arena where
  signature := sig
  Law R := ∀ {a b : ℝ}, ∀ {t : Selector}, Admissible t →
    moment 0 t=moment 0 (band a b) → moment 2 t=moment 2 (band a b) →
    (R.readout () () t=moment 4 (band a b) ↔ t=ᵐ[volume.restrict panel] band a b)

abbrev orderArena : Arena where
  signature := sig
  Law R := ∀ {e : ℝ}, 0≤e → e≤3/44 → ∃ t : Selector, Admissible t ∧
    moment 0 t=moment 0 (band (25/44) (9/11)) ∧ moment 2 t=moment 2 (band (25/44) (9/11)) ∧
    discrepancy (25/44) (9/11) t=11/3*e ∧
    R.readout () () t-moment 4 (band (25/44) (9/11))=1525/1936*e^2-25/72*e^4

private theorem shifted_stability : ¬stability.Law shifted := by
  intro h
  have r := h (a:=1/2) (b:=3/4) (admissible_band _ _) rfl rfl
  have hw : stabilityWeight (1/2) (3/4)=99/512 := by norm_num [stabilityWeight]
  change stabilityWeight (1/2) (3/4)*discrepancy _ _ _^2/8 ≤ moment 4 _-1-moment 4 _ at r
  rw [hw] at r
  nlinarith [sq_nonneg (discrepancy (1/2) (3/4) (band (1/2) (3/4)))]

private theorem shifted_uniqueness : ¬uniqueness.Law shifted := by
  intro h
  have r := (h (a:=1/2) (b:=3/4) (admissible_band _ _) rfl rfl).mpr Filter.EventuallyEq.rfl
  change moment 4 _-1=moment 4 _ at r
  linarith

private theorem stuck_order : ¬orderArena.Law stuck := by
  intro h
  obtain ⟨_,_,_,_,_,r⟩ := h (e:=1/32) (by norm_num) (by norm_num)
  change moment 4 _ - moment 4 _ = _ at r
  norm_num at r

def stabilityEvidence : Registration stability (type_of% (@selector_quartic_stability_all_endpoints)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@selector_quartic_stability_all_endpoints,shifted,shifted_stability⟩
  sensitivity := sensitivity _ actual shifted shifted_stability
  dependence := varies

def stabilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@selector_quartic_stability_all_endpoints) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.selector_quartic_stability_all_endpoints.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.stabilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨stability⟩
  objectArena := .source ⟨stability⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stability ⟨stabilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def uniquenessEvidence : Registration uniqueness (type_of% (@quartic_equality_iff_all_endpoints)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quartic_equality_iff_all_endpoints,shifted,shifted_uniqueness⟩
  sensitivity := sensitivity _ actual shifted shifted_uniqueness
  dependence := varies

def uniquenessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_equality_iff_all_endpoints) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.quartic_equality_iff_all_endpoints.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.uniquenessEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨uniqueness⟩
  objectArena := .source ⟨uniqueness⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniqueness ⟨uniquenessEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def orderArenaEvidence : Registration orderArena (type_of% (@quadratic_order_attained)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_order_attained,stuck,stuck_order⟩
  sensitivity := sensitivity _ actual stuck stuck_order
  dependence := varies

def orderArenaRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_order_attained) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.quadratic_order_attained.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.orderArenaEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena⟩
  objectArena := .source ⟨orderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena ⟨orderArenaEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","arg","body","arg","arg","arg","arg","fn","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Legacy

/- These historical registrations preserve the source binding of the two deprecated declarations. -/

abbrev stability : Arena where
  signature := sig
  Law R := ∀ {a b : ℝ}, 1/2≤a → a≤b → ∀ {t : Selector}, Admissible t →
    moment 0 t=moment 0 (band a b) → moment 2 t=moment 2 (band a b) →
    (a+1/2)*(b+1/2)*(b-a)*discrepancy a b t^2/16 ≤ R.readout () () t - moment 4 (band a b)

abbrev uniqueness : Arena where
  signature := sig
  Law R := ∀ {a b : ℝ}, 1/2≤a → ∀ {t : Selector}, Admissible t →
    moment 0 t=moment 0 (band a b) → moment 2 t=moment 2 (band a b) →
    (R.readout () () t=moment 4 (band a b) ↔ t=ᵐ[volume.restrict panel] band a b)


private theorem shifted_stability : ¬stability.Law shifted := by
  intro h
  have r := h (a:=1/2) (b:=3/4) le_rfl (by norm_num) (admissible_band _ _) rfl rfl
  change ((1/2:ℝ)+1/2)*(3/4+1/2)*(3/4-1/2)*discrepancy _ _ _^2/16 ≤ moment 4 _-1-moment 4 _ at r
  nlinarith [sq_nonneg (discrepancy (1/2) (3/4) (band (1/2) (3/4)))]

private theorem shifted_uniqueness : ¬uniqueness.Law shifted := by
  intro h
  have r := (h (a:=1/2) (b:=3/4) le_rfl (admissible_band _ _) rfl rfl).mpr Filter.EventuallyEq.rfl
  change moment 4 _-1=moment 4 _ at r
  linarith


set_option linter.deprecated false in
def stabilityEvidence : Registration stability (type_of% (@selector_quartic_stability)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@selector_quartic_stability,shifted,shifted_stability⟩
  sensitivity := sensitivity _ actual shifted shifted_stability
  dependence := varies

set_option linter.deprecated false in
def stabilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@selector_quartic_stability) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.selector_quartic_stability.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.Legacy.stabilityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨stability⟩
  objectArena := .source ⟨stability⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source stability ⟨stabilityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","arg","fn","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


set_option linter.deprecated false in
def uniquenessEvidence : Registration uniqueness (type_of% (@quartic_equality_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quartic_equality_iff,shifted,shifted_uniqueness⟩
  sensitivity := sensitivity _ actual shifted shifted_uniqueness
  dependence := varies

set_option linter.deprecated false in
def uniquenessRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_equality_iff) (Realization sig) Unit Unit where
  unitName := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.quartic_equality_iff.audit
  realizationName := `Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability.Legacy.uniquenessEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨uniqueness⟩
  objectArena := .source ⟨uniqueness⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniqueness ⟨uniquenessEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => moment 4 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Legacy

end Reg.D5.S3.Estimation.DecisionRisk.OctaveSelectorStability
