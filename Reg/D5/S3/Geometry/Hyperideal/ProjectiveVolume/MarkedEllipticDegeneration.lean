import D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.TerminalReadouts
import Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.HelperReadoutsA
import Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.HelperReadoutsB

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℕ → ℝ × ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => (0,0)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s t : ℝ)
    (_hs : s ≠ 0) (_ht : t ≠ 0) (_hqs : 1+2*s ≠ 0) (_hqt : 1+2*t ≠ 0) (k : ℕ),
    y ((rot s 1 1)^[k] (rot t 1 (-1) probe)) -
      y (rot t 1 (-1) ((rot s 1 1)^[k] probe)) =
      (R.readout () () s k).2*baseQ t*(s+t)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  rw [powered_commutator_coordinate _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)] at he
  norm_num [rejected, realize, coeff, baseQ, baseC] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg Prod.snd (congrFun h 1)
  norm_num [actual, realize, coeff, baseQ, baseC] at he

def family : Registration arena (type_of% @powered_commutator_coordinate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨powered_commutator_coordinate, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@powered_commutator_coordinate) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.powered_commutator_coordinate.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg",
        "fn", "arg", "fn", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
namespace Terminals
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev rotSig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def rotActual : Realization rotSig :=
  realize rotSig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rotBad : Realization rotSig :=
  realize rotSig (fun _ _ s _ _ _ => rot s 1 (-1) (rot s 1 1 probe))
    (fun e => nomatch e)
private abbrev noncommuteArena : Arena where
  signature := rotSig
  Law R := ∀ (k : ℕ) (_hk : 0<k),
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 < s → s < δ → 0 < t → t < δ →
      (R.readout () () s 1 1)^[k] (rot t 1 (-1) probe) ≠
        rot t 1 (-1) ((rot s 1 1)^[k] probe)
private theorem noncommuteBad : ¬ noncommuteArena.Law rotBad := by
  intro h
  obtain ⟨d, hd, hh⟩ := h 1 (by norm_num)
  have hs : 0 < d/2 := by linarith
  have hsd : d/2 < d := by linarith
  exact (hh (d/2) (d/2) hs hsd hs hsd) (by simp [rotBad, realize])
private theorem rotDep : ObservationalDependence rotSig rotActual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [rotActual, realize, rot, side, plane, probe, mk,u,v,y,z] at he

def noncommuteFamily : Registration noncommuteArena
    (type_of% @nonempty_old_word_cannot_be_commuting_torus_lift) where
  actual := rotActual
  bridge := Iff.rfl
  variation := ⟨nonempty_old_word_cannot_be_commuting_torus_lift, rotBad, noncommuteBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    noncommuteArena.Law rotActual rotBad noncommuteBad
  dependence := rotDep

private abbrev mapSig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → Light → Light)
private def longitudinalActual : Realization mapSig :=
  realize mapSig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e)
private def mapBad : Realization mapSig :=
  realize mapSig (fun _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev commuteArena : Arena where
  signature := mapSig
  Law R := ∀ (s L : ℝ) (X : Light) (_h : 0<s) (k : ℕ),
    R.readout () () s L ((rot s 1 1)^[k] X) =
      (rot s 1 1)^[k] (longitudinal s L X)
private theorem commuteBad : ¬ commuteArena.Law mapBad := by
  intro h
  have he := congrArg u (h 1 0 (mk 1 0 0 0) (by norm_num) 0)
  norm_num [mapBad, realize, longitudinal, boostCore, mk,u,v,y,z] at he
private theorem longitudinalDep : ObservationalDependence mapSig longitudinalActual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun h 1) (mk 1 0 0 0))
  norm_num [longitudinalActual, realize, longitudinal, boostCore, mk,u,v,y,z] at he

def commuteFamily : Registration commuteArena (type_of% @longitudinal_commutes_with_old_word) where
  actual := longitudinalActual
  bridge := Iff.rfl
  variation := ⟨longitudinal_commutes_with_old_word, mapBad, commuteBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    commuteArena.Law longitudinalActual mapBad commuteBad
  dependence := longitudinalDep

private def shiftActual : Realization mapSig :=
  realize mapSig (fun _ _ a b X => nullShift a b X) (fun e => nomatch e)
private abbrev limitArena : Arena where
  signature := mapSig
  Law R := ∀ (k : ℕ) (X : Light),
    Filter.Tendsto
      (fun p : (ℝ × ℝ) × Light => longitudinal p.1.1 p.1.2 ((rot p.1.1 1 1)^[k] p.2))
      (nhds ((0,2),X))
      (nhds (R.readout () () (2*k+2) (2*k-2) X))
private theorem limitBad : ¬ limitArena.Law mapBad := by
  intro h
  have h1 := h 0 (mk 1 0 0 0)
  have h2 := commuting_word_has_joint_marked_limit 0 (mk 1 0 0 0)
  have he := tendsto_nhds_unique h1 h2
  have h0 := congrArg u he
  norm_num [mapBad, realize, nullShift, mk,u,v,y,z] at h0
private theorem shiftDep : ObservationalDependence mapSig shiftActual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun h 0) (mk 1 0 0 0))
  norm_num [shiftActual, realize, nullShift,mk,u,v,y,z] at he

def limitFamily : Registration limitArena (type_of% @commuting_word_has_joint_marked_limit) where
  actual := shiftActual
  bridge := Iff.rfl
  variation := ⟨commuting_word_has_joint_marked_limit, mapBad, limitBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    limitArena.Law shiftActual mapBad limitBad
  dependence := shiftDep

end Terminals
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Terminals
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
def noncommuteRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nonempty_old_word_cannot_be_commuting_torus_lift) (Realization rotSig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.nonempty_old_word_cannot_be_commuting_torus_lift.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Terminals.noncommuteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨noncommuteArena⟩
  objectArena := .source ⟨noncommuteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source noncommuteArena ⟨noncommuteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotSig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def commuteRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@longitudinal_commutes_with_old_word) (Realization mapSig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.longitudinal_commutes_with_old_word.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Terminals.commuteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨commuteArena⟩
  objectArena := .source ⟨commuteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source commuteArena ⟨commuteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mapSig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@commuting_word_has_joint_marked_limit) (Realization mapSig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.commuting_word_has_joint_marked_limit.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Terminals.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mapSig (fun _ _ a b X => nullShift a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Terminals

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SpeedProbe

open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℕ → ℝ × ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => (1,4)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (k : ℕ) (_hk : 0<k),
    Filter.Tendsto (fun s : ℝ => (4/(1-8*s))/(R.readout () () s k).2)
      (nhds 0) (nhds (1/(k:ℝ)))
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 2 (by norm_num)
  change Filter.Tendsto (fun s : ℝ => (4/(1-8*s))/4)
    (nhds 0) (nhds (1/(2:ℝ))) at hb
  have hc : ContinuousAt (fun s:ℝ => (4/(1-8*s))/4) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Filter.Tendsto (fun s : ℝ => (4/(1-8*s))/4) (nhds 0) (nhds 1) := by
    simpa using hc.tendsto
  have he := tendsto_nhds_unique hb hlim
  norm_num at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg Prod.snd (congrFun h 1)
  norm_num [actual, realize, coeff, baseQ, baseC] at he

def family : Registration arena (type_of% @normalized_peripheral_speed_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normalized_peripheral_speed_ratio, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_peripheral_speed_ratio) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SpeedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SpeedProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "arg", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SpeedProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PositiveProbe

open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (e a b : ℝ) (_he : 0<e),
    let X := mk e (1/e) 0 0
    form X = -1 ∧ 0 < u X ∧ 0 < v X ∧ R.readout () () (e^2) a b X = X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h 1 0 0 (by norm_num)).2.2.2
  have bad := congrArg u he
  norm_num [rejected,realize,mk,u] at bad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @positive_rotation_has_hyperbolic_fixed_point) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positive_rotation_has_hyperbolic_fixed_point, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_rotation_has_hyperbolic_fixed_point) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PositiveProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PositiveProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","arg","arg","arg","fn","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PositiveProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideHelpers
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => side s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual, realize, side, plane, probe, mk,u,v,y,z] at he

private abbrev fixesArena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light) (_hp : plane s a b X = 0),
    R.readout () () s a b X = X
private theorem fixesBad : ¬ fixesArena.Law rejected := by
  intro h
  have he := congrArg u (h 1 0 0 (mk 1 1 0 0) (by norm_num [plane,mk,u,v,y,z]))
  norm_num [rejected,realize,mk,u] at he

def fixesFamily : Registration fixesArena (type_of% @side_fixes_plane) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨side_fixes_plane, rejected, fixesBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    fixesArena.Law actual rejected fixesBad
  dependence := dependence

private abbrev preserveArena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light)
    (_h : a^2+b^2=2) (_hs : 1+2*s ≠ 0),
    form (R.readout () () s a b X) = form X
private theorem preserveBad : ¬ preserveArena.Law rejected := by
  intro h
  have he := h 0 1 1 (mk 1 1 0 0) (by norm_num) (by norm_num)
  norm_num [rejected,realize,form,mk,u,v,y,z] at he

def preserveFamily : Registration preserveArena (type_of% @side_preserves_lorentz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨side_preserves_lorentz, rejected, preserveBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    preserveArena.Law actual rejected preserveBad
  dependence := dependence

private abbrev reverseArena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light)
    (_h : a^2+b^2=2) (_hs : 1+2*s ≠ 0),
    plane s a b (R.readout () () s a b X) = -plane s a b X
private theorem reverseBad : ¬ reverseArena.Law rejected := by
  intro h
  have he := h 0 1 1 (mk 1 0 0 0) (by norm_num) (by norm_num)
  norm_num [rejected,realize,plane,mk,u,v,y,z] at he

def reverseFamily : Registration reverseArena (type_of% @side_reverses_normal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨side_reverses_normal, rejected, reverseBad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    reverseArena.Law actual rejected reverseBad
  dependence := dependence

def fixesRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@side_fixes_plane) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.side_fixes_plane.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideHelpers.fixesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixesArena⟩
  objectArena := .source ⟨fixesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixesArena ⟨fixesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => side s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def preserveRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@side_preserves_lorentz) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.side_preserves_lorentz.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideHelpers.preserveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨preserveArena⟩
  objectArena := .source ⟨preserveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source preserveArena ⟨preserveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => side s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def reverseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@side_reverses_normal) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.side_reverses_normal.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideHelpers.reverseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reverseArena⟩
  objectArena := .source ⟨reverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reverseArena ⟨reverseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => side s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideHelpers
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffZeroProbe

open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℕ → ℝ × ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => (0,0)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ k : ℕ, R.readout () () 0 k = (1,4*(k:ℝ))
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg Prod.fst (h 1)
  norm_num [rejected,realize] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg Prod.snd (congrFun h 1)
  norm_num [actual, realize, coeff, baseQ, baseC] at he

def family : Registration arena (type_of% @coeff_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coeff_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_zero) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffZeroProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffZeroProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffZeroProbe


namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotZeroIterateProbe

open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b : ℝ) (X : Light) (_h : a^2+b^2=2) (k : ℕ),
    (R.readout () () 0 a b)^[k] X = nullShift (2*k*a) (2*k*b) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 1 1 (mk 1 0 0 0) (by norm_num) 1
  have bad := congrArg u he
  norm_num [rejected,realize,mk,u,nullShift] at bad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @rot_zero_iterate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rot_zero_iterate, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rot_zero_iterate) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotZeroIterateProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotZeroIterateProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","fn","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotZeroIterateProbe
