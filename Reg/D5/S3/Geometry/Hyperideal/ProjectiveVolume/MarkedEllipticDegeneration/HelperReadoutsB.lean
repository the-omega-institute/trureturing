import D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ZeroRotationControl
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b : ℝ) (X : Light) (_h : a^2+b^2=2),
    R.readout () () 0 a b X = nullShift (2*a) (2*b) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv := congrArg v (h 1 1 probe (by norm_num))
  norm_num [rejected,realize,nullShift,probe,mk,u,v,y,z] at hv
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @rot_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rot_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rot_zero) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ZeroRotationControl.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ZeroRotationControl.family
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
      path := #["body","body","body","body","fn","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ZeroRotationControl

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PairCoordinateControl
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s t : ℝ) (_hs : 1+2*s≠0) (_ht : 1+2*t≠0),
    y (R.readout () () s 1 1 (R.readout () () t 1 (-1) probe)) -
      y (R.readout () () t 1 (-1) (R.readout () () s 1 1 probe)) =
      16*(s+t)*(2*s-1)*(2*t-1)/((1+2*s)^2*(1+2*t)^2)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv := h (1/4) 0 (by norm_num) (by norm_num)
  norm_num [rejected,realize,mk,y] at hv
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @pair_commutator_coordinate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pair_commutator_coordinate, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@pair_commutator_coordinate) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PairCoordinateControl.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PairCoordinateControl.family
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
      path := #["body","body","body","body","fn","arg","fn","arg","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PairCoordinateControl

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.NullCompositionControl
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ a b X => nullShift a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ X => nullShift 1 0 X) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b c d : ℝ) (X : Light),
    R.readout () () a b (R.readout () () c d X) = R.readout () () (a+c) (b+d) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hv := congrArg y (h 0 0 0 0 (mk 1 0 0 0))
  norm_num [rejected,realize,nullShift,mk,u,v,y,z] at hv
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun h 0) (mk 1 0 0 0))
  norm_num [actual,realize,nullShift,mk,u,v,y,z] at he

def family : Registration arena (type_of% @nullShift_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨nullShift_comp, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nullShift_comp) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.NullCompositionControl.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.NullCompositionControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b X => nullShift a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.NullCompositionControl

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalContinuityControl
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ s _ _ => if s=0 then mk 1 0 0 0 else mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s L : ℝ) (X : Light) (_h : 1-2*s*L^2≠0),
    ContinuousAt (fun p : (ℝ × ℝ) × Light => R.readout () () p.1.1 p.1.2 p.2) ((s,L),X)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0 0 (mk 0 0 0 0) (by norm_num)
  have hp : ContinuousAt (fun s : ℝ => ((s, (0:ℝ)), mk 0 0 0 0)) 0 := by
    fun_prop
  have h1 : ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
    have hfst : ContinuousAt
        (fun p : (ℝ × ℝ) × Light => (rejected.readout () () p.1.1 p.1.2 p.2).1)
        ((0,0),mk 0 0 0 0) :=
      ContinuousAt.comp' (f := fun p : (ℝ × ℝ) × Light => rejected.readout () () p.1.1 p.1.2 p.2)
        (g := fun x : Light => x.1) continuousAt_fst h0
    have hc := ContinuousAt.comp'
      (f := fun s : ℝ => ((s, (0:ℝ)), mk 0 0 0 0))
      (g := fun p : (ℝ × ℝ) × Light => (rejected.readout () () p.1.1 p.1.2 p.2).1)
      hfst hp
    simpa [rejected,realize,mk,apply_ite] using hc
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp h1 (1/2) (by norm_num)
  have hp' : 0 < δ/2 := by linarith
  have he : dist (δ/2) (0:ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp']
    linarith
  have hv := hh he
  norm_num [ne_of_gt hp', Real.dist_eq] at hv
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg y (congrFun (congrFun h 1) (mk 1 0 0 0))
  norm_num [actual,realize,longitudinal,boostCore,mk,u,v,y,z] at he

def family : Registration arena (type_of% @longitudinal_continuousAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨longitudinal_continuousAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@longitudinal_continuousAt) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalContinuityControl.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalContinuityControl.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","body","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalContinuityControl


namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration

theorem jump_not_continuous :
    ¬ ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
  intro h
  obtain ⟨d,hd,hc⟩ := Metric.continuousAt_iff.mp h (1/2) (by norm_num)
  have hp : 0<d/2 := by linarith
  have hdist : dist (d/2) 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp]
    linarith
  have hbad := hc hdist
  norm_num [ne_of_gt hp, Real.dist_eq] at hbad
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideContinuityProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => side s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ s a b X => if s=0 then side s a b X else mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b s : ℝ) (X : Light) (_hs : 1+2*s ≠ 0),
    ContinuousAt (fun p : ℝ × Light => R.readout () () p.1 a b p.2) (s,X)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 1 0 (mk 1 0 0 0) (by norm_num)
  have hp : ContinuousAt (fun s : ℝ => (s,mk 1 0 0 0)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hh' := (ContinuousAt.comp' (f := fun s : ℝ => (s,mk 1 0 0 0))
    (g := (fun p : ℝ × Light => rejected.readout () () p.1 1 1 p.2)) hh hp).fst
  have he : ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
    convert hh' using 1
    funext s
    by_cases hs : s=0 <;> simp [hs,rejected,realize,side,side,plane,mk,u,v,y,z]
  exact Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport.jump_not_continuous he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual, realize, side,side,plane,probe,mk,u,v,y,z] at he


def family : Registration arena (type_of% @side_continuousAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨side_continuousAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@side_continuousAt) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideContinuityProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideContinuityProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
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
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.SideContinuityProbe


namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotContinuityProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ s a b X => if s=0 then rot s a b X else mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b s : ℝ) (X : Light) (_hs : 1+2*s ≠ 0),
    ContinuousAt (fun p : ℝ × Light => R.readout () () p.1 a b p.2) (s,X)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 1 0 (mk 1 0 0 0) (by norm_num)
  have hp : ContinuousAt (fun s : ℝ => (s,mk 1 0 0 0)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hh' := (ContinuousAt.comp' (f := fun s : ℝ => (s,mk 1 0 0 0))
    (g := (fun p : ℝ × Light => rejected.readout () () p.1 1 1 p.2)) hh hp).fst
  have he : ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
    convert hh' using 1
    funext s
    by_cases hs : s=0 <;> simp [hs,rejected,realize,rot,side,plane,mk,u,v,y,z]
  exact Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport.jump_not_continuous he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual, realize, rot,side,plane,probe,mk,u,v,y,z] at he


def family : Registration arena (type_of% @rot_continuousAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rot_continuousAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rot_continuousAt) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotContinuityProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotContinuityProbe.family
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
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotContinuityProbe


namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffContinuityProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℕ → ℝ × ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ s k => coeff s k) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ s k => if s=0 then coeff s k else (0,0)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ k : ℕ, ContinuousAt (fun s : ℝ => R.readout () () s k) 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 1).fst
  have he : ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
    convert hh using 1
    funext s
    by_cases hs : s=0 <;> simp [hs,rejected,realize,coeff_zero]
  exact Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport.jump_not_continuous he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1/2, ?_⟩
  intro h
  have he := congrArg Prod.snd (congrFun h 1)
  norm_num [actual, realize, coeff, baseQ, baseC] at he


def family : Registration arena (type_of% @coeff_continuousAt_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coeff_continuousAt_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_continuousAt_zero) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffContinuityProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffContinuityProbe.family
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
      path := #["body", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.CoeffContinuityProbe


namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IterateContinuityProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => rot s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ s a b X => if s=0 then rot s a b X else mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (a b s : ℝ) (X : Light) (_hs : 1+2*s ≠ 0) (k : ℕ),
    ContinuousAt (fun p : ℝ × Light => (R.readout () () p.1 a b)^[k] p.2) (s,X)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 1 0 (mk 1 0 0 0) (by norm_num) 2
  have hp : ContinuousAt (fun s : ℝ => (s,mk 1 0 0 0)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hh' := (ContinuousAt.comp' (f := fun s : ℝ => (s,mk 1 0 0 0))
    (g := (fun p : ℝ × Light => (rejected.readout () () p.1 1 1)^[2] p.2)) hh hp).fst
  have he : ContinuousAt (fun s : ℝ => if s=0 then (1:ℝ) else 0) 0 := by
    convert hh' using 1
    funext s
    by_cases hs : s=0 <;> simp [hs,rejected,realize,Function.iterate_succ_apply',rot,side,plane,mk,u,v,y,z]
  exact Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ContinuitySupport.jump_not_continuous he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, 1/4, ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual, realize, rot,side,plane,probe,mk,u,v,y,z] at he


def family : Registration arena (type_of% @rot_iterate_continuousAt) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rot_iterate_continuousAt, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rot_iterate_continuousAt) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IterateContinuityProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IterateContinuityProbe.family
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
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IterateContinuityProbe

