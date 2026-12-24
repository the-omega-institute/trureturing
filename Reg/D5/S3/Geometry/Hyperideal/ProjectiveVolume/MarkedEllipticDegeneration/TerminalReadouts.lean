import D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalLorentzProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ X => mk (2*u X) (v X) (y X) (z X)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s L : ℝ) (X : Light) (_h : 1-2*s*L^2 ≠ 0), form (R.readout () () s L X)=form X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 1 (mk 1 1 0 0) (by norm_num)
  norm_num [rejected, realize, form,mk,u,v,y,z] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun h 1) (mk 1 1 0 0))
  norm_num [actual, realize, longitudinal, boostCore, mk, u,v,y,z] at he

def family : Registration arena (type_of% @longitudinal_preserves_lorentz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨longitudinal_preserves_lorentz, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@longitudinal_preserves_lorentz) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalLorentzProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalLorentzProbe.family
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
      path := #["body","body","body","body","fn","arg","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalLorentzProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalNoFixedProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s L X => longitudinal s L X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ X => X) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s L : ℝ) (X : Light) (_h : 1-2*s*L^2 ≠ 0) (_hL : L≠0) (_hT : 0<u X+s*v X), R.readout () () s L X ≠ X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 1 (mk 1 1 0 0) (by norm_num) (by norm_num) (by norm_num [mk,u,v])
  exact he rfl
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun h 1) (mk 1 1 0 0))
  norm_num [actual, realize, longitudinal, boostCore, mk, u,v,y,z] at he

def family : Registration arena (type_of% @longitudinal_has_no_future_timelike_fixed_point) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨longitudinal_has_no_future_timelike_fixed_point, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@longitudinal_has_no_future_timelike_fixed_point) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalNoFixedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalNoFixedProbe.family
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
      path := #["body","body","body","body","body","body","fn","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalNoFixedProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.InvolutionProbe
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
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light) (_h : a^2+b^2=2)
    (_hs : 1+2*s ≠ 0),
    R.readout () () s a b (side s a b X) = X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 1 1 probe (by norm_num) (by norm_num)
  have bad := congrArg z he
  norm_num [rejected,realize,probe,mk,z] at bad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,side,plane,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @side_involution) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨side_involution, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@side_involution) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.InvolutionProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.InvolutionProbe.family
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
      path := #["body","body","body","body","body","body","fn","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.InvolutionProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotationLorentzProbe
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
  Law R := ∀ (s a b : ℝ) (X : Light) (_h : a^2+b^2=2)
    (_hs : 1+2*s ≠ 0),
    form (R.readout () () s a b X) = form X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 1 1 (mk 1 1 0 0) (by norm_num) (by norm_num)
  norm_num [rejected,realize,form,mk,u,v,y,z] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @rot_preserves_lorentz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rot_preserves_lorentz, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@rot_preserves_lorentz) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotationLorentzProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotationLorentzProbe.family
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
      path := #["body","body","body","body","body","body","fn","arg","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.RotationLorentzProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IndependentProbe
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
  Law R := ∀ (s t : ℝ) (_hs : 0 ≤ s) (_ht : 0 ≤ t) (_hpos : 0<s+t) (_hs' : s<1/2) (_ht' : t<1/2),
    R.readout () () s 1 1 (R.readout () () t 1 (-1) probe) ≠ R.readout () () t 1 (-1) (R.readout () () s 1 1 probe)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h (1/4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @independent_plane_pairs_do_not_commute) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨independent_plane_pairs_do_not_commute, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@independent_plane_pairs_do_not_commute) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IndependentProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IndependentProbe.family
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
      path := #["body","body","body","body","body","body","body","fn","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.IndependentProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.FixedProbe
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
  Law R := ∀ (k : ℕ) (X : Light),
    Filter.Tendsto
      (fun p : (ℝ × ℝ) × Light => (R.readout () () p.1.1 1 1)^[k] (R.readout () () p.1.2 1 (-1) p.2))
      (nhds ((0,0),X)) (nhds (nullShift (2*k+2) (2*k-2) X))
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0 probe
  have hh' : Filter.Tendsto (fun _ : (ℝ × ℝ) × Light => mk 0 0 0 0)
      (nhds ((0,0),probe)) (nhds (nullShift 2 (-2) probe)) := by
    simpa [rejected,realize] using hh
  have hzero : Filter.Tendsto (fun _ : (ℝ × ℝ) × Light => mk 0 0 0 0)
      (nhds ((0,0),probe)) (nhds (mk 0 0 0 0)) := tendsto_const_nhds
  have he := tendsto_nhds_unique hh' hzero
  have hv := congrArg v he
  norm_num [nullShift,probe,mk,u,v,y,z] at hv
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he

def family : Registration arena (type_of% @fixed_word_has_joint_marked_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_word_has_joint_marked_limit, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixed_word_has_joint_marked_limit) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.FixedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.FixedProbe.family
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
      path := #["body","body","fn","fn","arg","body","fn","fn","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.FixedProbe

