import D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Ext4Probe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

-- The structural helper is a consumed coordinate-extensionality binding.
-- Observe its literal first coordinate on P; Q and the other three
-- coordinates stay exactly as in the actual theorem.
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Light)
    (fun _ => ℝ)
private def actual : Realization sig :=
  realize sig (fun _ _ P => u P) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {P Q : Light} (_hu : R.readout () () P = u Q)
    (_hv : v P = v Q) (_hy : y P = y Q) (_hz : z P = z Q), P=Q
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := @h (mk 1 0 0 0) (mk 0 0 0 0)
    (by norm_num [rejected,realize,u,mk]) (by rfl) (by rfl) (by rfl)
  have hu := congrArg u he
  norm_num [u,mk] at hu
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), (mk 0 0 0 0), (mk 1 0 0 0), ?_⟩
  norm_num [actual,realize,u,mk]

def family : Registration arena (type_of% @ext4) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ext4, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ext4) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.ext4.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Ext4Probe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ P => u P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","domain","fn","arg","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.Ext4Probe
namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreLorentzProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ X => mk (2*u X) (v X) (y X) (z X)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light) (_h : 2*a+2*s*a^2-b^2=0), form (R.readout () () s a b X)=form X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 2 2 (mk 1 1 0 0) (by norm_num)
  norm_num [rejected,realize,form,mk,u,v,y,z] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) (mk 1 1 0 0))
  norm_num [actual,realize,boostCore,mk,u,v,y,z] at he

def family : Registration arena (type_of% @boostCore_preserves_lorentz) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨boostCore_preserves_lorentz, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boostCore_preserves_lorentz) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreLorentzProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreLorentzProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreLorentzProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreCommuteProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ X => mk (2*u X) (v X) (y X) (z X)) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s a b c q : ℝ) (X : Light) (_hs : s≠0), R.readout () () s a b (reduced s 1 c q X) = reduced s 1 c q (R.readout () () s a b X)
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg v (h 1 0 0 0 1 (mk 1 0 0 0) (by norm_num))
  norm_num [rejected,realize,reduced,mk,u,v,y,z] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) (mk 1 1 0 0))
  norm_num [actual,realize,boostCore,mk,u,v,y,z] at he

def family : Registration arena (type_of% @boostCore_commutes_reduced_old) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨boostCore_commutes_reduced_old, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boostCore_commutes_reduced_old) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreCommuteProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreCommuteProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e))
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
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreCommuteProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreNoFixedProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ X => X) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s a b : ℝ) (X : Light) (_h : 2*a+2*s*a^2-b^2=0) (_ha : a≠0) (_hT : 0<u X+s*v X), R.readout () () s a b X ≠ X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h 0 2 2 (mk 1 1 0 0) (by norm_num) (by norm_num) (by norm_num [mk,u,v])
  exact he rfl
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) (mk 1 1 0 0))
  norm_num [actual,realize,boostCore,mk,u,v,y,z] at he

def family : Registration arena (type_of% @boostCore_has_no_future_timelike_fixed_point) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨boostCore_has_no_future_timelike_fixed_point, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@boostCore_has_no_future_timelike_fixed_point) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreNoFixedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreNoFixedProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s a b X => boostCore s a b X) (fun e => nomatch e))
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
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.BoostCoreNoFixedProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalZeroProbe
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
  Law R := ∀ (L : ℝ) (X : Light), R.readout () () 0 L X = nullShift L (-L) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := congrArg y (h 1 (mk 1 0 0 0))
  norm_num [rejected,realize,nullShift,mk,u,v,y,z] at he
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/4), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun h 1) (mk 1 1 0 0))
  norm_num [actual,realize,longitudinal,boostCore,mk,u,v,y,z] at he

def family : Registration arena (type_of% @longitudinal_zero) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨longitudinal_zero, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@longitudinal_zero) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalZeroProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalZeroProbe.family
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
      path := #["body","body","fn","arg","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.LongitudinalZeroProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldRotationReducedProbe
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
  Law R := ∀ (s : ℝ) (X : Light) (_hs : s ≠ 0) (_hq : 1+2*s ≠ 0),
    R.readout () () s 1 1 X = reduced s 1 (baseC s) (baseQ s) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (1/2) probe (by norm_num) (by norm_num)
  have hbad := congrArg y he
  norm_num [rejected,realize,reduced,baseC,baseQ,probe,mk,u,v,y,z] at hbad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @old_rot_reduced) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨old_rot_reduced, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@old_rot_reduced) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldRotationReducedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldRotationReducedProbe.family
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
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldRotationReducedProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PolarRotationReducedProbe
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
  Law R := ∀ (s : ℝ) (X : Light) (_hs : s ≠ 0) (_hq : 1+2*s ≠ 0),
    R.readout () () s 1 (-1) X = reduced s (-1) (baseC s) (baseQ s) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (1/2) probe (by norm_num) (by norm_num)
  have hbad := congrArg y he
  norm_num [rejected,realize,reduced,baseC,baseQ,probe,mk,u,v,y,z] at hbad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @polar_rot_reduced) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨polar_rot_reduced, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@polar_rot_reduced) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PolarRotationReducedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PolarRotationReducedProbe.family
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
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.PolarRotationReducedProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldReducedCompositionProbe
open _root_.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
private abbrev sig : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ → ℝ → Light → Light)
private def actual : Realization sig :=
  realize sig (fun _ _ s b c q X => reduced s b c q X) (fun e => nomatch e)
private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ _ _ _ => mk 0 0 0 0) (fun e => nomatch e)
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (s c q C Q : ℝ) (X : Light) (_hs : s ≠ 0),
    R.readout () () s 1 c q (reduced s 1 C Q X) =
      reduced s 1 (c*C-2*s*q*Q) (q*C+c*Q) X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (1/2) 1 0 1 0 probe (by norm_num)
  have hbad := congrArg z he
  norm_num [rejected,realize,reduced,probe,mk,u,v,y,z] at hbad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), (1/2), 1, ?_⟩
  intro h
  have he := congrArg u (congrFun (congrFun (congrFun (congrFun h 1) 0) 1) probe)
  norm_num [actual,realize,reduced,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @old_reduced_comp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨old_reduced_comp, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@old_reduced_comp) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldReducedCompositionProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldReducedCompositionProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s b c q X => reduced s b c q X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","fn","fn","fn","fn","fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
#print axioms family
#print axioms registration
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldReducedCompositionProbe

namespace Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldIterationReducedProbe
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
  Law R := ∀ (s : ℝ) (X : Light) (_hs : s ≠ 0) (_hq : 1+2*s ≠ 0) (k : ℕ),
    (R.readout () () s 1 1)^[k] X = reduced s 1 (coeff s k).1 (coeff s k).2 X
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (1/2) probe (by norm_num) (by norm_num) 1
  have hbad := congrArg y he
  norm_num [rejected,realize,reduced,coeff,baseC,baseQ,probe,mk,u,v,y,z] at hbad
private theorem dependence : ObservationalDependence sig actual := by
  intro i
  refine ⟨(), 0, (1/2), ?_⟩
  intro h
  have he := congrArg v (congrFun (congrFun (congrFun h 1) 1) probe)
  norm_num [actual,realize,rot,side,plane,probe,mk,u,v,y,z] at he
def family : Registration arena (type_of% @old_iterate_reduced) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨old_iterate_reduced, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence
def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@old_iterate_reduced) (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldIterationReducedProbe.unit
  realizationName := `Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldIterationReducedProbe.family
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
end Reg.D5.S3.Geometry.Hyperideal.ProjectiveVolume.MarkedEllipticDegeneration.OldIterationReducedProbe


