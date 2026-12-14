import D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
open scoped Quaternion Matrix

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Q) (fun _ => Q)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {p q v : Q}, Quaternion.normSq p = 1 → Quaternion.normSq q = 1 →
      pairing p q = 0 → pairing p (R.readout () () v) = 0 →
    roundArc p q 0 = p ∧ roundArc p q (Real.pi/2) = q ∧
      parallelField p q v 0 = v ∧ parallelField p q v (Real.pi/2) = arcEnd p q v ∧
      ∀ t : ℝ, Quaternion.normSq (roundArc p q t) = 1 ∧
        pairing (roundArc p q t) (parallelField p q v t) = 0 ∧
        HasDerivAt (parallelField p q v) (-(pairing q v) • roundArc p q t) t

private def actual : Realization signature :=
  realize signature (fun _ _ v => v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let q : Q := ⟨0,1,0,0⟩
  have h := law (p := 1) (q := q) (v := 1)
    (by simp) (by norm_num [q,Quaternion.normSq_def'])
    (by norm_num [q,pairing]) (by change pairing 1 0 = 0; simp [pairing])
  obtain ⟨ha, _, hb, _, hall⟩ := h
  have h0 := (hall 0).2.1
  rw [ha,hb,pairing_self] at h0
  norm_num at h0

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), (0 : Q), 1, by change (0 : Q) ≠ 1; exact zero_ne_one⟩

def source : Registration arena (type_of% (@round_orthogonal_arc_transport)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨round_orthogonal_arc_transport, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@round_orthogonal_arc_transport) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.round_orthogonal_arc_transport.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end


end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.OrthogonalTransport
