import D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.FrameGeometry
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
open scoped Quaternion Matrix

namespace Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.FrameGeometry

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.Cube
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.Coordinates (imaginary)
open _root_.D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame (Reference rotation)

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Q) (fun _ => Q)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ {left middle right q₀ : Q},
        (Quaternion.normSq left = 1 ∧ left.re = 1/2) →
        (Quaternion.normSq middle = 1 ∧ middle.re = 1/2) →
        (Quaternion.normSq right = 1 ∧ right.re = 1/2) →
        (Quaternion.normSq q₀ = 1) →
        (gate middle right (gate left middle q₀) = gate left right q₀) →
        (pairing q₀ (gate left middle q₀) = 0) →
        (pairing q₀ (gate left right q₀) = 0) →
        (pairing (gate left middle q₀) (gate left right q₀) = 0) →
    let q₁ := gate left middle q₀
    let q₂ := gate left right q₀
    let L := loopTransport q₀ q₁ q₂
    let G := gateReturn left middle
    let loss := fun v => Quaternion.normSq (L v-v) + Quaternion.normSq (G v-v)
    (∃ (F : Q ≃ₐ[ℝ] Q) (positive : Bool),
      (∀ v, Quaternion.normSq (F v) = Quaternion.normSq v) ∧
      (∀ v, (F v).re = v.re) ∧
      (∀ v, L (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction quarter v)) ∧
      (∀ v, G (tangentVector q₀ F v) = tangentVector q₀ F (matrixAction (cycle positive) v)) ∧
      (Submonoid.closure ({quarter, cycle positive} : Set M) : Set M) = Set.range rotation ∧
      Function.Injective rotation ∧ Fintype.card Reference = 24 ∧
      (((quarter.trace : ℤ) : ℝ)-1)/2 = Real.cos (Real.pi/2) ∧
      ((((cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos (2*Real.pi/3) ∧
      ((((quarterᵀ * cycle positive).trace : ℤ) : ℝ)-1)/2 = Real.cos Real.pi ∧
      (∀ x y z : ℝ, x^2+y^2+z^2 = 1 →
        (loss (q₀ * F (imaginary x y z)) = 1 ↔
          -x = (if positive then 1 else -1) * y ∧ z = 2*x))) ∧
    (∃ h g, pairing q₀ h = 0 ∧ pairing q₀ g = 0 ∧
      Quaternion.normSq h = 1 ∧ Quaternion.normSq g = 1 ∧
      L h = h ∧ G g = g ∧ (pairing h g)^2 = 1/3) ∧
    (∀ v, pairing q₀ v = 0 → Quaternion.normSq (R.readout () () v) = 1 → 1 ≤ loss v) ∧
    (∃ v, pairing q₀ v = 0 ∧ Quaternion.normSq v = 1 ∧ loss v = 1)

private def actual : Realization signature :=
  realize signature (fun _ _ v => v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let a : Q := ⟨1/2,-1/2,-1/2,-1/2⟩
  let b : Q := ⟨1/2,-1/2,1/2,1/2⟩
  let p : Q := ⟨0,0,0,1⟩
  have h := law (left := a) (middle := b) (right := a) (q₀ := p)
    (by norm_num [a,Quaternion.normSq_def'])
    (by norm_num [b,Quaternion.normSq_def'])
    (by norm_num [a,Quaternion.normSq_def'])
    (by norm_num [p,Quaternion.normSq_def'])
    (by norm_num [a,b,p,gate])
    (by norm_num [a,b,p,gate,pairing])
    (by norm_num [a,b,p,gate,pairing])
    (by norm_num [a,b,p,gate,pairing])
  have hzero := h.2.2.1 (0 : Q) (by simp [pairing]) (by change Quaternion.normSq (1 : Q) = 1; simp)
  norm_num [loopTransport,arcEnd,gateReturn,pairing] at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), (0 : Q), 1, by change (0 : Q) ≠ 1; exact zero_ne_one⟩

def source : Registration arena (type_of% (@strict_reunion_frames)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨strict_reunion_frames, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@strict_reunion_frames) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.strict_reunion_frames.__information_unit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.FrameGeometry.source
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
    owner := `D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.FrameGeometry
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg",
        "fn", "arg", "body", "body", "domain", "fn", "arg", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end


end Reg.D5.S3.Geometry.UnitQuaternions.Holonomy.StrictReunion.FrameGeometry
