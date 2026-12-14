import D5.S3.Geometry.UnitQuaternions.OctantRestart.CentralReadout
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the central restart law on all Borel events. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.CentralReadout

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.OctantRestart
open LeanInformationAudit Set MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Point := ℝ × ℝ

private noncomputable abbrev center : Point := (1/3, 1/3)

private abbrev signature : Signature.{0,0,0,0,0} where
  Params := ℕ
  State _ := Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Point
  Anchor := Empty
  finiteAnchor := inferInstance

private noncomputable def actual : Realization signature :=
  realize signature (fun _ r => oppositeEdgeCentralProjective r) (fun e => nomatch e)

private def identityReadout : Realization signature :=
  realize signature (fun _ _ z => z) (fun e => nomatch e)

private noncomputable abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law realization :=
    ∀ (r : ℕ) (_ : 0 < r) (w : Point → ℝ) (_ : ContinuousOn w (planarCap 1))
      (_ : ∀ z ∈ planarCap 1, 0 ≤ w z) (_ : 0 < w center),
      let f := realization.readout () r
      (∀ E : Set Point, MeasurableSet E → E ⊆ planarCap 1 →
        (∫ z in f '' E, w z ∂planarArea) / (∫ z in f '' planarCap 1, w z ∂planarArea) =
        (∫ z in E, w z ∂planarArea) / (∫ z in planarCap 1, w z ∂planarArea)) ↔
        ∀ z ∈ planarCap 1, w z = w center

private theorem rejectsIdentity : ¬ arena.Law identityReadout := by
  intro law
  let w : Point → ℝ := fun z => z.1 + 1
  have hw : ContinuousOn w (planarCap 1) :=
    (continuous_fst.add continuous_const).continuousOn
  have hn : ∀ z ∈ planarCap 1, 0 ≤ w z := fun z hz =>
    add_nonneg hz.1 zero_le_one
  have hc : 0 < w center := by norm_num [w, center]
  have constant := (law 1 Nat.one_pos w hw hn hc).mp (by
    intro E _ _
    simp [identityReadout, realize])
  have h := constant (0, 0) (by norm_num [planarCap])
  norm_num [w, center] at h

noncomputable def source : Registration arena (type_of% @central_restart_law_iff_constant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨central_restart_law_iff_constant, identityReadout, rejectsIdentity⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨identityReadout, ?_, ?_, rejectsIdentity⟩
      · intro j ne
        exact (ne (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    refine ⟨1, (0, 0), (1, 0), ?_⟩
    intro equal
    have h := congrArg Prod.fst equal
    change (oppositeEdgeCentralProjective 1 (0, 0)).1 =
      (oppositeEdgeCentralProjective 1 (1, 0)).1 at h
    rw [central_projective_map] at h
    change (centeredScale ((-1/2)^1) center (0, 0)).1 =
      (centeredScale ((-1/2)^1) center (1, 0)).1 at h
    norm_num [centeredScale, center] at h

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@central_restart_law_iff_constant) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.OctantRestart.central_restart_law_iff_constant.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.CentralReadout.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ r => oppositeEdgeCentralProjective r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.OctantRestart.CentralReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.OctantRestart.CentralReadout
