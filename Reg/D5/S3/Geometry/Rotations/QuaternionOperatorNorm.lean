import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.Rotations.QuaternionOperatorNorm

/-! Source-bound observations of rotation distances and the first-order splitting coefficient. -/

noncomputable section

open Filter LeanInformationAudit NormedSpace Quaternion
open scoped Quaternion Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Rotations.QuaternionOperatorNorm

namespace Reg.D5.S3.Geometry.Rotations.QuaternionOperatorNorm

private theorem norm_dependence (E : Type) [SeminormedAddGroup E]
    (x : E) (hx : ‖x‖ ≠ 0) :
    ObservationalDependence
      (_root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => E) (fun _ => ℝ))
      (realize _ (fun _ _ y => ‖y‖) (fun e => nomatch e)) := by
  intro _
  refine ⟨(), x, 0, ?_⟩
  change ‖x‖ ≠ ‖(0 : E)‖
  simpa using hx

namespace Distance

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Space →L[ℝ] Space) (fun _ => ℝ)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {p q : ℍ[ℝ]}, normSq p = 1 → normSq q = 1 →
    O.readout () () (rotation p - rotation q) = 2 * ‖(star p * q).im‖

def actual : Realization signature :=
  realize signature (fun _ _ A => ‖A‖) (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem bad_fails : ¬ arena.Law bad := by
  intro h
  have h' := h (p := 1) (q := 1) (by simp) (by simp)
  change (1 : ℝ) = 2 * ‖(star (1 : ℍ[ℝ]) * 1).im‖ at h'
  simp at h'

def family : Registration arena (type_of% (@norm_rotation_sub)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@norm_rotation_sub, bad, bad_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_fails
  dependence := norm_dependence _ (1 : Space →L[ℝ] Space) (by simp)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_rotation_sub) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Rotations.QuaternionOperatorNorm.norm_rotation_sub.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.QuaternionOperatorNorm.Distance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => ‖A‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionOperatorNorm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

namespace Reverse

/- The two roles follow the order of the multiplication in the two sides. -/

abbrev signature : Signature where
  Params := Unit
  State _ := Space →L[ℝ] Space
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law O := ∀ (a b : Space) (n : ℕ),
    O.readout true ()
      ((exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
        exp (generator (a + b))) =
    O.readout false ()
      ((exp ((n : ℝ)⁻¹ • generator b) * exp ((n : ℝ)⁻¹ • generator a)) ^ n -
        exp (generator (b + a)))

def actual : Realization signature :=
  realize signature (fun _ _ A => ‖A‖) (fun e => nomatch e)

def bad (i : Bool) : Realization signature :=
  realize signature (fun j _ A => if j = i then 1 else ‖A‖) (fun e => nomatch e)

private theorem bad_fails (i : Bool) : ¬ arena.Law (bad i) := by
  intro h
  have h' := h 0 0 0
  have hz : generator (0 : Space) = 0 := by
    ext x
    simp [generator]
  cases i <;> simp [bad, realize, hz] at h'

def family : Registration arena (type_of% (@norm_trotter_error_reverse)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨norm_trotter_error_reverse, bad false, bad_fails false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨bad i, ?_, rfl, bad_fails i⟩
      intro j hj
      funext p A
      change ‖A‖ = if j = i then 1 else ‖A‖
      simp [hj]
    · intro i
      exact nomatch i
  dependence := by
    intro _
    refine ⟨(), 1, 0, ?_⟩
    change ‖(1 : Space →L[ℝ] Space)‖ ≠ ‖(0 : Space →L[ℝ] Space)‖
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_trotter_error_reverse) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Rotations.QuaternionOperatorNorm.norm_trotter_error_reverse.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.QuaternionOperatorNorm.Reverse.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => ‖A‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionOperatorNorm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reverse

namespace FirstOrder

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Space) (fun _ => ℝ)

abbrev arena : Arena where
  signature := signature
  Law O := ∀ a b : Space,
    Tendsto (fun n : ℕ => (n : ℝ) *
      ‖(exp ((n : ℝ)⁻¹ • generator a) * exp ((n : ℝ)⁻¹ • generator b)) ^ n -
        exp (generator (a + b))‖) atTop
      (𝓝 (O.readout () () (generator a b) * |Real.sinc (‖a + b‖ / 2)| / 2))

def actual : Realization signature :=
  realize signature (fun _ _ x => ‖x‖) (fun e => nomatch e)

def bad : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem bad_fails : ¬ arena.Law bad := by
  intro h
  have hbad := h 0 0
  have hactual := tendsto_trotter_error 0 0
  change Tendsto _ atTop (𝓝 ((1 : ℝ) * |Real.sinc (‖(0 : Space) + 0‖ / 2)| / 2)) at hbad
  have heq := tendsto_nhds_unique hactual hbad
  norm_num at heq

def family : Registration arena (type_of% (@tendsto_trotter_error)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tendsto_trotter_error, bad, bad_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ bad_fails
  dependence := norm_dependence _ (WithLp.toLp 2 ![1, 0, 0] : Space)
    (by norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three])

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tendsto_trotter_error) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Rotations.QuaternionOperatorNorm.tendsto_trotter_error.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.QuaternionOperatorNorm.FirstOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => ‖x‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.QuaternionOperatorNorm
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirstOrder

end Reg.D5.S3.Geometry.Rotations.QuaternionOperatorNorm
