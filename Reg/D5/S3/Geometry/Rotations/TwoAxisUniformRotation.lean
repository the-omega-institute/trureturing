import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.Rotations.TwoAxisUniformRotation

/-! Source-bound observation of the axis separation in each of the two rotation laws. -/

noncomputable section

open LeanInformationAudit Real InnerProductGeometry
open scoped InnerProductSpace
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.TwoAxisFiniteRotation
open _root_.D5.S3.Geometry.Rotations.TwoAxisPaidRotation (IsLabeledAxisWord)
open _root_.D5.S3.Geometry.Rotations.TwoAxisUniformRotation

namespace Reg.D5.S3.Geometry.Rotations.TwoAxisUniformRotation

abbrev signature := _root_.Reg.Support.UniverseSingleReadout.signature
  Space (fun _ => Space) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ a b => angle a b) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => π) (fun e => nomatch e)

private def a₀ : Space := WithLp.toLp 2 ![1, 0, 0]
private def b₀ : Space := WithLp.toLp 2 ![0, 1, 0]

private theorem a₀_unit : ‖a₀‖ = 1 := by
  norm_num [a₀, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

private theorem b₀_unit : ‖b₀‖ = 1 := by
  norm_num [b₀, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

private theorem separation : angle a₀ b₀ = π / 2 := by
  apply (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
  norm_num [a₀, b₀, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨a₀, a₀, b₀, ?_⟩
  change angle a₀ a₀ ≠ angle a₀ b₀
  rw [separation, angle_self (norm_ne_zero_iff.mp (by rw [a₀_unit]; norm_num))]
  positivity

namespace Schedule

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {a b : Space}, ‖a‖ = 1 → ‖b‖ = 1 → angle a b ≤ π / 2 →
    ∀ (length : ℕ) (R : Orthogonal), determinant R = 1 →
    let d := O.readout () a b
    (match length with
      | 0 => Achieves [] R
      | n + 1 => Achieves (alternatingAxes a b n) R) ↔
    (match length with
      | 0 => R = 1
      | 1 => R a = a
      | n + 2 =>
        let t := angle ((alternatingAxes a b (n + 1)).getLastD a) (R a)
        if n = 0 then t = d else t ≤ (n + 1 : ℕ) * d)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hdet : determinant (1 : Orthogonal) = 1 := (axisCircle a₀).one_mem.1
  have hI : Achieves (alternatingAxes a₀ b₀ 1) 1 :=
    ⟨1, (axisCircle a₀).one_mem, 1, ⟨1, (axisCircle b₀).one_mem, 1, rfl, by simp⟩, by simp⟩
  have heq := (h a₀_unit b₀_unit separation.le 2 1 hdet).mp hI
  change angle b₀ a₀ = π at heq
  rw [angle_comm b₀ a₀, separation] at heq
  linarith [pi_pos]

def family : Registration arena (type_of% (@alternating_schedule_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨alternating_schedule_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alternating_schedule_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Rotations.TwoAxisUniformRotation.alternating_schedule_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.TwoAxisUniformRotation.Schedule.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a b => angle a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.TwoAxisUniformRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Schedule

namespace Uniform

abbrev arena : Arena where
  signature := signature
  Law O := ∀ {a b : Space}, ‖a‖ = 1 → ‖b‖ = 1 → 0 < angle a b → angle a b ≤ π / 2 →
    let d := O.readout () a b
    let N := ⌈π / d⌉₊
    (∀ R : Orthogonal, determinant R = 1 → ∃ w : List (Bool × Orthogonal),
      IsLabeledAxisWord a b w ∧ (w.map Prod.snd).prod = R ∧ w.length ≤ N + 1) ∧
    ∃ R : Orthogonal, determinant R = 1 ∧ ∀ w : List (Bool × Orthogonal),
      IsLabeledAxisWord a b w → (w.map Prod.snd).prod = R → N < w.length

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hpos : 0 < angle a₀ b₀ := separation ▸ (by positivity : 0 < π / 2)
  have hN : ⌈π / angle a₀ b₀⌉₊ = 2 := by
    rw [separation, show π / (π / 2) = 2 by field_simp, Nat.ceil_ofNat]
  obtain ⟨R, hR, hlong⟩ := (uniform_word_length a₀_unit b₀_unit hpos separation.le).2
  obtain ⟨w, hw, he, hshort⟩ := (h a₀_unit b₀_unit hpos separation.le).1 R hR
  change w.length ≤ ⌈π / π⌉₊ + 1 at hshort
  rw [div_self pi_ne_zero, Nat.ceil_one] at hshort
  have hlength := hlong w hw he
  change ⌈π / angle a₀ b₀⌉₊ < w.length at hlength
  omega

def family : Registration arena (type_of% (@uniform_word_length)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨uniform_word_length, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@uniform_word_length) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Rotations.TwoAxisUniformRotation.uniform_word_length.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Rotations.TwoAxisUniformRotation.Uniform.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a b => angle a b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.TwoAxisUniformRotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniform

end Reg.D5.S3.Geometry.Rotations.TwoAxisUniformRotation
