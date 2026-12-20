import D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Typed registrations for the fixed-matrix declarations of AnchoredFiveByFiveDefect. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2048

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
  (all_rotations_gap concrete_orbit_ratio rawOrbitPoint)
open _root_.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveFrobenius (Joint Rotation)
open _root_.R99ConcreteWeyl (S W perturbation_hermitian)

noncomputable section

private abbrev Gram := Matrix Joint Joint ℝ

private theorem norm_sq_one_ne_zero : ‖(1 : Gram)‖ ^ 2 ≠ ‖(0 : Gram)‖ ^ 2 := by
  rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr one_ne_zero)

namespace RotationGap

private inductive Role where
  | reference | target | baseline

private instance : DecidableEq Role := fun left right => by
  cases left <;> cases right
  all_goals first | exact isTrue rfl | exact isFalse (by intro h; cases h)

private instance : Fintype Role :=
  ⟨{.reference, .target, .baseline}, by intro role; cases role <;> simp⟩

private abbrev signature : Signature where
  Params := Unit
  State _ := Gram
  Role := Role
  finiteRole := inferInstance
  nonemptyRole := ⟨.reference⟩
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (P Q : Rotation) (_hP : Pᵀ * P = 1) (_hp : P.det = 1)
    (_hQ : Qᵀ * Q = 1) (_hq : Q.det = 1) {t : ℝ} (_ht : 0 ≤ t),
    let T := rawOrbitPoint P Q
    (1 - 2*t) * model.readout .reference () (S - T) ≤
      model.readout .target () (S - t • W - T) - model.readout .baseline () (S - t • W - S)

private def rejected (changed : Role) : Realization signature :=
  realize signature
    (fun role _ A => if role = changed then (if changed = .target then -1 else 1) else ‖A‖ ^ 2)
    (fun e => nomatch e)

private theorem rejects (changed : Role) : ¬ arena.Law (rejected changed) := by
  intro law
  have atIdentity := law 1 1 (by simp) Matrix.det_one (by simp) Matrix.det_one
    (t := 0) (by norm_num)
  cases changed <;> norm_num [rejected, realize, rawOrbitPoint, reduceCtorEq] at atIdentity

private theorem sensitivity : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨rejected i, ?_, ?_, rejects i⟩
    · intro j h
      funext p A
      simp [actual, rejected, realize, h]
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def source : Registration arena (type_of% @all_rotations_gap) where
  actual := realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@all_rotations_gap, rejected .reference, rejects .reference⟩
  sensitivity := sensitivity
  dependence := fun _ => ⟨(), 1, 0, norm_sq_one_ne_zero⟩

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_rotations_gap) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect.all_rotations_gap.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect.RotationGap.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
        stateBinder := 0
        stateOperand := some #["fn", "arg", "arg"]
        functionOperand := false
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
        stateBinder := 0
        stateOperand := some #["fn", "arg", "arg"]
        functionOperand := false
        booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
        stateBinder := 0
        stateOperand := some #["fn", "arg", "arg"]
        functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotationGap

namespace OrbitRatio

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Gram) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ {t : ℝ} (_ht : 0 < t) (_ht' : t < 1/4),
    let h := 5 - (perturbation_hermitian t).eigenvalues₀ 0
    ∃ d : ℝ, IsLeast {d' : ℝ | ∃ P Q : Rotation,
      Pᵀ * P = 1 ∧ P.det = 1 ∧ Qᵀ * Q = 1 ∧ Q.det = 1 ∧
      d' = model.readout () () (S - t • W - rawOrbitPoint P Q)} d ∧
      0 < h ∧ (125 / 44 : ℝ) < d / h^2 ∧ d / h^2 ≤ 125 / 44 + t / 100

private theorem rejects : ¬ arena.Law rejected := by
  intro law
  obtain ⟨d, hmin, _, hlower, _⟩ :=
    law (t := (1 / 8 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, _, hd⟩ := hmin.1
  change d = 0 at hd
  rw [hd, zero_div] at hlower
  norm_num at hlower

def source : Registration arena (type_of% @concrete_orbit_ratio) where
  actual := realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@concrete_orbit_ratio, rejected, rejects⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := fun _ => ⟨(), 1, 0, norm_sq_one_ne_zero⟩

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@concrete_orbit_ratio) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect.concrete_orbit_ratio.audit
  realizationName := `Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect.OrbitRatio.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => ‖A‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg",
          "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg"]
        stateBinder := 0
        stateOperand := some #["fn", "arg", "arg"]
        functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrbitRatio

end
end Reg.D5.S3.Quantum.Information.GramGeometry.AnchoredFiveByFiveDefect
