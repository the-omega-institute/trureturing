import D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Topology.Separation.Connected

namespace Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension

open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit Matrix

set_option autoImplicit false
noncomputable section

private abbrev State := specialOrthogonalGroup Cell ℚ

private abbrev densitySignature : Signature :=
  signature Unit (fun _ => State) (fun _ => State)

private def actual : Realization densitySignature :=
  realize densitySignature (fun _ _ R => R) (fun e => nomatch e)

private def erased : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := densitySignature
  Law O :=
    (∃ R : State,
      DenseAffineExtension (O.readout () () R)) ∧
      ¬ DenseAffineExtension 1

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨⟨_, hdense⟩, hidentity⟩
  exact hidentity hdense

private theorem actual_dependence : ObservationalDependence densitySignature actual := by
  intro _
  obtain ⟨⟨R, hU⟩, hidentity⟩ :=
    rational_rotation_affine_generates_dense
  refine ⟨(), R, 1, ?_⟩
  change R ≠ 1
  intro eq
  exact hidentity (eq ▸ hU)

def family : Registration arena (type_of% rational_rotation_affine_generates_dense) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_rotation_affine_generates_dense, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    rational_rotation_affine_generates_dense (Realization densitySignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.rational_rotation_affine_generates_dense.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end
open _root_.Reg.Support

noncomputable section

namespace PlaneIndexOther

universe u_1

private abbrev Params := Σ I : Type u_1, Σ _ : I, I

private abbrev observationSignature : Signature :=
  UniverseSingleReadout.signature Params
    (fun p => {x : p.1 // ¬ (x = p.2.1 ∨ x = p.2.2)}) (fun p => p.1)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ _ x => x.val) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ p _ => p.2.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := ∀ {I : Type u_1} [_d : DecidableEq I] (i j : I) (h : i ≠ j)
      (x : {x : I // ¬ (x = i ∨ x = j)}),
    planeIndex i j h (Sum.inr x) = O.readout () ⟨I, i, j⟩ x

private abbrev Test := ULift.{u_1} (Fin 4)
private abbrev t (n : Fin 4) : Test.{u_1} := ⟨n⟩

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro law
  have e := @law Test.{u_1} inferInstance (t 0) (t 1) (by decide)
    ⟨t 2, by decide⟩
  exact (by decide : (t 2 : Test) ≠ t 0) e

private theorem actual_dependence : ObservationalDependence observationSignature.{u_1} actual := by
  rintro ⟨⟩
  exact ⟨⟨Test.{u_1}, t 0, t 1⟩,
    ⟨t 2, by decide⟩, ⟨t 3, by decide⟩, by decide⟩

def family : Registration arena.{u_1} (type_of% @planeIndex_other.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeIndex_other.{u_1}, erased, erased_fails⟩
  sensitivity := UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@planeIndex_other.{u_1}) (Realization observationSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.planeIndex_other.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.PlaneIndexOther.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end PlaneIndexOther

namespace PlaneMatrixApply

universe u_1 u_2

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ I : Type u_1, Σ _ : DecidableEq I, Σ R : Type u_2, Σ _ : Ring R, Σ _ : I, Σ _ : I,
    Σ _ : R, Σ _ : R, I

private abbrev observationSignature : Signature :=
  UniverseSingleReadout.signature Params (fun p => p.1) (fun p => p.2.2.1)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ p l =>
    letI : DecidableEq p.1 := p.2.1
    letI : Ring p.2.2.1 := p.2.2.2.1
    let ⟨i, j, c, s, k⟩ := p.2.2.2.2
    if k = i then (if l = i then c else if l = j then -s else 0)
    else if k = j then (if l = i then s else if l = j then c else 0)
    else if k = l then 1 else 0) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ p _ => letI : Ring p.2.2.1 := p.2.2.2.1; 0)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := ∀ {I : Type u_1} [d : DecidableEq I] {R : Type u_2} [r : Ring R]
    (i j : I) (h : i ≠ j) (c s : R) (k l : I),
    planeMatrix i j h c s k l = O.readout () ⟨I, d, R, r, i, j, c, s, k⟩ l

private abbrev TestI := ULift.{u_1} (Fin 2)
private abbrev TestR := ULift.{u_2} ℤ

private theorem erased_fails : ¬ arena.{u_1,u_2}.Law erased := by
  intro law
  let i : TestI.{u_1} := ⟨0⟩
  let j : TestI.{u_1} := ⟨1⟩
  have different : i ≠ j := by decide
  have e := @law TestI.{u_1} inferInstance TestR.{u_2} inferInstance i j different 1 0 i i
  change planeMatrix i j different (1 : TestR.{u_2}) 0 i i = 0 at e
  simp [planeMatrix_apply] at e

private theorem actual_dependence : ObservationalDependence observationSignature.{u_2,u_1} actual := by
  intro _
  let i : TestI.{u_1} := ⟨0⟩
  let j : TestI.{u_1} := ⟨1⟩
  have different : j ≠ i := by decide
  refine ⟨⟨TestI.{u_1}, inferInstance, TestR.{u_2}, inferInstance, i, j, 1, 0, i⟩, i, j, ?_⟩
  change (if i = i then (1 : TestR.{u_2}) else if i = j then -0 else 0) ≠
    (if j = i then 1 else if j = j then -0 else 0)
  simp [different]

def family : Registration arena.{u_1,u_2} (type_of% @planeMatrix_apply.{u_1,u_2}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeMatrix_apply.{u_1,u_2}, erased, erased_fails⟩
  sensitivity := UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@planeMatrix_apply.{u_1,u_2}) (Realization observationSignature.{u_2,u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.planeMatrix_apply.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.PlaneMatrixApply.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[0, 2, 4, 5, 7, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end PlaneMatrixApply

namespace CirclePowerDense

private abbrev observationSignature : Signature :=
  signature ℝ (fun _ => ℤ) (fun _ => Circle)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ angle n => Circle.exp angle ^ n) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := ∀ {θ : ℝ}, Real.cos θ = 3 / 5 → DenseRange (fun n : ℤ => O.readout () θ n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have result : DenseRange (fun _ : ℤ => (1 : Circle)) := law seed_cos
  have member := result (Circle.exp Real.pi)
  rw [Set.range_const, closure_singleton, Set.mem_singleton_iff] at member
  exact Circle.exp_pi_ne_one member

private theorem actual_dependence : ObservationalDependence observationSignature actual := by
  intro _
  refine ⟨seedAngle, 1, 0, ?_⟩
  change Circle.exp seedAngle ^ (1 : ℤ) ≠ Circle.exp seedAngle ^ (0 : ℤ)
  rw [zpow_one, zpow_zero]
  intro e
  have hRe := congrArg (fun z : Circle => (z : ℂ).re) e
  norm_num [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, seed_cos] at hRe

def family : Registration arena (type_of% @circle_pow_dense) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circle_pow_dense, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@circle_pow_dense) (Realization observationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.circle_pow_dense.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.CirclePowerDense.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end CirclePowerDense

namespace SeedCosine

private abbrev observationSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ _ x => Real.cos x) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := O.readout () () seedAngle = 3 / 5

private theorem erased_fails : ¬ arena.Law erased := by
  change (0 : ℝ) ≠ 3 / 5
  norm_num

private theorem actual_dependence : ObservationalDependence observationSignature actual := by
  intro _
  refine ⟨(), 0, Real.pi, ?_⟩
  change Real.cos 0 ≠ Real.cos Real.pi
  norm_num

def family : Registration arena (type_of% seed_cos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨seed_cos, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (seed_cos) (Realization observationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.seed_cos.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.SeedCosine.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end SeedCosine

namespace LiftSeed

private abbrev observationSignature : Signature :=
  signature Unit (fun _ => Matrix.specialOrthogonalGroup Cell ℚ)
    (fun _ => Matrix.specialOrthogonalGroup Cell ℝ)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ _ A => liftSO A) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := O.readout () () rationalSeed =
    planeCircle cellZero cellOne cellZero_ne_cellOne (Circle.exp seedAngle)

private theorem lift_distinct : liftSO rationalSeed ≠ 1 := by
  intro e
  have h := congrArg (fun A : Matrix.specialOrthogonalGroup Cell ℝ => A.1 cellZero cellZero) e
  change (Rat.castHom ℝ)
    (planeMatrix cellZero cellOne cellZero_ne_cellOne (3 / 5 : ℚ) (4 / 5) cellZero cellZero) = 1 at h
  norm_num [planeMatrix_apply] at h

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  change 1 = planeCircle cellZero cellOne cellZero_ne_cellOne (Circle.exp seedAngle) at h
  exact lift_distinct (lift_seed_eq.trans h.symm)

private theorem actual_dependence : ObservationalDependence observationSignature actual := by
  intro _
  refine ⟨(), rationalSeed, 1, ?_⟩
  change liftSO rationalSeed ≠ liftSO 1
  have hone : liftSO (1 : Matrix.specialOrthogonalGroup Cell ℚ) = 1 := by
    apply Subtype.ext
    ext i j
    simp [liftSO, Matrix.one_apply]
  rw [hone]
  exact lift_distinct

def family : Registration arena (type_of% lift_seed_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨lift_seed_eq, erased, erased_fails⟩
  sensitivity := sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (lift_seed_eq) (Realization observationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.lift_seed_eq.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.LiftSeed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end LiftSeed

end

noncomputable section

namespace PlaneCircleContinuity

universe u_1

private abbrev Params := Σ I : Type u_1, Σ _ : DecidableEq I, Fintype I

private abbrev State (p : Params) :=
  letI : DecidableEq p.1 := p.2.1
  letI : Fintype p.1 := p.2.2
  Circle →* Matrix.specialOrthogonalGroup p.1 ℝ

private abbrev Output (p : Params) :=
  letI : DecidableEq p.1 := p.2.1
  letI : Fintype p.1 := p.2.2
  Circle → Matrix.specialOrthogonalGroup p.1 ℝ

private abbrev observationSignature : Signature :=
  UniverseSingleReadout.signature Params State Output

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ p f =>
    letI : DecidableEq p.1 := p.2.1
    letI : Fintype p.1 := p.2.2
    ⇑f) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ p f z =>
    letI : DecidableEq p.1 := p.2.1
    letI : Fintype p.1 := p.2.2
    @ite _ (z = 1) (Classical.propDecidable _) (f (Circle.exp Real.pi)) (f 1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := ∀ {I : Type u_1} [d : DecidableEq I] [f : Fintype I] (i j : I) (h : i ≠ j),
    Continuous (O.readout () ⟨I, d, f⟩ (planeCircle i j h))

private abbrev Test := ULift.{u_1} (Fin 2)
private abbrev i : Test.{u_1} := ⟨0⟩
private abbrev j : Test.{u_1} := ⟨1⟩
private theorem different : i.{u_1} ≠ j := by decide

private abbrev rotation : Circle →* Matrix.specialOrthogonalGroup Test.{u_1} ℝ :=
  planeCircle i j different

private theorem rotation_pi_ne : rotation.{u_1} (Circle.exp Real.pi) ≠ rotation 1 := by
  intro h
  have hh := congrArg (fun A : Matrix.specialOrthogonalGroup Test.{u_1} ℝ => A.1 i i) h
  change planeMatrix i j different ((Circle.exp Real.pi : Circle) : ℂ).re
    ((Circle.exp Real.pi : Circle) : ℂ).im i i =
    planeMatrix i j different ((1 : Circle) : ℂ).re ((1 : Circle) : ℂ).im i i at hh
  rw [planeMatrix_apply, planeMatrix_apply] at hh
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at hh

private theorem erased_fails : ¬ arena.{u_1}.Law erased := by
  intro law
  have cont := @law Test.{u_1} inferInstance inferInstance i j different
  let g : Circle → Matrix.specialOrthogonalGroup Test.{u_1} ℝ :=
    fun z => @ite _ (z = 1) (Classical.propDecidable _) (rotation (Circle.exp Real.pi)) (rotation 1)
  change Continuous g at cont
  have hclosed : IsClosed (g ⁻¹' {rotation 1}) := isClosed_singleton.preimage cont
  have fiber : g ⁻¹' {rotation 1} = ({1} : Set Circle)ᶜ := by
    ext z
    by_cases hz : z = 1
    · change (g z = rotation 1) ↔ z ∉ ({1} : Set Circle)
      rw [show g z = rotation (Circle.exp Real.pi) by simp only [g, ite_eq_left hz]]
      simp only [rotation_pi_ne, Set.mem_singleton_iff, hz, not_true_eq_false]
    · change (g z = rotation 1) ↔ z ∉ ({1} : Set Circle)
      rw [show g z = rotation 1 by simp only [g, ite_eq_right hz]]
      simp only [Set.mem_singleton_iff, hz, not_false_eq_true]
  have hopen : IsOpen ({1} : Set Circle) := by
    rw [fiber] at hclosed
    exact isClosed_compl_iff.mp hclosed
  let : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, Circle.exp_pi_ne_one⟩⟩
  exact not_isOpen_singleton (1 : Circle) hopen

private theorem actual_dependence : ObservationalDependence observationSignature.{u_1} actual := by
  rintro ⟨⟩
  refine ⟨⟨Test.{u_1}, inferInstance, inferInstance⟩, rotation, 1, ?_⟩
  change (⇑rotation.{u_1} : Circle → Matrix.specialOrthogonalGroup Test.{u_1} ℝ) ≠ ⇑(1 :
    Circle →* Matrix.specialOrthogonalGroup Test.{u_1} ℝ)
  intro eq
  have eπ := congrFun eq (Circle.exp Real.pi)
  exact rotation_pi_ne (by simpa using eπ)

def family : Registration arena.{u_1} (type_of% @planeCircle_continuous.{u_1}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@planeCircle_continuous.{u_1}, erased, erased_fails⟩
  sensitivity := UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@planeCircle_continuous.{u_1}) (Realization observationSignature.{u_1}) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.planeCircle_continuous.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.PlaneCircleContinuity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end PlaneCircleContinuity

end
namespace SeedEndpoints

private abbrev observationSignature : Signature :=
  signature Unit (fun _ => Cell) (fun _ => Cell → Prop)

private def actual : Realization observationSignature :=
  realize observationSignature (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private def erased : Realization observationSignature :=
  realize observationSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := observationSignature
  Law O := O.readout () () cellZero cellOne

private theorem erased_fails : ¬ arena.Law erased := fun h => h

private theorem actual_dependence : ObservationalDependence observationSignature actual := by
  rintro ⟨⟩
  refine ⟨(), cellZero, cellOne, ?_⟩
  intro readout_eq
  have endpoint_eq := congrFun readout_eq cellOne
  change (cellZero ≠ cellOne) = (cellOne ≠ cellOne) at endpoint_eq
  exact (endpoint_eq.mp cellZero_ne_cellOne) rfl

def family : Registration arena (type_of% cellZero_ne_cellOne) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cellZero_ne_cellOne, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cellZero_ne_cellOne (Realization observationSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Algebra.AffineWalsh.cellZero_ne_cellOne.audit
  realizationName := `Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension.SeedEndpoints.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observationSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end SeedEndpoints

end Reg.D5.S3.Quantum.Algebra.AffineWalsh.DenseRealExtension
