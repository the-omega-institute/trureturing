import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison

open _root_.PositiveWeightComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped RealInnerProductSpace

noncomputable section
universe u

private abbrev Params :=
  Σ V : Type u, Σ group : NormedAddCommGroup V,
    Σ _ : (letI := group; InnerProductSpace ℝ V), V

private abbrev arcSignature : Signature.{u+1,u,0,0,0} :=
  signature Params.{u} (fun p => p.1) (fun _ => ℝ)

private def observe (p : Params.{u}) (w : p.1) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  projectiveAngle p.2.2.2 w

private def actual : Realization arcSignature.{u} :=
  realize arcSignature (fun _ => observe) (fun e => nomatch e)

private def zeroReadout : Realization arcSignature.{u} :=
  realize arcSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := arcSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {e f u v w : V} (_ : ‖e‖ = 1) (_ : ‖f‖ = 1) (_ : ⟪e, f⟫ = 0)
    (_ : ‖u‖ = 1) (_ : ‖v‖ = 1) (_ : ‖w‖ = 1)
    {δ a b η l r : ℝ} (_ : 0 ≤ δ) (_ : δ ≤ Real.pi / 2)
    (_ : 0 < a) (_ : 0 < b) (_ : 0 ≤ η) (_ : 0 < l) (_ : 0 < r),
    let q := pinArc e f
    let A := q 0
    let B := q δ
    let d := R.readout () ⟨V, group, space, v⟩ w
    ∃ tv tu tw : ℝ, 0 ≤ tv ∧ tv ≤ tu ∧ tu ≤ tw ∧ tw ≤ δ ∧
      tw - tv = min d δ ∧
      action a b η l r A B (q tu) (q tv) (q tw) ≤ action a b η l r A B u v w ∧
      ((δ < d ∨
        δ < projectiveAngle A v + d + projectiveAngle w B ∨
        d < projectiveAngle v u + projectiveAngle u w) →
        action a b η l r A B (q tu) (q tv) (q tw) < action a b η l r A B u v w)

private abbrev Sample := EuclideanSpace ℝ (ULift.{u} (Fin 3))

private def basis (i : Fin 3) : Sample.{u} :=
  EuclideanSpace.single (ULift.up i) 1

private theorem norm_basis (i : Fin 3) : ‖basis.{u} i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one (ULift.up i)

private theorem inner_basis {i j : Fin 3} (hne : i ≠ j) :
    ⟪basis.{u} i, basis.{u} j⟫ = 0 :=
  EuclideanSpace.orthonormal_single.inner_eq_zero
    (fun h => hne (congrArg ULift.down h))

private theorem angle_basis {i j : Fin 3} (hne : i ≠ j) :
    projectiveAngle (basis.{u} i) (basis.{u} j) = Real.pi / 2 := by
  simp [projectiveAngle, inner_basis hne]

private def q := pinArc (basis.{u} 0) (basis.{u} 1)

private theorem q_zero : q.{u} 0 = basis.{u} 0 := by simp [q, pinArc]

private theorem q_half : q.{u} (Real.pi / 2) = basis.{u} 1 := by simp [q, pinArc]

private theorem dist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi / 2) :
    projectiveAngle (q.{u} s) (q.{u} t) = t - s :=
  projectiveAngle_pinArc (norm_basis 0) (norm_basis 1) (inner_basis (by decide : (0 : Fin 3) ≠ 1))
    hst (by linarith)

private theorem angle_self (s : ℝ) : projectiveAngle (q.{u} s) (q.{u} s) = 0 := by
  have hn := norm_pinArc (norm_basis 0) (norm_basis 1)
    (inner_basis (by decide : (0 : Fin 3) ≠ 1)) s
  change ‖q s‖ = 1 at hn
  rw [projectiveAngle, real_inner_self_eq_norm_sq, hn]
  norm_num

private def fixtureCost (u v w : Sample.{u}) : ℝ :=
  action 1 1 0 3 3 (q.{u} 0) (q.{u} (Real.pi / 2)) u v w

private theorem original_cost :
    fixtureCost.{u} (basis 2) (q 0) (q (Real.pi / 2)) = 2 := by
  have h02 := angle_basis.{u} (by decide : (0 : Fin 3) ≠ 2)
  have h21 := angle_basis.{u} (by decide : (2 : Fin 3) ≠ 1)
  simp only [fixtureCost, action, angle_self, mul_zero, add_zero, one_mul, defect,
    Real.sin_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [q_zero, q_half, h02, h21, Real.sin_pi_div_two]
  norm_num

private theorem collapsed_cost {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ Real.pi / 2) :
    fixtureCost.{u} (q s) (q s) (q s) = 3 := by
  simp only [fixtureCost, action, angle_self, dist.{u} le_rfl hs ht, dist.{u} hs ht le_rfl,
    sub_zero, defect, Real.sin_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero,
    Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq s]

private theorem zeroReadoutFails : ¬ arena.{u}.Law zeroReadout := by
  intro law
  have hp : 0 ≤ Real.pi / 2 := by positivity
  have horth := inner_basis.{u} (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨tv, tu, tw, htv, hvu, huw, hwδ, hspan, hle, _⟩ :=
    law (norm_basis 0) (norm_basis 1) horth (norm_basis 2)
      (norm_pinArc (norm_basis 0) (norm_basis 1) horth 0)
      (norm_pinArc (norm_basis 0) (norm_basis 1) horth (Real.pi / 2))
      (δ := Real.pi / 2) (a := 1) (b := 1) (η := 0) (l := 3) (r := 3)
      hp le_rfl zero_lt_one zero_lt_one le_rfl (by norm_num) (by norm_num)
  change tw - tv = min 0 (Real.pi / 2) at hspan
  rw [min_eq_left hp] at hspan
  have htu : tu = tv := by linarith
  have htw : tw = tv := by linarith
  change fixtureCost.{u} (q tu) (q tv) (q tw) ≤
    fixtureCost.{u} (basis 2) (q 0) (q (Real.pi / 2)) at hle
  rw [htu, htw, collapsed_cost htv (htw ▸ hwδ), original_cost] at hle
  norm_num at hle

private theorem observesW : ObservationalDependence arcSignature.{u} actual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, q 0⟩, q 0, q (Real.pi / 2), ?_⟩
  change projectiveAngle (q 0) (q 0) ≠ projectiveAngle (q 0) (q (Real.pi / 2))
  have hp : 0 < Real.pi / 2 := by positivity
  rw [angle_self, dist.{u} le_rfl hp.le le_rfl, sub_zero]
  exact hp.ne

private def arcEvidence :
    Registration arena.{u} (type_of% @action_pinArc_comparison.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@action_pinArc_comparison.{u}, zeroReadout, zeroReadoutFails⟩
  sensitivity := sensitivity arena.Law actual zeroReadout zeroReadoutFails
  dependence := observesW

private def arcAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@action_pinArc_comparison.{u}) (Realization arcSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.action_pinArc_comparison.__information_unit
  realizationName := ``arcEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨arcEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arcSignature.{u} (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private abbrev CalibrationParams :=
  Σ V : Type u, Σ group : NormedAddCommGroup V,
    Σ _ : (letI := group; InnerProductSpace ℝ V), Σ _ : V, Σ _ : V, ℝ

private abbrev calibrationSignature : Signature.{u+1,0,0,0,0} :=
  signature CalibrationParams.{u} (fun _ => ℝ) (fun _ => ℝ)

private def observeCalibration (p : CalibrationParams.{u}) (t : ℝ) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  let e := p.2.2.2.1
  let f := p.2.2.2.2.1
  let s := p.2.2.2.2.2
  projectiveAngle (pinArc e f s) (pinArc e f t)

private def calibrationActual : Realization calibrationSignature.{u} :=
  realize calibrationSignature (fun _ => observeCalibration) (fun e => nomatch e)

private def calibrationZero : Realization calibrationSignature.{u} :=
  realize calibrationSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev calibrationArena : Arena where
  signature := calibrationSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {e f : V}, ‖e‖ = 1 → ‖f‖ = 1 → ⟪e, f⟫ = 0 →
    ∀ {s t : ℝ}, s ≤ t → t - s ≤ Real.pi / 2 →
    R.readout () ⟨V, group, space, e, f, s⟩ t = t - s

private theorem calibrationZeroFails : ¬ calibrationArena.{u}.Law calibrationZero := by
  intro law
  have hp := Real.pi_pos
  have ht : 0 ≤ Real.pi / 4 := by positivity
  have hhalf : Real.pi / 4 - 0 ≤ Real.pi / 2 := by linarith
  have h := law (norm_basis.{u} 0) (norm_basis 1)
    (inner_basis (by decide : (0 : Fin 3) ≠ 1)) ht hhalf
  change 0 = Real.pi / 4 - 0 at h
  linarith

private theorem observesT :
    ObservationalDependence calibrationSignature.{u} calibrationActual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, basis 0, basis 1, 0⟩,
    0, Real.pi / 4, ?_⟩
  change projectiveAngle (q 0) (q 0) ≠ projectiveAngle (q 0) (q (Real.pi / 4))
  have hp := Real.pi_pos
  have ht : 0 ≤ Real.pi / 4 := by positivity
  have hhalf : Real.pi / 4 ≤ Real.pi / 2 := by linarith
  rw [angle_self, dist le_rfl ht hhalf, sub_zero]
  exact ne_of_lt (by positivity)

private def calibrationEvidence :
    Registration calibrationArena.{u} (type_of% @projectiveAngle_pinArc.{u}) where
  actual := calibrationActual
  bridge := Iff.rfl
  variation := ⟨@projectiveAngle_pinArc.{u}, calibrationZero, calibrationZeroFails⟩
  sensitivity := sensitivity calibrationArena.Law calibrationActual calibrationZero calibrationZeroFails
  dependence := observesT

private def calibrationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projectiveAngle_pinArc.{u}) (Realization calibrationSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.projectiveAngle_pinArc.__information_unit
  realizationName := ``calibrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨calibrationArena.{u}⟩
  objectArena := .source ⟨calibrationArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibrationArena ⟨calibrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature.{u} (fun _ => observeCalibration) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
    definition := none
    coordinates := #[0, 3, 4, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def observeOuter (p : Params.{u}) (w : p.1) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  projectiveAngle w p.2.2.2

private def outerActual : Realization arcSignature.{u} :=
  realize arcSignature (fun _ => observeOuter) (fun e => nomatch e)

private abbrev outerArena : Arena where
  signature := arcSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {A v w B : V} (_ : ‖A‖ = 1) (_ : ‖v‖ = 1) (_ : ‖w‖ = 1) (_ : ‖B‖ = 1)
    {l r : ℝ} (_ : 0 < l) (_ : 0 < r)
    (_ : projectiveAngle v w ≤ projectiveAngle A B),
    let x := projectiveAngle A v
    let d := projectiveAngle v w
    let y := R.readout () ⟨V, group, space, B⟩ w
    let δ := projectiveAngle A B
    ∃ x' y' : ℝ, 0 ≤ x' ∧ 0 ≤ y' ∧ x' + d + y' = δ ∧
      l * defect x' + r * defect y' ≤ l * defect x + r * defect y ∧
      (δ < x + d + y → l * defect x' + r * defect y' < l * defect x + r * defect y)

private theorem outerZeroFails : ¬ outerArena.{u}.Law zeroReadout := by
  intro law
  have hself : projectiveAngle (basis.{u} 0) (basis.{u} 0) = 0 := by
    simpa only [q_zero] using angle_self.{u} 0
  have hpin := angle_basis.{u} (by decide : (0 : Fin 3) ≠ 1)
  have hguard : projectiveAngle (basis.{u} 0) (basis.{u} 0) ≤
      projectiveAngle (basis.{u} 0) (basis.{u} 1) := by
    rw [hself, hpin]
    positivity
  obtain ⟨x', y', _, _, hspan, hcost, _⟩ :=
    law (norm_basis 0) (norm_basis 0) (norm_basis 0) (norm_basis 1)
      (l := 1) (r := 1) zero_lt_one zero_lt_one hguard
  change x' + projectiveAngle (basis 0) (basis 0) + y' =
    projectiveAngle (basis 0) (basis 1) at hspan
  change 1 * defect x' + 1 * defect y' ≤ 1 * defect (projectiveAngle (basis 0) (basis 0)) +
    1 * defect 0 at hcost
  rw [hself, hpin] at hspan
  have hy : y' = Real.pi / 2 - x' := by linarith
  rw [hself, hy] at hcost
  simp [defect, Real.sin_pi_div_two_sub] at hcost
  linarith [Real.sin_sq_add_cos_sq x']

private theorem observesOuter : ObservationalDependence arcSignature.{u} outerActual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, basis 1⟩, basis 1, basis 2, ?_⟩
  change projectiveAngle (basis 1) (basis 1) ≠ projectiveAngle (basis 2) (basis 1)
  have hself : projectiveAngle (basis.{u} 1) (basis.{u} 1) = 0 := by
    simpa only [q_half] using angle_self.{u} (Real.pi / 2)
  rw [hself, angle_basis (by decide : (2 : Fin 3) ≠ 1)]
  exact ne_of_lt (by positivity)

private def outerEvidence :
    Registration outerArena.{u} (type_of% @outer_face_comparison.{u}) where
  actual := outerActual
  bridge := Iff.rfl
  variation := ⟨@outer_face_comparison.{u}, zeroReadout, outerZeroFails⟩
  sensitivity := sensitivity outerArena.Law outerActual zeroReadout outerZeroFails
  dependence := observesOuter

private def outerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_face_comparison.{u}) (Realization arcSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.outer_face_comparison.__information_unit
  realizationName := ``outerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨outerArena.{u}⟩
  objectArena := .source ⟨outerArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outerArena ⟨outerEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arcSignature.{u} (fun _ => observeOuter) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def observeSquaredOverlap (p : Params.{u}) (y : p.1) : ℝ :=
  letI := p.2.1
  letI := p.2.2.1
  ⟪p.2.2.2, y⟫ ^ 2

private def overlapActual : Realization arcSignature.{u} :=
  realize arcSignature (fun _ => observeSquaredOverlap) (fun e => nomatch e)

private abbrev overlapArena : Arena where
  signature := arcSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {x y : V}, ‖x‖ = 1 → ‖y‖ = 1 →
    defect (projectiveAngle x y) = 1 - R.readout () ⟨V, group, space, x⟩ y

private theorem overlapZeroFails : ¬ overlapArena.{u}.Law zeroReadout := by
  intro law
  have h := law (norm_basis.{u} 0) (norm_basis 0)
  change defect (projectiveAngle (basis.{u} 0) (basis 0)) = 1 - 0 at h
  have hself : projectiveAngle (basis.{u} 0) (basis 0) = 0 := by
    simpa only [q_zero] using angle_self.{u} 0
  rw [hself] at h
  norm_num [defect] at h

private theorem observesSquaredOverlap : ObservationalDependence arcSignature.{u} overlapActual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, basis 0⟩, basis 0, basis 1, ?_⟩
  change ⟪basis.{u} 0, basis 0⟫ ^ 2 ≠ ⟪basis.{u} 0, basis 1⟫ ^ 2
  rw [real_inner_self_eq_norm_sq, norm_basis, inner_basis (by decide : (0 : Fin 3) ≠ 1)]
  norm_num

private def overlapEvidence :
    Registration overlapArena.{u} (type_of% @defect_projectiveAngle.{u}) where
  actual := overlapActual
  bridge := Iff.rfl
  variation := ⟨@defect_projectiveAngle.{u}, zeroReadout, overlapZeroFails⟩
  sensitivity := sensitivity overlapArena.Law overlapActual zeroReadout overlapZeroFails
  dependence := observesSquaredOverlap

private def overlapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@defect_projectiveAngle.{u}) (Realization arcSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.defect_projectiveAngle.__information_unit
  realizationName := ``overlapEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨overlapArena.{u}⟩
  objectArena := .source ⟨overlapArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source overlapArena ⟨overlapEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arcSignature.{u} (fun _ => observeSquaredOverlap) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PinArcParams :=
  Σ V : Type u, Σ group : NormedAddCommGroup V,
    Σ _ : (letI := group; InnerProductSpace ℝ V), Σ _ : V, V

private abbrev pinArcVectorSignature : Signature.{u+1,0,0,u,0} :=
  signature PinArcParams.{u} (fun _ => ℝ) (fun p => p.1)

private def observePinArcVector (p : PinArcParams.{u}) (s : ℝ) : p.1 :=
  letI := p.2.1
  letI := p.2.2.1
  pinArc p.2.2.2.1 p.2.2.2.2 s

private def pinArcVectorActual : Realization pinArcVectorSignature.{u} :=
  realize pinArcVectorSignature (fun _ => observePinArcVector) (fun e => nomatch e)

private def pinArcVectorZero : Realization pinArcVectorSignature.{u} :=
  realize pinArcVectorSignature (fun _ p _ => letI := p.2.1; (0 : p.1))
    (fun e => nomatch e)

private abbrev pinArcNormArena : Arena where
  signature := pinArcVectorSignature.{u}
  Law R := ∀ {V : Type u} [group : NormedAddCommGroup V] [space : InnerProductSpace ℝ V]
    {e f : V} (_ : ‖e‖ = 1) (_ : ‖f‖ = 1) (_ : ⟪e, f⟫ = 0) (s : ℝ),
    ‖R.readout () ⟨V, group, space, e, f⟩ s‖ = 1

private theorem pinArcVectorZeroFails : ¬ pinArcNormArena.{u}.Law pinArcVectorZero := by
  intro law
  have h := law (norm_basis.{u} 0) (norm_basis 1)
    (inner_basis (by decide : (0 : Fin 3) ≠ 1)) 0
  change ‖(0 : Sample.{u})‖ = 1 at h
  simp at h

private theorem pinArcVectorDepends :
    ObservationalDependence pinArcVectorSignature.{u} pinArcVectorActual := by
  intro _
  refine ⟨⟨Sample.{u}, inferInstance, inferInstance, basis 0, basis 1⟩,
    0, Real.pi / 2, ?_⟩
  change q.{u} 0 ≠ q (Real.pi / 2)
  rw [q_zero, q_half]
  intro h
  have hinner := congrArg (fun v => ⟪basis.{u} 0, v⟫) h
  change ⟪basis.{u} 0, basis 0⟫ = ⟪basis.{u} 0, basis 1⟫ at hinner
  rw [real_inner_self_eq_norm_sq, norm_basis, inner_basis (by decide : (0 : Fin 3) ≠ 1)] at hinner
  norm_num at hinner

private def pinArcNormEvidence :
    Registration pinArcNormArena.{u} (type_of% @norm_pinArc.{u}) where
  actual := pinArcVectorActual
  bridge := Iff.rfl
  variation := ⟨@norm_pinArc.{u}, pinArcVectorZero, pinArcVectorZeroFails⟩
  sensitivity := sensitivity pinArcNormArena.Law pinArcVectorActual pinArcVectorZero pinArcVectorZeroFails
  dependence := pinArcVectorDepends

private def pinArcNormAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@norm_pinArc.{u}) (Realization pinArcVectorSignature.{u}) Unit Unit where
  unitName := `PositiveWeightComparison.norm_pinArc.__information_unit
  realizationName := ``pinArcNormEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨pinArcNormArena.{u}⟩
  objectArena := .source ⟨pinArcNormArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pinArcNormArena ⟨pinArcNormEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pinArcVectorSignature.{u} (fun _ => observePinArcVector) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Geometry.UnitQuaternions.ProjectiveArc.PositiveWeightComparison
