import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.FixedCarrierGramRank.Rotation
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-! Source registrations for rational rotations and the six cyclic coordinates. -/

namespace Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Geometry.FixedCarrierGramRank
open LeanInformationAudit

set_option autoImplicit false

noncomputable section


namespace PlaneReal

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun q => unitary (Plane q)) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ u => u.val.re) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 1, -1, ?_⟩
  change (1 : ℚ) ≠ -1
  norm_num

private abbrev plane_normArena : Arena where
  signature := signature
  Law R := ∀ {q : ℚ} (u : unitary (Plane q)),
    (R.readout () q u) ^ 2 + q * u.val.im ^ 2 = 1

private theorem plane_normRejected : ¬ plane_normArena.Law rejected := by
  intro h
  have h₀ := h (q := 0) 1
  change (2 : ℚ) ^ 2 + 0 * ((1 : unitary (Plane 0)).val.im) ^ 2 = 1 at h₀
  norm_num at h₀

def plane_normFamily : Registration plane_normArena (type_of% @plane_norm) where
  actual := realize signature (fun _ _ u => u.val.re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@plane_norm, rejected, plane_normRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity plane_normArena.Law
    actual rejected plane_normRejected
  dependence := dependence

def plane_normAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@plane_norm) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_normUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_normFamily
  realizationSource := none
  generated := false
  arena := .source ⟨plane_normArena⟩
  objectArena := .source ⟨plane_normArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source plane_normArena ⟨plane_normFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => u.val.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev plane_re_divArena : Arena where
  signature := signature
  Law R := ∀ {q : ℚ} (u v : unitary (Plane q)),
    u.val.re * v.val.re + q * u.val.im * v.val.im = R.readout () q (u / v)

private theorem plane_re_divRejected : ¬ plane_re_divArena.Law rejected := by
  intro h
  have h₀ := h (q := 0) 1 1
  change (1 : ℚ) * 1 + 0 * 0 * 0 = 2 at h₀
  norm_num at h₀

def plane_re_divFamily : Registration plane_re_divArena (type_of% @plane_re_div) where
  actual := realize signature (fun _ _ u => u.val.re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@plane_re_div, rejected, plane_re_divRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity plane_re_divArena.Law
    actual rejected plane_re_divRejected
  dependence := dependence

def plane_re_divAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@plane_re_div) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_re_divUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_re_divFamily
  realizationSource := none
  generated := false
  arena := .source ⟨plane_re_divArena⟩
  objectArena := .source ⟨plane_re_divArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source plane_re_divArena ⟨plane_re_divFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => u.val.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev plane_re_boundArena : Arena where
  signature := signature
  Law R := ∀ {q : ℚ} (_hq : 0 ≤ q) (u : unitary (Plane q)),
    |R.readout () q u| ≤ 1

private theorem plane_re_boundRejected : ¬ plane_re_boundArena.Law rejected := by
  intro h
  have h₀ := h (q := 0) (by norm_num) 1
  change |(2 : ℚ)| ≤ 1 at h₀
  norm_num at h₀

def plane_re_boundFamily : Registration plane_re_boundArena (type_of% @plane_re_bound) where
  actual := realize signature (fun _ _ u => u.val.re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@plane_re_bound, rejected, plane_re_boundRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity plane_re_boundArena.Law
    actual rejected plane_re_boundRejected
  dependence := dependence

def plane_re_boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@plane_re_bound) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_re_boundUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.PlaneReal.plane_re_boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨plane_re_boundArena⟩
  objectArena := .source ⟨plane_re_boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source plane_re_boundArena ⟨plane_re_boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => u.val.re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PlaneReal

namespace Trace

universe u

private abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ R : Type u, Σ _ : CommRing R, Σ _ : R, R
  State p := QuadraticAlgebra p.1 p.2.2.1 p.2.2.2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z)
    (fun e => nomatch e)

private def twiceReal : Realization signature.{u} :=
  realize signature.{u} (fun _ p z => letI := p.2.1; 2 * z.re) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let a : ULift.{u} ℚ := ⟨-13 / 16⟩
  let b : ULift.{u} ℚ := ⟨1 / 2⟩
  refine ⟨⟨ULift.{u} ℚ, inferInstance, a, b⟩, 1, QuadraticAlgebra.omega, ?_⟩
  intro h
  have hdown := congrArg ULift.down h
  change (QuadraticAlgebra.trace (1 : QuadraticAlgebra (ULift.{u} ℚ) a b)).down =
    (QuadraticAlgebra.trace (QuadraticAlgebra.omega : QuadraticAlgebra (ULift.{u} ℚ) a b)).down
    at hdown
  rw [QuadraticAlgebra.trace_one, QuadraticAlgebra.trace_omega] at hdown
  change (2 : ℚ) = 1 / 2 at hdown
  norm_num at hdown

private abbrev isIntegral_trace_of_isOfFinOrderArena : Arena.{u + 1, u, 0, u, 0} where
  signature := signature.{u}
  Law A := ∀ {R : Type u} [inst : CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b), IsOfFinOrder z →
      IsIntegral ℤ (A.readout () ⟨R, inst, a, b⟩ z)

private theorem isIntegral_trace_of_isOfFinOrderRejected :
    ¬ isIntegral_trace_of_isOfFinOrderArena.{u}.Law twiceReal := by
  intro law
  -- The sixth root of unity z has trace 1 and twice its real part is 1/2.
  let z : QuadraticAlgebra (ULift.{u} ℚ) ⟨-13 / 16⟩ ⟨1 / 2⟩ := ⟨⟨1 / 4⟩, ⟨1⟩⟩
  have hz : IsOfFinOrder z :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, by decide +kernel⟩
  have hi := map_isIntegral_int (ULift.ringEquiv : ULift.{u} ℚ ≃+* ℚ) (law z hz)
  change IsIntegral ℤ (2 * (1 / 4 : ℚ)) at hi
  norm_num at hi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (k : ℚ) = 1 / 2 at hk
  have hden : (1 / 2 : ℚ).den ≠ 1 := by decide +kernel
  exact hden (hk ▸ Rat.den_intCast k)

def isIntegral_trace_of_isOfFinOrderFamily :
    Registration isIntegral_trace_of_isOfFinOrderArena.{u}
      (type_of% @isIntegral_trace_of_isOfFinOrder.{u}) where
  actual := realize signature.{u}
    (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z) (fun e => nomatch e)
  bridge := Iff.rfl
  variation :=
    ⟨@isIntegral_trace_of_isOfFinOrder, twiceReal, isIntegral_trace_of_isOfFinOrderRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨twiceReal, ?_, rfl, isIntegral_trace_of_isOfFinOrderRejected⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def isIntegral_trace_of_isOfFinOrderAudit :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
        (@isIntegral_trace_of_isOfFinOrder.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Trace.isIntegral_trace_of_isOfFinOrderUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Trace.isIntegral_trace_of_isOfFinOrderFamily
  realizationSource := none
  generated := false
  arena := .source ⟨isIntegral_trace_of_isOfFinOrderArena.{u}⟩
  objectArena := .source ⟨isIntegral_trace_of_isOfFinOrderArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source isIntegral_trace_of_isOfFinOrderArena.{u}
    ⟨isIntegral_trace_of_isOfFinOrderFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p z => @QuadraticAlgebra.trace p.1 p.2.2.1 p.2.2.2 p.2.1 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trace

namespace Parameter

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ r => 1 - r ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1 / 2, ?_⟩
  change (1 : ℚ) - 0 ^ 2 ≠ 1 - (1 / 2) ^ 2
  norm_num

private abbrev parameter_posArena : Arena where
  signature := signature
  Law R := ∀ {r : ℚ} (_hlo : -1 < r) (_hhi : r < 1),
    0 < R.readout () () r

private theorem parameter_posRejected : ¬ parameter_posArena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℚ)) (h (r := 0) (by norm_num) (by norm_num))

def parameter_posFamily : Registration parameter_posArena (type_of% @parameter_pos) where
  actual := realize signature (fun _ _ r => 1 - r ^ 2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@parameter_pos, rejected, parameter_posRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity parameter_posArena.Law
    actual rejected parameter_posRejected
  dependence := dependence

def parameter_posAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@parameter_pos) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Parameter.parameter_posUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Parameter.parameter_posFamily
  realizationSource := none
  generated := false
  arena := .source ⟨parameter_posArena⟩
  objectArena := .source ⟨parameter_posArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source parameter_posArena ⟨parameter_posFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => 1 - r ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def coordinate : Realization signature :=
  realize signature (fun _ _ r => r) (fun e => nomatch e)

private def halfConstant : Realization signature :=
  realize signature (fun _ _ _ => 1 / 2) (fun e => nomatch e)

private theorem coordinateDependence : ObservationalDependence signature coordinate := by
  intro _
  refine ⟨(), 0, 1 / 2, ?_⟩
  change (0 : ℚ) ≠ 1 / 2
  norm_num

private abbrev two_mul_not_integralArena : Arena where
  signature := signature
  Law R := ∀ {r : ℚ} (_hr : Admissible r), ¬ IsIntegral ℤ (2 * R.readout () () r)

private theorem two_mul_not_integralRejected : ¬ two_mul_not_integralArena.Law halfConstant := by
  intro h
  have htrace := h (r := 1 / 3) (by norm_num [Admissible])
  change ¬ IsIntegral ℤ (2 * (1 / 2 : ℚ)) at htrace
  apply htrace
  norm_num
  exact isIntegral_one

def two_mul_not_integralFamily :
    Registration two_mul_not_integralArena (type_of% @Admissible.two_mul_not_integral) where
  actual := realize signature (fun _ _ r => r) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@Admissible.two_mul_not_integral, halfConstant, two_mul_not_integralRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity two_mul_not_integralArena.Law
    coordinate halfConstant two_mul_not_integralRejected
  dependence := coordinateDependence

def two_mul_not_integralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Admissible.two_mul_not_integral) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Parameter.two_mul_not_integralUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.Parameter.two_mul_not_integralFamily
  realizationSource := none
  generated := false
  arena := .source ⟨two_mul_not_integralArena⟩
  objectArena := .source ⟨two_mul_not_integralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source two_mul_not_integralArena ⟨two_mul_not_integralFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ r => r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parameter

namespace AngleReal

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℤ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  change (angle 0 0).re ≠ (angle 0 1).re
  rw [angle_zero, angle_one]
  change (1 : ℚ) ≠ 0
  norm_num

private abbrev angle_recurrenceArena : Arena where
  signature := signature
  Law R := ∀ (r : ℚ) (n : ℤ),
    R.readout () r (n + 2) = 2 * r * (angle r (n + 1)).re - (angle r n).re

private theorem angle_recurrenceRejected : ¬ angle_recurrenceArena.Law rejected := by
  intro h
  have h₀ := h 0 0
  change (2 : ℚ) = 2 * 0 * (angle 0 1).re - (angle 0 0).re at h₀
  rw [angle_zero, angle_one] at h₀
  change (2 : ℚ) = 2 * 0 * 0 - 1 at h₀
  norm_num at h₀

def angle_recurrenceFamily : Registration angle_recurrenceArena (type_of% @angle_recurrence) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_recurrence, rejected, angle_recurrenceRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_recurrenceArena.Law
    actual rejected angle_recurrenceRejected
  dependence := dependence

def angle_recurrenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_recurrence) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_recurrenceUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_recurrenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_recurrenceArena⟩
  objectArena := .source ⟨angle_recurrenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_recurrenceArena ⟨angle_recurrenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angle_oneArena : Arena where
  signature := signature
  Law R := ∀ r : ℚ, R.readout () r 1 = r

private theorem angle_oneRejected : ¬ angle_oneArena.Law rejected := by
  intro h
  have h₀ := h 0
  change (2 : ℚ) = 0 at h₀
  norm_num at h₀

def angle_oneFamily : Registration angle_oneArena (type_of% @angle_one) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_one, rejected, angle_oneRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_oneArena.Law
    actual rejected angle_oneRejected
  dependence := dependence

def angle_oneAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_one) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_oneUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_oneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_oneArena⟩
  objectArena := .source ⟨angle_oneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_oneArena ⟨angle_oneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angle_re_strictArena : Arena where
  signature := signature
  Law R := ∀ {r : ℚ} (_hr : Admissible r) {n : ℤ} (_hn : n ≠ 0),
    |R.readout () r n| < 1

private theorem angle_re_strictRejected : ¬ angle_re_strictArena.Law rejected := by
  intro h
  have h₀ := h (r := 1 / 3) (by norm_num [Admissible]) (n := 1) (by norm_num)
  change |(2 : ℚ)| < 1 at h₀
  norm_num at h₀

def angle_re_strictFamily : Registration angle_re_strictArena (type_of% @angle_re_strict) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_re_strict, rejected, angle_re_strictRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_re_strictArena.Law
    actual rejected angle_re_strictRejected
  dependence := dependence

def angle_re_strictAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_re_strict) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_re_strictUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_re_strictFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_re_strictArena⟩
  objectArena := .source ⟨angle_re_strictArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_re_strictArena ⟨angle_re_strictFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angle_re_subArena : Arena where
  signature := signature
  Law R := ∀ (r : ℚ) (n m : ℤ),
    R.readout () r (n - m) =
      (angle r n).re * (angle r m).re + (1 - r ^ 2) * (angle r n).im * (angle r m).im

private theorem angle_re_subRejected : ¬ angle_re_subArena.Law rejected := by
  intro h
  have h₀ := h 0 0 0
  change (2 : ℚ) = (angle 0 0).re * (angle 0 0).re +
    (1 - (0 : ℚ) ^ 2) * (angle 0 0).im * (angle 0 0).im at h₀
  rw [angle_zero] at h₀
  change (2 : ℚ) = 1 * 1 + (1 - 0 ^ 2) * 0 * 0 at h₀
  norm_num at h₀

def angle_re_subFamily : Registration angle_re_subArena (type_of% @angle_re_sub) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_re_sub, rejected, angle_re_subRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_re_subArena.Law
    actual rejected angle_re_subRejected
  dependence := dependence

def angle_re_subAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_re_sub) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_re_subUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_re_subFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_re_subArena⟩
  objectArena := .source ⟨angle_re_subArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_re_subArena ⟨angle_re_subFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angle_twoArena : Arena where
  signature := signature
  Law R := ∀ r : ℚ, R.readout () r 2 = 2 * r ^ 2 - 1

private theorem angle_twoRejected : ¬ angle_twoArena.Law rejected := by
  intro h
  have h₀ := h 0
  change (2 : ℚ) = 2 * 0 ^ 2 - 1 at h₀
  norm_num at h₀

def angle_twoFamily : Registration angle_twoArena (type_of% @angle_two) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_two, rejected, angle_twoRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_twoArena.Law
    actual rejected angle_twoRejected
  dependence := dependence

def angle_twoAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_two) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_twoUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_twoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_twoArena⟩
  objectArena := .source ⟨angle_twoArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_twoArena ⟨angle_twoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angle_neg_oneArena : Arena where
  signature := signature
  Law R := ∀ r : ℚ, R.readout () r (-1) = r

private theorem angle_neg_oneRejected : ¬ angle_neg_oneArena.Law rejected := by
  intro h
  have h₀ := h 0
  change (2 : ℚ) = 0 at h₀
  norm_num at h₀

def angle_neg_oneFamily : Registration angle_neg_oneArena (type_of% @angle_neg_one) where
  actual := realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_neg_one, rejected, angle_neg_oneRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_neg_oneArena.Law
    actual rejected angle_neg_oneRejected
  dependence := dependence

def angle_neg_oneAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_neg_one) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_neg_oneUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleReal.angle_neg_oneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_neg_oneArena⟩
  objectArena := .source ⟨angle_neg_oneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_neg_oneArena ⟨angle_neg_oneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => (angle r n).re) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AngleReal

namespace AngleValue

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℤ) (fun r => Plane (1 - r ^ 2))

private def actual : Realization signature :=
  realize signature (fun _ r n => angle r n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ r _ => angle r 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  change (angle 0 0).re = (angle 0 1).re at hre
  rw [angle_zero, angle_one] at hre
  change (1 : ℚ) = 0 at hre
  norm_num at hre

private abbrev angle_zeroArena : Arena where
  signature := signature
  Law R := ∀ r : ℚ, R.readout () r 0 = 1

private theorem angle_zeroRejected : ¬ angle_zeroArena.Law rejected := by
  intro h
  have hre := congrArg QuadraticAlgebra.re (h 0)
  change (angle 0 1).re = 1 at hre
  rw [angle_one] at hre
  norm_num at hre

def angle_zeroFamily : Registration angle_zeroArena (type_of% @angle_zero) where
  actual := realize signature (fun _ r n => angle r n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@angle_zero, rejected, angle_zeroRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity angle_zeroArena.Law
    actual rejected angle_zeroRejected
  dependence := dependence

def angle_zeroAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_zero) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleValue.angle_zeroUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.AngleValue.angle_zeroFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angle_zeroArena⟩
  objectArena := .source ⟨angle_zeroArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angle_zeroArena ⟨angle_zeroFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ r n => angle r n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AngleValue

namespace CyclicReal

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ZMod 6) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 3, ?_⟩
  change cyclicRe 0 ≠ cyclicRe 3
  decide +kernel

private abbrev cyclic_re_subArena : Arena where
  signature := signature
  Law R := ∀ k h : ZMod 6,
    R.readout () () (k - h) = cyclicRe k * cyclicRe h + 3 * cyclicIm k * cyclicIm h

private theorem cyclic_re_subRejected : ¬ cyclic_re_subArena.Law rejected := by
  intro h
  have h₀ := h 0 0
  change (2 : ℚ) = cyclicRe 0 * cyclicRe 0 + 3 * cyclicIm 0 * cyclicIm 0 at h₀
  exact (by decide +kernel : ¬ ((2 : ℚ) = cyclicRe 0 * cyclicRe 0 +
    3 * cyclicIm 0 * cyclicIm 0)) h₀

def cyclic_re_subFamily : Registration cyclic_re_subArena (type_of% @cyclic_re_sub) where
  actual := realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cyclic_re_sub, rejected, cyclic_re_subRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclic_re_subArena.Law
    actual rejected cyclic_re_subRejected
  dependence := dependence

def cyclic_re_subAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cyclic_re_sub) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_re_subUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_re_subFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cyclic_re_subArena⟩
  objectArena := .source ⟨cyclic_re_subArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclic_re_subArena ⟨cyclic_re_subFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cyclic_boundArena : Arena where
  signature := signature
  Law R := ∀ k : ZMod 6, |R.readout () () k| ≤ 1

private theorem cyclic_boundRejected : ¬ cyclic_boundArena.Law rejected := by
  intro h
  have h₀ := h 0
  change |(2 : ℚ)| ≤ 1 at h₀
  norm_num at h₀

def cyclic_boundFamily : Registration cyclic_boundArena (type_of% @cyclic_bound) where
  actual := realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cyclic_bound, rejected, cyclic_boundRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclic_boundArena.Law
    actual rejected cyclic_boundRejected
  dependence := dependence

def cyclic_boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cyclic_bound) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_boundUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cyclic_boundArena⟩
  objectArena := .source ⟨cyclic_boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclic_boundArena ⟨cyclic_boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cyclic_re_oneArena : Arena where
  signature := signature
  Law R := ∀ k : ZMod 6, R.readout () () k = 1 ↔ k = 0

private theorem cyclic_re_oneRejected : ¬ cyclic_re_oneArena.Law rejected := by
  intro h
  have h₀ := (h 0).mpr rfl
  change (2 : ℚ) = 1 at h₀
  norm_num at h₀

def cyclic_re_oneFamily : Registration cyclic_re_oneArena (type_of% @cyclic_re_one) where
  actual := realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@cyclic_re_one, rejected, cyclic_re_oneRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclic_re_oneArena.Law
    actual rejected cyclic_re_oneRejected
  dependence := dependence

def cyclic_re_oneAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cyclic_re_one) (Realization signature) Unit Unit where
  unitName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_re_oneUnit
  realizationName :=
    `Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation.CyclicReal.cyclic_re_oneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cyclic_re_oneArena⟩
  objectArena := .source ⟨cyclic_re_oneArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclic_re_oneArena ⟨cyclic_re_oneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => cyclicRe k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FixedCarrierGramRank.Rotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CyclicReal

end
end Reg.D5.S3.Geometry.FixedCarrierGramRank.Rotation
