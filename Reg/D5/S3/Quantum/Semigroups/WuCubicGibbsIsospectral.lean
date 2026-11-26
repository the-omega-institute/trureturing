import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
import Batteries.Tactic.OpenPrivate

/-! Source-bound readouts of the Gibbs-orbit cubic deficit and its exact bridges. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Semigroups.WuCubicDirectedOccupationCap (Mat frameWeight)
open _root_.D5.S3.Quantum.Semigroups.WuCubicBalancedRepeatedPairs
  (cubicEnergy relativeEntropy sharpCoefficient normalizedCubicDeficit)
open _root_.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
open private A J extra u v p q e from D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral

namespace Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def equal : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def falseEquality : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private def le : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def reverseStrict : Realization signature :=
  realize signature (fun _ _ x y => y < x) (fun e => nomatch e)

private theorem equality_dependence : ObservationalDependence signature equal := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact one_ne_zero (show (1 : ℝ) = 0 from Eq.mp (congrFun h 0) rfl)

private theorem le_dependence : ObservationalDependence signature le := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (not_le_of_gt zero_lt_one) (Eq.mp (congrFun h 0) (le_rfl : (0 : ℝ) ≤ 0))

namespace MomentIdentity

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (U : unitary Mat),
    W.readout () () (moment R U)
      ((R^3 - 1) * (u U + 2 * p U) + R^3 * (R^3 - 1) * (v U + 2 * q U))

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact h 2 1

def family : Registration arena (type_of% @moment_eq) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@moment_eq, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moment_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.moment_eq.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.MomentIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MomentIdentity

namespace DeficitIdentity

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (_ : 1 < R) (U : unitary Mat),
    W.readout () () (deficit R U)
      ((J R - A R) * u U^2 + R^3 * (J R - A R * R^3) * v U^2 -
      A R * R^3 * (e U 1^2 + e U 2^2) +
      2 * A R * (R^2 + R) * (p U + R^3 * q U) +
      R^3 * A R * (frameWeight U 0 3 + frameWeight U 1 2 + frameWeight U 2 1) +
      extra R * frameWeight U 3 0)

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact h 2 (by norm_num) 1

def family : Registration arena (type_of% @deficit_eq) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@deficit_eq, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deficit_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.deficit_eq.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.DeficitIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeficitIdentity

namespace MomentBound

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (_ : 1 < R) (U : unitary Mat),
    W.readout () ()
      (A R * (R^2 + R) * moment R U^2 / (2 * (R^3 - 1)^2 * (1 + R^3)))
      (deficit R U)

private theorem rejected_law : ¬ arena.Law reverseStrict := by
  intro h
  have hR : (1 : ℝ) < 2 := by norm_num
  exact (not_lt_of_ge (deficit_ge_moment_sq 2 hR 1)) (h 2 hR 1)

def family : Registration arena (type_of% @deficit_ge_moment_sq) where
  actual := le
  bridge := Iff.rfl
  variation := ⟨@deficit_ge_moment_sq, reverseStrict, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law le reverseStrict rejected_law
  dependence := le_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deficit_ge_moment_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.deficit_ge_moment_sq.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.MomentBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MomentBound

namespace EntropyMoment

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h R : ℝ} (_ : R = Real.exp (2 * h / 3)) (U : unitary Mat),
    W.readout () () (relativeEntropy h (gibbsRoots R) (frameWeight U))
      (2 * h * moment R U / (1 + R^3)^2)

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact h (h := 1) rfl 1

def family : Registration arena (type_of% @relativeEntropy_eq_moment) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@relativeEntropy_eq_moment, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@relativeEntropy_eq_moment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.relativeEntropy_eq_moment.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.EntropyMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EntropyMoment

namespace Normalization

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h : ℝ} (_ : 0 < h) (U : unitary Mat),
    let R := Real.exp (2 * h / 3)
    W.readout () () (deficit R U)
      (2 * Real.exp h * (1 + R^3)^2 *
        normalizedCubicDeficit h (gibbsRoots R) (frameWeight U))

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact h (h := 1) zero_lt_one 1

def family : Registration arena (type_of% @deficit_eq_normalizedCubicDeficit) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@deficit_eq_normalizedCubicDeficit, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deficit_eq_normalizedCubicDeficit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.deficit_eq_normalizedCubicDeficit.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.Normalization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Normalization

namespace OrdinaryTraceBound

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h : ℝ} (_ : 0 < h) (U : unitary Mat),
    let R := Real.exp (2 * h / 3)
    W.readout () ()
      (A R * (R^2 + R) * moment R U^2 /
        ((2 * (R^3 - 1)^2 * (1 + R^3)) * (2 * Real.exp h * (1 + R^3)^2 * (4 * Real.cosh h / 9))))
      (cubicEnergy h (gibbsRoots R) (frameWeight U) -
        sharpCoefficient h * relativeEntropy h (gibbsRoots R) (frameWeight U))

private theorem rejected_law : ¬ arena.Law reverseStrict := by
  intro h
  exact (not_lt_of_ge (ordinaryTrace_ge_moment_sq (h := 1) zero_lt_one 1))
    (h (h := 1) zero_lt_one 1)

def family : Registration arena (type_of% @ordinaryTrace_ge_moment_sq) where
  actual := le
  bridge := Iff.rfl
  variation := ⟨@ordinaryTrace_ge_moment_sq, reverseStrict, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law le reverseStrict rejected_law
  dependence := le_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordinaryTrace_ge_moment_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.ordinaryTrace_ge_moment_sq.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.OrdinaryTraceBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryTraceBound

namespace EndpointAttainment

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (_ : 1 < R),
    let U := gibbsEndpointSwap
    W.readout () () (deficit R U) (2 * A R * (R^2 + R) * (1 + R^3)) ∧
    moment R U = 2 * (R^6 - 1) ∧ 0 < moment R U ∧
    A R * (R^2 + R) * moment R U^2 / (2 * (R^3 - 1)^2 * (1 + R^3)) = deficit R U

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact (h 2 (by norm_num)).1

def family : Registration arena (type_of% @gibbsEndpointSwap_moment_sq_attained) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@gibbsEndpointSwap_moment_sq_attained, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gibbsEndpointSwap_moment_sq_attained) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.gibbsEndpointSwap_moment_sq_attained.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.EndpointAttainment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EndpointAttainment

namespace OrdinaryTraceAttainment

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h : ℝ} (_ : 0 < h),
    let R := Real.exp (2 * h / 3)
    let U := gibbsEndpointSwap
    0 < moment R U ∧
    W.readout () ()
      (A R * (R^2 + R) * moment R U^2 /
        ((2 * (R^3 - 1)^2 * (1 + R^3)) * (2 * Real.exp h * (1 + R^3)^2 * (4 * Real.cosh h / 9))))
      (cubicEnergy h (gibbsRoots R) (frameWeight U) -
        sharpCoefficient h * relativeEntropy h (gibbsRoots R) (frameWeight U))

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact (h (h := 1) zero_lt_one).2

def family : Registration arena (type_of% @ordinaryTrace_moment_sq_attained) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@ordinaryTrace_moment_sq_attained, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordinaryTrace_moment_sq_attained) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.ordinaryTrace_moment_sq_attained.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.OrdinaryTraceAttainment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryTraceAttainment

namespace DeficitZero

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (_ : 1 < R) (U : unitary Mat),
    W.readout () () (deficit R U) 0 ↔
      Unitary.conjStarAlgAut ℂ Mat U (gibbsDensity R) = gibbsDensity R

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact (h 2 (by norm_num) 1).mpr (by simp)

def family : Registration arena (type_of% @deficit_eq_zero_iff) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@deficit_eq_zero_iff, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@deficit_eq_zero_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.deficit_eq_zero_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.DeficitZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DeficitZero

namespace OrdinaryTraceZero

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h : ℝ} (_ : 0 < h) (U : unitary Mat),
    let R := Real.exp (2 * h / 3)
    W.readout () ()
      (cubicEnergy h (gibbsRoots R) (frameWeight U) -
        sharpCoefficient h * relativeEntropy h (gibbsRoots R) (frameWeight U)) 0 ↔
      Unitary.conjStarAlgAut ℂ Mat U (gibbsDensity R) = gibbsDensity R

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact (h (h := 1) zero_lt_one 1).mpr (by simp)

def family : Registration arena (type_of% @ordinaryTrace_eq_zero_iff) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@ordinaryTrace_eq_zero_iff, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordinaryTrace_eq_zero_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.ordinaryTrace_eq_zero_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.OrdinaryTraceZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryTraceZero

namespace RotationIdentity

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ (R : ℝ) (_ : 1 < R) (θ : ℝ),
    W.readout () () (deficit R (secondModeRotation θ))
      (A R * (1 + R^3) * (R^2 + R) * (Real.sin θ)^4) ∧
    moment R (secondModeRotation θ) = (R^6 - 1) * (Real.sin θ)^2

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact (h 2 (by norm_num) 0).1

def family : Registration arena (type_of% @secondModeRotation_deficit_moment) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@secondModeRotation_deficit_moment, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@secondModeRotation_deficit_moment) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.secondModeRotation_deficit_moment.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.RotationIdentity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotationIdentity

namespace RotationEntropy

private abbrev arena : Arena where
  signature := signature
  Law W := ∀ {h : ℝ} (_ : 0 < h) (θ : ℝ),
    let R := Real.exp (2 * h / 3)
    let U := secondModeRotation θ
    W.readout () () ((2 * h * (R^6 - 1) / (1 + R^3)^2)^2 * deficit R U)
      (A R * (1 + R^3) * (R^2 + R) * (relativeEntropy h (gibbsRoots R) (frameWeight U))^2)

private theorem rejected_law : ¬ arena.Law falseEquality := by
  intro h
  exact h (h := 1) zero_lt_one 0

def family : Registration arena (type_of% @secondModeRotation_quadraticEntropy) where
  actual := equal
  bridge := Iff.rfl
  variation := ⟨@secondModeRotation_quadraticEntropy, falseEquality, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law equal falseEquality rejected_law
  dependence := equality_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@secondModeRotation_quadraticEntropy) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.secondModeRotation_quadraticEntropy.audit
  realizationName := `Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral.RotationEntropy.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotationEntropy

end Reg.D5.S3.Quantum.Semigroups.WuCubicGibbsIsospectral

