import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent

/-! Source-bound audits of the radial resolvent estimates and the trace-entropy derivative. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u

open Matrix LeanInformationAudit MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent

namespace Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent

private abbrev ScalarMatrix := Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ

private abbrev relationSignature (X : Type) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => X) (fun _ => X → Prop)

private def rejectedRelation (X : Type) : Realization (relationSignature X) :=
  realize (relationSignature X) (fun _ _ _ _ => False) (fun e => nomatch e)

namespace WeightAbsorption

open scoped Matrix.Norms.Frobenius

private abbrev signature := relationSignature ℝ

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A W : Matrix n n ℂ) (_hA : A.IsHermitian) (_hW : W.IsHermitian)
    {t ε : ℝ} (_hLower : -(ε • A) ≤ t • W) (_hUpper : t • W ≤ ε • A),
    R.readout () () (t ^ 2 * ‖W ^ 2‖ ^ 2) (ε ^ 2 * ‖A * W‖ ^ 2)

private theorem rejected_law : ¬ arena.{u}.Law (rejectedRelation ℝ) := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance inferInstance 0 0
    Matrix.isHermitian_zero Matrix.isHermitian_zero 0 0 (by simp) (by simp)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hc := congrFun h 0
  norm_num [actual, realize] at hc

def family : Registration arena.{u} (type_of% @resolvent_weight_absorption.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@resolvent_weight_absorption.{u}, rejectedRelation ℝ, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual (rejectedRelation ℝ) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@resolvent_weight_absorption.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.resolvent_weight_absorption.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.WeightAbsorption.family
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
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WeightAbsorption

namespace ProductBounds

open scoped Matrix.Norms.Frobenius

private abbrev signature := relationSignature ℝ

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A W : Matrix n n ℂ) (_hA : A.IsHermitian) (_hW : W.IsHermitian)
    {t ε : ℝ} (_ht : 0 ≤ t) (_hε : 0 ≤ ε)
    (_hLower : -(ε • A) ≤ t • W) (_hUpper : t • W ≤ ε • A)
    (_hOp : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) W‖ ≤ ε),
    R.readout () () ‖(A + t • 1) * W ^ 2‖ (2 * ε * ‖A * W‖) ∧
      ‖W * (A + t • 1) * W‖ ≤ 2 * ε * ‖A * W‖

private theorem rejected_law : ¬ arena.{u}.Law (rejectedRelation ℝ) := by
  intro h
  exact (@h (ULift.{u} Unit) inferInstance inferInstance 0 0
    Matrix.isHermitian_zero Matrix.isHermitian_zero 0 0 le_rfl le_rfl
    (by simp) (by simp) (by simp)).1

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hc := congrFun h 0
  norm_num [actual, realize] at hc

def family : Registration arena.{u} (type_of% @resolvent_product_bounds.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@resolvent_product_bounds.{u}, rejectedRelation ℝ, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual (rejectedRelation ℝ) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@resolvent_product_bounds.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.resolvent_product_bounds.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.ProductBounds.family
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
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProductBounds

namespace CubeVariation

private abbrev signature : Signature where
  Params := Type u
  State n := Matrix n n ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ n := Matrix n n ℂ → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A Y S T : Matrix n n ℂ) (t u : ℝ)
    (_hST : S * T = 1) (_hTS : T * S = 1) (_hP : T * T = A + t • 1),
    let N := A + u • Y
    let P := A + t • (1 : Matrix n n ℂ)
    let W := S * Y * S
    R.readout () n (S * (N ^ 2 * Y + N * Y * N + Y * N ^ 2) * S)
      ((A ^ 2 * W + A * W * A + W * A ^ 2) +
        u • ((2 : ℕ) • (A * W * P * W + W * P * W * A) +
          (2 : ℕ) • (W * P * A * W)) +
        (u ^ 2) • ((3 : ℕ) • (W * P * W * P * W)))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance inferInstance 1 0 1 1 0 0
    (by simp) (by simp) (by simp)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨ULift.{u} Unit, 0, 1, ?_⟩
  intro h
  have hc := congrFun h 0
  change ((0 : ScalarMatrix.{u}) = 0) = (1 = 0) at hc
  exact one_ne_zero (Eq.mp hc rfl)

def family : Registration arena.{u} (type_of% @radial_cube_variation.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radial_cube_variation.{u}, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radial_cube_variation.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.radial_cube_variation.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.CubeVariation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X Y => X = Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CubeVariation

namespace TraceDerivative

open scoped Matrix.Norms.L2Operator

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ → ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ f => HasDerivAt f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A Y : Matrix n n ℂ) (_hA : A.IsHermitian) (_hY : Y.IsHermitian)
    (u : ℝ) (_hN : (A + u • Y).PosDef),
    let M := fun v : ℝ => A + v • Y
    let N := M u
    let V := N ^ 2 * Y + N * Y * N + Y * N ^ 2
    R.readout () ()
      (fun v => ((M v) ^ 3 * cfc Real.log ((M v) ^ 3)).trace.re -
        ((M v) ^ 3 * cfc Real.log (A ^ 3)).trace.re -
        ((M v) ^ 3).trace.re + (A ^ 3).trace.re)
      (3 * (V * (cfc Real.log N - cfc Real.log A)).trace.re) u

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance inferInstance 1 0
    Matrix.isHermitian_one Matrix.isHermitian_zero 0
    (by simpa using (Matrix.PosDef.one : (1 : ScalarMatrix.{u}).PosDef))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (fun _ : ℝ => 0), id, ?_⟩
  intro h
  have hz : HasDerivAt (id : ℝ → ℝ) 0 0 :=
    Eq.mp (congrFun (congrFun h 0) 0) (hasDerivAt_const 0 (0 : ℝ))
  exact one_ne_zero ((hasDerivAt_id 0).unique hz)

def family : Registration arena.{u} (type_of% @hasDerivAt_radial_trace_entropy.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hasDerivAt_radial_trace_entropy.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasDerivAt_radial_trace_entropy.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.hasDerivAt_radial_trace_entropy.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.TraceDerivative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => HasDerivAt f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TraceDerivative

namespace SpectralCoefficient

private abbrev signature := relationSignature ℝ

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A Y : Matrix n n ℂ) (hA : A.PosDef) (_hY : Y.IsHermitian)
    (t : ℝ) (_ht : 0 ≤ t),
    let P := (A + t • (1 : Matrix n n ℂ))⁻¹
    let a := hA.isHermitian.eigenvalues
    let Z := (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.isHermitian.eigenvectorUnitary).symm Y
    R.readout () () (((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (P * Y * P)).trace.re)
      (∑ i, ∑ j, ((a i ^ 2 + a i * a j + a j ^ 2) /
        ((a i + t) * (a j + t))) * ‖Z i j‖ ^ 2)

private theorem rejected_law : ¬ arena.{u}.Law (rejectedRelation ℝ) := by
  intro h
  exact @h (ULift.{u} Unit) inferInstance inferInstance 1 0 Matrix.PosDef.one
    Matrix.isHermitian_zero 0 le_rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact one_ne_zero (Eq.mp (congrFun h 0) rfl : (1 : ℝ) = 0)

def family : Registration arena.{u} (type_of% @radial_trace_resolvent_coefficient.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radial_trace_resolvent_coefficient.{u}, rejectedRelation ℝ, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual (rejectedRelation ℝ) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radial_trace_resolvent_coefficient.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.radial_trace_resolvent_coefficient.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.SpectralCoefficient.family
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
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpectralCoefficient

namespace IntegratedCoefficient

private abbrev signature := relationSignature ℝ

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Type u} [Fintype n] [DecidableEq n]
    (A Y : Matrix n n ℂ) (hA : A.PosDef) (_hY : Y.IsHermitian),
    let J₀ := fun t : ℝ =>
      let P := (A + t • (1 : Matrix n n ℂ))⁻¹
      ((A ^ 2 * Y + A * Y * A + Y * A ^ 2) * (P * Y * P)).trace.re
    let a := hA.isHermitian.eigenvalues
    let Z := (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.isHermitian.eigenvectorUnitary).symm Y
    IntegrableOn J₀ (Set.Ioi 0) ∧
      R.readout () () (∫ t in Set.Ioi (0 : ℝ), J₀ t) (∑ i, ∑ j,
        (a i ^ 2 + a i * a j + a j ^ 2) *
          (if a i = a j then 1 / a i else (Real.log (a i) - Real.log (a j)) / (a i - a j)) *
          ‖Z i j‖ ^ 2)

private theorem rejected_law : ¬ arena.{u}.Law (rejectedRelation ℝ) := by
  intro h
  exact (@h (ULift.{u} Unit) inferInstance inferInstance 1 0
    Matrix.PosDef.one Matrix.isHermitian_zero).2

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact one_ne_zero (Eq.mp (congrFun h 0) rfl : (1 : ℝ) = 0)

def family : Registration arena.{u} (type_of% @integral_radial_trace_resolvent_coefficient.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integral_radial_trace_resolvent_coefficient.{u}, rejectedRelation ℝ, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual (rejectedRelation ℝ) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_radial_trace_resolvent_coefficient.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.integral_radial_trace_resolvent_coefficient.audit
  realizationName :=
    `Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent.IntegratedCoefficient.family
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
    owner := `D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegratedCoefficient

end Reg.D5.S3.Quantum.Divergence.TraceEntropy.WuCubicRadialResolvent

