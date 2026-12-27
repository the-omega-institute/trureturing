import D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of one vector in the laws for spreads. Each rejected realization replaces one
occurrence and breaks the law. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.RationalVertexSpread

open _root_.D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps rationalRing intRing intRingLaws)
open Omega.Geometry.BargmannGram.RankOne (dot normSq gram spread vertexSpread)

noncomputable section

private abbrev Vector := Omega.Nat → FiniteRatio

private abbrev sig : Signature := signature Unit (fun _ => Vector) (fun _ => Vector)

private def actual : Realization sig :=
  realize sig (fun _ _ s => s) (fun e => nomatch e)

private def origin : Vector := fun _ => .zero

/-- The first vector is replaced by zero. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => origin) (fun e => nomatch e)

/-- The vector with entry one at position `k` and zero elsewhere. -/
private def axis (k : Omega.Nat) : Vector := fun i => ⟨if i = k then 1 else 0, 0⟩

private theorem axis_ne (k : Omega.Nat) (h : k < 3) :
    Omega.Not ((normSq 3 (axis k)).Equivalent .zero) := by
  match k, h with
  | 0, _ => exact fun h => absurd (show (1 : Int) = 0 from h) (by decide)
  | 1, _ => exact fun h => absurd (show (1 : Int) = 0 from h) (by decide)
  | 2, _ => exact fun h => absurd (show (1 : Int) = 0 from h) (by decide)

private theorem axis_ne₀ : Omega.Not ((normSq 3 (axis 0)).Equivalent .zero) :=
  axis_ne 0 (by decide)

private theorem axis_ne₁ : Omega.Not ((normSq 3 (axis 1)).Equivalent .zero) :=
  axis_ne 1 (by decide)

private theorem axis_ne₂ : Omega.Not ((normSq 3 (axis 2)).Equivalent .zero) :=
  axis_ne 2 (by decide)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), origin, axis 0, fun h =>
    absurd (show (0 : Int) = 1 from congrArg (fun v : Vector => (v 0).num) h) (by decide)⟩

private theorem spread_ne₀₁ :
    Omega.Not ((spread 3 (axis 0) (axis 1)).Equivalent .zero) := fun h =>
  absurd (show (1 : Int) = 0 from h) (by decide)

private theorem spread_ne₂₀ :
    Omega.Not ((spread 3 (axis 2) (axis 0)).Equivalent .zero) := fun h =>
  absurd (show (1 : Int) = 0 from h) (by decide)

namespace SpreadProductSubGram

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector)
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n c).Equivalent FiniteRatio.zero)),
      (((spread n a b).mul (spread n c a)).sub (gram n (R.readout () () a) b c)).Equivalent
        ((((normSq n a).mul (dot n b c)).sub ((dot n a b).mul (dot n c a))).square.mul
          (((normSq n a).mul (normSq n b)).mul ((normSq n c).mul (normSq n a))).inv)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from
    h 3 (axis 0) (axis 1) (axis 2) axis_ne₀ axis_ne₁ axis_ne₂) (by decide)

def source : Registration arena (type_of% @spread_product_sub_gram) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spread_product_sub_gram, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spread_product_sub_gram) (Realization sig) Unit Unit where
  unitName := .str ``spread_product_sub_gram "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpreadProductSubGram

namespace VertexSpreadMemUnit

private abbrev Params := Σ _ : Omega.Nat, Σ _ : Vector, Vector

private abbrev lastSig : Signature :=
  signature Params (fun _ => Vector) (fun _ => FiniteRatio)

private def lastActual : Realization lastSig :=
  realize lastSig (fun _ p c => vertexSpread p.1 p.2.1 p.2.2 c) (fun e => nomatch e)

/-- The value is replaced by minus one. -/
private def lastRejected : Realization lastSig :=
  realize lastSig (fun _ _ _ => FiniteRatio.one.neg) (fun e => nomatch e)

private theorem last_dependence : ObservationalDependence lastSig lastActual := by
  intro _
  exact ⟨⟨3, axis 0, axis 1⟩, axis 2, origin, fun h =>
    absurd (show (1 : Int) = 0 from congrArg FiniteRatio.num h) (by decide)⟩

private abbrev arena : Arena where
  signature := lastSig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector)
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n c).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((spread n a b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((spread n c a).Equivalent FiniteRatio.zero)),
      Omega.And (FiniteRatio.Le FiniteRatio.zero (R.readout () ⟨n, a, b⟩ c))
        (FiniteRatio.Le (vertexSpread n a b c) FiniteRatio.one)

private theorem rejected_law : ¬ arena.Law lastRejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from
    (h 3 (axis 0) (axis 1) (axis 2) axis_ne₀ axis_ne₁ axis_ne₂ spread_ne₀₁ spread_ne₂₀).1)
    (by decide)

def source : Registration arena (type_of% @vertex_spread_mem_unit) where
  actual := lastActual
  bridge := Iff.rfl
  variation := ⟨@vertex_spread_mem_unit, lastRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law lastActual lastRejected rejected_law
  dependence := last_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vertex_spread_mem_unit) (Realization lastSig) Unit Unit where
  unitName := .str ``vertex_spread_mem_unit "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lastSig (fun _ p c => vertexSpread p.1 p.2.1 p.2.2 c)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VertexSpreadMemUnit

namespace VertexSpreadEqOneIff

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector)
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n c).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((spread n a b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((spread n c a).Equivalent FiniteRatio.zero)),
      Omega.Iff ((vertexSpread n (R.readout () () a) b c).Equivalent FiniteRatio.one)
        (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from
    (h 3 (axis 0) (axis 1) (axis 2) axis_ne₀ axis_ne₁ axis_ne₂ spread_ne₀₁ spread_ne₂₀).2 rfl)
    (by decide)

def source : Registration arena (type_of% @vertex_spread_eq_one_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@vertex_spread_eq_one_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vertex_spread_eq_one_iff) (Realization sig) Unit Unit where
  unitName := .str ``vertex_spread_eq_one_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VertexSpreadEqOneIff

namespace SpreadRightAngleLawIff

/-- The first vector is replaced by the second axis. -/
private def axisRejected : Realization sig :=
  realize sig (fun _ _ _ => axis 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector)
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n c).Equivalent FiniteRatio.zero)),
      Omega.Iff
        ((spread n b c).Equivalent
          (((spread n (R.readout () () a) b).add (spread n c a)).sub
            ((spread n a b).mul (spread n c a))))
        (Omega.Or (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)))
          (((normSq n a).mul (dot n b c)).Equivalent ((dot n a b).mul (dot n c a)).neg))

private theorem rejected_law : ¬ arena.Law axisRejected := fun h =>
  absurd (show (1 : Int) = 0 from
    (h 3 (axis 0) (axis 1) (axis 2) axis_ne₀ axis_ne₁ axis_ne₂).2 (Or.inl rfl)) (by decide)

def source : Registration arena (type_of% @spread_right_angle_law_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spread_right_angle_law_iff, axisRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual axisRejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spread_right_angle_law_iff) (Realization sig) Unit Unit where
  unitName := .str ``spread_right_angle_law_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpreadRightAngleLawIff

end

end Reg.D5.S3.LinearAlgebra.Matrix.RationalVertexSpread
