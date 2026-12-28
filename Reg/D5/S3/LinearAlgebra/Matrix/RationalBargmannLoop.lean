import D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of the first vector, of the ring and of the Gram value in the laws of the cyclic
invariant. Each rejected realization replaces one occurrence and breaks the law. -/

compile_only_with_mathlib

namespace Reg.D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop

open _root_.D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio CommRingOps rationalRing intRing intRingLaws)
open Omega.Geometry.BargmannGram.RankOne (normSq projection overlap loop gram scale)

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

private theorem one_ne : Omega.Not (FiniteRatio.one.Equivalent .zero) := fun h =>
  absurd (show (1 : Int) = 0 from h) (by decide)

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

namespace LoopScale

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector) (k l m : FiniteRatio)
      (_ : Omega.Not (FiniteRatio.Equivalent k FiniteRatio.zero))
      (_ : Omega.Not (FiniteRatio.Equivalent l FiniteRatio.zero))
      (_ : Omega.Not (FiniteRatio.Equivalent m FiniteRatio.zero)),
      (loop n (scale k a) (scale l b) (scale m c)).Equivalent (loop n (R.readout () () a) b c)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from
    h 1 (axis 0) (axis 0) (axis 0) .one .one .one one_ne one_ne one_ne) (by decide)

def source : Registration arena (type_of% @loop_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@loop_scale, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loop_scale) (Realization sig) Unit Unit where
  unitName := .str ``loop_scale "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LoopScale

namespace GramScale

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector) (k l m : FiniteRatio)
      (_ : Omega.Not (FiniteRatio.Equivalent k FiniteRatio.zero))
      (_ : Omega.Not (FiniteRatio.Equivalent l FiniteRatio.zero))
      (_ : Omega.Not (FiniteRatio.Equivalent m FiniteRatio.zero)),
      (gram n (scale k a) (scale l b) (scale m c)).Equivalent (gram n (R.readout () () a) b c)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from
    h 3 (axis 0) (axis 1) (axis 2) .one .one .one one_ne one_ne one_ne) (by decide)

def source : Registration arena (type_of% @gram_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_scale, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_scale) (Realization sig) Unit Unit where
  unitName := .str ``gram_scale "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GramScale

namespace LoopSquare

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector),
      (loop n a b c).square.Equivalent
        (((overlap n (R.readout () () a) b).mul (overlap n b c)).mul (overlap n c a))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from h 1 (axis 0) (axis 0) (axis 0)) (by decide)

def source : Registration arena (type_of% @loop_square) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@loop_square, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@loop_square) (Realization sig) Unit Unit where
  unitName := .str ``loop_square "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LoopSquare

namespace ProjectionLoopTrace

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector),
      (Omega.RangeMatrix.trace rationalRing n
        (Omega.RangeMatrix.product rationalRing n
          (Omega.RangeMatrix.product rationalRing n (projection n a) (projection n b))
          (projection n c))).Equivalent (loop n (R.readout () () a) b c)

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (1 : Int) = 0 from h 1 (axis 0) (axis 0) (axis 0)) (by decide)

def source : Registration arena (type_of% @projection_loop_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@projection_loop_trace, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projection_loop_trace) (Realization sig) Unit Unit where
  unitName := .str ``projection_loop_trace "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ProjectionLoopTrace

namespace SymmetricDeterminant

private abbrev Params := Σ A : Type, A → A → Prop

private abbrev ringSig : Signature :=
  signature Params (fun p => CommRingOps p.1 p.2) (fun p => CommRingOps p.1 p.2)

private def ringActual : Realization ringSig :=
  realize ringSig (fun _ _ s => s) (fun e => nomatch e)

/-- Every product is replaced by zero. -/
private def ringRejected : Realization ringSig :=
  realize ringSig (fun _ _ r => ⟨r.constant, r.add, fun _ _ => r.zero, r.neg⟩)
    (fun e => nomatch e)

private theorem ring_dependence : ObservationalDependence ringSig ringActual := by
  intro _
  exact ⟨⟨Int, @Omega.Eq Int⟩, intRing, ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩,
    fun h => absurd (show (1 : Int) = 0 from congrArg (fun r => r.constant true) h) (by decide)⟩

private abbrev arena : Arena where
  signature := ringSig
  Law R := ∀ {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation) (_ : r.Laws)
      (x y z p q s : A),
      r.eqv (Omega.GramDeterminant.det3 (R.readout () ⟨A, relation⟩ r) x p s p y q s q z)
        (r.sub (r.add (r.mul (r.mul x y) z) (r.mul r.two (r.mul (r.mul p q) s)))
          (r.add (r.add (r.mul (r.square p) z) (r.mul (r.square q) x)) (r.mul (r.square s) y)))

private theorem rejected_law : ¬ arena.Law ringRejected := fun h =>
  absurd (show (0 : Int) = 1 from h intRing intRingLaws 1 1 1 0 0 0) (by decide)

def source : Registration arena (type_of% @symmetric_determinant) where
  actual := ringActual
  bridge := Iff.rfl
  variation := ⟨@symmetric_determinant, ringRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law ringActual ringRejected rejected_law
  dependence := ring_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@symmetric_determinant) (Realization ringSig) Unit Unit where
  unitName := .str ``symmetric_determinant "audit"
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
  readout := some (realize ringSig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "fn", "fn", "fn", "fn", "fn", "fn", "fn", "fn",
        "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SymmetricDeterminant

namespace GramClosedForm

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (n : Omega.Nat) (a b c : Vector)
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n b).Equivalent FiniteRatio.zero))
      (_ : Omega.Not ((normSq n c).Equivalent FiniteRatio.zero)),
      (gram n (R.readout () () a) b c).Equivalent
        ((FiniteRatio.one.add (rationalRing.two.mul (loop n a b c))).sub
          (((overlap n a b).add (overlap n b c)).add (overlap n c a)))

private theorem rejected_law : ¬ arena.Law rejected := fun h =>
  absurd (show (0 : Int) = 1 from
    h 3 (axis 0) (axis 1) (axis 2) axis_ne₀ axis_ne₁ axis_ne₂) (by decide)

def source : Registration arena (type_of% @gram_closed_form) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gram_closed_form, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_closed_form) (Realization sig) Unit Unit where
  unitName := .str ``gram_closed_form "audit"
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
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn",
        "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GramClosedForm

namespace GramNonnegative

private abbrev Params := Σ _ : Omega.Nat, Σ _ : Vector, Vector

private abbrev lastSig : Signature :=
  signature Params (fun _ => Vector) (fun _ => FiniteRatio)

private def lastActual : Realization lastSig :=
  realize lastSig (fun _ p c => gram p.1 p.2.1 p.2.2 c) (fun e => nomatch e)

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
      (_ : Omega.Not ((normSq n a).Equivalent FiniteRatio.zero)),
      FiniteRatio.Le FiniteRatio.zero (R.readout () ⟨n, a, b⟩ c)

private theorem rejected_law : ¬ arena.Law lastRejected := fun h =>
  absurd (show (0 : Int) ≤ -1 from h 3 (axis 0) (axis 1) (axis 2) axis_ne₀) (by decide)

def source : Registration arena (type_of% @gram_nonnegative) where
  actual := lastActual
  bridge := Iff.rfl
  variation := ⟨@gram_nonnegative, lastRejected, rejected_law⟩
  sensitivity := sensitivity arena.Law lastActual lastRejected rejected_law
  dependence := last_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gram_nonnegative) (Realization lastSig) Unit Unit where
  unitName := .str ``gram_nonnegative "audit"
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
  readout := some (realize lastSig (fun _ p c => gram p.1 p.2.1 p.2.2 c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GramNonnegative

end

end Reg.D5.S3.LinearAlgebra.Matrix.RationalBargmannLoop
