import D5.S3.Analysis.IntervalStreams.RationalInverse
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import OmegaBuild.Commands
import Mathlib.Data.Int.Order.Basic

/-! Observation of whole streams of exact ratios in the statements on
inverses. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Analysis.IntervalStreams.RationalInverse

open _root_.D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open _root_.D5.S3.Analysis.IntervalStreams.RationalArithmetic
open _root_.D5.S3.Analysis.IntervalStreams.RationalInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio RatioInterval)
open Omega.FiniteRatio (Le Lt Equivalent zero one)

noncomputable section

private instance (x y : FiniteRatio) : Decidable (Le x y) :=
  inferInstanceAs (Decidable (_ ≤ (_ : Int)))

private abbrev sig : Signature :=
  signature Unit (fun _ => Stream FiniteRatio) (fun _ => Stream FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ I => I) (fun e => nomatch e)

/-- The stream all of whose intervals are `[0, 0]`. -/
private abbrev Z : Stream FiniteRatio := ⟨fun _ => zero, fun _ => zero⟩

/-- The stream all of whose intervals have lower endpoint `1` and upper endpoint `0`. -/
private abbrev N : Stream FiniteRatio := ⟨fun _ => one, fun _ => zero⟩

/-- Every stream is replaced by `Z`. -/
private def allZero : Realization sig :=
  realize sig (fun _ _ _ => Z) (fun e => nomatch e)

/-- Every stream is replaced by `N`. -/
private def allReversed : Realization sig :=
  realize sig (fun _ _ _ => N) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), Z, N, fun h =>
    absurd (show (0 : Int) = 1 from congrArg (fun I : Stream FiniteRatio => (I.lower 0).num) h)
      (by decide)⟩

namespace InverseLaws

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ I : Stream FiniteRatio,
        (Ordered Le I → (Ordered Le (inv I) ↔
          ∀ k, RatioInterval.AvoidsZero (level I k) ∨
            (Equivalent (I.lower k) zero ∧ Equivalent (I.upper k) zero))) ∧
        (Overlap Le (mul I (inv I)) (const one) ↔
          ∀ k, ¬ (Equivalent (I.lower k) zero ∧ Equivalent (I.upper k) zero))) ∧
      (∀ I J : Stream FiniteRatio, AvoidsZero I → AvoidsZero J →
        (Overlap Le (inv I) (inv J) ↔ Overlap Le I J)) ∧
      ∀ I : Stream FiniteRatio, AvoidsZero I →
        (Ordered Le (inv I) ↔ Ordered Le (R.readout () () I)) ∧
        (Nested Le (inv I) ↔ Nested Le I) ∧ (Keeps Le (inv I) ↔ Keeps Le I)

private theorem rejected_law : ¬ arena.Law allReversed := by
  intro h
  have pos : Lt zero one := ⟨show Le zero one by decide,
    fun e : (_ : Int) = _ => absurd e (by decide)⟩
  have a : AvoidsZero (const one) := fun _ => .inl ⟨pos, pos⟩
  have o : Le ((inv (const one)).lower 0) ((inv (const one)).upper 0) := by decide
  exact absurd ((h.2.2 _ a).1.1 (fun _ => o) 0) (by decide)

def source : Registration arena (type_of% @inverse_laws) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_laws, allReversed, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allReversed rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_laws) (Realization sig) Unit Unit where
  unitName := .str ``inverse_laws "audit"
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
  readout := some (realize sig (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RationalInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseLaws

namespace InverseModulus

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Stream FiniteRatio} {μ : FiniteRatio → Nat}
      (_ : Modulus μ (R.readout () () I)) {δ : FiniteRatio} {N : Nat} (_ : Lt zero δ)
      (_ : ∀ k, Nat.le N k → Le δ (I.lower k).abs ∧ Le δ (I.upper k).abs),
      Modulus (fun ε => Nat.max N (μ ((δ.mul δ).mul ε))) (inv I)

private theorem rejected_law : ¬ arena.Law allZero := by
  intro h
  have flat : Modulus (fun _ => 0) Z := fun ε hε _ _ => hε.1
  have far : Le one one.abs ∧ Le one (one.add one).abs := by decide
  have k := @h ⟨fun _ => one, fun _ => one.add one⟩ (fun _ => 0) flat one 0
    ⟨show Le zero one by decide, fun e : (_ : Int) = _ => absurd e (by decide)⟩
    (fun _ _ => far)
    one.half.half ⟨show Le zero one.half.half by decide,
      fun e : (_ : Int) = _ => absurd e (by decide)⟩ 0 (Nat.le_refl 0)
  exact absurd k (by decide)

def source : Registration arena (type_of% @inverse_modulus) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inverse_modulus, allZero, rejected_law⟩
  sensitivity := sensitivity arena.Law actual allZero rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_modulus) (Realization sig) Unit Unit where
  unitName := .str ``inverse_modulus "audit"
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
  readout := some (realize sig (fun _ _ I => I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analysis.IntervalStreams.RationalInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InverseModulus

end

end Reg.D5.S3.Analysis.IntervalStreams.RationalInverse
