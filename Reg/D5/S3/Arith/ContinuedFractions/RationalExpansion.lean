import D5.S3.Arith.ContinuedFractions.RationalExpansion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import OmegaBuild.Commands

/-! Observation of a finite ratio in the statements on its continued fraction. -/

compile_only_with_mathlib

namespace Reg.D5.S3.Arith.ContinuedFractions.RationalExpansion

open _root_.D5.S3.Arith.ContinuedFractions.RationalExpansion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Omega (FiniteRatio IntRatio)
open Omega.FiniteRatio (Le Lt Equivalent zero one)
open Omega.Arithmetic.ContinuedFraction (floor fract convergents coefficients convergent
  continuants)

noncomputable section

private instance (x y : FiniteRatio) : Decidable (Equivalent x y) :=
  inferInstanceAs (Decidable (_ = (_ : Int)))

private abbrev sig : Signature :=
  signature Unit (fun _ => FiniteRatio) (fun _ => FiniteRatio)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

/-- Every ratio is read as `0`. -/
private def constant : Realization sig :=
  realize sig (fun _ _ _ => zero) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  exact ⟨(), zero, one, fun h =>
    absurd (show (0 : Int) = 1 from congrArg FiniteRatio.num h) (by decide)⟩

namespace Recursion

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x : FiniteRatio,
      (Equivalent ((FiniteRatio.ofInt (floor x)).add (fract x)) (R.readout () () x) ∧
        Le zero (fract x) ∧ Lt (fract x) one) ∧
      (Equivalent (fract x) zero →
        convergents x = .cons (FiniteRatio.ofInt (floor x)) .nil) ∧
      (¬ Equivalent (fract x) zero →
        convergents x = .cons (FiniteRatio.ofInt (floor x))
          (List.map (fun z => (FiniteRatio.ofInt (floor x)).add z.inv)
            (convergents (fract x).inv)))

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  have e : Equivalent ((FiniteRatio.ofInt (floor one)).add (fract one)) zero := (h one).1.1
  exact absurd e (by decide)

def source : Registration arena (type_of% @convergent_recursion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@convergent_recursion, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@convergent_recursion) (Realization sig) Unit Unit where
  unitName := .str ``convergent_recursion "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.RationalExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recursion

namespace CoefficientsAndValue

private abbrev arena : Arena where
  signature := sig
  Law R := (∀ x y : FiniteRatio, coefficients x = coefficients y ↔ Equivalent x y) ∧
      ∀ x : FiniteRatio, Equivalent (convergent (coefficients x)) (R.readout () () x)

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  have e : Equivalent (convergent (coefficients one)) zero := h.2 one
  exact absurd e (by decide)

def source : Registration arena (type_of% @coefficients_determine_ratio) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coefficients_determine_ratio, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coefficients_determine_ratio) (Realization sig) Unit Unit where
  unitName := .str ``coefficients_determine_ratio "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.RationalExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientsAndValue

namespace Members

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ x z : FiniteRatio,
      List.Mem (R.readout () () z) (convergents x) ↔
        ∃ p, (¬ p = .nil ∧ ∃ s, List.append p s = coefficients x) ∧
          z.num = (continuants p).a ∧ IntRatio.denominator z.denPred = (continuants p).c

private theorem rejected_law : ¬ arena.Law constant := by
  intro h
  have e : convergents zero = [FiniteRatio.ofInt (floor zero)] :=
    (convergent_recursion zero).2.1 (by decide)
  have m : zero ∈ convergents zero := by rw [e]; exact .head _
  have o : one ∈ convergents zero := (mem_convergents_iff zero one).2 ((h zero one).1 m)
  rw [e] at o
  cases o with
  | tail _ t => cases t

def source : Registration arena (type_of% @mem_convergents_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_convergents_iff, constant, rejected_law⟩
  sensitivity := sensitivity arena.Law actual constant rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_convergents_iff) (Realization sig) Unit Unit where
  unitName := .str ``mem_convergents_iff "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ContinuedFractions.RationalExpansion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Members

end

end Reg.D5.S3.Arith.ContinuedFractions.RationalExpansion
