import D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.GaloisField
import Reg.Support.UniverseSingleReadout

/-! Source-bound registration of the displayed polynomial in the degree-three criterion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree

open _root_.D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open scoped BigOperators

universe u

noncomputable section

private abbrev Params := Σ K : Type u, Field K

private abbrev signature : Signature :=
  UniverseSingleReadout.signature Params.{u} (fun _ => ℕ) (fun p =>
    letI : Field p.1 := p.2
    Polynomial p.1)

private def observe (p : Params.{u}) : ℕ → signature.Output () p :=
  @displayedPolynomial p.1 p.2

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observe) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : Field p.1 := p.2
    (0 : Polynomial p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {K : Type u} [field : Field K] [finite : Fintype K] {e : ℕ}
    (_ : 2 < e) (_ : Fintype.card K = 4 ^ e),
    Function.Bijective (R.readout () ⟨K, field⟩ e).eval ↔ e = 3

private abbrev Sample := ULift.{u} (GaloisField 2 6)

private theorem sample_card [Fintype Sample.{u}] :
    Fintype.card Sample.{u} = 4 ^ 3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_ulift]
  calc
    Nat.card (GaloisField 2 6) = 2 ^ 6 := GaloisField.card 2 (n := 6) (by decide)
    _ = 4 ^ 3 := by decide

private theorem rejects : ¬ arena.{u}.Law rejected := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype Sample.{u} := Fintype.ofFinite _
  intro h
  have hActual := displayed_bijective_iff (K := Sample.{u}) (e := 3) (by decide) sample_card
  have hRejected := h (K := Sample.{u}) (e := 3) (by decide) sample_card
  change (Function.Bijective (0 : Polynomial Sample.{u}).eval ↔ (3 : ℕ) = 3) at hRejected
  have hZeroBij := (hActual.trans hRejected.symm).mp (hActual.mpr rfl)
  have heq : (0 : Sample.{u}) = 1 := hZeroBij.injective (by simp)
  exact zero_ne_one heq

private theorem dependence : ObservationalDependence signature.{u} actual := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro _
  refine ⟨⟨Sample.{u}, inferInstance⟩, 0, 1, ?_⟩
  change displayedPolynomial Sample.{u} 0 ≠ displayedPolynomial Sample.{u} 1
  let trace (m : ℕ) : Polynomial Sample.{u} :=
    ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial Sample.{u}) ^ (4 ^ i)
  have hZero : (displayedPolynomial Sample.{u} 0).eval 1 = 0 := by
    change (trace 0 * trace 0 + trace 2 ^ (4 ^ 0 : ℕ) * trace 0 + trace 0 ^ 2).eval 1 = 0
    simp [trace]
  have hOne : (displayedPolynomial Sample.{u} 1).eval 1 = 1 := by
    change (trace 0 * trace 1 + trace 2 ^ (4 ^ 0 : ℕ) * trace 0 + trace 1 ^ 2).eval 1 = 1
    simp [trace, Finset.sum_range_succ, Polynomial.eval_pow]
  intro h
  have hEval := congrArg (fun p : Polynomial Sample.{u} => p.eval 1) h
  exact zero_ne_one (hZero.symm.trans (hEval.trans hOne))

def family : Registration arena.{u} (type_of% @displayed_bijective_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@displayed_bijective_iff.{u}, rejected, rejects⟩
  sensitivity := UniverseSingleReadout.sensitivity arena.Law actual rejected rejects
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@displayed_bijective_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree.displayed_bijective_iff.audit
  realizationName := `Reg.D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg",
        "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree
