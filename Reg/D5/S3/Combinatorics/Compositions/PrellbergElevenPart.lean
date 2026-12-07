import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergElevenPart
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The generating polynomial as a source-bound observation of the total. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergElevenPart

open _root_.D5.S3.Combinatorics.Compositions.PrellbergElevenPart
open _root_.D5.S3.Combinatorics.Compositions.PrellbergSevenPart
  (Composition Point compositionEquiv)
open _root_.D5.S3.Combinatorics.CylindricPartition.LiUncuDefs (gauss)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPart (series)
open Polynomial

noncomputable section

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℤ[X])

def actual : Realization signature :=
  realize signature (fun _ _ n => compositionPolynomial n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (n : ℕ), 22 ≤ n → 11 ∣ n →
    (series 11 1 * r.readout () () n = gauss (n - 1) 10 * series 11 (n + 1)) ∧
      series 11 1 ≠ 0

private theorem eval_compositions (n : ℕ) :
    (compositionPolynomial n).eval 1 = (Fintype.card (Composition 10 n) : ℤ) := by
  simp [compositionPolynomial, eval_finsetSum]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hr : series 11 1 * (0 : ℤ[X]) = gauss 21 10 * series 11 23 :=
    (h 22 (by decide) (by decide)).1
  have ha : series 11 1 * compositionPolynomial 22 = gauss 21 10 * series 11 23 :=
    (composition_identity 22 (by decide) (by decide)).1
  have e := hr.trans ha.symm
  have hz : (0 : ℤ[X]) = compositionPolynomial 22 :=
    mul_left_cancel₀ (composition_identity 22 (by decide) (by decide)).2 e
  have he := congrArg (eval (1 : ℤ)) hz
  rw [eval_zero, eval_compositions] at he
  have hpos : 0 < Fintype.card (Composition 10 22) :=
    Fintype.card_pos_iff.mpr ⟨(compositionEquiv (k := 10) (n := 22) (by decide)).symm
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩⟩
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 22, 33, ?_⟩
  let widen : Point 10 11 → Point 10 22 := fun p =>
    ⟨p.val, p.property.1, fun i => (p.property.2 i).trans (by decide)⟩
  have hinj : Function.Injective widen := fun _ _ h =>
    Subtype.ext (congrArg (fun p : Point 10 22 => p.val) h)
  have hmiss : ¬ Function.Surjective widen := by
    intro hs
    let top : Point 10 22 := ⟨fun _ => 22, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
    obtain ⟨p, hp⟩ := hs top
    have ht : p.val 0 = 22 := congrFun (congrArg Subtype.val hp) 0
    have hb := p.property.2 0
    omega
  have hcard := Fintype.card_lt_of_injective_not_surjective widen hinj hmiss
  have h22 := Fintype.card_congr (compositionEquiv (k := 10) (n := 22) (by decide))
  have h33 := Fintype.card_congr (compositionEquiv (k := 10) (n := 33) (by decide))
  change compositionPolynomial 22 ≠ compositionPolynomial 33
  intro h
  have he := congrArg (eval (1 : ℤ)) h
  rw [eval_compositions, eval_compositions] at he
  change Fintype.card (Composition 10 22) = Fintype.card (Point 10 11) at h22
  change Fintype.card (Composition 10 33) = Fintype.card (Point 10 22) at h33
  omega

def sourceRegistration : Registration arena (type_of% @composition_identity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@composition_identity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@composition_identity) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergElevenPart.composition_identity.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergElevenPart.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => compositionPolynomial n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergElevenPart
    definition := none
    coordinates := #[]
    readouts := #[{
      path :=  #["body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergElevenPart
