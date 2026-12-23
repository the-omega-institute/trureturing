import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment

open _root_.D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.Reg.Support

abbrev sig := SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization sig :=
  realize sig (fun _ _ m => m * 2304) (fun e => nomatch e)

def erased : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig
  Law V := ∀ (m : ℕ), 0 < m →
    ∃ (x y : Fin 10 → ℤ) (w : Fin 10 → ℕ) (c : Fin 10 → Fin 10),
      (∀ i, (x i)^2 + (y i)^2 = 5^2) ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i) = V.readout () () m ∧
      (∀ i, c (c i) = i ∧ x (c i) = x i ∧ y (c i) = -y i ∧ w (c i) = w i) ∧
      ∀ k : Fin 4,
        (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).1) = 0 ∧
        (∑ i, (w i : ℤ) * (powerNumerators (x i) (y i) (k.val + 1)).2) = 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro all
  obtain ⟨_, _, w, _, _, hpos, hcount, _, _⟩ := all 1 (by decide)
  change (∑ i, w i) = 0 at hcount
  have each_zero : ∀ i : Fin 10, w i = 0 := by simpa using hcount
  have impossible := hpos 0
  rw [each_zero 0] at impossible
  exact (Nat.lt_irrefl 0) impossible

private theorem dependence : ObservationalDependence sig actual := by
  rintro ⟨⟩
  refine ⟨(), 1, 2, ?_⟩
  decide

def evidence : Registration arena (type_of% @four_harmonics_attained) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_harmonics_attained, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def panelRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@four_harmonics_attained) (Realization sig) Unit Unit where
  unitName := `D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment.four_harmonics_attained.audit
  realizationName := `Reg.D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m * 2304)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms panelRegistration

end Reg.D5.S3.Arith.Congruence.RationalTangentFourMoments.Attainment
