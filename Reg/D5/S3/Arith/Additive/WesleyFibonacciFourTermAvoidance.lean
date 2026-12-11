import D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance

open _root_.D5.S3.Arith.Additive.FibonacciSuperAccessibility (fibSet HasAP)
open _root_.D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance (two_coloring)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature : Signature where
  Params := ℕ → Fin 2
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 2
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ c n => c n) (fun e => nomatch e)

private def zeroColor : Fin 2 := ⟨0, by decide⟩

private def rejected (i : Bool) : Realization signature :=
  realize signature (fun j c n => if j = i then zeroColor else c n) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    ∃ c : ℕ → Fin 2,
      (∀ j : Fin 2, ¬ HasAP fibSet {n | R.readout false c n = j} 4) ∧
      (∀ (N : ℕ) (j : Fin 2),
        ¬ HasAP fibSet {n | ∃ _hn : n ∈ Set.Icc 1 N, R.readout true c n = j} 4)

private theorem four_in_interval {A : Set ℕ}
    (hterms : ∀ n ∈ Set.Icc (1 : ℕ) 4, n ∈ A) : HasAP fibSet A 4 := by
  refine ⟨1, 1, le_rfl, ⟨1, le_rfl, rfl⟩, ?_⟩
  intro i hi
  have hn : 1 + i * 1 ∈ Set.Icc (1 : ℕ) 4 := by
    change 1 ≤ 1 + i * 1 ∧ 1 + i * 1 ≤ 4
    simp only [Nat.mul_one]
    omega
  exact hterms _ hn

private theorem rejected_law (i : Bool) : ¬ arena.Law (rejected i) := by
  rintro ⟨c, hglobal, hinterval⟩
  have hconstant (n : ℕ) : (rejected i).readout i c n = zeroColor := ite_eq_left rfl
  cases i with
  | false => exact hglobal zeroColor (four_in_interval fun n _ => hconstant n)
  | true => exact hinterval 4 zeroColor (four_in_interval fun n hn => ⟨hn, hconstant n⟩)

def family : Registration arena (type_of% @two_coloring) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_coloring, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hji
      funext c n
      exact (ite_eq_right hji).symm
    · intro e
      exact nomatch e
  dependence := by
    intro _
    obtain ⟨c, _, hinterval⟩ := two_coloring
    have hdifferent : ∃ n ∈ Set.Icc (1 : ℕ) 4, c n ≠ c 1 := by
      classical
      by_contra h
      apply hinterval 4 (c 1)
      refine four_in_interval fun n hn => ⟨hn, ?_⟩
      by_contra hne
      exact h ⟨n, hn, hne⟩
    obtain ⟨n, _, hn⟩ := hdifferent
    exact ⟨c, n, 1, hn⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@two_coloring) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance.two_coloring.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c n => c n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- The function operand of c n in the global color class.
      path := #["arg", "body", "fn", "arg", "body", "arg", "fn", "arg",
        "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }, {
      -- The function operand of c n under the interval membership witness.
      path := #["arg", "body", "arg", "body", "body", "arg", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.WesleyFibonacciFourTermAvoidance
