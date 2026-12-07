import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
import Reg.Support.SingleDependentReadout

/-! The half-multiplicity is observed at the lower bound on the original length. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent

open _root_.D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout (sensitivity)

set_option autoImplicit false
noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def relaxed : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : AddSubmonoid ℕ) (_hS : ((S : Set ℕ)ᶜ).Finite)
      {k j : ℕ} (_hm : Multiplicity S (2 * k)), R.readout () () k < j →
    j < 2 * k → Length S j → Length S (j - 1)

/-- The numerical semigroup with sole gap one has multiplicity two and length one. -/
private def soleGap : AddSubmonoid ℕ where
  carrier := {n | n ≠ 1}
  zero_mem' := by decide
  add_mem' := by
    change ∀ {a b : ℕ}, a ≠ 1 → b ≠ 1 → a + b ≠ 1
    intro a b ha hb
    omega

private theorem soleGap_numerical : Numerical soleGap := by
  apply (Set.finite_singleton 1).subset
  intro n hn
  change ¬ (n ≠ 1) at hn
  exact Set.mem_singleton_iff.mpr (not_not.mp hn)

private theorem soleGap_irreducible : Irreducible soleGap := by
  intro T U _ _ hIntersection
  have hT : soleGap ≤ T := hIntersection ▸ (inf_le_left : T ⊓ U ≤ T)
  have hU : soleGap ≤ U := hIntersection ▸ (inf_le_right : T ⊓ U ≤ U)
  have eqOfOmits (A : AddSubmonoid ℕ) (hA : soleGap ≤ A) (hOne : 1 ∉ A) :
      A = soleGap := by
    refine le_antisymm (fun {n} hn => ?_) hA
    change n ≠ 1
    rintro rfl
    exact hOne hn
  by_cases ht : 1 ∈ T
  · right
    apply eqOfOmits U hU
    intro hu
    have hOne : 1 ∈ T ⊓ U := ⟨ht, hu⟩
    rw [hIntersection] at hOne
    exact hOne rfl
  · exact Or.inl (eqOfOmits T hT ht)

private theorem soleGap_length : Length soleGap 1 := by
  classical
  refine ⟨by decide, {soleGap}, Finset.card_singleton _, ?_, ?_, ?_⟩
  · intro T hT
    obtain rfl := Finset.mem_singleton.mp hT
    exact ⟨soleGap_numerical, soleGap_irreducible⟩
  · intro n
    simp only [Finset.mem_singleton, forall_eq]
  · intro T hT
    obtain rfl := Finset.mem_singleton.mp hT
    refine ⟨1, fun h => h rfl, ?_⟩
    intro U hU hne
    exact (hne (Finset.mem_singleton.mp hU)).elim

private theorem relaxed_fails : ¬ arena.Law relaxed := by
  intro h
  have hMultiplicity : Multiplicity soleGap 2 := by
    refine ⟨by decide, (show (2 : ℕ) ≠ 1 by decide), ?_⟩
    intro n hn hmem
    change n ≠ 1 at hmem
    omega
  have hZero := h soleGap soleGap_numerical (k := 1) (j := 1)
    hMultiplicity (by decide) (by decide) soleGap_length
  exact (Nat.lt_irrefl 0) hZero.1

def evidence : Registration arena (type_of% @conjecture_3_9) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨conjecture_3_9, relaxed, relaxed_fails⟩
  sensitivity := sensitivity arena.Law actual relaxed relaxed_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, Nat.zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture_3_9) (Realization signature) Unit Unit where
  unitName :=
    Lean.Name.str
      `Reg.D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
      "__information_unit"
  realizationName :=
    `Reg.D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Arith.NumericalSemigroups.GarciaSanchezONeillEvenMultiplicityDescent
