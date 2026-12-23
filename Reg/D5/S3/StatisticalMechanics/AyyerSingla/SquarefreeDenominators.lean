import LeanInformationAuditInterface.Contract.Registration
import D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
import Reg.Support.SingleDependentReadout

/-! Observation of the monic common denominator across squarefree moduli. -/

set_option autoImplicit false

namespace Reg.D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators

open Finset Polynomial LeanInformationAudit
open _root_.D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
open _root_.D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open private root from D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators

open private exists_stationary from D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℚ[X])

private def actual : Realization signature :=
  realize signature (fun _ _ m => rationalDenominator m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Z := ∀ {m : ℕ} (hm : Squarefree m),
    letI : NeZero m := ⟨hm.ne_zero⟩
    (Z.readout () () m).Monic ∧
      Clears (ZMod m) ℚ (Rat.castHom ℝ) (rationalDenominator m) ∧
      (∀ D : ℚ[X], Clears (ZMod m) ℚ (Rat.castHom ℝ) D → rationalDenominator m ∣ D) ∧
      0 < (integralDenominator m).leadingCoeff ∧
      Clears (ZMod m) ℤ (Int.castRingHom ℝ) (integralDenominator m) ∧
      (∀ D : ℤ[X], Clears (ZMod m) ℤ (Int.castRingHom ℝ) D → integralDenominator m ∣ D)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (not_monic_zero : ¬ (0 : ℚ[X]).Monic) (h (m := 1) squarefree_one).1

private theorem denominator_one : rationalDenominator 1 = 1 := by
  let : IsEmpty (Nat.primeFactors 1) := ⟨fun p => by simpa using p.property⟩
  have h : (univ : Finset (Nat.primeFactors 1)).powerset.erase ∅ = ∅ := by simp
  rw [rationalDenominator, h, prod_empty]

private theorem denominator_two_ne_one : rationalDenominator 2 ≠ 1 := by
  intro h
  let p : Nat.primeFactors 2 := ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩⟩
  let S : Finset (Nat.primeFactors 2) := {p}
  have hS : S ∈ (univ : Finset (Nat.primeFactors 2)).powerset.erase ∅ := by simp [S]
  have hd : X - C (root S) ∣ rationalDenominator 2 := dvd_prod_of_mem _ hS
  rw [h, dvd_iff_isRoot, IsRoot.def, eval_one] at hd
  exact one_ne_zero hd

def family : Registration arena (type_of% @squarefree_denominators) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squarefree_denominators, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 2, 1, ?_⟩
    change rationalDenominator 2 ≠ rationalDenominator 1
    rw [denominator_one]
    exact denominator_two_ne_one

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squarefree_denominators) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators.squarefree_denominators.audit
  realizationName := `Reg.D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


namespace ResidueMoment

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun m => Finset m.primeFactors) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ S =>
    (∏ p ∈ S, ((p : ℕ) - 1)) / ((∏ p ∈ S, (p : ℕ)) : ℕ)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Z := ∀ {m : ℕ} (hm : Squarefree m)
      (α : ℝ) (π : ZMod m → ℝ) (_hπ : letI : NeZero m := ⟨hm.ne_zero⟩; Stationary α π)
      (S : Finset m.primeFactors),
    letI : NeZero m := ⟨hm.ne_zero⟩
    let c : ℝ := Z.readout () m S
    let μ := ∑ x : ZMod m, π x * (if ∀ p ∈ S, squarefreeCRT hm x p ≠ 0 then 1 else 0)
    (1 - (1 - α) * c) * μ = α * c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨π, hπ⟩ := exists_stationary (R := ZMod 1) 1 zero_lt_one le_rfl
  have he := h squarefree_one 1 π hπ ∅
  simp only [rejected, realize, notMem_empty, false_implies, implies_true, ite_true, mul_one,
    mul_zero, sub_zero, one_mul] at he
  exact zero_ne_one (he.symm.trans hπ.2.1)

def family : Registration arena (type_of% @squarefree_support_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@squarefree_support_moment, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    let p : Nat.primeFactors 2 :=
      ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩⟩
    refine ⟨2, ∅, {p}, ?_⟩
    simp only [actual, realize, Finset.prod_empty, Finset.prod_singleton]
    norm_num [p]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squarefree_support_moment) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators.squarefree_support_moment.audit
  realizationName :=
    `Reg.D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators.ResidueMoment.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidueMoment

end
end Reg.D5.S3.StatisticalMechanics.AyyerSingla.SquarefreeDenominators
