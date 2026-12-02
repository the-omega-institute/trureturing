import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Recurrence.Invariants.FactorialSumCongruences
import Reg.Support.DependentFamily
import Reg.Support.SourceSelection

/-! Source-bound audits of the A000522 values in the congruence and closure laws. -/

namespace Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences

open _root_.D5.S1.Recurrence.Invariants.FactorialSumCongruences
open _root_.D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence (T)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e)

private def constantReadout (value : ℕ) : Realization signature :=
  realize signature (fun _ _ _ => value) (fun e => nomatch e)

private theorem sensitivityToConstant (law : Realization signature → Prop) (value : ℕ)
    (fails : ¬ law (constantReadout value)) : Sensitivity ⟨signature, law⟩ actual := by
  constructor
  · intro i
    refine ⟨constantReadout value, ?_, rfl, fails⟩
    intro j hj
    exact (hj (Subsingleton.elim j i)).elim
  · intro e
    exact nomatch e

private theorem actualDepends : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change T 0 ≠ T 1
  decide

namespace Periodic

abbrev arena : Arena where
  signature := signature
  Law R := ∀ m d : ℕ,
    R.readout () () (m + d) ≡ T m [MOD d]

private theorem counterexample : ¬ arena.Law (constantReadout 0) := by
  intro law
  have impossible := law 0 2
  exact (by decide : ¬ (0 ≡ T 0 [MOD 2])) impossible

def family : Registration arena (type_of% (@t_periodic)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@t_periodic, constantReadout 0, counterexample⟩
  sensitivity := sensitivityToConstant arena.Law 0 counterexample
  dependence := actualDepends

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@t_periodic) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Invariants.FactorialSumCongruences.t_periodic.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences.Periodic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Invariants.FactorialSumCongruences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Periodic

namespace Divisor

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n d : ℕ},
    0 < n → d ∣ n → n ∣ T (n - 1) → d ∣ R.readout () () (d - 1)

private theorem counterexample : ¬ arena.Law (constantReadout 1) := by
  intro law
  have impossible := @law 2 2 (by decide) (by decide) (by decide)
  exact (by decide : ¬ ((2 : ℕ) ∣ 1)) impossible

def family : Registration arena (type_of% (@t_divisor_closure)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@t_divisor_closure, constantReadout 1, counterexample⟩
  sensitivity := sensitivityToConstant arena.Law 1 counterexample
  dependence := actualDepends

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@t_divisor_closure) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Invariants.FactorialSumCongruences.t_divisor_closure.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences.Divisor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Invariants.FactorialSumCongruences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Divisor

namespace Product

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℕ},
    0 < a → 0 < b → Nat.Coprime a b → a ∣ T (a - 1) → b ∣ T (b - 1) →
    a * b ∣ R.readout () () (a * b - 1)

private theorem counterexample : ¬ arena.Law (constantReadout 1) := by
  intro law
  have impossible := @law 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ ((2 : ℕ) ∣ 1)) impossible

def family : Registration arena (type_of% (@t_coprime_product_closure)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@t_coprime_product_closure, constantReadout 1, counterexample⟩
  sensitivity := sensitivityToConstant arena.Law 1 counterexample
  dependence := actualDepends

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@t_coprime_product_closure) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Invariants.FactorialSumCongruences.t_coprime_product_closure.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences.Product.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Invariants.FactorialSumCongruences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Product

namespace Alternating

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ},
    0 < n → (R.readout () () (n - 1) : ℤ) ≡ alternatingFactorialSum n [ZMOD (n : ℤ)]

private theorem counterexample : ¬ arena.Law (constantReadout 0) := by
  intro law
  have impossible := @law 3 (by decide)
  exact (by decide : ¬ ((0 : ℤ) ≡ alternatingFactorialSum 3 [ZMOD 3])) impossible

def family : Registration arena (type_of% (@t_modEq_alternating_factorial)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@t_modEq_alternating_factorial, constantReadout 0, counterexample⟩
  sensitivity := sensitivityToConstant arena.Law 0 counterexample
  dependence := actualDepends

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@t_modEq_alternating_factorial) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Invariants.FactorialSumCongruences.t_modEq_alternating_factorial.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences.Alternating.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Invariants.FactorialSumCongruences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Alternating

namespace Prime

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ},
    p.Prime → (p ∈ a064384 ↔ p ∣ R.readout () () (p - 1))

private theorem counterexample : ¬ arena.Law (constantReadout 0) := by
  intro law
  have impossible := (@law 3 (by decide)).mpr (by decide)
  change Nat.Prime 3 ∧ (3 : ℤ) ∣ alternatingFactorialSum 3 at impossible
  exact (by decide : ¬ ((3 : ℤ) ∣ alternatingFactorialSum 3)) impossible.2

def family : Registration arena (type_of% (@mem_a064384_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_a064384_iff, constantReadout 0, counterexample⟩
  sensitivity := sensitivityToConstant arena.Law 0 counterexample
  dependence := actualDepends

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_a064384_iff) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Invariants.FactorialSumCongruences.mem_a064384_iff.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences.Prime.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize.{0, 0, 0, 0, 0} signature (fun _ _ index => T index) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Invariants.FactorialSumCongruences
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prime

end Reg.D5.S1.Recurrence.Invariants.FactorialSumCongruences
