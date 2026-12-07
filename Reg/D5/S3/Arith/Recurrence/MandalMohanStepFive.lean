import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Arith.Recurrence.MandalMohanStepFive

noncomputable section

namespace Reg.D5.S3.Arith.Recurrence.MandalMohanStepFive

open _root_.D5.S3.Arith.Recurrence.MandalMohanStepFive
open _root_.D5.S3.ConceptDynamics.InformationEscape

private abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def sumAt (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Nat.fib (5 * (i + 1))

private def erased :=
  DependentFamily.realize signature (fun _ _ _ => 1) (fun e => nomatch e)

namespace PrimeFamily

private def observation (_ _ : Unit) (p : ℕ) : ℕ := sumAt (Nat.fib (2 * p))

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ {p : ℕ}, p.Prime → p % 30 = 17 ∨ p % 30 = 23 →
    Odd (Nat.fib (2 * p)) ∧ Nat.fib (2 * p) ∣ r.readout () () p

private theorem erasedFails : ¬ arena.Law erased := by
  intro h
  have hd : Nat.fib (2 * 17) ∣ 1 :=
    (h (p := 17) (by decide) (Or.inl (by decide))).2
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  have hge : 2 ≤ Nat.fib (2 * 17) := Nat.fib_mono (show 3 ≤ 2 * 17 by decide)
  omega

private def actual :=
  DependentFamily.realize signature observation (fun e => nomatch e)

private theorem bridge : (type_of% (@prime_family)) ↔ arena.Law actual := Iff.rfl

def family : DependentFamily.Registration arena (type_of% (@prime_family)) where
  actual := DependentFamily.realize signature observation (fun e => nomatch e)
  bridge := bridge
  variation := ⟨bridge.mp (@prime_family), erased, erasedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erasedFails⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@prime_family) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Recurrence.MandalMohanStepFive.prime_family.__information_unit
  realizationName := `Reg.D5.S3.Arith.Recurrence.MandalMohanStepFive.PrimeFamily.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature observation (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Recurrence.MandalMohanStepFive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeFamily

namespace Unbounded

private def observation (_ _ : Unit) (n : ℕ) : ℕ := sumAt n

private abbrev arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ B : ℕ, ∃ n : ℕ, max B 1 < n ∧ Odd n ∧ n ∣ r.readout () () n

private theorem erasedFails : ¬ arena.Law erased := by
  intro h
  obtain ⟨n, hn, _, hd⟩ := h 1
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

private def actual :=
  DependentFamily.realize signature observation (fun e => nomatch e)

private theorem bridge : (type_of% (@result)) ↔ arena.Law actual := Iff.rfl

def family : DependentFamily.Registration arena (type_of% (@result)) where
  actual := DependentFamily.realize signature observation (fun e => nomatch e)
  bridge := bridge
  variation := ⟨bridge.mp (@result), erased, erasedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erasedFails⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim j i))
    · intro e
      exact nomatch e
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 0, 1, by decide⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@result) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Recurrence.MandalMohanStepFive.result.__information_unit
  realizationName := `Reg.D5.S3.Arith.Recurrence.MandalMohanStepFive.Unbounded.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature observation (fun e => nomatch e))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Recurrence.MandalMohanStepFive
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Unbounded

#print axioms PrimeFamily.registration
#print axioms Unbounded.registration

end Reg.D5.S3.Arith.Recurrence.MandalMohanStepFive
