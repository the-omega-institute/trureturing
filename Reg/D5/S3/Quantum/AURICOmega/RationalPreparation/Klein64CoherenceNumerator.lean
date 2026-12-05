import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℚ × ℕ × Bool × ℕ) (fun _ => ℤ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ p a => Occurs p.1 p.2.1 p.2.2.1 p.2.2.2 a) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (r : ℚ) (n p q : ℕ), 0 < p → 0 < q → p.Coprime q →
    r^(n+1) = (p:ℚ)/q → ∀ (strict : Bool) (B : ℕ) (a : ℤ),
      let occurs := R.readout () (r,n,strict,B) a
      (occurs ↔ ∃ z : ℤ, z^2 ≡ -1 [ZMOD ((p / p.gcd a.natAbs : ℕ) : ℤ)^2]) ∧
      (occurs ↔ FullObstructingPowersDivide p a.natAbs)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (h 1 0 1 1 (by decide) (by decide) (by decide) (by norm_num) true 0 0).2.mpr
    (fun l hl _ => by simp)

private theorem parity_dependence :
    Occurs (2/3) 0 true 0 0 ≠ Occurs (2/3) 0 true 0 1 := by
  have law := coherence_numerator_iff (2/3) 0 2 3 (by decide) (by decide) (by decide) (by norm_num) true 0
  intro eq
  have hz := (law 0).2.mpr (fun l hl _ => by simp)
  have bad := (law 1).2.mp (eq ▸ hz) 2 Nat.prime_two (by decide)
  norm_num [Nat.prime_two.factorization_self] at bad

def source : Registration arena (type_of% @coherence_numerator_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coherence_numerator_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := fun _ => ⟨(2/3,0,true,0),0,1,parity_dependence⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coherence_numerator_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator.coherence_numerator_iff.__information_unit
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
  readout := some (realize signature (fun _ p a => Occurs p.1 p.2.1 p.2.2.1 p.2.2.2 a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
    definition := none
    coordinates := #[0,1,8,9]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","value"]
      stateBinder := 10, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64CoherenceNumerator
