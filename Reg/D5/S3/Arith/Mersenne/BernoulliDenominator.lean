import D5.S3.Arith.Mersenne.BernoulliDenominator
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Arith.Mersenne.BernoulliDenominator

open _root_.D5.S3.Arith.Mersenne.BernoulliDenominator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n) (fun e => nomatch e)

private def one : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(),0,1,?_⟩
  change (0 : ℕ) ≠ 1
  decide

private abbrev divisibilityArena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    (bernoulli n).den ∣ 2 * (2 ^ n - 1) ∧
      (3 * (bernoulli n).den ∣ 2 * (2 ^ n - 1) ↔ 6 ∣ R.readout () () n) ∧
      (3 * (bernoulli n).den = 2 * (2 ^ n - 1) ↔ n = 6 ∨ n = 12) ∧
      (2 * (2 ^ n - 1) < 3 * (bernoulli n).den ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4)

/-- With the readout frozen at one, index six would refute its own divisibility. -/
private theorem divisibility_rejected : ¬ divisibilityArena.Law one := by
  intro h
  obtain ⟨_,hiff,heq,_⟩ := h 6
  have hbad : 6 ∣ 1 := hiff.mp (dvd_of_eq (heq.mpr (Or.inl rfl)))
  exact absurd hbad (by decide)

def divisibilityFamily :
    Registration divisibilityArena (type_of% @bernoulli_den_dvd_twice_mersenne) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bernoulli_den_dvd_twice_mersenne,one,divisibility_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ divisibility_rejected
  dependence := depends

def divisibilityRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bernoulli_den_dvd_twice_mersenne) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Mersenne.BernoulliDenominator.bernoulli_den_dvd_twice_mersenne.__information_unit
  realizationName := `Reg.D5.S3.Arith.Mersenne.BernoulliDenominator.divisibilityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨divisibilityArena⟩
  objectArena := .source ⟨divisibilityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source divisibilityArena ⟨divisibilityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Mersenne.BernoulliDenominator
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Mersenne.BernoulliDenominator
