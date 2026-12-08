import D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude
import D5.S3.Arith.FactorialRatio.ChungCentralBinomialBand
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude

open _root_.D5.S3.Arith.FactorialRatio.ChungCentralBinomialBand
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Infinitude

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ n P => (B1 n P).gcd id) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ n P => n * P.minFac) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    {n : ℕ | 2 ≤ n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ s : ℕ, n ≠ 2 ^ s + 2) ∧
      ∀ P p e : ℕ, MaxPrimePower n P p e → R.readout () n P ≠ n * p}.Infinite

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨n, hn⟩ := h.nonempty
  change 2 ≤ n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ s : ℕ, n ≠ 2 ^ s + 2) ∧
    (∀ P p e : ℕ, MaxPrimePower n P p e → n * P.minFac ≠ n * p) at hn
  obtain ⟨P, p, e, hm⟩ := max_exists n hn.1
  have hbase : P.minFac = p := by
    rw [hm.2.2.1, hm.1.pow_minFac (Nat.ne_of_gt hm.2.1)]
  exact hn.2.2.2.2 P p e hm (by rw [hbase])

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨3, 1, 3, ?_⟩
  change (B1 3 1).gcd id ≠ (B1 3 3).gcd id
  decide

def family : Registration arena
    (type_of% (@_root_.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude.result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude.result,
    rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude.result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude.result.audit
  realizationName := `Reg.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude.Infinitude.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n P => (B1 n P).gcd id) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg", "arg", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Infinitude

end

end Reg.D5.S3.Arith.FactorialRatio.ChungEvenCentralBinomialGcdInfinitude
