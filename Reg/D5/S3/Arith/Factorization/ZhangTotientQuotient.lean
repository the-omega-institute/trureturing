import D5.S3.Arith.Factorization.ZhangTotientQuotient
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Arith.Factorization.ZhangTotientQuotient

open _root_.D5.S3.Arith.Factorization.ZhangTotientQuotient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ m => Nat.totient (m ^ 2)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev exactArena : Arena where
  signature := signature
  Law R := ∀ (q : ℚ) (_hq : 0 < q), ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    q = (R.readout () () m : ℚ) ^ 3 / (Nat.totient (n ^ 2) : ℚ) ^ 5

abbrev nestedArena : Arena where
  signature := signature
  Law R := ∀ (q : ℚ) (_hq : 0 < q), ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    n.primeFactors ⊆ m.primeFactors ∧
    q = (R.readout () () m : ℚ) ^ 3 / (Nat.totient (n ^ 2) : ℚ) ^ 5

private theorem rejectsExact : ¬ exactArena.Law rejected := by
  intro h
  obtain ⟨m, n, _, _, hq⟩ := h 1 (by decide)
  simp [rejected, realize] at hq

private theorem rejectsNested : ¬ nestedArena.Law rejected := by
  intro h
  apply rejectsExact
  intro q hq
  obtain ⟨m, n, hm, hn, _, heq⟩ := h q hq
  exact ⟨m, n, hm, hn, heq⟩

private theorem depends : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 1, 2, ?_⟩
  change Nat.totient (1 ^ 2) ≠ Nat.totient (2 ^ 2)
  decide

def exactFamily : Registration exactArena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejectsExact⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    exactArena.Law actual rejected rejectsExact
  dependence := depends

def nestedFamily : Registration nestedArena (type_of% (@representWithNestedSupport)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨representWithNestedSupport, rejected, rejectsNested⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    nestedArena.Law actual rejected rejectsNested
  dependence := depends

def registerResult : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Arith.Factorization.ZhangTotientQuotient.result)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Factorization.ZhangTotientQuotient.result.audit
  realizationName := `Reg.D5.S3.Arith.Factorization.ZhangTotientQuotient.exactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source exactArena ⟨exactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => Nat.totient (m ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Factorization.ZhangTotientQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def registerNestedSupport : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@_root_.D5.S3.Arith.Factorization.ZhangTotientQuotient.representWithNestedSupport)
    (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Factorization.ZhangTotientQuotient.representWithNestedSupport.audit
  realizationName := `Reg.D5.S3.Arith.Factorization.ZhangTotientQuotient.nestedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨nestedArena⟩
  objectArena := .source ⟨nestedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source nestedArena ⟨nestedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => Nat.totient (m ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Factorization.ZhangTotientQuotient
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Arith.Factorization.ZhangTotientQuotient
