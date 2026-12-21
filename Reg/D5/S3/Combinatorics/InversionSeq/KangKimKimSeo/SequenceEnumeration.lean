import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open _root_.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.Inversion
open scoped BigOperators

noncomputable section

namespace Ranked

private abbrev countExpression (n m t : ℕ) : ℤ :=
  (((m + 1).choose (2*m-n) : ℤ) *
    ∑ j : Fin ((n-m-t)/2+1), ((n-m+1).choose j : ℤ) * rankedBracket n m t j) / ((m : ℤ)+1)

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ p t => countExpression p.1 p.2 t) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n m t : ℕ, m ≤ n → n ≤ 2*m → t ≤ n-m →
    ∀ [Fintype (Sequences n m (some t))],
      (Fintype.card (Sequences n m (some t)) : ℤ) = r.readout () ⟨n, m⟩ t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hr
  let := Fintype.ofEquiv Unit (emptySequenceEquiv (some 0) (Or.inr rfl))
  have h := hr 0 0 0 (by decide) (by decide) (by decide)
  change (Fintype.card (Sequences 0 0 (some 0)) : ℤ) = 0 at h
  rw [rankedSequenceCount 0 0 0 (by decide) (by decide) (by decide)] at h
  change countExpression 0 0 0 = 0 at h
  have hzero : countExpression 0 0 0 = 1 := by decide
  rw [hzero] at h
  omega

def family : Registration arena (type_of% @rankedSequenceCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rankedSequenceCount, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨⟨4, 3⟩, 0, 1, ?_⟩
    change countExpression 4 3 0 ≠ countExpression 4 3 1
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rankedSequenceCount) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.rankedSequenceCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration.Ranked.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t => countExpression p.1 p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Ranked

namespace Unranked

private abbrev countExpression (n m : ℕ) : ℤ :=
  (((m + 1).choose (2*m-n) : ℤ) *
    ∑ j : Fin ((n-m)/2+1), ((n-m+1).choose j : ℤ) * unrankedBracket n m j) / ((m : ℤ)+1)

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature (fun _ n m => countExpression n m) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n m : ℕ, m ≤ n → n ≤ 2*m →
    ∀ [Fintype (Sequences n m none)],
      (Fintype.card (Sequences n m none) : ℤ) = r.readout () n m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro hr
  let := Fintype.ofEquiv Unit (emptySequenceEquiv none (Or.inl rfl))
  have h := hr 0 0 (by decide) (by decide)
  change (Fintype.card (Sequences 0 0 none) : ℤ) = 0 at h
  rw [unrankedSequenceCount 0 0 (by decide) (by decide)] at h
  change countExpression 0 0 = 0 at h
  have hzero : countExpression 0 0 = 1 := by decide
  rw [hzero] at h
  omega

def family : Registration arena (type_of% @unrankedSequenceCount) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unrankedSequenceCount, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨3, 2, 3, ?_⟩
    change countExpression 3 2 ≠ countExpression 3 3
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unrankedSequenceCount) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.unrankedSequenceCount.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration.Unranked.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n m => countExpression n m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Unranked

end
end Reg.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequenceEnumeration
