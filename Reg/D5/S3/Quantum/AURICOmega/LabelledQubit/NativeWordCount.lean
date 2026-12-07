import D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount

open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

noncomputable section

open _root_.D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate)

private def firstAddressRow : Row := (productPerm [0]).symm 0

namespace PrefixRow

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Unit) (fun _ => Equiv.Perm Row) (fun _ => Row)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p 0) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (if firstAddressRow = 0 then 1 else 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (gates : ℕ → Gate) {n : ℕ} (k : Fin n),
    wordRow prior (fun i : Fin n => gates i.val) k =
      prior (r.readout () ()
        (productPerm (List.ofFn (fun i : Fin (k.val + 1) => gates i.val))).symm)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (Equiv.refl Row) (fun _ => 0) (0 : Fin 1)
  change firstAddressRow = (if firstAddressRow = 0 then 1 else 0) at e
  by_cases hz : firstAddressRow = 0 <;> simp [hz] at e

def family : Registration arena (type_of% @wordRow_restrict) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wordRow_restrict, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), Equiv.refl Row, Equiv.swap 0 1, by simp [actual, realize]⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@wordRow_restrict) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.wordRow_restrict.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount.PrefixRow.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => p 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrefixRow

namespace CountProbability

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : Equiv.Perm Row, ℕ → Row) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p n => nativeWordCount p.1 p.2 n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ),
    (r.readout () ⟨prior, word⟩ n : ℝ) / (64 : ℝ)^n =
      (rowLaw (prior 0)).real {rows | ∀ k : Fin n, rows k = word k}

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (Equiv.refl Row) (fun _ => 0) 0
  have he : {rows : ℕ → Row | ∀ k : Fin 0, rows k = 0} = Set.univ := by
    ext rows
    simp
  rw [he] at e
  norm_num [erased, realize, MeasureTheory.Measure.real] at e

def family : Registration arena (type_of% @nativeWordCount_eq_rowLaw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nativeWordCount_eq_rowLaw, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨Equiv.refl Row, fun _ => 0⟩, 0, 1, ?_⟩
    have h₀ : nativeWordCount (Equiv.refl Row) (fun _ => 0) 0 = 1 :=
      (nativeWordCount_eq_product (Equiv.refl Row) (fun _ => 0) 0).trans (by simp)
    have h₁ : nativeWordCount (Equiv.refl Row) (fun _ => 0) 1 = 32 :=
      (nativeWordCount_eq_product (Equiv.refl Row) (fun _ => 0) 1).trans
        (by simp [rowBefore])
    simpa only [actual, realize, h₀, h₁] using (by decide : 1 ≠ (32 : ℕ))

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@nativeWordCount_eq_rowLaw) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.nativeWordCount_eq_rowLaw.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount.CountProbability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => nativeWordCount p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CountProbability

namespace CountProduct

private abbrev signature : Signature :=
  SingleDependentReadout.signature (Σ _ : Equiv.Perm Row, ℕ → Row) (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p n => nativeWordCount p.1 p.2 n) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (prior : Equiv.Perm Row) (word : ℕ → Row) (n : ℕ),
    r.readout () ⟨prior, word⟩ n =
      ∏ k ∈ Finset.range n, if rowBefore (prior 0) word k = word k then 32 else 16

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have e := h (Equiv.refl Row) (fun _ => 0) 0
  simp [erased, realize] at e

def family : Registration arena (type_of% @nativeWordCount_eq_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nativeWordCount_eq_product, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨⟨Equiv.refl Row, fun _ => 0⟩, 0, 1, ?_⟩
    have h₀ : nativeWordCount (Equiv.refl Row) (fun _ => 0) 0 = 1 :=
      (nativeWordCount_eq_product (Equiv.refl Row) (fun _ => 0) 0).trans (by simp)
    have h₁ : nativeWordCount (Equiv.refl Row) (fun _ => 0) 1 = 32 :=
      (nativeWordCount_eq_product (Equiv.refl Row) (fun _ => 0) 1).trans
        (by simp [rowBefore])
    simpa only [actual, realize, h₀, h₁] using (by decide : 1 ≠ (32 : ℕ))

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@nativeWordCount_eq_product) (Realization signature) Unit True where
  unitName := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeFrameLaw.nativeWordCount_eq_product.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount.CountProduct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => nativeWordCount p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CountProduct

end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.NativeWordCount
