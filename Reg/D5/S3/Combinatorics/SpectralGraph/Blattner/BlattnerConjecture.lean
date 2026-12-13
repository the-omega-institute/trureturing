import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

namespace Reg.D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ SignWord (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ K w => degree K w) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (K : ℕ), 4 ≤ K →
    let d := R.readout () K
    Nat.card {w : SignWord K // d w = 2} = 3 * 2 ^ (K - 1) ∧
    (∀ w : SignWord K, d w ≠ 3) ∧
    (∀ w : SignWord K, zeroMultiplicity K w ≠ (2 ^ K - 1) - 6)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₄ := (h 4 le_rfl).1
  let : IsEmpty {w : SignWord 4 // (0 : ℕ) = 2} :=
    ⟨fun w => Nat.zero_ne_add_one 1 w.property⟩
  change Nat.card {w : SignWord 4 // (0 : ℕ) = 2} = 24 at h₄
  simp at h₄

private theorem degree_varies :
    ∃ w v : SignWord 4, degree 4 w ≠ degree 4 v := by
  have h₄ : Nat.card {w : SignWord 4 // degree 4 w = 2} = 24 :=
    (result 4 le_rfl).1
  have hpos : 0 < Nat.card {w : SignWord 4 // degree 4 w = 2} := by omega
  obtain ⟨w⟩ := Nat.card_pos_iff.mp hpos |>.1
  by_contra! h
  have hfull (v : SignWord 4) : degree 4 v = 2 := (h w.1 v).symm.trans w.2
  have hcard := Nat.card_congr (Equiv.subtypeUnivEquiv hfull)
  have hwords : Nat.card (SignWord 4) = 16384 := by
    change Nat.card (Fin 14 → Bool) = 16384
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]
    decide
  rw [hwords] at hcard
  omega

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    obtain ⟨w, v, h⟩ := degree_varies
    exact ⟨(4 : ℕ), w, v, h⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture.result.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ K w => degree K w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture
