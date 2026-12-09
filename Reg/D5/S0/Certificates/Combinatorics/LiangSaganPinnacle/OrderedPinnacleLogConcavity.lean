import LeanInformationAuditInterface.Contract.Registration
import D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
import Reg.Support.SingleDependentReadout

/-! The ordered pinnacle count at the successor or center size is the observed
readout. Each law retains the source word, all hypotheses, and the remaining
counts in the original statement. -/

namespace Reg.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity

open LeanInformationAudit
open _root_.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
open _root_.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.Result (pinnacleWord)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

noncomputable section

abbrev signature : Signature where
  Params := List ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ σ n => pin n σ) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev doublingArena : Arena where
  signature := signature
  Law R := ∀ (σ : List ℕ) (n : ℕ), 0 < n → n + 1 ∉ σ →
    R.readout () σ (n + 1) = 2 * pin n σ

abbrev positiveArena : Arena where
  signature := signature
  Law R := ∀ (σ : List ℕ) (n : ℕ), 2 ≤ n →
    R.readout () σ n ^ 2 ≥ pin (n - 1) σ * pin (n + 1) σ

abbrev nonemptyArena : Arena where
  signature := signature
  Law R := ∀ (σ : List ℕ), σ ≠ [] → ∀ (n : ℕ), 1 ≤ n →
    R.readout () σ n ^ 2 ≥ pin (n - 1) σ * pin (n + 1) σ

private theorem pin_zero_three : pin 0 [3] = 0 := by
  rw [pin, Nat.card_eq_zero]
  left
  refine ⟨?_⟩
  rintro ⟨π, hπ⟩
  simp [pinnacleWord] at hπ

private theorem pin_three_pos : 0 < pin 3 [3] := by
  classical
  let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let peak (j : Fin 3) : Prop :=
    ∃ l r : Fin 3, l.val + 1 = j.val ∧ j.val + 1 = r.val ∧ π l < π j ∧ π r < π j
  have first_not_peak : ¬ peak 0 := by
    rintro ⟨l, r, hl, _, _, _⟩
    change l.val + 1 = 0 at hl
    omega
  have last_not_peak : ¬ peak 2 := by
    rintro ⟨l, r, _, hr, _, _⟩
    change 2 + 1 = r.val at hr
    have := r.isLt
    omega
  have middle_peak : peak 1 := by
    refine ⟨0, 2, rfl, rfl, ?_, ?_⟩
    · change Equiv.swap (1 : Fin 3) 2 0 < Equiv.swap 1 2 1
      decide
    · change Equiv.swap (1 : Fin 3) 2 2 < Equiv.swap 1 2 1
      decide
  have word : pinnacleWord π = [2] := by
    unfold pinnacleWord
    change ((List.finRange 3).filter fun j =>
      @decide (peak j) (Classical.propDecidable _)).map π = [2]
    rw [show List.finRange 3 = [0, 1, 2] from rfl]
    simp only [List.filter_cons, decide_eq_true_eq, first_not_peak, last_not_peak,
      middle_peak, ite_true, ite_false, List.filter_nil, List.map_cons, List.map_nil]
    rfl
  let : Nonempty {τ : Equiv.Perm (Fin 3) //
      (pinnacleWord τ).map (fun v => v.val + 1) = [3]} := ⟨⟨π, by simp [word]⟩⟩
  exact Nat.card_pos

private theorem pin_five_pos : 0 < pin 5 [3] := by
  rw [pin_succ_eq_two_mul [3] 4 (by decide) (by decide),
    pin_succ_eq_two_mul [3] 3 (by decide) (by decide)]
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) pin_three_pos)

private theorem doubling_erased_fails : ¬ doublingArena.Law erased := by
  intro h
  have he := h [3] 3 (by decide) (by decide)
  change 0 = 2 * pin 3 [3] at he
  exact (Nat.ne_of_gt (Nat.mul_pos (by decide) pin_three_pos)) he.symm

private theorem positive_erased_fails : ¬ positiveArena.Law erased := by
  intro h
  have he := h [3] 4 (by decide)
  change pin 3 [3] * pin 5 [3] ≤ 0 ^ 2 at he
  exact (Nat.not_le_of_gt (Nat.mul_pos pin_three_pos pin_five_pos)) he

private theorem nonempty_erased_fails : ¬ nonemptyArena.Law erased := by
  intro h
  have he := h [3] (by decide) 4 (by decide)
  change pin 3 [3] * pin 5 [3] ≤ 0 ^ 2 at he
  exact (Nat.not_le_of_gt (Nat.mul_pos pin_three_pos pin_five_pos)) he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨[3], 0, 3, ?_⟩
  change pin 0 [3] ≠ pin 3 [3]
  rw [pin_zero_three]
  exact (Nat.ne_of_gt pin_three_pos).symm

def doublingFamily : Registration doublingArena (type_of% (@pin_succ_eq_two_mul)) where
  actual := realize signature (fun _ σ n => pin n σ) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨pin_succ_eq_two_mul, erased, doubling_erased_fails⟩
  sensitivity := sensitivity _ _ _ doubling_erased_fails
  dependence := dependence

def pin_succ_eq_two_mulRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@pin_succ_eq_two_mul) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    (Lean.Name.str `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
      "pin_succ_eq_two_mul")
    "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    "doublingFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨doublingArena⟩
  objectArena := .source ⟨doublingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source doublingArena ⟨doublingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ σ n => pin n σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def positiveFamily : Registration positiveArena (type_of% (@positive_logConcave)) where
  actual := realize signature (fun _ σ n => pin n σ) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨positive_logConcave, erased, positive_erased_fails⟩
  sensitivity := sensitivity _ _ _ positive_erased_fails
  dependence := dependence

def positive_logConcaveRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@positive_logConcave) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    (Lean.Name.str `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
      "positive_logConcave")
    "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    "positiveFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨positiveArena⟩
  objectArena := .source ⟨positiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source positiveArena ⟨positiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ σ n => pin n σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def nonemptyFamily : Registration nonemptyArena (type_of% (@nonempty_logConcave)) where
  actual := realize signature (fun _ σ n => pin n σ) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨nonempty_logConcave, erased, nonempty_erased_fails⟩
  sensitivity := sensitivity _ _ _ nonempty_erased_fails
  dependence := dependence

def nonempty_logConcaveRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@nonempty_logConcave) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    (Lean.Name.str `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
      "nonempty_logConcave")
    "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    "nonemptyFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨nonemptyArena⟩
  objectArena := .source ⟨nonemptyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nonemptyArena ⟨nonemptyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ σ n => pin n σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Certificates.Combinatorics.LiangSaganPinnacle.OrderedPinnacleLogConcavity
