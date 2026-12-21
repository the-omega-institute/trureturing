import D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registration for the two extra input cells of a line word. -/

namespace Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage

open _root_.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ n => n + 2) (fun e => nomatch e)

private def noPadding : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {Alphabet : Type} (rule : Alphabet → Alphabet → Alphabet → Alphabet)
      [Finite Alphabet] (n : Nat),
    let pad := fun (lengthIndex : Nat) => r.readout () () lengthIndex
    Nat.card (Set.range (ringStep rule (n := n))) ≤
        Nat.card (Set.range (lineWord rule (n := n + 1))) ∧
      Nat.card (Set.range (lineWord rule (n := n + 1))) ≤
        Nat.card (Set.range (ringStep rule (n := pad n)))

private theorem noPadding_fails : ¬ arena.Law noPadding := by
  intro law
  let centerRule : Bool → Bool → Bool → Bool := fun _ center _ => center
  have bound := (law centerRule 1).2
  have ringCard : Nat.card (Set.range (ringStep centerRule (n := 0))) = 2 := by
    rw [Nat.card_range_of_injective (show Function.Injective
      (ringStep centerRule (n := 0)) from fun _ _ eq => eq)]
    simp [Nat.card_fun]
  let source (word : Fin 2 → Bool) (i : Int) : Bool :=
    if hi : 0 ≤ i ∧ i < 2 then word ⟨i.toNat, by omega⟩ else false
  have word_eq (word : Fin 2 → Bool) : lineWord centerRule (source word) = word := by
    funext i
    have hi : (i.val : Int) < 2 := by exact_mod_cast i.isLt
    simp [source, lineWord, centerRule, hi]
  let words := Set.range (lineWord centerRule (n := 2))
  let inject (word : Fin 2 → Bool) : words := ⟨word, source word, word_eq word⟩
  have cardTwo : Nat.card (Fin 2 → Bool) = 4 := by simp [Nat.card_fun]
  have enough := Nat.card_le_card_of_injective inject
    (by intro a b eq; exact congrArg Subtype.val eq)
  rw [cardTwo] at enough
  change Nat.card words ≤ Nat.card (Set.range (ringStep centerRule (n := 0))) at bound
  omega

def family : Registration arena (type_of% @ring_line_image_card_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_line_image_card_bounds, noPadding, noPadding_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual noPadding noPadding_fails
  dependence := by
    intro role
    cases role
    exact ⟨(), 0, 1, by decide⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ring_line_image_card_bounds) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage.ring_line_image_card_bounds
    "__information_unit"
  realizationName := `Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n + 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "body"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.StatisticalMechanics.CellularAutomata.PeriodicImageLanguage
