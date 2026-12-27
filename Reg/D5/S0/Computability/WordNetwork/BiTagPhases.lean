import D5.S0.Computability.WordNetwork.BiTagPhases
import Reg.D5.S0.Computability.WordNetwork.BiTagPhasePrimitives

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

open PhaseReadouts

namespace NonterminalTagStep

private abbrev arena : Arena where
  signature := moveSignature
  Law R := ∀ {q h : Nat} (p : Input q h) (c : Configuration)
    (e : Fin (h - 1)) (a : Fin q) (tail : List (Fin q))
    (atHead : p.beforeTag = []) (tagIndex : p.tag.val = e.val) (letters : p.afterTag = a :: tail)
    (sync : Synchronized p c),
    let next := match p.productions e a with
      | .one first tag =>
        { p with
          beforeTag := tail ++ [first]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
      | .two first second tag =>
        { p with
          beforeTag := tail ++ [first, second]
          tag := tag
          afterTag := []
          hasLetter := Or.inl (by simp) }
    ∃ fuel after, 0 < fuel ∧ R.readout () c fuel = some after ∧ Synchronized next after ∧
      ∀ n, n ≤ fuel → Complexity.run biTagReference n c = none

private theorem absent_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, after, _, impossible, _, _⟩ :=
    law workingInput (load workingInput) 0 0 [] rfl rfl rfl (load_synchronized workingInput)
  change (none : Option Configuration) = some after at impossible
  cases impossible

def family : Registration arena (type_of% @nonterminal_tag_step) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@nonterminal_tag_step, moveAbsent, absent_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent absent_fails
  dependence := moveDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@nonterminal_tag_step) (Realization moveSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagPhases.nonterminal_tag_step.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagPhases.NonterminalTagStep.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize moveSignature
    (fun _ c fuel => afterMoves fuel c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagPhases
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonterminalTagStep

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
