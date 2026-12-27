import D5.S0.Computability.WordNetwork.BiTagPhaseIndexPrint
import Reg.Support.BiTagPhase.PhaseCounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.TerminalOnlyObstruction (afterMoves)
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace IndexPrintReadouts
open PhaseCounting

abbrev moveAtFuel : Signature :=
  signature Nat (fun _ => Configuration) (fun _ => Option Configuration)

private def moveActual : Realization moveAtFuel :=
  realize moveAtFuel (fun _ fuel c => afterMoves fuel c) (fun e => nomatch e)

private def moveAbsent : Realization moveAtFuel :=
  realize moveAtFuel (fun _ _ _ => none) (fun e => nomatch e)

private theorem moveDepends : ObservationalDependence moveAtFuel moveActual := by
  intro role
  cases role
  let c : Configuration := ⟨5, ⟨[], []⟩⟩
  refine ⟨1, c, ⟨0, ⟨[], []⟩⟩, ?_⟩
  change (none : Option Configuration) ≠
    some ⟨0, ⟨[], [.blank, sep]⟩⟩
  intro impossible
  cases impossible

abbrev runAtFuel : Signature :=
  signature Nat (fun _ => Configuration) (fun _ => Option (Bool × Complexity.Tape))

private def runActual : Realization runAtFuel :=
  realize runAtFuel (fun _ fuel c => Complexity.run biTagReference fuel c) (fun e => nomatch e)

private def runAbsent : Realization runAtFuel :=
  realize runAtFuel (fun _ _ _ => none) (fun e => nomatch e)

private theorem runDepends : ObservationalDependence runAtFuel runActual := by
  intro role
  cases role
  refine ⟨1, ⟨0, ⟨[], []⟩⟩, ⟨5, ⟨[], []⟩⟩, ?_⟩
  change (none : Option (Bool × Complexity.Tape)) ≠ some (true, ⟨[], []⟩)
  intro impossible
  cases impossible

namespace PrintZeroPairs

abbrev arena : Arena where
  signature := moveAtFuel
  Law R := ∀ (n : Nat) (data left : List Complexity.Symbol)
    (marker : Complexity.Symbol) (hm : marker = b ∨ marker = sep) (valid : soundEdge data),
    ∃ fuel, R.readout () fuel ⟨2, ⟨List.replicate (3 * n) g ++ left, marker :: data⟩⟩ =
      some ⟨2, ⟨left, List.replicate (3 * n) b ++
        marker :: (data ++ List.replicate (2 * n) b)⟩⟩

private theorem replacement_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, impossible⟩ := law 0 [] [] sep (Or.inr rfl) (by simp [soundEdge])
  change (none : Option Configuration) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @print_zero_pairs) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@print_zero_pairs, moveAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent replacement_fails
  dependence := moveDepends

end PrintZeroPairs

namespace PrintSeparatedRun

abbrev arena : Arena where
  signature := moveAtFuel
  Law R := ∀ (n : Nat) (data left : List Complexity.Symbol) (valid : soundEdge data),
    ∃ fuel, R.readout () fuel ⟨2, ⟨List.replicate (3 * n + 2) g ++ sep :: sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: sep :: b :: b :: (List.replicate (3 * n) b ++
        sep :: (data ++ List.replicate (2 * n) b ++ [sep, b]))⟩⟩

private theorem replacement_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, impossible⟩ := law 0 [] [] (by simp [soundEdge])
  change (none : Option Configuration) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @print_separated_run) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@print_separated_run, moveAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent replacement_fails
  dependence := moveDepends

end PrintSeparatedRun

namespace BeginSelectedPrint

abbrev arena : Arena where
  signature := moveAtFuel
  Law R := ∀ (marks left data : List Complexity.Symbol)
    (markable : ∀ x ∈ marks, x = g ∨ x = .blank) (valid : soundEdge data),
    ∃ fuel, R.readout () fuel ⟨0, ⟨marks ++ sep :: left, sep :: data⟩⟩ =
      some ⟨2, ⟨left, sep :: ((.blank :: marks).reverse.map printLeftLetter ++
        (data ++ [b, b]))⟩⟩

private theorem replacement_fails : ¬ arena.Law moveAbsent := by
  intro law
  obtain ⟨_, impossible⟩ := law [] [] [] (by simp) (by simp [soundEdge])
  change (none : Option Configuration) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @begin_selected_print) where
  actual := moveActual
  bridge := Iff.rfl
  variation := ⟨@begin_selected_print, moveAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law moveActual moveAbsent replacement_fails
  dependence := moveDepends

end BeginSelectedPrint

namespace HaltFromDividers

abbrev arena : Arena where
  signature := runAtFuel
  Law R := ∀ (used : List Complexity.Symbol)
    (blocks : List (List Complexity.Symbol)) (symbols left : List Complexity.Symbol)
    (head : ∀ a ∈ used, a = g ∨ a = .blank) (rest : ∀ block ∈ blocks, isGreen block)
    (data : soundEdge symbols),
    ∃ fuel, R.readout () fuel
      ⟨0, ⟨used ++ sep :: dividers (b :: g :: .blank :: left) blocks,
        List.replicate (blocks.length + 1) b ++ sep :: symbols⟩⟩ =
      some (true, ⟨left, .blank :: b :: b :: ((.blank :: covered used blocks).reverse.map
        printLeftLetter ++ (symbols ++ [b, b]))⟩)

private theorem replacement_fails : ¬ arena.Law runAbsent := by
  intro law
  obtain ⟨_, impossible⟩ := law [] [] [] [] (by simp) (by simp) (by simp [soundEdge])
  change (none : Option (Bool × Complexity.Tape)) = some _ at impossible
  cases impossible

def family : Registration arena (type_of% @halt_from_dividers) where
  actual := runActual
  bridge := Iff.rfl
  variation := ⟨@halt_from_dividers, runAbsent, replacement_fails⟩
  sensitivity := sensitivity arena.Law runActual runAbsent replacement_fails
  dependence := runDepends

end HaltFromDividers

namespace GreenCount

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ (word : List Complexity.Symbol) (all : isGreen word),
    R.readout () () word = 0

private theorem replacement_fails : ¬ arena.Law countWrong := by
  intro law
  exact (by decide : (1 : Nat) ≠ 0) (law [] (by simp [isGreen]))

def family : Registration arena (type_of% @green_count) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@green_count, countWrong, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countWrong replacement_fails
  dependence := countDepends

end GreenCount

namespace DividersCountAdd

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ (xs ys : List Complexity.Symbol),
    R.readout () () (xs ++ ys) = countDividers xs + countDividers ys

private theorem replacement_fails : ¬ arena.Law countWrong := by
  intro law
  exact (by decide : (1 : Nat) ≠ 0) (law [] [])

def family : Registration arena (type_of% @dividers_count_add) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@dividers_count_add, countWrong, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countWrong replacement_fails
  dependence := countDepends

end DividersCountAdd

namespace DividersCount

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ (blocks : List (List Complexity.Symbol)) (left : List Complexity.Symbol)
    (all : ∀ block ∈ blocks, isGreen block),
    R.readout () () (dividers left blocks) = blocks.length + countDividers left

private theorem replacement_fails : ¬ arena.Law countWrong := by
  intro law
  exact (by decide : (1 : Nat) ≠ 0) (law [] [] (by simp))

def family : Registration arena (type_of% @dividers_count) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@dividers_count, countWrong, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countWrong replacement_fails
  dependence := countDepends

end DividersCount

end IndexPrintReadouts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
