import D5.S0.Computability.WordNetwork.BiTagPhaseRotation
import Reg.Support.BiTagPhase.PhaseCounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagPhases

open _root_.D5.S0.Computability.WordNetwork
open BiTagInput
open _root_.D5.S0.Computability.WordNetwork.BiTagPhases
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace RotationLayouts
open PhaseCounting

abbrev reverseSignature : Signature :=
  signature Unit (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def reverseActual : Realization reverseSignature :=
  realize reverseSignature (fun _ _ xs => xs.reverse) (fun e => nomatch e)

private def reverseEmpty : Realization reverseSignature :=
  realize reverseSignature (fun _ _ _ => []) (fun e => nomatch e)

private def reverseGreen : Realization reverseSignature :=
  realize reverseSignature (fun _ _ _ => [g]) (fun e => nomatch e)

private theorem reverseDepends : ObservationalDependence reverseSignature reverseActual := by
  intro role
  cases role
  refine ⟨(), [], [sep], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

abbrev dividersSignature : Signature :=
  signature (List (List Complexity.Symbol)) (fun _ => List Complexity.Symbol) (fun _ => List Complexity.Symbol)

private def dividersActual : Realization dividersSignature :=
  realize dividersSignature (fun _ rows suffix => dividers suffix rows) (fun e => nomatch e)

private def dividersEmpty : Realization dividersSignature :=
  realize dividersSignature (fun _ _ _ => []) (fun e => nomatch e)

private theorem dividersDepends : ObservationalDependence dividersSignature dividersActual := by
  intro role
  cases role
  refine ⟨[], [], [sep], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

abbrev intercalateSignature : Signature :=
  signature (List Complexity.Symbol) (fun _ => List (List Complexity.Symbol)) (fun _ => List Complexity.Symbol)

private def intercalateActual : Realization intercalateSignature :=
  realize intercalateSignature (fun _ gap rows => gap.intercalate rows) (fun e => nomatch e)

private def intercalateGreen : Realization intercalateSignature :=
  realize intercalateSignature (fun _ _ _ => [g]) (fun e => nomatch e)

private theorem intercalateDepends : ObservationalDependence intercalateSignature intercalateActual := by
  intro role
  cases role
  refine ⟨[], [], [[sep]], ?_⟩
  change ([] : List Complexity.Symbol) ≠ [sep]
  decide

private theorem green_not_even : ¬ EvenDividerText [g] := by
  rintro ⟨runs, same⟩
  cases runs with
  | nil =>
    change ([g] : List Complexity.Symbol) = [] at same
    cases same
  | cons n tail =>
    have delim : sep ∈ dividers [] (greenRows (n :: tail)) := by
      change sep ∈ List.replicate (n * 2) g ++ sep :: dividers [] (greenRows tail)
      simp
    rw [← same] at delim
    exact (by decide : sep ∉ ([g] : List Complexity.Symbol)) delim

namespace EvenDividerAppend

abbrev wordAppendSignature : Signature :=
  signature (List Complexity.Symbol) (fun _ => List Complexity.Symbol)
    (fun _ => List Complexity.Symbol)

private def actual : Realization wordAppendSignature :=
  realize wordAppendSignature (fun _ first second => first ++ second) (fun e => nomatch e)

private def rejected : Realization wordAppendSignature :=
  realize wordAppendSignature (fun _ _ _ => [g]) (fun e => nomatch e)

abbrev arena : Arena where
  signature := wordAppendSignature
  Law R := ∀ {first second : List Complexity.Symbol}
    (hfirst : EvenDividerText first) (hsecond : EvenDividerText second),
    EvenDividerText (R.readout () first second)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have empty : EvenDividerText [] := ⟨[], rfl⟩
  exact green_not_even (law empty empty)

def family : Registration arena (type_of% @EvenDividerText.append) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@EvenDividerText.append, rejected, rejected_fails⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨[], [], [sep], ?_⟩
    change ([] : List Complexity.Symbol) ≠ [sep]
    decide

end EvenDividerAppend

namespace IntercalateReverse

abbrev arena : Arena where
  signature := reverseSignature
  Law R := ∀ (gap : List Complexity.Symbol) (rows : List (List Complexity.Symbol)),
    R.readout () () (gap.intercalate rows) = gap.reverse.intercalate (rows.reverse.map List.reverse)

private theorem replacement_fails : ¬ arena.Law reverseEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep]) (law [] [[sep]])

def family : Registration arena (type_of% @intercalate_rev) where
  actual := reverseActual
  bridge := Iff.rfl
  variation := ⟨@intercalate_rev, reverseEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law reverseActual reverseEmpty replacement_fails
  dependence := reverseDepends

end IntercalateReverse

namespace DividersJoin

abbrev arena : Arena where
  signature := dividersSignature
  Law R := ∀ (xs ys : List (List Complexity.Symbol)) (left : List Complexity.Symbol),
    R.readout () xs (dividers left ys) = dividers left (xs ++ ys)

private theorem replacement_fails : ¬ arena.Law dividersEmpty := by
  intro law
  exact (by decide : ([] : List Complexity.Symbol) ≠ [sep]) (law [] [] [sep])

def family : Registration arena (type_of% @dividers_join) where
  actual := dividersActual
  bridge := Iff.rfl
  variation := ⟨@dividers_join, dividersEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law dividersActual dividersEmpty replacement_fails
  dependence := dividersDepends

end DividersJoin

namespace DividersAppendSuffix

abbrev arena : Arena where
  signature := dividersSignature
  Law R := ∀ (rows : List (List Complexity.Symbol)) (suffix : List Complexity.Symbol),
    dividers [] rows ++ suffix = R.readout () rows suffix

private theorem replacement_fails : ¬ arena.Law dividersEmpty := by
  intro law
  exact (by decide : ([sep] : List Complexity.Symbol) ≠ []) (law [] [sep])

def family : Registration arena (type_of% @dividers_append_suffix) where
  actual := dividersActual
  bridge := Iff.rfl
  variation := ⟨@dividers_append_suffix, dividersEmpty, replacement_fails⟩
  sensitivity := sensitivity arena.Law dividersActual dividersEmpty replacement_fails
  dependence := dividersDepends

end DividersAppendSuffix

namespace EvenDividerIntercalate

abbrev arena : Arena where
  signature := intercalateSignature
  Law R := ∀ (gap : List Complexity.Symbol) (rows : List (List Complexity.Symbol))
    (gapEven : EvenDividerText gap) (even : ∀ row ∈ rows, EvenDividerText row),
    EvenDividerText (R.readout () gap rows)

private theorem replacement_fails : ¬ arena.Law intercalateGreen := by
  intro law
  exact green_not_even (law [] [] ⟨[], rfl⟩ (by simp))

def family : Registration arena (type_of% @EvenDividerText.intercalate) where
  actual := intercalateActual
  bridge := Iff.rfl
  variation := ⟨@EvenDividerText.intercalate, intercalateGreen, replacement_fails⟩
  sensitivity := sensitivity arena.Law intercalateActual intercalateGreen replacement_fails
  dependence := intercalateDepends

end EvenDividerIntercalate

namespace ReverseActionEven

abbrev arena : Arena where
  signature := reverseSignature
  Law R := ∀ {q h : Nat} (rule : Production q h),
    EvenDividerText (R.readout () () (actionRule rule))

private theorem replacement_fails : ¬ arena.Law reverseGreen := by
  intro law
  exact green_not_even (law (.one 0 0 : Production 1 1))

def family : Registration arena (type_of% @reverse_action_even) where
  actual := reverseActual
  bridge := Iff.rfl
  variation := ⟨@reverse_action_even, reverseGreen, replacement_fails⟩
  sensitivity := sensitivity arena.Law reverseActual reverseGreen replacement_fails
  dependence := reverseDepends

end ReverseActionEven

namespace ReverseLetterEven

abbrev arena : Arena where
  signature := reverseSignature
  Law R := ∀ {q : Nat} (a : Fin q), EvenDividerText (R.readout () () (aRule a))

private theorem replacement_fails : ¬ arena.Law reverseGreen := by
  intro law
  exact green_not_even (law (q := 1) 0)

def family : Registration arena (type_of% @reverse_letter_even) where
  actual := reverseActual
  bridge := Iff.rfl
  variation := ⟨@reverse_letter_even, reverseGreen, replacement_fails⟩
  sensitivity := sensitivity arena.Law reverseActual reverseGreen replacement_fails
  dependence := reverseDepends

end ReverseLetterEven

namespace EvenDividersCount

abbrev arena : Arena where
  signature := dividerCount
  Law R := ∀ (rows : List Nat) (suffix : List Complexity.Symbol),
    R.readout () () (dividers suffix (greenRows rows)) = rows.length + countDividers suffix

private theorem replacement_fails : ¬ arena.Law countWrong := by
  intro law
  exact (by decide : (1 : Nat) ≠ 0) (law [] [])

def family : Registration arena (type_of% @even_dividers_count) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@even_dividers_count, countWrong, replacement_fails⟩
  sensitivity := sensitivity arena.Law countActual countWrong replacement_fails
  dependence := countDepends

end EvenDividersCount

end RotationLayouts

end
end Reg.D5.S0.Computability.WordNetwork.BiTagPhases
