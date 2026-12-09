import D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-!
# Escape registrations for the Capitelli–Somma all-odd subtraction game

The registered readouts are the win probability, the signed recurrence value,
and the endpoint value in the window identity.
-/

namespace Reg.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence (b legalMoves winProb)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

private theorem winProb_of_no_moves {S : Finset ℕ} {n : ℕ} (h : legalMoves S n = ∅) :
    winProb S n = 0 := by
  simpa only [h, Finset.not_nonempty_empty, ite_false] using
    _root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq S n

private theorem winProb_singleton_zero : winProb {3} 0 = 0 :=
  winProb_of_no_moves (by decide)

private theorem winProb_singleton_three : winProb {3} 3 = 1 := by
  have hlegal : legalMoves ({3} : Finset ℕ) 3 = {3} := by decide
  rw [_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq, hlegal]
  simp [winProb_singleton_zero]

namespace winProb_eq

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Finset ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ S n => winProb S n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (S : Finset ℕ) (n : ℕ),
    R.readout () S n = if (legalMoves S n).Nonempty then
      1 - (∑ s ∈ legalMoves S n, winProb S (n - s)) / (legalMoves S n).card else 0

abbrev sourceStatement :=
  type_of% (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h {3} 0
  have hlegal : legalMoves ({3} : Finset ℕ) 0 = ∅ := by decide
  norm_num [rejected, realize, hlegal] at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨{3}, 0, 3, ?_⟩
  change winProb {3} 0 ≠ winProb {3} 3
  rw [winProb_singleton_zero, winProb_singleton_three]
  exact zero_ne_one

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp
    @_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq)
      (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ S n => winProb S n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end winProb_eq

namespace b_recurrence

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Finset ℕ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ S n => b S n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {S : Finset ℕ} (_ho : ∀ s ∈ S, Odd s) {n : ℕ}
      (_hn : (legalMoves S n).Nonempty),
    (legalMoves S n).card * R.readout () S n = ∑ s ∈ legalMoves S n, b S (n - s)

abbrev sourceStatement :=
  type_of% (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b_recurrence)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hodd : ∀ s ∈ ({3} : Finset ℕ), Odd s := by
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    exact ⟨1, by decide⟩
  have hlegal : legalMoves ({3} : Finset ℕ) 3 = {3} := by decide
  have hnonempty : (legalMoves ({3} : Finset ℕ) 3).Nonempty := by
    rw [hlegal]
    exact ⟨3, Finset.mem_singleton_self 3⟩
  have hthree := h (S := {3}) hodd (n := 3) hnonempty
  norm_num [rejected, realize, hlegal, show (3 : ℕ) - 3 = 0 by decide, b,
    winProb_singleton_zero] at hthree

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨{3}, 3, 4, ?_⟩
  change b {3} 3 ≠ b {3} 4
  have hterminal : winProb {3} 1 = 0 := winProb_of_no_moves (by decide)
  have hlegal : legalMoves ({3} : Finset ℕ) 4 = {3} := by decide
  have hfour : winProb {3} 4 = 1 := by
    rw [_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.winProb_eq, hlegal]
    simp [show (4 : ℕ) - 3 = 1 by decide, hterminal]
  norm_num [b, winProb_singleton_three, hfour]

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp
    @_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b_recurrence,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b_recurrence)
      (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b_recurrence.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.b_recurrence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ S n => b S n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end b_recurrence

namespace window_step

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (ℕ → ℝ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ f N => f N) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (f : ℕ → ℝ) {N s : ℕ} (_hs : s ≤ N),
    (∑ r ∈ Finset.range s, f (N + 1 - s + r)) -
      (∑ r ∈ Finset.range s, f (N - s + r)) = R.readout () f N - f (N - s)

abbrev sourceStatement :=
  type_of% (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hone := h (fun k : ℕ => (k : ℝ)) (N := 1) (s := 1) le_rfl
  norm_num [rejected, realize, Finset.range_one] at hone

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨fun k : ℕ => (k : ℝ), 0, 1, ?_⟩
  change (↑(0 : ℕ) : ℝ) ≠ ↑(1 : ℕ)
  norm_num

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp
    @_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step)
      (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence.window_step.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f N => f N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end window_step

end
end Reg.D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
