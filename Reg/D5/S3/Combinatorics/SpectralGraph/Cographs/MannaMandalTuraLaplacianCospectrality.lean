import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality
import Reg.Support.SingleDependentReadout

/-! A source-bound observation of the population size of all cographs. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality

open _root_.D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout (signature sensitivity)

set_option autoImplicit false
noncomputable section

abbrev boundSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

abbrev boundArena : Arena where
  signature := boundSignature
  Law R := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
    (Nat.card (SingletonLapFiber (n := n) (fun _ => True)) : ℝ) <
      ε * (R.readout () () n : ℕ) ∧
    (Nat.card (SingletonLapFiber (@classConnected n)) : ℝ) <
      ε * Nat.card (ConnectedCographClass n) ∧
    (Nat.card (SingletonDistanceLaplacianFiber n) : ℝ) <
      ε * Nat.card (ConnectedCographClass n)

private def actual : Realization boundSignature :=
  realize boundSignature (fun _ _ n => Nat.card (CographClass n)) (fun e => nomatch e)

private def rejected : Realization boundSignature :=
  realize boundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ boundArena.Law rejected := by
  intro h
  obtain ⟨N, _, hN⟩ := h 1 zero_lt_one
  have hlt := (hN N le_rfl).1
  change (Nat.card (SingletonLapFiber (n := N) (fun _ => True)) : ℝ) < 1 * ((0 : ℕ) : ℝ) at hlt
  exact (not_lt_of_ge (Nat.cast_nonneg _)) (by simpa using hlt)

private theorem actual_dependence : ObservationalDependence boundSignature actual := by
  intro _
  have : Subsingleton (CographClass 0) := by
    constructor
    intro c d
    induction c using Quotient.inductionOn with
    | h G =>
      induction d using Quotient.inductionOn with
      | h H =>
        have h : G.val = H.val := by ext i; exact Fin.elim0 i
        exact congrArg (Quotient.mk (cographSetoid 0)) (Subtype.ext h)
  have : Nonempty (CographClass 0) :=
    ⟨Quotient.mk _ ⟨⊥, by
      intro i
      exact Fin.elim0 i⟩⟩
  have hzero : Nat.card (CographClass 0) = 1 := Nat.card_unique
  have htwo : 2 ≤ Nat.card (CographClass 2) := by
    rw [(cograph_population_counts (by decide : 2 ≤ 2)).2]
    have hpos := hierarchy_count_pos (by decide : 0 < 2)
    omega
  refine ⟨(), 2, 0, ?_⟩
  change Nat.card (CographClass 2) ≠ Nat.card (CographClass 0)
  omega

def boundFamily : Registration boundArena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := sensitivity boundArena.Law actual rejected rejected_law
  dependence := actual_dependence

def boundRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization boundSignature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree.result "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature (fun _ _ n => Nat.card (CographClass n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "body", "fn", "arg",
        "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraLaplacianCospectrality
