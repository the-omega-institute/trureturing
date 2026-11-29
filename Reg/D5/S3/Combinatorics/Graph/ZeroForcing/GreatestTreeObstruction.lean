import D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.Powerset
import Reg.Support.DependentFamily

/-! Source-bound comparison via the coefficient of the input tree at the witness degree. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
open _root_.D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation (coefficient leafCount)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type, Σ _ : Fintype V, SimpleGraph V
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ v i => @coefficient v.1 v.2.1 v.2.2 i) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ v _ => 2 ^ @Fintype.card v.1 v.2.1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    ∀ (p n : ℕ), 5 ≤ p → p * p.choose 2 + 1 ≤ n →
      ∀ (V : Type) [f : Fintype V] (T : SimpleGraph V),
        T.IsTree → Fintype.card V = n → leafCount T = p →
        ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W),
          U.IsTree ∧ Fintype.card W = n ∧ leafCount U = p ∧
            ∃ i : ℕ, R.readout () ⟨V, f, T⟩ i < coefficient U i

private theorem coefficient_le_all_sets {V : Type} [Fintype V] (T : SimpleGraph V) (i : ℕ) :
    coefficient T i ≤ 2 ^ Fintype.card V := by
  classical
  unfold coefficient
  simpa only [Finset.card_univ, Fintype.card_finset] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Finset V)))
      (p := fun S => S.card = i ∧
        _root_.D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation.connectedForcing T S)

private theorem coefficient_above_order {V : Type} [Fintype V] (T : SimpleGraph V)
    {i : ℕ} (hi : Fintype.card V < i) : coefficient T i = 0 := by
  classical
  unfold coefficient
  by_contra hn
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have hcard := (Finset.mem_filter.mp hs).2.1
  exact (not_le_of_gt hi) (hcard ▸ Finset.card_le_univ s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨V, f, T, ht, hv, hl, _⟩ :=
    exists_double_center (p := 5) (n := 51) (by decide) (by decide)
  obtain ⟨W, g, U, _, hw, _, i, hi⟩ := @h 5 51 (by decide) (by decide) V f T ht hv hl
  change 2 ^ @Fintype.card V f < @coefficient W g U i at hi
  have hu := @coefficient_le_all_sets W g U i
  rw [hw] at hu
  rw [hv] at hi
  exact (not_lt_of_ge hu) hi

def family : Registration arena claim where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨V, f, T, _, hv, _, hc⟩ :=
      exists_double_center (p := 4) (n := 6) (by decide) (by decide)
    refine ⟨⟨V, f, T⟩, 4, 7, ?_⟩
    change @coefficient V f T 4 ≠ @coefficient V f T 7
    rw [hc, @coefficient_above_order V f T 7 (by omega)]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ v i => @coefficient v.1 v.2.1 v.2.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
      name := `D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction.claim
      path := #[] }
    coordinates := #[4, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
