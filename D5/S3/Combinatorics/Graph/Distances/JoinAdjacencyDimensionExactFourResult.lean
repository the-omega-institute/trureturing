/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=none
   digest: The exact four-adjacency excess, its feasible budget domain, and attainment. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.BudgetSeven
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

/-! # Exact four-adjacency excess and attainment -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

/-- An eligible graph realizes the excess by an additive dimension equality. -/
def Attains (s d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (_ : DecidableEq V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    (∃ T, Generator (joinOne G) 4 T) ∧ adim G 4 ≤ (s : ℕ∞) ∧
      adim (joinOne G) 4 = adim G 4 + (d : ℕ∞)

/-- An attaining graph and the universal additive upper bound. -/
def ExactValue (s d : ℕ) : Prop :=
  Attains s d ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ T, Generator (joinOne G) 4 T) → adim G 4 ≤ (s : ℕ∞) →
        adim (joinOne G) 4 ≤ adim G 4 + (d : ℕ∞)

private theorem attains_iff_mem_excessValues {s d : ℕ} :
    Attains s d ↔ (d : ℕ∞) ∈ ExcessValues s := by
  constructor
  · rintro ⟨W, _, _, _, G, _, hf, hb, he⟩
    refine ⟨W, inferInstance, inferInstance, inferInstance, G, inferInstance, hf, hb, ?_⟩
    have hne := ne_of_lt (hb.trans_lt (ENat.natCast_lt_top s))
    rw [he, (ENat.addLECancellable_of_ne_top hne).add_tsub_cancel_left]
  · rintro ⟨W, _, _, _, G, _, hf, hb, he⟩
    refine ⟨W, Fintype.ofFinite W, inferInstance, inferInstance, G, inferInstance, hf, hb, ?_⟩
    obtain ⟨U, hU, hu⟩ := exists_basis (joinOne G) hf
    have hle : adim G 4 ≤ adim (joinOne G) 4 := by
      rw [hu]
      exact (adim_le_card G (generator_of_join G hU)).trans
        (ENat.natCast_le_natCast.mpr (Finset.card_eraseNone_le U))
    calc
      adim (joinOne G) 4 = (adim (joinOne G) 4 - adim G 4) + adim G 4 :=
        (tsub_add_cancel_of_le hle).symm
      _ = adim G 4 + (d : ℕ∞) := by rw [he, add_comm]

private theorem exactValue_iff_isGreatest {s d : ℕ} :
    ExactValue s d ↔ IsGreatest (ExcessValues s) (d : ℕ∞) := by
  constructor
  · rintro ⟨hatt, hupper⟩
    refine ⟨attains_iff_mem_excessValues.mp hatt, ?_⟩
    rintro e ⟨W, _, _, _, G, _, hf, hb, rfl⟩
    let _ := Fintype.ofFinite W
    exact tsub_le_iff_right.mpr (by simpa only [add_comm] using hupper W G hf hb)
  · intro hg
    refine ⟨attains_iff_mem_excessValues.mpr hg.1, ?_⟩
    intro W _ _ _ G _ hf hb
    have hmem : adim (joinOne G) 4 - adim G 4 ∈ ExcessValues s :=
      ⟨W, inferInstance, inferInstance, inferInstance, G, inferInstance, hf, hb, rfl⟩
    simpa only [add_comm] using tsub_le_iff_right.mp (hg.2 hmem)

/-- The totalized formula, taking value zero below the feasible domain. -/
def E4Value (s : ℕ) : ℕ :=
  if s ≤ 7 then s - 4 else 1 + s / 2

/-- The exact supremum at every budget and the attained maximum on the feasible domain. -/
theorem E4_exact (s : ℕ) :
    E4 s = (E4Value s : ℕ∞) ∧
    ((ExcessValues s).Nonempty ↔ 5 ≤ s) ∧
    (5 ≤ s → IsGreatest (ExcessValues s) (E4Value s : ℕ∞) ∧ ExactValue s (E4Value s)) := by
  refine ⟨?_, excessValues_nonempty_iff, ?_⟩
  · rw [E4_eq]
    unfold E4Value
    by_cases h : s ≤ 6
    · simp [h, show s ≤ 7 by omega]
    · by_cases h' : s = 7
      · subst s
        rfl
      · simp [h, h', show ¬ s ≤ 7 by omega]
  · intro hs
    have hg : IsGreatest (ExcessValues s) (E4Value s : ℕ∞) := by
      by_cases hlarge : 8 ≤ s
      · simpa [E4Value, show ¬ s ≤ 7 by omega] using excessValues_isGreatest_uniform hlarge
      · by_cases hseven : s = 7
        · subst s
          exact excessValues_isGreatest_seven
        · simpa [E4Value, show s ≤ 7 by omega] using
            excessValues_isGreatest_small hs (by omega)
    exact ⟨hg, exactValue_iff_isGreatest.mpr hg⟩

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
