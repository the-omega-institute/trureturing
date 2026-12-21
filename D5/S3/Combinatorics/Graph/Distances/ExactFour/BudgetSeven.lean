/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=none
   digest: At budget seven the largest feasible excess is three, attained on a graph of order nine. -/

module

public import D5.S3.Combinatorics.Graph.Distances.ExactFour.Certificates
public import D5.S3.Combinatorics.Graph.Distances.ExactFour.OrderTenRelabel
public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourSmall
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourSmall
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

private theorem budget_seven_upper {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hf : ∃ T, Generator (joinOne H) 4 T) (hb : adim H 4 ≤ 7) :
    adim (joinOne H) 4 - adim H 4 ≤ 3 := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨S, hS, hdim⟩ := exists_basis H ⟨T.eraseNone, generator_of_join H hT⟩
  obtain ⟨U, _, hjoin⟩ := exists_basis (joinOne H) ⟨T, hT⟩
  have hmin := basis_card_at_least_five H hS ⟨T, hT⟩
  rw [hdim] at hb
  have hmax : S.card ≤ 7 := by exact_mod_cast hb
  have hfull := generator_mono (joinOne H) (Finset.subset_univ T) hT
  have horder := adim_le_card (joinOne H) hfull
  rw [hjoin, Finset.card_univ, Fintype.card_option] at horder
  have hcard := ENat.natCast_le_natCast.mp horder
  have hresult : U.card ≤ S.card + 3 := by
    by_cases h5 : S.card = 5
    · have := card_le_five_of_generator H hS h5
      omega
    by_cases h6 : S.card = 6
    · have := card_le_seven_of_generator H hS h6
      omega
    have h7 : S.card = 7 := by omega
    have hbound := Census.card_outside_lt_four H h7 hS
    by_cases h10 : Fintype.card V = 10
    · obtain ⟨v, hv⟩ :=
        Census.orderTen_deletion H h10 hfull h7 hS
      have hle := adim_le_card (joinOne H) hv
      rw [hjoin, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_option, h10] at hle
      have hle' : U.card ≤ 10 := by exact_mod_cast hle
      omega
    · omega
  rw [hjoin, hdim, ← ENat.natCast_sub]
  exact_mod_cast (show U.card - S.card ≤ 3 by omega)

set_option maxRecDepth 16384 in
/-- The budget-seven excess three is attained and bounds every feasible excess. -/
theorem excessValues_isGreatest_seven : IsGreatest (ExcessValues 7) 3 := by
  constructor
  · have hbase : Generator witnessSeven 4 (first 9 7) := by decide +kernel
    have hjoin : Generator (joinOne witnessSeven) 4 Finset.univ := by decide +kernel
    refine excess_mem_of_dimensions (t := 7) (u := 10) witnessSeven ⟨Finset.univ, hjoin⟩ ?_ ?_ le_rfl
    · exact (adim_of_pairs witnessSeven hbase [(2, 3), (3, 4)]
        (by decide +kernel)).trans (by decide)
    · exact (adim_of_pairs _ hjoin [(some 2, some 3), (some 3, some 4), (none, some 7), (none, some 8)]
        (by decide +kernel)).trans (by decide)
  · rintro _ ⟨V, _, _, _, H, _, hf, hb, rfl⟩
    let := Fintype.ofFinite V
    exact budget_seven_upper H hf hb

/-- The supremum of feasible excesses at budget seven is three. -/
theorem E4_seven : E4 7 = 3 :=
  excessValues_isGreatest_seven.csSup_eq

/-- The exact supremum at every budget. Below five the feasible set is empty,
so its supremum in `ℕ∞` is zero. -/
theorem E4_eq (s : ℕ) :
    E4 s = ((if s ≤ 6 then s - 4 else if s = 7 then 3 else 1 + s / 2 : ℕ) : ℕ∞) := by
  by_cases hlo : 5 ≤ s
  · by_cases hseven : s = 7
    · subst s
      simpa using E4_seven
    · simpa [hseven] using E4_of_ne_seven hlo hseven
  · rw [E4, Set.not_nonempty_iff_eq_empty.mp (mt excessValues_nonempty_iff.mp hlo), sSup_empty]
    rw [if_pos (show s ≤ 6 by omega), show s - 4 = 0 by omega]
    rfl

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
