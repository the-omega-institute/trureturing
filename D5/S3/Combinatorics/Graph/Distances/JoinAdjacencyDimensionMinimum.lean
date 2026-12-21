/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The least order violating the additive four bound is twelve, attained by the published H44. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Data.Fintype.Prod

/-! # The least order for failure of the additive four bound -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

abbrev WitnessVertex := Fin 4 × Fin 3

/-- The graph H_{4,4} from Theorem 7.2, with rows indexed from zero. -/
def H44 : SimpleGraph WitnessVertex where
  Adj v w := v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hc => Or.inl hc.symm)
    (fun hc => Or.inr ⟨hc.2, hc.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel H44.Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))))

private instance generatorDecidable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) (S : Finset V) : Decidable (Generator H k S) :=
  inferInstanceAs (Decidable (∀ x y : V, x ≠ y → k ≤ (distinguishers H S x y).card))

private def H44Set : Finset WitnessVertex := Finset.univ.filter fun v => v.2 ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem H44_set_generator : Generator H44 4 H44Set := by decide

private theorem H44_set_card : H44Set.card = 8 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem H44_join_generator : Generator (joinOne H44) 4 Finset.univ := by decide

private theorem H44_row_distinguisher_card (i : Fin 4) :
    (distinguishers (joinOne H44) Finset.univ none (some (i, 0))).card = 4 := by
  revert i
  decide

private theorem H44_row_distinguisher_mem (v : WitnessVertex) :
    some v ∈ distinguishers (joinOne H44) Finset.univ none (some (v.1, 0)) := by
  revert v
  decide

theorem H44_join_generator_eq_univ {T : Finset (Option WitnessVertex)}
    (hT : Generator (joinOne H44) 4 T) : T = Finset.univ := by
  have hrow (i : Fin 4) :
      distinguishers (joinOne H44) Finset.univ none (some (i, 0)) ⊆ T := by
    have hsub : distinguishers (joinOne H44) T none (some (i, 0)) ⊆
        distinguishers (joinOne H44) Finset.univ none (some (i, 0)) :=
      Finset.filter_subset_filter _ (Finset.subset_univ T)
    have hcard := hT none (some (i, 0)) (by simp)
    have hcompare := (H44_row_distinguisher_card i).le.trans hcard
    rw [← Finset.eq_of_subset_of_card_le hsub hcompare]
    exact Finset.filter_subset _ _
  refine Finset.eq_univ_of_forall fun z => ?_
  cases z with
  | none =>
    exact hrow 0 (by decide)
  | some v =>
    exact hrow v.1 (H44_row_distinguisher_mem v)

theorem H44_join_adim : adim (joinOne H44) 4 = 13 := by
  have hd := adim_eq_card (joinOne H44) H44_join_generator
    (fun T hT => Finset.card_le_card (H44_join_generator_eq_univ hT).symm.le)
  have hc : (Finset.univ : Finset (Option WitnessVertex)).card = 13 := by decide
  simpa [hc] using hd

theorem H44_adim : adim H44 4 = 8 := by
  have hup := adim_le_card H44 H44_set_generator
  rw [H44_set_card] at hup
  have h := (adim_join_scaled H44).1 ⟨Finset.univ, H44_join_generator⟩
  rw [H44_join_adim] at h
  obtain ⟨S, _, hs⟩ := exists_basis H44 ⟨H44Set, H44_set_generator⟩
  rw [hs] at h hup ⊢
  have hl : 2 * 13 ≤ 3 * S.card + 4 := by exact_mod_cast h
  have hu : S.card ≤ 8 := by exact_mod_cast hup
  have hc : S.card = 8 := by omega
  exact_mod_cast hc

def CounterexampleOrder (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V)
    (_ : DecidableRel H.Adj), Fintype.card V = n ∧
    (∃ T, Generator (joinOne H) 4 T) ∧ adim H 4 + 4 < adim (joinOne H) 4

/-- The feasible counterexamples to the additive four bound have least order twelve. -/
theorem least_counterexample_order_four : IsLeast {n | CounterexampleOrder n} 12 := by
  constructor
  · exact ⟨WitnessVertex, inferInstance, inferInstance, H44, inferInstance, by decide,
      ⟨Finset.univ, H44_join_generator⟩, by rw [H44_adim, H44_join_adim]; decide⟩
  · intro n hn
    obtain ⟨V, _, _, H, _, hcard, hfeas, hbad⟩ := hn
    by_contra! hsmall
    exact (not_lt_of_ge (adim_join_four_additive_of_card_le_eleven H (by omega) hfeas)) hbad

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
