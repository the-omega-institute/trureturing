/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/SharpSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/SharpSupport
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: An even number of independent edges admits an edge-moving involution and attains the support bound. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.ConnectedCensus

namespace AndresRezan
open SimpleGraph
open scoped BigOperators
open private familyGraph copiesGraph hasEdgeFree_copiesGraph from D5.S3.Combinatorics.Graph.MatchedInvolution.MatchedInvolutions

/-- An even number of independent edges attains the support bound at its deficit. -/
theorem support_bound_attained_by_matching (d : ℕ) (hd : Even d) :
    ∃ a : SupportClasses (2 * d) d, supportOrder a = 2 * d := by
  let B := ConnectedCensus.graphOf (n := 2) [(0, 1)]
  let M := familyGraph (fun _ : Fin d ↦ B)
  have hB : Nat.card B.edgeSet = 1 :=
    (ConnectedCensus.edgeCount_eq [(0, 1)]).symm.trans (by decide)
  have hS : ∀ u : Fin 2, ∃ v, B.Adj u v := by decide
  have hs : M.support = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨i, u⟩
    obtain ⟨v, hv⟩ := hS u
    exact ⟨⟨i, v⟩, rfl, hv⟩
  have he : Nat.card M.edgeSet = d := by
    rw [← Nat.card_congr (familyEdgeEquiv (fun _ : Fin d ↦ B)), Nat.card_sigma]
    change (∑ _ : Fin d, Nat.card B.edgeSet) = d
    simp only [hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
  let i : M ≃g copiesGraph B (Fin d) :=
    ⟨Equiv.sigmaEquivProd _ _, by
      rintro ⟨a, u⟩ ⟨b, v⟩
      change a = b ∧ B.Adj u v ↔ M.Adj ⟨a, u⟩ ⟨b, v⟩
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, h⟩
      · rintro ⟨hab, h⟩
        change a = b at hab
        subst b
        exact ⟨rfl, h⟩⟩
  have hu : HasEdgeFree M :=
    hasEdgeFree_of_iso i.symm (hasEdgeFree_copiesGraph fun h ↦
      ((Nat.not_odd_iff_even.mpr hd) (by simpa only [Nat.card_fin] using h)).elim)
  have hc : Nat.card (Σ _ : Fin d, Fin 2) = 2 * d := by
    simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  let relabel := Finite.equivFinOfCardEq hc
  let j := Iso.map relabel M
  let a : SupportGraphs (2 * d) d :=
    ⟨⟨⟨2 * d, Nat.lt_succ_self _⟩, M.map relabel.toEmbedding⟩,
      by rw [support_map, hs, Set.image_univ]; exact Set.range_eq_univ.mpr relabel.surjective,
      (Nat.card_congr j.mapEdgeSet).symm.trans he, hasEdgeFree_of_iso j hu⟩
  exact ⟨Quotient.mk _ a, rfl⟩

example : ∃ a : SupportClasses 4 2, supportOrder a = 4 :=
  support_bound_attained_by_matching 2 (by decide)

example : ∃ a : SupportClasses 16 8, supportOrder a = 16 :=
  support_bound_attained_by_matching 8 (by decide)


end AndresRezan
