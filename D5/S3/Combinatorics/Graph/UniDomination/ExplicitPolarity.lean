/- GID: D5/S3/Combinatorics/Graph/UniDomination/ExplicitPolarity
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit Polarity for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PaddingParameters

namespace GraphDomination45946

open scoped BigOperators LinearAlgebra.Projectivization Matrix

/-- Labels for [1:a:b], [0:1:a], and [0:0:1], in that order. -/
abbrev NormalizedPoint (q : ℕ) :=
  (Fin q × Fin q) ⊕ (Fin q ⊕ Fin 1)

def normalizedCoords (q : ℕ) : NormalizedPoint q → Fin 3 → ZMod q
  | .inl (a, b) => ![1, (a.val : ZMod q), (b.val : ZMod q)]
  | .inr (.inl a) => ![0, 1, (a.val : ZMod q)]
  | .inr (.inr _) => ![0, 0, 1]

def normalizedPivot {q : ℕ} : NormalizedPoint q → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem normalizedCoords_pivot (q : ℕ) (v : NormalizedPoint q) :
    normalizedCoords q v (normalizedPivot v) = 1 := by
  rcases v with ⟨a,b⟩ | a | v <;> rfl

theorem normalizedCoords_ne_zero (q : ℕ) [Fact q.Prime] (v : NormalizedPoint q) :
    normalizedCoords q v ≠ 0 := by
  intro h
  have hp := normalizedCoords_pivot q v
  rw [h, Pi.zero_apply] at hp
  exact zero_ne_one hp

private theorem fin_eq_of_cast_eq {q : ℕ} {a b : Fin q}
    (h : (a.val : ZMod q) = (b.val : ZMod q)) : a = b :=
  Fin.ext (by
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv)

def normalizedToProjective (q : ℕ) [Fact q.Prime] (v : NormalizedPoint q) : PolarityPoint q :=
  Projectivization.mk (ZMod q) (normalizedCoords q v) (normalizedCoords_ne_zero q v)

theorem normalizedToProjective_injective (q : ℕ) [Fact q.Prime] :
    Function.Injective (normalizedToProjective q) := by
  intro u v h
  obtain ⟨k, hk⟩ := (Projectivization.mk_eq_mk_iff (ZMod q) _ _ _ _).mp h
  have h0 := congrFun hk 0
  have h1 := congrFun hk 1
  have h2 := congrFun hk 2
  rcases u with ⟨a,b⟩ | a | a <;> rcases v with ⟨c,d⟩ | c | c <;>
    simp [normalizedCoords, Pi.smul_apply, Units.smul_def, smul_eq_mul] at h0 h1 h2
  · subst k
    exact congrArg Sum.inl (Prod.ext (fin_eq_of_cast_eq (by simpa using h1.symm))
      (fin_eq_of_cast_eq (by simpa using h2.symm)))
  · subst k
    exact congrArg (Sum.inr ∘ Sum.inl) (fin_eq_of_cast_eq (by simpa using h2.symm))
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim _ _)

def normalizedPointEquivFin (q : ℕ) : NormalizedPoint q ≃ Fin (polarityOrder q) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by unfold polarityOrder; ring)))

theorem normalizedToProjective_bijective (q : ℕ) [Fact q.Prime] :
    Function.Bijective (normalizedToProjective q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨normalizedToProjective_injective q, by
    rw [Fintype.card_congr (normalizedPointEquivFin q), Fintype.card_fin, card_polarityPoint]⟩

def normalizedPolarityGraph (q : ℕ) : SimpleGraph (NormalizedPoint q) where
  Adj u v := u ≠ v ∧ (normalizedCoords q u ⬝ᵥ normalizedCoords q v) = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, (dotProduct_comm _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (q : ℕ) : DecidableRel (normalizedPolarityGraph q).Adj := fun u v => by
  change Decidable (u ≠ v ∧ (normalizedCoords q u ⬝ᵥ normalizedCoords q v) = 0)
  infer_instance

/-- The computable normalized-coordinate graph realizes the native polarity graph. -/
noncomputable def normalizedPolarityIso (q : ℕ) [Fact q.Prime] :
    normalizedPolarityGraph q ≃g polarityGraph q where
  toEquiv := Equiv.ofBijective (normalizedToProjective q) (normalizedToProjective_bijective q)
  map_rel_iff' := by
    intro u v
    have hi := normalizedToProjective_injective q
    change (normalizedToProjective q u ≠ normalizedToProjective q v ∧
      Projectivization.orthogonal (normalizedToProjective q u)
      (normalizedToProjective q v)) ↔
        u ≠ v ∧ (normalizedCoords q u ⬝ᵥ normalizedCoords q v) = 0
    rw [show normalizedToProjective q u ≠ normalizedToProjective q v ↔ u ≠ v from
      hi.ne_iff, normalizedToProjective, normalizedToProjective, Projectivization.orthogonal_mk]

section Isomorphism

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- Relabeling carries each closed neighborhood to a closed neighborhood. -/
theorem closedNeighborhood_map_iso (e : G ≃g H) (v : V) :
    (closedNeighborhood G v).map e.toEquiv.toEmbedding = closedNeighborhood H (e v) := by
  classical
  ext w
  obtain ⟨u, rfl⟩ := e.toEquiv.surjective w
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp [e.map_rel_iff]

private theorem packingValue_le_of_iso (e : G ≃g H) : packingValue G ≤ packingValue H := by
  classical
  obtain ⟨S, hS, hw⟩ := exists_maximizing_packing G
  have hmap : IsTwoPacking H (S.map e.toEquiv.toEmbedding) := by
    intro v hv w hw' hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw'
    change Disjoint (closedNeighborhood H (e u)) (closedNeighborhood H (e z))
    rw [← closedNeighborhood_map_iso e, ← closedNeighborhood_map_iso e]
    exact (Finset.disjoint_map _).mpr (hS hu hz (fun h => hne (congrArg e h)))
  have hweight : packingWeight H (S.map e.toEquiv.toEmbedding) = packingWeight G S := by
    unfold packingWeight
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v _
    change (closedNeighborhood H (e v)).card = _
    rw [← closedNeighborhood_map_iso e, Finset.card_map]
  rw [← hw, ← hweight]
  exact packingWeight_le_value hmap

theorem packingValue_iso (e : G ≃g H) : packingValue G = packingValue H :=
  le_antisymm (packingValue_le_of_iso e) (packingValue_le_of_iso e.symm)

end Isomorphism

theorem packingValue_normalizedPolarityGraph (q : ℕ) [Fact q.Prime] :
    packingValue (normalizedPolarityGraph q) = q + 2 :=
  (packingValue_iso (normalizedPolarityIso q)).trans (packingValue_polarityGraph q)

end GraphDomination45946
