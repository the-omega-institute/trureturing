/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedCatalogue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/WeightedCatalogue
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: The usable connected types give a finite weighted catalogue and a coefficient and cumulative count of ordinary classes. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WeightedConvolution

namespace AndresRezan
open SimpleGraph
open scoped BigOperators

noncomputable def copyStep {d : ℕ} (t : ConnectedTypes d) : ℕ := by
  classical
  exact if t.localWitness then 1 else 2

theorem copyStep_pos {d : ℕ} (t : ConnectedTypes d) : 0 < copyStep t := by
  classical
  unfold copyStep
  split <;> decide

theorem allowed_iff_copyStep_dvd {d : ℕ} (m : ConnectedTypes d → ℕ) :
    Allowed m ↔ ∀ t, copyStep t ∣ m t := by
  classical
  unfold Allowed
  apply forall_congr'
  intro t
  unfold copyStep
  by_cases h : t.localWitness
  · simp [h]
  · simp only [h, imp_false]
    exact Nat.not_odd_iff_even.trans even_iff_two_dvd

abbrev UsableTypes (d : ℕ) := {t : ConnectedTypes d // copyStep t * t.edges ≤ d}

structure WeightedCatalogue (d : ℕ) (weights : List (ℕ × ℕ)) where
  index : Fin weights.length ≃ UsableTypes d
  weight_eq : ∀ i, weights.get i =
    (copyStep (index i).val * (index i).val.edges, copyStep (index i).val * (index i).val.vertices)

theorem WeightedCatalogue.positive {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) : ∀ w ∈ weights, 0 < w.1 := by
  intro w h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  rw [c.weight_eq]
  exact Nat.mul_pos (copyStep_pos _) (ConnectedTypes.edges_pos _)

theorem zero_of_not_usable {d b : ℕ} (m : AllowedMultiplicities b d)
    (t : ConnectedTypes d) (ht : ¬ copyStep t * t.edges ≤ d) :
    m.val t = 0 := by
  obtain ⟨k, hk⟩ := (allowed_iff_copyStep_dvd _).mp m.property.1 t
  by_contra hn
  have hle : m.val t * t.edges ≤ d := by
    have hs := Finset.single_le_sum (f := fun u ↦ m.val u * u.edges)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    exact hs.trans (Nat.le_of_eq m.property.2.1)
  have hk' : 0 < k := by
    by_contra hz
    have : k = 0 := by omega
    simp [this] at hk
    exact hn hk
  apply ht
  calc
    copyStep t * t.edges ≤ (copyStep t * k) * t.edges :=
      Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left (copyStep t) hk')
    _ = m.val t * t.edges := by rw [hk]
    _ ≤ d := hle

noncomputable def toCoordinates {d b : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (m : AllowedMultiplicities b d)
    (i : Fin weights.length) : ℕ :=
  m.val (c.index i).val / copyStep (c.index i).val

noncomputable def fromCoordinates {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (k : Fin weights.length → ℕ)
    (t : ConnectedTypes d) : ℕ := by
  classical
  exact if ht : copyStep t * t.edges ≤ d then copyStep t * k (c.index.symm ⟨t, ht⟩) else 0

theorem fromCoordinates_allowed {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (k : Fin weights.length → ℕ) :
    Allowed (fromCoordinates c k) := by
  rw [allowed_iff_copyStep_dvd]
  intro t
  classical
  unfold fromCoordinates
  split
  · exact ⟨_, rfl⟩
  · exact dvd_zero _

theorem from_toCoordinates {d b : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (m : AllowedMultiplicities b d) :
    fromCoordinates c (toCoordinates c m) = m.val := by
  classical
  funext t
  unfold fromCoordinates
  split
  · simp only [toCoordinates, Equiv.apply_symm_apply]
    exact Nat.mul_div_cancel_left' ((allowed_iff_copyStep_dvd _).mp m.property.1 t)
  · rename_i ht
    exact (zero_of_not_usable m t ht).symm

theorem fromCoordinates_weight {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (k : Fin weights.length → ℕ)
    (size : ConnectedTypes d → ℕ) :
    (∑ t, fromCoordinates c k t * size t) =
      ∑ i, k i * (copyStep (c.index i).val * size (c.index i).val) := by
  classical
  have h : (∑ t : UsableTypes d, fromCoordinates c k t.val * size t.val) =
      ∑ t, fromCoordinates c k t * size t := by
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun t : ConnectedTypes d ↦
      copyStep t * t.edges ≤ d) (fun t ↦ fromCoordinates c k t * size t)
    have hz : (∑ t : {t : ConnectedTypes d // ¬ copyStep t * t.edges ≤ d},
        fromCoordinates c k t.val * size t.val) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp [fromCoordinates, t.property]
    simpa only [hz, add_zero] using hsum
  rw [← h, ← c.index.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  unfold fromCoordinates
  rw [dite_eq_left (c.index i).property]
  change copyStep (c.index i).val * k (c.index.symm (c.index i)) * size (c.index i).val = _
  rw [c.index.symm_apply_apply]
  ac_rfl

theorem fromCoordinates_edges {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (k : Fin weights.length → ℕ) :
    edgeWeight (fromCoordinates c k) = WeightedConvolution.edgeSum weights k := by
  unfold edgeWeight WeightedConvolution.edgeSum
  rw [fromCoordinates_weight]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [c.weight_eq]

theorem fromCoordinates_vertices {d : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) (k : Fin weights.length → ℕ) :
    vertexWeight (fromCoordinates c k) = WeightedConvolution.vertexSum weights k := by
  unfold vertexWeight WeightedConvolution.vertexSum
  rw [fromCoordinates_weight]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [c.weight_eq]

noncomputable def catalogueEquiv {d b : ℕ} {weights : List (ℕ × ℕ)}
    (c : WeightedCatalogue d weights) : AllowedMultiplicities b d ≃
      {k : Fin weights.length → ℕ // WeightedConvolution.edgeSum weights k = d ∧
        WeightedConvolution.vertexSum weights k ≤ b} where
  toFun m := ⟨toCoordinates c m,
    by rw [← fromCoordinates_edges, from_toCoordinates]; exact m.property.2.1,
    by rw [← fromCoordinates_vertices, from_toCoordinates]; exact m.property.2.2⟩
  invFun k := ⟨fromCoordinates c k.val, fromCoordinates_allowed c k.val,
    (fromCoordinates_edges c k.val).trans k.property.1,
    (fromCoordinates_vertices c k.val).trans_le k.property.2⟩
  left_inv m := Subtype.ext (from_toCoordinates c m)
  right_inv k := by
    classical
    apply Subtype.ext
    funext i
    change fromCoordinates c k.val (c.index i).val / copyStep (c.index i).val = k.val i
    unfold fromCoordinates
    rw [dite_eq_left (c.index i).property]
    change (copyStep (c.index i).val * k.val (c.index.symm (c.index i))) /
      copyStep (c.index i).val = k.val i
    rw [c.index.symm_apply_apply, Nat.mul_comm, Nat.mul_div_cancel _ (copyStep_pos _)]

theorem originalCount_eq_cumulative {n d : ℕ} (hd : d ≤ n.choose 2)
    {weights : List (ℕ × ℕ)} (c : WeightedCatalogue d weights) :
    originalCount n (n.choose 2 - d) = WeightedConvolution.cumulative weights d (min n (2*d)) := by
  rw [originalCount_eq_multiplicities n d hd, Nat.card_congr (catalogueEquiv c),
    WeightedConvolution.cumulative_eq_card weights c.positive]

theorem supportCountAtOrder_eq_coefficient {b d v : ℕ} (hb : v ≤ b)
    {weights : List (ℕ × ℕ)} (c : WeightedCatalogue d weights) :
    Nat.card {a : SupportClasses b d // supportOrder a = v} =
      WeightedConvolution.coefficient weights d v := by
  let e := (supportMultiplicityEquiv b d).trans (catalogueEquiv c)
  have hweight (a : SupportClasses b d) :
      WeightedConvolution.vertexSum weights (e a).val = supportOrder a := by
    change WeightedConvolution.vertexSum weights
      (toCoordinates c (supportMultiplicityEquiv b d a)) = supportOrder a
    rw [← fromCoordinates_vertices, from_toCoordinates, supportMultiplicityEquiv_vertices]
  let f := e.subtypeEquiv
    (p := fun a ↦ supportOrder a = v)
    (q := fun k ↦ WeightedConvolution.vertexSum weights k.val = v)
    (fun a ↦ by rw [hweight])
  let g : {k : {k : Fin weights.length → ℕ // WeightedConvolution.edgeSum weights k = d ∧
        WeightedConvolution.vertexSum weights k ≤ b} //
        WeightedConvolution.vertexSum weights k.val = v} ≃
        WeightedConvolution.Configurations weights d v :=
    ⟨fun k ↦ ⟨k.val.val, k.val.property.1, k.property⟩,
      fun k ↦ ⟨⟨k.val, k.property.1, k.property.2.trans_le hb⟩, k.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (f.trans g), WeightedConvolution.coefficient_eq_card _ c.positive]


end AndresRezan
