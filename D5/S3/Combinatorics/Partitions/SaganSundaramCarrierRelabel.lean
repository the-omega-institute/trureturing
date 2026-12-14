/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramCarrierRelabel
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabel the two carriers in the partition recurrence. -/

import D5.S3.Combinatorics.Partitions.SaganSundaramPrefixOrders

/-! Relabeling the ordered and unordered partition posets on finite carriers. -/

open Finset
open scoped BigOperators

namespace SaganMobius

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private abbrev mapParts (e : α ↪ β) (parts : Finset (Finset α)) : Finset (Finset β) :=
  parts.map (Finset.mapEmbedding e).toEmbedding

omit [DecidableEq α] in
private theorem exists_mapParts_eq (e : α ↪ β) {s : Finset α}
    {parts : Finset (Finset β)} (h : ∀ b ∈ parts, b ⊆ s.map e) :
    ∃ original, mapParts e original = parts := by
  classical
  have hsub : parts ⊆ s.powerset.image (Finset.map e) := by
    intro b hb
    have hbs := h b hb
    rw [map_eq_image] at hbs
    obtain ⟨a, ha, he⟩ := subset_image_iff.mp hbs
    exact mem_image.mpr ⟨a, mem_powerset.mpr ha, (map_eq_image _ _).trans he⟩
  obtain ⟨original, _, he⟩ := subset_image_iff.mp hsub
  exact ⟨original, (map_eq_image _ _).trans he⟩

private noncomputable def standardEmbedding {s : Finset α} {n : ℕ} (h : s.card = n) :
    Fin n ↪ α :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans h)).symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ s))

omit [DecidableEq α] in
private theorem map_univ_standardEmbedding {s : Finset α} {n : ℕ} (h : s.card = n) :
    (univ : Finset (Fin n)).map (standardEmbedding h) = s := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans h)).symm i).property
  · intro ha
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans h)
    exact mem_map.mpr ⟨e ⟨a, ha⟩, mem_univ _, congrArg Subtype.val (e.symm_apply_apply _)⟩

namespace CutChain

variable {d : ℕ} {s : Finset α}

omit [DecidableEq α] [DecidableEq β] in
private theorem map_cuts_valid_iff (e : α ↪ β) (parts : Finset (Finset α)) :
    ((∀ a ∈ mapParts e parts, a.Nonempty ∧ a ⊂ s.map e ∧ d ∣ a.card) ∧
      (∀ a ∈ mapParts e parts, ∀ b ∈ mapParts e parts, a ⊆ b ∨ b ⊆ a)) ↔
    ((∀ a ∈ parts, a.Nonempty ∧ a ⊂ s ∧ d ∣ a.card) ∧
      (∀ a ∈ parts, ∀ b ∈ parts, a ⊆ b ∨ b ⊆ a)) := by
  simp only [mapParts, forall_mem_map]
  change ((∀ a ∈ parts, (a.map e).Nonempty ∧ a.map e ⊂ s.map e ∧ d ∣ (a.map e).card) ∧
      (∀ a ∈ parts, ∀ b ∈ parts, a.map e ⊆ b.map e ∨ b.map e ⊆ a.map e)) ↔ _
  simp only [map_nonempty, map_ssubset_map, card_map, map_subset_map]

/-- Relabel every proper prefix by the same embedding of the carrier. -/
noncomputable def relabel (e : α ↪ β) : CutChain d s ≃o CutChain d (s.map e) where
  toEquiv := by
    let lift (x : CutChain d s) : CutChain d (s.map e) :=
      ⟨OrderDual.toDual (mapParts e (cuts x)), (map_cuts_valid_iff e (cuts x)).2 x.property⟩
    refine Equiv.ofBijective lift ⟨?_, ?_⟩
    · intro x y he
      apply Subtype.ext
      exact map_inj.mp (congrArg cuts he)
    · intro y
      obtain ⟨parts, hparts⟩ := exists_mapParts_eq e
        (fun b hb => (y.property.1 b hb).2.1.le)
      change mapParts e parts = cuts y at hparts
      have hy := y.property
      change ((∀ a ∈ cuts y, a.Nonempty ∧ a ⊂ s.map e ∧ d ∣ a.card) ∧
        (∀ a ∈ cuts y, ∀ b ∈ cuts y, a ⊆ b ∨ b ⊆ a)) at hy
      rw [← hparts] at hy
      refine ⟨⟨OrderDual.toDual parts, (map_cuts_valid_iff e parts).mp hy⟩, Subtype.ext ?_⟩
      exact hparts
  map_rel_iff' := by
    intro x y
    change mapParts e (cuts y) ⊆ mapParts e (cuts x) ↔ cuts y ⊆ cuts x
    exact map_subset_map

variable [Fintype α] [Fintype β]

private theorem number_map (e : α ↪ β) : number d s = number d (s.map e) := by
  rw [number_eq_sum, number_eq_sum]
  apply Fintype.sum_equiv (relabel e).toEquiv
  intro x
  change (-1 : ℤ) ^ ((cuts x).card + if s.Nonempty then 1 else 0) =
    (-1 : ℤ) ^ ((mapParts e (cuts x)).card + if (s.map e).Nonempty then 1 else 0)
  simp only [mapParts, card_map, map_nonempty]

omit [DecidableEq β] [Fintype β] in
private theorem number_eq_fin_of_card_eq {n : ℕ} (h : s.card = n) :
    number d s = number d (univ : Finset (Fin n)) := by
  rw [← map_univ_standardEmbedding h, ← number_map]

end CutChain

namespace Divisible

variable {d : ℕ} {s : Finset α}

private theorem sup_mapParts (e : α ↪ β) (parts : Finset (Finset α)) :
    (mapParts e parts).sup id = (parts.sup id).map e := by
  rw [sup_map]
  exact (apply_sup_eq_sup_comp (Finset.map e) (fun a b => map_union a b) (map_empty e)).symm

private theorem supIndep_mapParts (e : α ↪ β) (parts : Finset (Finset α)) :
    (mapParts e parts).SupIndep id ↔ parts.SupIndep id := by
  rw [supIndep_map, supIndep_iff_pairwiseDisjoint, supIndep_iff_pairwiseDisjoint]
  change (∀ ⦃a⦄, a ∈ parts → ∀ ⦃b⦄, b ∈ parts → a ≠ b →
    Disjoint (a.map e) (b.map e)) ↔
    (∀ ⦃a⦄, a ∈ parts → ∀ ⦃b⦄, b ∈ parts → a ≠ b → Disjoint a b)
  simp only [disjoint_map]

omit [DecidableEq α] [DecidableEq β] in
private theorem empty_mem_mapParts (e : α ↪ β) (parts : Finset (Finset α)) :
    ∅ ∈ mapParts e parts ↔ ∅ ∈ parts := by
  have h := mem_map' (Finset.mapEmbedding e).toEmbedding (a := ∅) (s := parts)
  change (∅ : Finset α).map e ∈ mapParts e parts ↔ ∅ ∈ parts at h
  simpa only [map_empty] using h

omit [DecidableEq α] [DecidableEq β] in
private theorem dvd_card_mapParts (e : α ↪ β) (parts : Finset (Finset α)) :
    (∀ b ∈ mapParts e parts, d ∣ b.card) ↔ ∀ b ∈ parts, d ∣ b.card := by
  rw [mapParts, forall_mem_map]
  change (∀ b ∈ parts, d ∣ (b.map e).card) ↔ _
  simp only [card_map]

/-- Relabel every block by the same embedding, preserving the refinement order. -/
noncomputable def relabel (e : α ↪ β) : Divisible d s ≃o Divisible d (s.map e) where
  toEquiv := by
    let lift (x : Divisible d s) : Divisible d (s.map e) :=
      ⟨{ parts := mapParts e x.val.parts
         supIndep := (supIndep_mapParts e _).2 x.val.supIndep
         sup_parts := (sup_mapParts e _).trans (congrArg (Finset.map e) x.val.sup_parts)
         bot_notMem := fun h => x.val.bot_notMem ((empty_mem_mapParts e _).1 h) },
       (dvd_card_mapParts (d := d) e _).2 x.property⟩
    refine Equiv.ofBijective lift ⟨?_, ?_⟩
    · intro x y he
      exact Subtype.ext (Finpartition.ext
        (map_inj.mp (congrArg (fun z : Divisible d (s.map e) => z.val.parts) he)))
    · intro y
      obtain ⟨parts, hparts⟩ := exists_mapParts_eq e (fun _ hb => y.val.le hb)
      have hindep := y.val.supIndep
      have hs := y.val.sup_parts
      have hbot := y.val.bot_notMem
      have hd := y.property
      rw [← hparts] at hindep hs hbot hd
      rw [sup_mapParts] at hs
      refine ⟨⟨{ parts := parts
                 supIndep := (supIndep_mapParts e _).1 hindep
                 sup_parts := map_inj.mp hs
                 bot_notMem := fun h => hbot ((empty_mem_mapParts e _).2 h) },
               (dvd_card_mapParts (d := d) e _).1 hd⟩,
        Subtype.ext (Finpartition.ext hparts)⟩
  map_rel_iff' := by
    intro x y
    change (∀ a ∈ mapParts e x.val.parts, ∃ b ∈ mapParts e y.val.parts, a ⊆ b) ↔
      (∀ a ∈ x.val.parts, ∃ b ∈ y.val.parts, a ⊆ b)
    simp only [mapParts, forall_mem_map]
    constructor
    · intro h a ha
      obtain ⟨b, hb, hab⟩ := h a ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      exact ⟨b', hb', map_subset_map.mp hab⟩
    · intro h a ha
      obtain ⟨b, hb, hab⟩ := h a ha
      exact ⟨b.map e, mem_map_of_mem _ hb, map_subset_map.mpr hab⟩

variable [Fintype α] [Fintype β]

private theorem number_map (e : α ↪ β) {t : Finset β} (h : s.map e = t)
    (hs : s.Nonempty) (ht : t.Nonempty) (hd : d ∣ s.card) (he : d ∣ t.card) :
    number hs hd = number ht he := by
  subst t
  rw [number_eq_sum, number_eq_sum]
  apply Fintype.sum_equiv (relabel e).toEquiv
  intro x
  change -Insertion.weight x.val.parts.card = -Insertion.weight (mapParts e x.val.parts).card
  rw [card_map]

omit [DecidableEq β] [Fintype β] in
private theorem number_eq_fin_of_card_eq {n : ℕ} (h : s.card = n) (hs : s.Nonempty)
    (ht : (univ : Finset (Fin n)).Nonempty) (hd : d ∣ s.card) (he : d ∣ n) :
    number hs hd = number ht (by simpa using he) := by
  exact (number_map (standardEmbedding h) (map_univ_standardEmbedding h)
    ht hs (by simpa using he) hd).symm

end Divisible

namespace CutChain

variable {d m : ℕ} {a : Fin (d * m)}

/-- Relabel the prefix onto the standard carrier used by the unordered Möbius number. -/
private theorem leftRelabel (t : LeftCarrier d (univ : Finset (Fin (d * m))) a) :
    Divisible.number (show t.val.Nonempty from ⟨a, t.property.1⟩) t.property.2.2 =
      unorderedNumber d (t.val.card / d) := by
  have hs : t.val.Nonempty := ⟨a, t.property.1⟩
  have hcard : t.val.card = d * (t.val.card / d) := (Nat.mul_div_cancel' t.property.2.2).symm
  have hpos : 0 < d * (t.val.card / d) := hcard ▸ card_pos.mpr hs
  rw [unorderedNumber, dite_eq_left hpos]
  exact Divisible.number_eq_fin_of_card_eq hcard hs _ t.property.2.2 (dvd_mul_right _ _)

/-- Relabel the suffix onto its standard carrier, including the empty suffix. -/
private theorem rightRelabel (t : LeftCarrier d (univ : Finset (Fin (d * m))) a) :
    number d (univ \ t.val) = orderedNumber d (m - t.val.card / d) := by
  unfold orderedNumber
  apply number_eq_fin_of_card_eq
  rw [card_sdiff_of_subset t.property.2.1, card_univ, Fintype.card_fin,
    Nat.mul_sub_left_distrib, Nat.mul_div_cancel' t.property.2.2]

/-- The standard recurrence with only the prefix encoding as an input. -/
theorem standard_recurrence_of_prefixEncoding (hd : 0 < d) (hm : 0 < m)
    (a : Fin (d * m))
    (encode : ∀ t : LeftCarrier d (univ : Finset (Fin (d * m))) a,
      PrefixEncoding d t.property.1) :
    orderedNumber d m =
      ∑ j ∈ Icc 1 m, ((d * m - 1).choose (d * j - 1) : ℤ) *
        unorderedNumber d j * orderedNumber d (m - j) :=
  standard_recurrence_of_encodings hd hm a encode
    (leftRelabel := leftRelabel) (rightRelabel := rightRelabel)

end CutChain

end SaganMobius
