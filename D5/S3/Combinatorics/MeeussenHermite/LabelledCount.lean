/- GID: D5/S3/Combinatorics/MeeussenHermite/LabelledCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MeeussenHermite/LabelledCount
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Counting forced skeletons on their own labelled active axes gives the binomial evaluation formula for actual finite Ferrers ideals. -/

/-
proof_shape: labelledCount_formula: content
admission_basis: escape-witness (issue #37598)
escape_witness: labelledCount_formula proves exact relabelling of every skeleton fiber onto its selected support and counts those supports by binomial coefficients.
Direct mathematical dependency: SupportBound.
Utility: general uniform identities and constructive equivalences, no computational instance, checker, reduction or certified numerical bound.
-/

import D5.S3.Combinatorics.MeeussenHermite.SupportBound
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.MeeussenHermite

open Finset
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- Extra ideals and skeletons can be transported along an injective labelling. -/
noncomputable def relabel (e : α ↪ β) (K : Finset (Multiset α)) : Finset (Multiset β) :=
  K.map (Multiset.mapEmbedding e).toEmbedding

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem mem_relabel (e : α ↪ β) (K : Finset (Multiset α)) (x : Multiset β) :
    x ∈ relabel e K ↔ ∃ y ∈ K, y.map e = x := by
  simp [relabel, Multiset.mapEmbedding]

-- A subnode supported in the range has a unique multiset preimage.
omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem exists_relabel_node (e : α ↪ β) (x : Multiset β)
    (h : ∀ i ∈ x, i ∈ Set.range e) : ∃ y : Multiset α, y.map e = x := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨i, hi⟩ := h a (by simp)
    obtain ⟨y, hy⟩ := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    exact ⟨i ::ₘ y, by simp [hi, hy]⟩

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem relabel_extra_iff (e : α ↪ β) (K : Finset (Multiset α)) :
    IsExtraIdeal (relabel e K) ↔ IsExtraIdeal K := by
  constructor
  · intro h x hx
    have hx' := h (x.map e) ((mem_relabel e K _).mpr ⟨x, hx, rfl⟩)
    refine ⟨by simpa using hx'.1, fun y hy hy2 => ?_⟩
    obtain ⟨z, hz, he⟩ := (mem_relabel e K _).mp
      (hx'.2 (y.map e) (Multiset.map_le_map hy) (by simpa using hy2))
    exact (Multiset.map_injective e.injective he) ▸ hz
  · intro h x hx
    obtain ⟨a, ha, rfl⟩ := (mem_relabel e K _).mp hx
    refine ⟨by simpa using (h a ha).1, fun y hy hy2 => ?_⟩
    obtain ⟨z, rfl⟩ := exists_relabel_node e y (fun i hi => by
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hy hi)
      exact ⟨j, hj⟩)
    exact (mem_relabel e K _).mpr ⟨z, (h a ha).2 z
      ((Multiset.map_le_map_iff e.injective).mp hy) (by simpa using hy2), rfl⟩

omit [Fintype α] [Fintype β] in
private theorem relabel_skeleton_iff (e : α ↪ β) (K : Finset (Multiset α)) :
    IsSkeleton (relabel e K) ↔ IsSkeleton K := by
  rw [IsSkeleton, IsSkeleton, relabel_extra_iff]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, Finset.Subset.antisymm (fun x hx => (mem_skeleton.mp hx).1) ?_⟩
    intro x hx
    have hx' : x.map e ∈ skeleton (relabel e K) := he.symm ▸ (mem_relabel e K _).mpr ⟨x, hx, rfl⟩
    obtain ⟨_, y, hy, hy3, hxy⟩ := mem_skeleton.mp hx'
    obtain ⟨a, ha, rfl⟩ := (mem_relabel e K _).mp hy
    exact mem_skeleton.mpr ⟨hx, a, ha, by simpa using hy3,
      (Multiset.map_le_map_iff e.injective).mp hxy⟩
  · rintro ⟨h, he⟩
    refine ⟨h, Finset.Subset.antisymm (fun x hx => (mem_skeleton.mp hx).1) ?_⟩
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (mem_relabel e K _).mp hx
    have ha' : a ∈ skeleton K := he.symm ▸ ha
    obtain ⟨_, y, hy, hy3, hay⟩ := mem_skeleton.mp ha'
    exact mem_skeleton.mpr ⟨hx, y.map e, (mem_relabel e K _).mpr ⟨y, hy, rfl⟩,
      by simpa using hy3, Multiset.map_le_map hay⟩

omit [Fintype α] [Fintype β] in
private theorem active_relabel (e : α ↪ β) (K : Finset (Multiset α)) :
    activeAxes (relabel e K) = (activeAxes K).map e := by
  ext i
  simp only [activeAxes, mem_biUnion, mem_relabel, Multiset.mem_toFinset, mem_map]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, hi⟩
    obtain ⟨j, hj, he⟩ := Multiset.mem_map.mp hi
    exact ⟨j, ⟨y, hy, hj⟩, he⟩
  · rintro ⟨j, ⟨y, hy, hj⟩, rfl⟩
    exact ⟨y.map e, ⟨y, hy, rfl⟩, Multiset.mem_map_of_mem _ hj⟩

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem forced_relabel (e : α ↪ β) (K : Finset (Multiset α)) :
    forcedQuadratics (relabel e K) = relabel e (forcedQuadratics K) := by
  ext x
  simp only [forcedQuadratics, mem_filter, mem_relabel]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h2⟩
    exact ⟨y, ⟨hy, by simpa using h2⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h2⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by simpa using h2⟩

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem card_relabel (e : α ↪ β) (K : Finset (Multiset α)) :
    (relabel e K).card = K.card := card_map _

private theorem free_card (r : ℕ) (K : Finset (Multiset (Fin r))) :
    (quadratics \ K).card = (r + 1).choose 2 - (forcedQuadratics K).card := by
  rw [card_sdiff, card_quadratics]
  have h : K ∩ quadratics = forcedQuadratics K := by
    ext x
    simp only [mem_inter, mem_quadratics, forcedQuadratics, mem_filter]
  rw [h]

/-- Skeletons with all t axes active, on a minimally labelled support. -/
noncomputable def compressedSkeletons (m t : ℕ) : Finset (Finset (Multiset (Fin t))) :=
  (skeletons m).filter fun K => activeAxes K = univ

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
private theorem relabel_injective (e : α ↪ β) :
    Function.Injective (relabel e : Finset (Multiset α) → Finset (Multiset β)) :=
  map_injective _

omit [Fintype α] [Fintype β] in
private theorem relabel_surjective_support (e : α ↪ β) (K : Finset (Multiset β))
    (h : ∀ i ∈ activeAxes K, i ∈ Set.range e) : ∃ L, relabel e L = K := by
  classical
  have pre (x : ↥K) : ∃ y : Multiset α, y.map e = x.val :=
    exists_relabel_node e x.val fun i hi => h i (mem_biUnion.mpr
      ⟨x.val, x.property, Multiset.mem_toFinset.mpr hi⟩)
  choose f hf using pre
  refine ⟨K.attach.image f, ?_⟩
  ext x
  simp only [mem_relabel, mem_image, mem_attach, true_and]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    rw [hf z]
    exact z.property
  · intro hx
    exact ⟨f ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hf ⟨x, hx⟩⟩

private theorem active_card_le_size (K : Finset (Multiset α)) (hK : IsSkeleton K) :
    (activeAxes K).card ≤ K.card := by
  by_cases h : K.Nonempty
  · exact (activeAxes_lt_card K hK h).le
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [activeAxes]

private theorem support_sum (r m t : ℕ) (S : Finset (Fin r)) (hS : S.card = t) :
    ∑ K ∈ (skeletons m).filter (fun K => activeAxes K = S),
        ((quadratics \ K).card).choose (m - K.card) =
      ∑ K ∈ compressedSkeletons m t, ((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card) := by
  classical
  let e := (S.orderEmbOfFin hS).toEmbedding
  have he : univ.map e = S := S.map_orderEmbOfFin_univ hS
  symm
  apply Finset.sum_bij (fun K _ => relabel e K)
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.mp hK
    obtain ⟨hsk, hcard⟩ := (mem_skeletons m K).mp h1
    exact mem_filter.mpr ⟨(mem_skeletons m _).mpr
      ⟨(relabel_skeleton_iff e K).mpr hsk, by simpa only [card_relabel]⟩,
      by rw [active_relabel, h2, he]⟩
  · intro K hK L hL heq
    exact relabel_injective e heq
  · intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.mp hK
    obtain ⟨hsk, hcard⟩ := (mem_skeletons m K).mp h1
    obtain ⟨L, rfl⟩ := relabel_surjective_support e K (fun i hi => by
      rw [h2, ← he] at hi
      obtain ⟨j, _, hj⟩ := mem_map.mp hi
      exact ⟨j, hj⟩)
    refine ⟨L, mem_filter.mpr ⟨(mem_skeletons m L).mpr
      ⟨(relabel_skeleton_iff e L).mp hsk, by simpa only [card_relabel] using hcard⟩, ?_⟩, rfl⟩
    apply map_injective e
    rwa [← active_relabel, he]
  · intro K hK
    rw [free_card, forced_relabel, card_relabel, card_relabel]

/-- The labelled count, with zero contribution when t is larger than r. The
    outer binomial factor chooses the active axes, and the inner summation
    chooses the skeleton on those axes and its freely adjoined quadratic nodes. -/
theorem labelledCount_formula (r m : ℕ) :
    idealCount r m =
      ∑ t ∈ range (m + 1), r.choose t *
        ∑ K ∈ compressedSkeletons m t,
          ((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card) := by
  classical
  rw [idealCount_sum]
  have hmap : ∀ K ∈ skeletons (α := Fin r) m, activeAxes K ∈ (univ : Finset (Fin r)).powerset := by
    intro K hK
    exact mem_powerset.mpr (subset_univ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  rw [Finset.sum_powerset]
  have hzero : ∀ t ≥ m + 1, ∀ S ∈ (univ : Finset (Fin r)).powersetCard t,
      ∑ K ∈ (skeletons m).filter (fun K => activeAxes K = S),
        ((quadratics \ K).card).choose (m - K.card) = 0 := by
    intro t ht S hS
    apply sum_eq_zero
    intro K hK
    obtain ⟨h1, h2⟩ := mem_filter.mp hK
    obtain ⟨hsk, hcard⟩ := (mem_skeletons m K).mp h1
    have hb := (active_card_le_size K hsk).trans hcard
    rw [h2, (mem_powersetCard.mp hS).2] at hb
    omega
  have hterm (t : ℕ) :
      ∑ S ∈ (univ : Finset (Fin r)).powersetCard t,
          ∑ K ∈ (skeletons m).filter (fun K => activeAxes K = S),
            ((quadratics \ K).card).choose (m - K.card) =
      r.choose t * ∑ K ∈ compressedSkeletons m t,
        ((r + 1).choose 2 - (forcedQuadratics K).card).choose (m - K.card) := by
    rw [sum_congr rfl (fun S hS => support_sum r m t S (mem_powersetCard.mp hS).2)]
    simp [card_powersetCard]
  simp only [card_univ, Fintype.card_fin]
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => t)
  · intro t ht hne
    apply mem_range.mpr
    by_contra hn
    have hz : r.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hz] at hne
  · intros
    assumption
  · intro t ht hne
    refine ⟨t, mem_range.mpr ?_, ?_, rfl⟩
    · by_contra hn
      exact hne (sum_eq_zero fun S hS => hzero t (by omega) S hS)
    · rw [← hterm]
      exact hne
  · intro t ht hne
    symm
    exact hterm t

end D5.S3.Combinatorics.MeeussenHermite
