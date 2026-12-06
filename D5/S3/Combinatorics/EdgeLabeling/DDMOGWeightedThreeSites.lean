/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Eleven-vertex ornaments attached at three sites have minimum arc count ten. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.NineArcExclusion

/-! The eleven-vertex, three-site case of the sparsest ornament question in
arXiv:2606.16001v3, §4. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

open Finset
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group magnitudes positive negative
  group_card_ge_three triple)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open NineArcExclusion (Vertex label permutationWeight signedSum noNineArcSuccessor)

private def permutationOrnament (p : Equiv.Perm Vertex) : Digraph (Vertex ⊕ Fin 2) where
  Adj
    | .inl u, .inl v => p u = v
    | _, _ => False

private def permutationLabel : Vertex ⊕ Fin 2 → ℤ := Sum.elim label (fun v => v.val + 10)

private theorem permutationOrnament_activeWeight (p : Equiv.Perm Vertex) (v : Vertex) :
    weight (permutationOrnament p) permutationLabel (.inl v) = permutationWeight p v := by
  classical
  have incoming (u : Vertex) : p u = v ↔ p.symm v = u := by
    constructor
    · intro hu
      rw [← hu, Equiv.symm_apply_apply]
    · intro hu
      rw [← hu, Equiv.apply_symm_apply]
  have outgoing (u : Vertex) : p v = u ↔ u = p v := eq_comm
  simp [weight, permutationOrnament, permutationLabel, permutationWeight, Fintype.sum_sum_type,
    incoming, outgoing]

private theorem permutationOrnament_isolateWeight (p : Equiv.Perm Vertex) (v : Fin 2) :
    weight (permutationOrnament p) permutationLabel (.inr v) = 0 := by
  classical
  simp [weight, permutationOrnament]

/-- Any order-three DDM base and any permutation on the nine given labels,
extended by isolated labels 10 and 11, fail to give a three-site weighted join. -/
private theorem noNineArcPermutationAttachment {V : Type} [Fintype V] {G : Digraph V} {g : V → ℤ}
    (hg : IsDDMLabeling G g) (order : Fintype.card V = 3) (p : Equiv.Perm Vertex) :
    ¬ UnshiftedAttachment 3 G g (permutationOrnament p) permutationLabel := by
  classical
  intro hj
  obtain ⟨_, _, oriented, admissible, siteBalance, cardSites⟩ := (unshiftedAttachment_iff hg).mp hj
  have noDigons (v : Vertex) : p (p v) ≠ v := by
    intro h
    have first : (permutationOrnament p).Adj (.inl v) (.inl (p v)) := rfl
    exact (asymm_def.mp oriented) first h
  have fixed (v : Vertex) : p v ≠ v := by
    intro hv
    exact noDigons v (by rw [hv, hv])
  have labelInj : ∀ u v : Vertex, label u = label v → u = v := by
    decide +kernel
  have weightNe (v : Vertex) : permutationWeight p v ≠ 0 := by
    intro hv
    have he := labelInj _ _ (sub_eq_zero.mp hv)
    exact noDigons v (by rw [← he, Equiv.apply_symm_apply])
  let w := weight (permutationOrnament p) permutationLabel
  have bound (x : Vertex ⊕ Fin 2) : |w x| ≤ 3 := by
    rcases admissible x with hzero | ⟨a, ha⟩
    · change w x = 0 at hzero
      simp [hzero]
    · change |w x| = g a at ha
      have hga := (hg.1.mapsTo (Set.mem_univ a)).2
      rw [order] at hga
      exact ha ▸ hga
  let sites := (univ.image fun x : Vertex ⊕ Fin 2 => |w x|).erase 0
  have subset : sites ⊆ Icc (1 : ℤ) 3 := by
    intro a ha
    obtain ⟨hne, hmem⟩ := mem_erase.mp ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
    have hnonneg := abs_nonneg (w x)
    exact mem_Icc.mpr ⟨by omega, bound x⟩
  have equalSites : sites = Icc (1 : ℤ) 3 := by
    apply eq_of_subset_of_card_le subset
    rw [show sites.card = 3 from cardSites]
    decide +kernel
  refine noNineArcSuccessor ⟨p, fixed, noDigons, ?_, ?_, ?_⟩
  · intro v
    have hpos : 0 < |permutationWeight p v| := abs_pos.mpr (weightNe v)
    have hle := bound (.inl v)
    change |weight (permutationOrnament p) permutationLabel (.inl v)| ≤ 3 at hle
    rw [permutationOrnament_activeWeight] at hle
    exact ⟨by omega, hle⟩
  · intro a hlo hhi
    have hsite : a ∈ sites := equalSites ▸ mem_Icc.mpr ⟨hlo, hhi⟩
    obtain ⟨_, hmem⟩ := mem_erase.mp hsite
    obtain ⟨x, _, hx⟩ := mem_image.mp hmem
    change |weight (permutationOrnament p) permutationLabel x| = a at hx
    cases x with
    | inl v => exact ⟨v, by simpa only [permutationOrnament_activeWeight] using hx⟩
    | inr v =>
      simp only [permutationOrnament_isolateWeight, abs_zero] at hx
      omega
  · intro a hlo hhi
    have ha : a ∈ Set.Icc (1 : ℤ) (Fintype.card V : ℤ) := by simpa [order] using And.intro hlo hhi
    obtain ⟨v, _, hv⟩ := hg.1.surjOn ha
    have hb := siteBalance v
    simp only [Fintype.sum_sum_type, permutationOrnament_activeWeight,
      permutationOrnament_isolateWeight, hv] at hb
    simpa [permutationLabel, signedSum, show (0 : ℤ) ≠ a by omega, show (0 : ℤ) ≠ -a by omega]
      using hb

local notation "highLabel" => DDMOGThreeNodeOrnaments.label

private theorem highLabelEquiv {W : Type} [Fintype W] {n k : ℕ} {h : W → ℤ}
    (hcard : Fintype.card W = k)
    (hh : Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k))) :
    ∃ e : W ≃ Fin k, ∀ x, h x = (highLabel n e x : ℤ) := by
  have bounds (x : W) := hh.mapsTo (Set.mem_univ x)
  simp only [Set.mem_Icc] at bounds
  let f (x : W) : Fin k := ⟨(h x - n - 1).toNat, by have := bounds x; omega⟩
  have hf (x : W) : (f x).val + (n : ℤ) + 1 = h x := by
    have := bounds x
    change ((h x - n - 1).toNat : ℤ) + n + 1 = h x
    omega
  have hinj : Function.Injective f := by
    intro x y e
    exact hh.injOn (Set.mem_univ x) (Set.mem_univ y)
      ((hf x).symm.trans ((congrArg (fun i : Fin k => (i.val : ℤ) + n + 1) e).trans (hf y)))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simpa using hcard⟩
  refine ⟨Equiv.ofBijective f hbij, fun x => ?_⟩
  change h x = ((n + (f x).val + 1 : ℕ) : ℤ)
  push_cast
  have := hf x
  omega

private theorem card_magnitudes {W : Type} [Fintype W] (w : W → ℤ) :
    ((magnitudes w).erase 0).card = ((univ.image fun x => |w x|).erase 0).card := by
  have himage : (((magnitudes w).erase 0).image (fun a : ℕ => (a : ℤ))) =
      (univ.image fun x => |w x|).erase 0 := by
    ext a
    simp only [mem_image, mem_erase, magnitudes, mem_univ, true_and]
    constructor
    · rintro ⟨b, ⟨hb, x, rfl⟩, rfl⟩
      exact ⟨by exact_mod_cast hb, x, (Int.natCast_natAbs _).symm⟩
    · rintro ⟨ha, x, rfl⟩
      refine ⟨(w x).natAbs, ⟨?_, x, rfl⟩, Int.natCast_natAbs _⟩
      exact fun e => ha (by simp [← Int.natCast_natAbs, e])
  rw [← himage, card_image_of_injective]
  intro a b hab
  change (a : ℤ) = (b : ℤ) at hab
  exact_mod_cast hab

private theorem attachmentBalanced {V W : Type} [Fintype V] [Fintype W] {k : ℕ}
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 3 G g H h)
    (e : W ≃ Fin k) (he : ∀ x, h x = (highLabel (Fintype.card V) e x : ℤ)) :
    Balanced (Fintype.card V) e (weight H h) ∧
    (∀ x, (weight H h x).natAbs ≤ Fintype.card V) ∧
    ((magnitudes (weight H h)).erase 0).card = 3 := by
  obtain ⟨_, _, _, hfit, hbal, hcard⟩ := (unshiftedAttachment_iff hg).mp ha
  have fit (x : W) : (weight H h x).natAbs ≤ Fintype.card V := by
    rcases hfit x with hz | ⟨v, hv⟩
    · simp [hz]
    · have hle := (hg.1.mapsTo (Set.mem_univ v)).2
      rw [← hv, ← Int.natCast_natAbs] at hle
      exact_mod_cast hle
  refine ⟨?_, fit, (card_magnitudes _).trans hcard⟩
  intro a ha
  by_cases hz : a = 0
  · subst a
    simp [positive, negative]
  obtain ⟨x, _, hxa⟩ := mem_image.mp ha
  have ah : a ≤ Fintype.card V := hxa ▸ fit x
  obtain ⟨v, _, hv⟩ := hg.1.surjOn
    (show (a : ℤ) ∈ Set.Icc 1 (Fintype.card V : ℤ) from ⟨by omega, by exact_mod_cast ah⟩)
  have heq := hbal v
  rw [hv] at heq
  simp_rw [he] at heq
  exact_mod_cast (show ((∑ x ∈ positive (weight H h) a, highLabel (Fintype.card V) e x : ℕ) : ℤ) =
      ((∑ x ∈ negative (weight H h) a, highLabel (Fintype.card V) e x : ℕ) : ℤ) by
    simpa [positive, negative, sum_filter] using heq)

open Classical in
private noncomputable def active {W : Type} [Fintype W] (w : W → ℤ) : Finset W :=
  univ.filter fun x => w x ≠ 0

private theorem mem_active {W : Type} [Fintype W] (w : W → ℤ) (x : W) :
    x ∈ active w ↔ w x ≠ 0 := by simp [active]

private theorem active_card_sum {W : Type} [Fintype W] (w : W → ℤ) :
    (active w).card = ∑ a ∈ (magnitudes w).erase 0, (group w a).card := by
  classical
  have maps (x : W) (hx : x ∈ active w) : (w x).natAbs ∈ (magnitudes w).erase 0 :=
    mem_erase.mpr ⟨by simpa using (mem_active w x).mp hx, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  have fiber (a : ℕ) (ha : a ∈ (magnitudes w).erase 0) :
      (active w).filter (fun x => (w x).natAbs = a) = group w a := by
    ext x
    simp only [mem_filter, mem_active, DDMOGThreeNodeOrnaments.group, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨fun hz => (mem_erase.mp ha).1 (by simpa [hz] using h.symm), h⟩⟩
  simp only [card_eq_sum_ones]
  rw [← sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))]
  exact sum_congr rfl (fun a ha => by rw [fiber a ha])

private theorem baseOrder_ge_three {W : Type} [Fintype W] {w : W → ℤ} {n : ℕ}
    (fit : ∀ x, (w x).natAbs ≤ n) (sites : ((magnitudes w).erase 0).card = 3) :
    3 ≤ n := by
  have hs : (magnitudes w).erase 0 ⊆ Icc 1 n := by
    intro a ha
    obtain ⟨ha0, ham⟩ := mem_erase.mp ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ham
    exact mem_Icc.mpr ⟨by omega, fit x⟩
  have h := card_le_card hs
  simpa [sites, Nat.card_Icc] using h

private theorem active_card_ge_nine {W : Type} [Fintype W] {w : W → ℤ} {n k : ℕ}
    (e : W ≃ Fin k) (bal : Balanced n e w) (sites : ((magnitudes w).erase 0).card = 3) :
    9 ≤ (active w).card := by
  rw [active_card_sum]
  calc
    9 = ∑ _a ∈ (magnitudes w).erase 0, (3 : ℕ) := by simp [sites]
    _ ≤ ∑ a ∈ (magnitudes w).erase 0, (group w a).card := by
      apply sum_le_sum
      intro a ha
      exact group_card_ge_three e w bal (mem_erase.mp ha).2 (by have := (mem_erase.mp ha).1; omega)

private theorem groups_card_eq_three {W : Type} [Fintype W] {w : W → ℤ} {n k : ℕ}
    (e : W ≃ Fin k) (bal : Balanced n e w) (sites : ((magnitudes w).erase 0).card = 3)
    (budget : (active w).card ≤ 9) :
    ∀ a ∈ (magnitudes w).erase 0, (group w a).card = 3 := by
  classical
  intro a ha
  let S := (magnitudes w).erase 0
  have lower (b : ℕ) (hb : b ∈ S) : 3 ≤ (group w b).card :=
    group_card_ge_three e w bal (mem_erase.mp hb).2 (by have := (mem_erase.mp hb).1; omega)
  apply le_antisymm _ (lower a ha)
  by_contra! h
  have inc := sum_lt_sum (f := fun _ : ℕ => (3 : ℕ)) (g := fun b => (group w b).card)
    (fun b hb => lower b hb) ⟨a, ha, h⟩
  rw [← active_card_sum] at inc
  change ∑ _b ∈ (magnitudes w).erase 0, (3 : ℕ) < _ at inc
  simp [sites] at inc
  omega

open Classical in
private noncomputable def outNeighbors {W : Type} [Fintype W] (H : Digraph W) (x : W) : Finset W :=
  univ.filter (H.Adj x)

open Classical in
private noncomputable def inNeighbors {W : Type} [Fintype W] (H : Digraph W) (x : W) : Finset W :=
  univ.filter fun y => H.Adj y x

private theorem weight_eq_neighbor_sums {W : Type} [Fintype W] (H : Digraph W) (h : W → ℤ) (x : W) :
    weight H h x = (∑ y ∈ inNeighbors H x, h y) - ∑ y ∈ outNeighbors H x, h y := by
  simp [weight, inNeighbors, outNeighbors, sum_filter]

private theorem sum_outDegrees {W : Type} [Fintype W] (H : Digraph W) :
    (∑ x, (outNeighbors H x).card) = edgeCount H := by
  classical
  rw [edgeCount, Fintype.card_subtype]
  simp only [outNeighbors, card_filter, Fintype.sum_prod_type]

private theorem sum_inDegrees {W : Type} [Fintype W] (H : Digraph W) :
    (∑ x, (inNeighbors H x).card) = edgeCount H := by
  classical
  rw [← sum_outDegrees H]
  simp only [inNeighbors, outNeighbors, card_filter]
  exact sum_comm

private theorem active_has_neighbors {W : Type} [Fintype W] {H : Digraph W} {h : W → ℤ}
    {n : ℕ} (bounds : ∀ x, (n : ℤ) + 1 ≤ h x ∧ h x ≤ (n : ℤ) + 11)
    (fit : ∀ x, (weight H h x).natAbs ≤ n) {x : W} (hx : weight H h x ≠ 0) :
    (outNeighbors H x).Nonempty ∧ (inNeighbors H x).Nonempty := by
  classical
  have hsmall : |weight H h x| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have small := abs_le.mp hsmall
  have sum_lower (s : Finset W) (hs : s.Nonempty) : (n : ℤ) + 1 ≤ ∑ y ∈ s, h y := by
    obtain ⟨y, hy⟩ := hs
    exact (bounds y).1.trans (single_le_sum (fun v _ => by have := (bounds v).1; omega) hy)
  have either (s t : Finset W) (ht : t = ∅) (hne : ∑ y ∈ s, h y ≠ 0)
      (upper : (∑ y ∈ s, h y) - ∑ y ∈ t, h y ≤ n) : False := by
    have hs : s.Nonempty := nonempty_iff_ne_empty.mpr (fun hz => hne (by simp [hz]))
    have := sum_lower s hs
    simp [ht] at upper
    omega
  rw [weight_eq_neighbor_sums] at small hx
  constructor
  · by_contra! hEmpty
    exact either _ _ hEmpty (by simpa [hEmpty] using hx) small.2
  · by_contra! hEmpty
    exact either _ _ hEmpty (by simpa [hEmpty] using hx) (by omega)

private theorem arcBudget {W : Type} [Fintype W] {H : Digraph W} {h : W → ℤ}
    {n : ℕ} (bounds : ∀ x, (n : ℤ) + 1 ≤ h x ∧ h x ≤ (n : ℤ) + 11)
    (fit : ∀ x, (weight H h x).natAbs ≤ n) :
    (active (weight H h)).card ≤ edgeCount H := by
  classical
  rw [← sum_outDegrees H, active, card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · exact card_pos.mpr (active_has_neighbors bounds fit hx).1
  · exact Nat.zero_le _

private theorem lowBudgetStructure {W : Type} [Fintype W] {H : Digraph W} {h : W → ℤ}
    {n : ℕ} (bounds : ∀ x, (n : ℤ) + 1 ≤ h x ∧ h x ≤ (n : ℤ) + 11)
    (fit : ∀ x, (weight H h x).natAbs ≤ n)
    (many : 9 ≤ (active (weight H h)).card) (few : edgeCount H ≤ 9) :
    edgeCount H = 9 ∧ (active (weight H h)).card = 9 ∧
    (∀ x, weight H h x ≠ 0 → (∃! y, H.Adj x y) ∧ (∃! y, H.Adj y x)) ∧
    (∀ x y, H.Adj x y → weight H h x ≠ 0 ∧ weight H h y ≠ 0) ∧
    (∀ x, weight H h x = 0 ↔ ∀ y, ¬H.Adj x y ∧ ¬H.Adj y x) := by
  classical
  have hle := arcBudget bounds fit
  have hedges : edgeCount H = 9 := by omega
  have hactive : (active (weight H h)).card = 9 := by omega
  let indicator (x : W) : ℕ := if weight H h x ≠ 0 then 1 else 0
  have hisum : ∑ x, indicator x = 9 := by
    simpa only [indicator, ← sum_filter, ← card_eq_sum_ones, active] using hactive
  have exactDegree (neighbors : W → Finset W)
      (nn : ∀ x, weight H h x ≠ 0 → (neighbors x).Nonempty)
      (total : ∑ x, (neighbors x).card = edgeCount H) (x : W) :
      (neighbors x).card = indicator x := by
    have le (y : W) : indicator y ≤ (neighbors y).card := by
      unfold indicator
      split_ifs with hy
      · exact card_pos.mpr (nn y hy)
      · exact Nat.zero_le _
    apply le_antisymm _ (le x)
    by_contra! h
    have := sum_lt_sum (fun y _ => le y) ⟨x, mem_univ x, h⟩
    omega
  have out := exactDegree (outNeighbors H)
    (fun _ hx => (active_has_neighbors bounds fit hx).1) (sum_outDegrees H)
  have inc := exactDegree (inNeighbors H)
    (fun _ hx => (active_has_neighbors bounds fit hx).2) (sum_inDegrees H)
  have uniqueEnds (x : W) (hx : weight H h x ≠ 0) :
      (∃! y, H.Adj x y) ∧ (∃! y, H.Adj y x) := by
    obtain ⟨y, hy⟩ := card_eq_one.mp (by simpa [indicator, hx] using out x)
    obtain ⟨z, hz⟩ := card_eq_one.mp (by simpa [indicator, hx] using inc x)
    have hout (v : W) : H.Adj x v ↔ v = y := by
      simpa [outNeighbors] using (iff_of_eq (congrArg (fun s : Finset W => v ∈ s) hy))
    have hin (v : W) : H.Adj v x ↔ v = z := by
      simpa [inNeighbors] using (iff_of_eq (congrArg (fun s : Finset W => v ∈ s) hz))
    exact ⟨⟨y, (hout y).mpr rfl, fun v => (hout v).mp⟩,
      ⟨z, (hin z).mpr rfl, fun v => (hin v).mp⟩⟩
  have endsActive (x y : W) (hxy : H.Adj x y) : weight H h x ≠ 0 ∧ weight H h y ≠ 0 := by
    have p : 0 < (outNeighbors H x).card := card_pos.mpr ⟨y, by simp [outNeighbors, hxy]⟩
    have q : 0 < (inNeighbors H y).card := card_pos.mpr ⟨x, by simp [inNeighbors, hxy]⟩
    rw [out x] at p
    rw [inc y] at q
    exact ⟨fun hz => by simp [indicator, hz] at p, fun hz => by simp [indicator, hz] at q⟩
  refine ⟨hedges, hactive, uniqueEnds, endsActive, fun x => ⟨?_, ?_⟩⟩
  · exact fun hz y => ⟨fun arc => (endsActive x y arc).1 hz, fun arc => (endsActive y x arc).2 hz⟩
  · intro isolated
    by_contra hz
    obtain ⟨y, arc, _⟩ := (uniqueEnds x hz).1
    exact (isolated y).1 arc

/-- The smaller six labels must balance the larger three in aggregate. -/
private theorem six_eq_three {n : ℕ} (hn : 3 ≤ n) {L U : Finset ℤ}
    (hL : L.card = 6) (hU : U.card = 3)
    (lo : ∀ x ∈ L, (n : ℤ) + 1 ≤ x) (hi : ∀ x ∈ U, x ≤ (n : ℤ) + 11)
    (hsum : ∑ x ∈ L, x = ∑ x ∈ U, x) :
    n = 3 ∧ L = {4, 5, 6, 7, 8, 9} ∧ U = {12, 13, 14} := by
  classical
  let l := L.orderEmbOfFin hL
  let u := U.orderEmbOfFin hU
  have el : univ.image l = L := L.image_orderEmbOfFin_univ hL
  have eu : univ.image u = U := U.image_orderEmbOfFin_univ hU
  have hlow := lo (l 0) (L.orderEmbOfFin_mem hL 0)
  have hhigh := hi (u 2) (U.orderEmbOfFin_mem hU 2)
  have stepsL : ∀ i j : Fin 6, i < j → l i < l j := fun _ _ h => l.strictMono h
  have stepsU : ∀ i j : Fin 3, i < j → u i < u j := fun _ _ h => u.strictMono h
  have l01 := stepsL 0 1 (by decide)
  have l12 := stepsL 1 2 (by decide)
  have l23 := stepsL 2 3 (by decide)
  have l34 := stepsL 3 4 (by decide)
  have l45 := stepsL 4 5 (by decide)
  have u01 := stepsU 0 1 (by decide)
  have u12 := stepsU 1 2 (by decide)
  rw [← el, ← eu, sum_image (f := fun x : ℤ => x) (g := l) (fun _ _ _ _ h => l.injective h),
    sum_image (f := fun x : ℤ => x) (g := u) (fun _ _ _ _ h => u.injective h)] at hsum
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  change l 0 + (l 1 + (l 2 + (l 3 + (l 4 + l 5)))) = u 0 + (u 1 + u 2) at hsum
  have exactOrder : n = 3 := by omega
  have exactL : l 0 = 4 ∧ l 1 = 5 ∧ l 2 = 6 ∧ l 3 = 7 ∧ l 4 = 8 ∧ l 5 = 9 :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have exactU : u 0 = 12 ∧ u 1 = 13 ∧ u 2 = 14 := ⟨by omega, by omega, by omega⟩
  refine ⟨exactOrder, eq_of_subset_of_card_le ?_ ?_, eq_of_subset_of_card_le ?_ ?_⟩
  · rw [← el]
    rintro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := exactL
    fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · rw [hL]
    decide +kernel
  · rw [← eu]
    rintro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨h0, h1, h2⟩ := exactU
    fin_cases i <;> simp [h0, h1, h2]
  · rw [hU]
    decide +kernel

namespace OrderBounds

export DDMOGWeightedThreeSites
  (highLabelEquiv attachmentBalanced active mem_active baseOrder_ge_three
   active_card_ge_nine groups_card_eq_three six_eq_three)

end OrderBounds

/-- Three occupied triples among eleven consecutive high labels force this sparse support. -/
private theorem exactActiveLabels {W : Type} [Fintype W] {n : ℕ} {w : W → ℤ} {h : W → ℤ}
    (e : W ≃ Fin 11) (he : ∀ x, h x = (highLabel n e x : ℤ))
    (bal : Balanced n e w) (fit : ∀ x, (w x).natAbs ≤ n)
    (sites : ((magnitudes w).erase 0).card = 3) (budget : (active w).card ≤ 9) :
    n = 3 ∧ ∀ x, w x ≠ 0 ↔ h x ∈ ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ) := by
  classical
  let S := (magnitudes w).erase 0
  let site : Fin 3 ≃ S := (Finset.equivFinOfCardEq sites).symm
  have chosen (i : Fin 3) := (site i).property
  have ofGroup {i : Fin 3} {x : W} (hx : x ∈ group w (site i).val) :
      (w x).natAbs = (site i).val := (mem_filter.mp hx).2
  have siteEq {i j : Fin 3} {x : W}
      (hi : x ∈ group w (site i).val) (hj : x ∈ group w (site j).val) : i = j :=
    site.injective (Subtype.ext ((ofGroup hi).symm.trans (ofGroup hj)))
  have nonzero {i : Fin 3} {x : W} (hx : x ∈ group w (site i).val) : w x ≠ 0 := by
    intro hz
    exact (mem_erase.mp (chosen i)).1 (by simpa [hz] using (ofGroup hx).symm)
  have triples (i : Fin 3) := triple e w bal (mem_erase.mp (chosen i)).2
    (by have := (mem_erase.mp (chosen i)).1; omega) (groups_card_eq_three e bal sites budget _ (chosen i))
  choose a b c ha hb hc hab hadd _ using triples
  have addH (i : Fin 3) : h (a i) + h (b i) = h (c i) := by
    simp only [he]
    exact_mod_cast hadd i
  have bounds (x : W) : (n : ℤ) + 1 ≤ h x ∧ h x ≤ (n : ℤ) + 11 := by
    have ht := (e x).isLt
    rw [he, DDMOGThreeNodeOrnaments.label]
    push_cast
    omega
  have hInj : Function.Injective h := by
    intro x y hxy
    apply e.injective
    apply Fin.ext
    simp only [he, DDMOGThreeNodeOrnaments.label, Nat.cast_add] at hxy
    omega
  let operands : Fin 3 ⊕ Fin 3 → W := Sum.elim a b
  have injOperands : Function.Injective operands := by
    rintro (i | i) (j | j) heq
    · change a i = a j at heq
      exact congrArg Sum.inl (siteEq (ha i) (heq.symm ▸ ha j))
    · change a i = b j at heq
      have hij := siteEq (ha i) (heq.symm ▸ hb j)
      exact (hab i (by simpa only [hij] using heq)).elim
    · change b i = a j at heq
      have hij := siteEq (hb i) (heq.symm ▸ ha j)
      exact (hab i (by simpa only [hij] using heq.symm)).elim
    · change b i = b j at heq
      exact congrArg Sum.inr (siteEq (hb i) (heq.symm ▸ hb j))
  have injSingletons : Function.Injective c := fun i j heq =>
    siteEq (hc i) (heq.symm ▸ hc j)
  let L := univ.image (h ∘ operands)
  let U := univ.image (h ∘ c)
  have hL : L.card = 6 := by
    simp [L, card_image_of_injective _ (hInj.comp injOperands)]
  have hU : U.card = 3 := by
    simp [U, card_image_of_injective _ (hInj.comp injSingletons)]
  have lo : ∀ x ∈ L, (n : ℤ) + 1 ≤ x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (bounds (operands v)).1
  have hi : ∀ x ∈ U, x ≤ (n : ℤ) + 11 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (bounds (c v)).2
  have hsum : ∑ x ∈ L, x = ∑ x ∈ U, x := by
    unfold L U
    rw [sum_image (f := fun x : ℤ => x) (g := h ∘ operands) (fun _ _ _ _ e => hInj.comp injOperands e),
      sum_image (f := fun x : ℤ => x) (g := h ∘ c) (fun _ _ _ _ e => hInj.comp injSingletons e)]
    simp only [Fintype.sum_sum_type, Function.comp_apply, operands, Sum.elim_inl, Sum.elim_inr,
      ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => addH i)
  obtain ⟨hn, hL_eq, hU_eq⟩ := six_eq_three (baseOrder_ge_three fit sites) hL hU lo hi hsum
  have hUnion : L ∪ U = ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ) := by
    rw [hL_eq, hU_eq]
    decide +kernel
  have allChosen : L ∪ U ⊆ (active w).image h := by
    intro z hz
    rcases mem_union.mp hz with hl | hu
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hl
      cases v with
      | inl i => exact mem_image.mpr ⟨a i, (mem_active w _).mpr (nonzero (ha i)), rfl⟩
      | inr i => exact mem_image.mpr ⟨b i, (mem_active w _).mpr (nonzero (hb i)), rfl⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨c i, (mem_active w _).mpr (nonzero (hc i)), rfl⟩
  have image_eq : L ∪ U = (active w).image h := by
    apply eq_of_subset_of_card_le allChosen
    rw [card_image_of_injective _ hInj, hUnion,
      show ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ).card = 9 by decide +kernel]
    exact budget
  refine ⟨hn, fun x => ?_⟩
  rw [← hUnion, image_eq]
  exact ⟨fun hx => mem_image.mpr ⟨x, (mem_active w x).mpr hx, rfl⟩, fun hx => by
    obtain ⟨y, hy, hyx⟩ := mem_image.mp hx
    exact (mem_active w x).mp (hInj hyx ▸ hy)⟩

private theorem reindexAttachment {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    {K : Digraph X} {k : X → ℤ}
    (hg : IsDDMLabeling G g) (e : X ≃ W)
    (adj : ∀ x y, K.Adj x y ↔ H.Adj (e x) (e y))
    (labels : ∀ x, k x = h (e x)) :
    UnshiftedAttachment s G g H h → UnshiftedAttachment s G g K k := by
  classical
  intro ha
  obtain ⟨labelRange, baseOrient, orient, fit, balance, sites⟩ := (unshiftedAttachment_iff hg).mp ha
  have sum_reindex (f : W → ℤ) : (∑ x : X, f (e x)) = ∑ y : W, f y := e.sum_comp f
  have weights (x : X) : weight K k x = weight H h (e x) := by
    simp only [weight, Set.mem_ofPred_eq, adj, labels]
    rw [sum_reindex (fun y => if H.Adj y (e x) then h y else 0),
      sum_reindex (fun y => if H.Adj (e x) y then h y else 0)]
  apply (unshiftedAttachment_iff hg).mpr
  refine ⟨?_, baseOrient, asymm_def.mpr (fun x y hxy hyx =>
    asymm_def.mp orient ((adj x y).mp hxy) ((adj y x).mp hyx)), ?_, ?_, ?_⟩
  · rw [Fintype.card_congr e]
    refine ⟨fun x _ => labels x ▸ labelRange.mapsTo (Set.mem_univ (e x)), ?_, ?_⟩
    · intro x _ y _ heq
      apply e.injective
      exact labelRange.injOn (Set.mem_univ _) (Set.mem_univ _) (by simpa only [labels] using heq)
    · intro z hz
      obtain ⟨y, _, hy⟩ := labelRange.surjOn hz
      exact ⟨e.symm y, Set.mem_univ _, by simpa only [labels, e.apply_symm_apply] using hy⟩
  · intro x
    rw [weights]
    exact fit (e x)
  · intro v
    simp only [weights, labels]
    rw [sum_reindex (fun y => if weight H h y = g v then h y else 0),
      sum_reindex (fun y => if weight H h y = -g v then h y else 0)]
    exact balance v
  · have image_eq : (univ.image fun x => |weight K k x|) =
        (univ.image fun y => |weight H h y|) := by
      ext a
      simp only [mem_image, mem_univ, true_and, weights]
      exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨y, hy⟩ =>
        ⟨e.symm y, by simpa only [e.apply_symm_apply] using hy⟩⟩
    rwa [image_eq]

private theorem permutationReindexing {W : Type} [Fintype W] {H : Digraph W} {h : W → ℤ}
    (hW : Fintype.card W = 11)
    (hh : Set.BijOn h Set.univ (Set.Icc (4 : ℤ) 14))
    (support : ∀ x, weight H h x ≠ 0 ↔ h x ∈ ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ))
    (uniqueEnds : ∀ x, weight H h x ≠ 0 → (∃! y, H.Adj x y) ∧ (∃! y, H.Adj y x))
    (endsActive : ∀ x y, H.Adj x y → weight H h x ≠ 0 ∧ weight H h y ≠ 0) :
    ∃ (p : Equiv.Perm Vertex) (e : (Vertex ⊕ Fin 2) ≃ W),
      (∀ x, permutationLabel x = h (e x)) ∧
      ∀ x y, (permutationOrnament p).Adj x y ↔ H.Adj (e x) (e y) := by
  classical
  have labelsInRange : ∀ x, 4 ≤ permutationLabel x ∧ permutationLabel x ≤ 14 := by decide +kernel
  have labelsInjective : ∀ x y, permutationLabel x = permutationLabel y → x = y := by decide +kernel
  have hasLabel (x : Vertex ⊕ Fin 2) : ∃ y, permutationLabel x = h y := by
    obtain ⟨y, _, hy⟩ := hh.surjOn (labelsInRange x)
    exact ⟨y, hy.symm⟩
  choose f hf using hasLabel
  have fInj : Function.Injective f := by
    intro x y heq
    apply labelsInjective
    rw [hf x, hf y, heq]
  have fBij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨fInj, by simp [hW, Vertex]⟩
  let e := Equiv.ofBijective f fBij
  have labels (x : Vertex ⊕ Fin 2) : permutationLabel x = h (e x) := hf x
  have activeLeft (x : Vertex) : weight H h (e (.inl x)) ≠ 0 := by
    apply (support _).mpr
    rw [← labels]
    exact (show ∀ v : Vertex, permutationLabel (.inl v) ∈
      ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ) by decide +kernel) x
  have inactiveRight (x : Fin 2) : ¬ weight H h (e (.inr x)) ≠ 0 := by
    rw [support, ← labels]
    exact (show ∀ v : Fin 2, permutationLabel (.inr v) ∉
      ({4, 5, 6, 7, 8, 9, 12, 13, 14} : Finset ℤ) by decide +kernel) x
  have successor (x : Vertex) : ∃ y : Vertex, H.Adj (e (.inl x)) (e (.inl y)) := by
    obtain ⟨z, hz, _⟩ := (uniqueEnds _ (activeLeft x)).1
    have hz' : H.Adj (e (.inl x)) (e (e.symm z)) := by simpa only [e.apply_symm_apply] using hz
    cases h : e.symm z with
    | inl y => exact ⟨y, h ▸ hz'⟩
    | inr y =>
      rw [h] at hz'
      exact (inactiveRight y (endsActive _ _ hz').2).elim
  choose next edgeNext using successor
  have nextInj : Function.Injective next := by
    intro x y heq
    have ex := edgeNext x
    have ey := edgeNext y
    rw [← heq] at ey
    obtain ⟨z, _, unique⟩ := (uniqueEnds _ (activeLeft (next x))).2
    exact Sum.inl.inj (e.injective ((unique _ ex).trans (unique _ ey).symm))
  let p : Equiv.Perm Vertex := Equiv.ofBijective next (Finite.injective_iff_bijective.mp nextInj)
  refine ⟨p, e, labels, ?_⟩
  rintro (x | x) (y | y)
  · change next x = y ↔ H.Adj (e (.inl x)) (e (.inl y))
    refine ⟨fun heq => heq ▸ edgeNext x, fun hed => ?_⟩
    obtain ⟨z, _, unique⟩ := (uniqueEnds _ (activeLeft x)).1
    exact Sum.inl.inj (e.injective ((unique _ (edgeNext x)).trans (unique _ hed).symm))
  · exact iff_false_intro (fun hed => inactiveRight y (endsActive _ _ hed).2) |>.symm
  · exact iff_false_intro (fun hed => inactiveRight x (endsActive _ _ hed).1) |>.symm
  · exact iff_false_intro (fun hed => inactiveRight x (endsActive _ _ hed).1) |>.symm

/-- Every three-site unshifted attachment on eleven ornament vertices uses at least ten arcs. -/
theorem edgeCount_ge_ten {V W : Type} [Fintype V] [Fintype W]
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (hW : Fintype.card W = 11)
    (ha : UnshiftedAttachment 3 G g H h) :
    10 ≤ edgeCount H := by
  classical
  by_contra! few
  have hh := ((unshiftedAttachment_iff hg).mp ha).1
  rw [hW] at hh
  obtain ⟨offset, he⟩ := highLabelEquiv hW hh
  obtain ⟨bal, fit, sites⟩ := attachmentBalanced hg ha offset he
  obtain ⟨_, cardActive, uniqueEnds, endsActive, _⟩ :=
    lowBudgetStructure (fun x => hh.mapsTo (Set.mem_univ x)) fit
      (active_card_ge_nine offset bal sites) (by omega)
  obtain ⟨order, support⟩ := exactActiveLabels offset he bal fit sites cardActive.le
  obtain ⟨p, e, labels, adj⟩ := permutationReindexing hW (by simpa [order] using hh)
    support uniqueEnds endsActive
  exact noNineArcPermutationAttachment hg order p (reindexAttachment hg e adj labels ha)

/-- Possible internal arc counts over all finite bases and eleven-vertex ornaments. -/
def arcCounts : Set ℕ := {m | ∃ (V W : Type) (fV : Fintype V) (fW : Fintype W),
  letI := fV
  letI := fW
  ∃ (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ),
    IsDDMLabeling G g ∧ Fintype.card W = 11 ∧ UnshiftedAttachment 3 G g H h ∧ edgeCount H = m}

theorem minimum_ten : IsLeast arcCounts 10 := by
  constructor
  · let witnessArcs : Finset (Fin 11 × Fin 11) :=
      {(0, 1), (0, 4), (1, 2), (2, 4), (3, 10), (4, 9), (5, 8), (8, 3), (9, 5), (10, 0)}
    let witness : Digraph (Fin 11) := ⟨fun v u => (v, u) ∈ witnessArcs⟩
    let witnessLabel (v : Fin 11) : ℤ := v.val + 4
    let baseLabel (v : Fin 3) : ℤ := v.val + 1
    let weights : Fin 11 → ℤ := ![1, -2, -3, -2, -3, 1, 0, 0, 2, -1, 3]
    let siteSums : Fin 3 → ℤ := ![13, 12, 14]
    have hcount : edgeCount witness = 10 := by
      classical
      unfold edgeCount
      dsimp only [witness]
      rw [Fintype.card_subtype]
      decide +kernel
    have hbase : IsDDMLabeling (⊥ : Digraph (Fin 3)) baseLabel :=
      DDMOGThreeNodeOrnaments.edgeless_ddm 3
    have horiented : Std.Asymm (⊥ : Digraph (Fin 3)).Adj := asymm_def.mpr (by simp)
    have hwitnessOriented : Std.Asymm witness.Adj := by
      apply asymm_def.mpr
      dsimp only [witness]
      decide +kernel
    have hinternal (v : Fin 11) : weight witness witnessLabel v = weights v := by
      fin_cases v <;>
        norm_num [weight, witness, witnessArcs, witnessLabel, weights, Fin.sum_univ_succ]
    have hlabels : Set.BijOn witnessLabel Set.univ
        (Set.Icc ((Fintype.card (Fin 3) : ℤ) + 1)
          ((Fintype.card (Fin 3) : ℤ) + Fintype.card (Fin 11))) := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      refine ⟨?_, ?_, ?_⟩
      · intro x _
        have := x.isLt
        simp only [Set.mem_Icc, witnessLabel]
        omega
      · intro x _ y _ he
        apply Fin.ext
        simp only [witnessLabel] at he
        omega
      · intro y hy
        simp only [Set.mem_Icc] at hy
        refine ⟨⟨(y - 4).toNat, by omega⟩, Set.mem_univ _, ?_⟩
        simp only [witnessLabel]
        omega
    have hweights : ∀ x, weight witness witnessLabel x = 0 ∨
        ∃ v, |weight witness witnessLabel x| = baseLabel v := by
      simp only [hinternal]
      decide +kernel
    have hbalance : ∀ a : Fin 3,
        (∑ v : Fin 11, if weight witness witnessLabel v = baseLabel a then witnessLabel v else 0)
          = siteSums a ∧
        (∑ v : Fin 11, if weight witness witnessLabel v = -baseLabel a then witnessLabel v else 0)
          = siteSums a := by
      simp only [hinternal]
      decide +kernel
    refine ⟨Fin 3, Fin 11, inferInstance, inferInstance, ⊥, baseLabel, witness, witnessLabel,
      hbase, Fintype.card_fin 11, (unshiftedAttachment_iff hbase).mpr ?_, hcount⟩
    refine ⟨hlabels, horiented, hwitnessOriented, hweights, ?_, ?_⟩
    · intro a
      exact (hbalance a).1.trans (hbalance a).2.symm
    · simp only [hinternal]
      decide +kernel
  · intro m hm
    obtain ⟨V, W, fV, fW, G, g, H, h, hg, hW, ha, hm⟩ := hm
    let := fV
    let := fW
    exact hm ▸ edgeCount_ge_ten hg hW ha

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
