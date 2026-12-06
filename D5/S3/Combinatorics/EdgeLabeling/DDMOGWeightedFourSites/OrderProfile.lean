/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile.four_sites_order_profile; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/OrderProfile.check_order_thirteen
   digest: Exact internal arc minima at every order for the original four-site ornament. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion

/-! The original unshifted four-site case of Aceska et al.,
[arXiv:2611.10196v1](https://arxiv.org/abs/2611.10196v1), Question 1.11. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group positive negative magnitudes sum_label_group
  sum_groups group_card_ge_three edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedTwoSites.AttachmentBalance (balances)
open DDMOGWeightedThreeSites.OrderBounds (active mem_active active_card_sum card_magnitudes
  highLabelEquiv inNeighbors outNeighbors weight_eq_neighbor_sums)
open DDMOGWeightedThreeSites.Threshold.ActiveVertices (signed_triple)
open DDMOGWeightedThreeSites.Threshold.CoreData (label label_bijOn)
open DDMOGWeightedThreeSites.Threshold (pad pad_attachment)
open Saturation (degree_saturation)
open private signedSites signedSite_mem from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold

open private label_injective from D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

section Packing

open Classical

private theorem sum_minimum (s : Finset ℕ) (m : ℕ) (lower : ∀ x ∈ s, m ≤ x) :
    let r := Ico m (m + s.card)
    (∑ x ∈ r, x) ≤ ∑ x ∈ s, x ∧
      ((∑ x ∈ r, x) = ∑ x ∈ s, x → s = r) := by
  let r := Ico m (m + s.card)
  let cutoff := m + s.card
  have card_r : r.card = s.card := by simp [r, Nat.card_Ico]
  have same_card := card_sdiff_comm card_r
  have lt_cut (x : ℕ) (hx : x ∈ r \ s) : x < cutoff := (mem_Ico.mp (mem_sdiff.mp hx).1).2
  have ge_cut (x : ℕ) (hx : x ∈ s \ r) : cutoff ≤ x := by
    obtain ⟨hs, hr⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun h => hr (mem_Ico.mpr ⟨lower x hs, h⟩)
  have sum_r := sum_sdiff (f := id) (inter_subset_left : r ∩ s ⊆ r)
  have sum_s := sum_sdiff (f := id) (inter_subset_right : r ∩ s ⊆ s)
  have diff_r : r \ (r ∩ s) = r \ s := by ext x; simp
  have diff_s : s \ (r ∩ s) = s \ r := by ext x; simp
  rw [diff_r] at sum_r
  rw [diff_s] at sum_s
  have sup : (∑ x ∈ r \ s, x) ≤ (r \ s).card * cutoff := by
    simpa using sum_le_sum (fun x hx => (lt_cut x hx).le)
  have inf : (s \ r).card * cutoff ≤ ∑ x ∈ s \ r, x := by
    simpa using sum_le_sum ge_cut
  change (∑ x ∈ r \ s, x) + (∑ x ∈ r ∩ s, x) = ∑ x ∈ r, x at sum_r
  change (∑ x ∈ s \ r, x) + (∑ x ∈ r ∩ s, x) = ∑ x ∈ s, x at sum_s
  rw [same_card] at sup
  change (∑ x ∈ r, x) ≤ (∑ x ∈ s, x) ∧
    ((∑ x ∈ r, x) = ∑ x ∈ s, x → s = r)
  constructor
  · omega
  · intro eq
    apply (eq_of_subset_of_card_le ?_ card_r.ge).symm
    intro x hx
    by_contra hx'
    have strict : (∑ x ∈ r \ s, x) < (r \ s).card * cutoff := by
      simpa using sum_lt_sum (fun x hx => (lt_cut x hx).le)
        ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩, lt_cut x (mem_sdiff.mpr ⟨hx, hx'⟩)⟩
    rw [same_card] at strict
    omega

private theorem sum_Ico_offset (m d : ℕ) :
    (∑ x ∈ Ico m (m + d), x) = d * m + d * (d - 1) / 2 := by
  have shift := Finset.sum_Ico_add (fun x : ℕ => x) 0 d m
  simp only [Nat.Ico_zero_eq_range, zero_add] at shift
  rw [Nat.add_comm m d, ← shift, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    Finset.sum_range_id]

private theorem sum_packing {A B : Finset ℕ} {n k t : ℕ}
    (hA : A.card = 2 * t) (hB : B.card = t)
    (lower : ∀ x ∈ A, n + 1 ≤ x) (upper : ∀ x ∈ B, x ≤ n + k)
    (balance : (∑ x ∈ A, x) = ∑ x ∈ B, x) :
    (t = 4 → 2 * n + 21 ≤ 2 * k) ∧
    (t = 3 → n + 8 ≤ k) ∧
    (t = 3 → n = 5 → k = 13 → A = Ico 6 12 ∧ B = Ico 16 19) := by
  let cutoff := n + k + 1
  let f (x : ℕ) := cutoff - x
  let R := B.image f
  have hf (x : ℕ) (hx : x ∈ B) : f x + x = cutoff := by
    have := upper x hx
    dsimp [f, cutoff]
    omega
  have inj : Set.InjOn f B := fun x hx y hy eq => by
    have := hf x hx
    have := hf y hy
    omega
  have hR : R.card = t := (card_image_of_injOn inj).trans hB
  have Rlower (y : ℕ) (hy : y ∈ R) : 1 ≤ y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have := upper x hx
    have := hf x hx
    dsimp [cutoff] at *
    omega
  have total : (∑ y ∈ R, y) + (∑ x ∈ B, x) = t * cutoff := by
    rw [sum_image inj, ← sum_add_distrib]
    simp [sum_congr rfl hf, hB]
  have hlo := (sum_minimum A (n + 1) lower).1
  have hhi := (sum_minimum R 1 Rlower).1
  rw [hA, sum_Ico_offset] at hlo
  rw [hR, sum_Ico_offset] at hhi
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    norm_num [cutoff, Nat.mul_add] at hlo hhi total
    omega
  · rintro rfl
    norm_num [cutoff, Nat.mul_add] at hlo hhi total
    omega
  · rintro rfl rfl rfl
    norm_num [cutoff] at hlo hhi total hA hR
    have eqA := (sum_minimum A 6 lower).2
    have eqR := (sum_minimum R 1 Rlower).2
    rw [hA] at eqA
    rw [hR] at eqR
    have Aeq := eqA (by rw [sum_Ico_offset]; norm_num; omega)
    have Req := eqR (by rw [sum_Ico_offset]; norm_num; omega)
    refine ⟨Aeq, ?_⟩
    apply eq_of_subset_of_card_le
    · intro x hx
      have hr : f x ∈ R := mem_image_of_mem f hx
      rw [Req] at hr
      have hh := mem_Ico.mp hr
      have := hf x hx
      exact mem_Ico.mpr (by omega : 16 ≤ x ∧ x < 19)
    · simpa [Nat.card_Ico] using hB.ge

variable {W : Type} [Fintype W]

private abbrev ActualLabel {k : ℕ} (n : ℕ) (e : W ≃ Fin k) :=
  DDMOGThreeNodeOrnaments.label n e

omit [Fintype W] in
private theorem label_bounds {n k : ℕ} (e : W ≃ Fin k) (x : W) :
    n + 1 ≤ ActualLabel n e x ∧ ActualLabel n e x ≤ n + k := by
  have := (e x).isLt
  dsimp [ActualLabel, DDMOGThreeNodeOrnaments.label]
  omega

private theorem site_bounds {w : W → ℤ} {n : ℕ} (fit : ∀ x, (w x).natAbs ≤ n)
    {a : ℕ} (ha : a ∈ (magnitudes w).erase 0) : 0 < a ∧ a ≤ n := by
  obtain ⟨hne, ha⟩ := mem_erase.mp ha
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  exact ⟨Nat.pos_of_ne_zero hne, fit x⟩

private theorem active_label_even {w : W → ℤ} {n k : ℕ} (e : W ≃ Fin k)
    (balance : Balanced n e w) : 2 ∣ ∑ x ∈ active w, ActualLabel n e x := by
  rw [← sum_fiberwise_of_maps_to
    (t := (magnitudes w).erase 0)
    (fun x hx => mem_erase.mpr ⟨by simpa using (mem_active w x).mp hx,
      mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩) (ActualLabel n e)]
  apply dvd_sum
  intro a ha
  have ha' := mem_erase.mp ha
  have filter_eq : (active w).filter (fun x => (w x).natAbs = a) = group w a := by
    ext x
    simp only [mem_filter, mem_active, group, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨fun hz => ha'.1 (by simpa [hz] using h.symm), h⟩⟩
  rw [filter_eq, sum_label_group e w balance ha'.2 (Nat.pos_of_ne_zero ha'.1)]
  exact dvd_mul_right _ _

private theorem total_labels {n k : ℕ} (e : W ≃ Fin k) :
    ∑ x, ActualLabel n e x = k * (n + 1) + k * (k - 1) / 2 := by
  rw [show (∑ x, ActualLabel n e x) = ∑ i : Fin k, (n + i.val + 1) from
    Equiv.sum_comp e (fun i => n + i.val + 1),
    Fin.sum_univ_eq_sum_range (fun i => n + i + 1) k]
  simp_rw [show ∀ i : ℕ, n + i + 1 = (n + 1) + i from fun i => by omega]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, Finset.sum_range_id]

/-- One ordered signed triple per three-vertex site, on the original labels. -/
private structure TriplePacking (n : ℕ) {k : ℕ} (e : W ≃ Fin k) (w : W → ℤ) (T : Finset ℕ) where
  first : T → W
  second : T → W
  last : T → W
  sign : T → ℤ
  magnitude : ∀ i, (sign i).natAbs = i.val
  first_weight : ∀ i, w (first i) = sign i
  second_weight : ∀ i, w (second i) = sign i
  last_weight : ∀ i, w (last i) = -sign i
  ordered : ∀ i, ActualLabel n e (first i) < ActualLabel n e (second i)
  add : ∀ i, ActualLabel n e (first i) + ActualLabel n e (second i) = ActualLabel n e (last i)
  cover : ∀ i v, v ∈ group w i.val ↔ v = first i ∨ v = second i ∨ v = last i

private theorem triple_packing_exists {n k : ℕ} {e : W ≃ Fin k} {w : W → ℤ}
    (balance : Balanced n e w) {T : Finset ℕ}
    (sites : T ⊆ (magnitudes w).erase 0) (size : ∀ a ∈ T, (group w a).card = 3) :
    Nonempty (TriplePacking n e w T) := by
  choose x y z s hs hx hy hz hlt hadd hgroup using
    (fun i : T => signed_triple e w balance (sites i.property) (size i i.property))
  exact ⟨⟨x, y, z, s, hs, hx, hy, hz, hlt, hadd, hgroup⟩⟩

private theorem TriplePacking.packing {n k : ℕ} {e : W ≃ Fin k} {w : W → ℤ} {T : Finset ℕ}
    (P : TriplePacking n e w T) :
    let L := ActualLabel n e
    (T.card = 4 → 2 * n + 21 ≤ 2 * k) ∧
    (T.card = 3 → n + 8 ≤ k) ∧
    (T.card = 3 → n = 5 → k = 13 →
      (∀ i, L (P.first i) ∈ Ico 6 12 ∧ L (P.second i) ∈ Ico 6 12) ∧
      (∀ l ∈ Ico 6 12, ∃ i, L (P.first i) = l ∨ L (P.second i) = l) ∧
      (∀ i, L (P.last i) ∈ Ico 16 19) ∧
      ∀ l ∈ Ico 16 19, ∃ i, L (P.last i) = l) := by
  let L := ActualLabel n e
  let pair (i : T ⊕ T) := Sum.elim P.first P.second i
  have same_site {a b : T} {u : W} (ha : u ∈ group w a.val) (hb : u ∈ group w b.val) : a = b :=
    Subtype.ext ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have mf (i : T) := (P.cover i (P.first i)).mpr (Or.inl rfl)
  have ms (i : T) := (P.cover i (P.second i)).mpr (Or.inr (Or.inl rfl))
  have ml (i : T) := (P.cover i (P.last i)).mpr (Or.inr (Or.inr rfl))
  have pair_inj : Function.Injective (L ∘ pair) := by
    intro i j eq
    have h := label_injective n e eq
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [pair, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (same_site (mf i) (h ▸ mf j))
    · have hij := same_site (mf i) (h ▸ ms j)
      exact ((P.ordered i).ne (congrArg L (h.trans (congrArg P.second hij.symm)))).elim
    · have hij := same_site (ms i) (h ▸ mf j)
      exact ((P.ordered i).ne' (congrArg L (h.trans (congrArg P.first hij.symm)))).elim
    · exact congrArg Sum.inr (same_site (ms i) (h ▸ ms j))
  have last_inj : Function.Injective (L ∘ P.last) := by
    intro i j eq
    exact same_site (ml i) (label_injective n e eq ▸ ml j)
  let A := univ.image (L ∘ pair)
  let B := univ.image (L ∘ P.last)
  have hA : A.card = 2 * T.card := by
    rw [card_image_of_injective _ pair_inj]
    simp [two_mul]
  have hB : B.card = T.card := by simp [B, card_image_of_injective _ last_inj]
  have lower : ∀ x ∈ A, n + 1 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (label_bounds e (pair i)).1
  have upper : ∀ x ∈ B, x ≤ n + k := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (label_bounds e (P.last i)).2
  have balance : (∑ x ∈ A, x) = ∑ x ∈ B, x := by
    rw [sum_image pair_inj.injOn, sum_image last_inj.injOn, Fintype.sum_sum_type]
    change (∑ i : T, L (P.first i)) + (∑ i : T, L (P.second i)) = ∑ i : T, L (P.last i)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => P.add i
  obtain ⟨four, three, tight⟩ := sum_packing hA hB lower upper balance
  refine ⟨four, three, fun ht hn hk => ?_⟩
  obtain ⟨eqA, eqB⟩ := tight ht hn hk
  refine ⟨fun i => ⟨?_, ?_⟩, fun l hl => ?_, fun i => ?_, fun l hl => ?_⟩
  · rw [← eqA]
    exact mem_image_of_mem _ (mem_univ (Sum.inl i))
  · rw [← eqA]
    exact mem_image_of_mem _ (mem_univ (Sum.inr i))
  · rw [← eqA] at hl
    obtain ⟨i, _, hi⟩ := mem_image.mp hl
    cases i with
    | inl i => exact ⟨i, Or.inl hi⟩
    | inr i => exact ⟨i, Or.inr hi⟩
  · rw [← eqB]
    exact mem_image_of_mem _ (mem_univ i)
  · rw [← eqB] at hl
    obtain ⟨i, _, hi⟩ := mem_image.mp hl
    exact ⟨i, hi⟩

/-- The four occupied magnitudes have three triple fibers and one quadruple fiber
through ornament order fourteen. -/
private structure SmallPacking (n : ℕ) {k : ℕ} (e : W ≃ Fin k) (w : W → ℤ) where
  active_card : (active w).card = 13
  order_lower : 13 ≤ k
  base_lower : 4 ≤ n
  base_upper : n + 8 ≤ k
  base_at_thirteen : k = 13 → n = 5
  triples : Finset ℕ
  triple_card : triples.card = 3
  quartet : ℕ
  quartet_separate : quartet ∉ triples
  quartet_size : (group w quartet).card = 4
  sites : (magnitudes w).erase 0 = insert quartet triples
  packing : TriplePacking n e w triples

private theorem small_packing {n k : ℕ} (e : W ≃ Fin k) (w : W → ℤ)
    (balance : Balanced n e w) (fit : ∀ x, (w x).natAbs ≤ n)
    (hk : k ≤ 14) (hs : ((magnitudes w).erase 0).card = 4) : Nonempty (SmallPacking n e w) := by
  let S := (magnitudes w).erase 0
  let T := S.filter fun a => (group w a).card = 3
  let U := S \ T
  have hS : S.card = 4 := hs
  have subset : S ⊆ Icc 1 n := fun a ha => mem_Icc.mpr (site_bounds fit ha)
  have hn : 4 ≤ n := by simpa [hS, Nat.card_Icc] using card_le_card subset
  have max_active : (active w).card ≤ k := by
    simpa [Fintype.card_congr e] using card_le_univ (active w)
  have size (a : ℕ) (ha : a ∈ S) : 3 ≤ (group w a).card :=
    group_card_ge_three e w balance (mem_erase.mp ha).2 (Nat.pos_of_ne_zero (mem_erase.mp ha).1)
  have excess : (active w).card = 12 + ∑ a ∈ S, ((group w a).card - 3) := by
    rw [active_card_sum]
    change (∑ a ∈ S, (group w a).card) = 12 + _
    calc
      _ = ∑ a ∈ S, (3 + ((group w a).card - 3)) := sum_congr rfl fun a ha => by
        have := size a ha
        omega
      _ = _ := by rw [sum_add_distrib, sum_const, hS, smul_eq_mul]
  have active_lower : 13 ≤ (active w).card := by
    by_contra! short
    have h0 : (∑ a ∈ S, ((group w a).card - 3)) = 0 := by omega
    have size' : ∀ a ∈ S, (group w a).card = 3 := fun a ha => by
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0 a ha
      have := size a ha
      omega
    obtain ⟨P⟩ := triple_packing_exists balance (Subset.rfl : S ⊆ S) size'
    have := P.packing.1 hS
    omega
  have active_all (he : (active w).card = k) : active w = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [Fintype.card_congr e, he])
  have even_all (he : (active w).card = k) :
      2 ∣ k * (n + 1) + k * (k - 1) / 2 := by
    have even := active_label_even e balance
    rwa [active_all he, total_labels] at even
  have active_eq : (active w).card = 13 := by
    by_contra! he
    have hk14 : k = 14 := by omega
    have even := even_all (by omega)
    rw [hk14] at even
    norm_num [Nat.mul_add] at even
    omega
  have hex : (∑ a ∈ S, ((group w a).card - 3)) = 1 := by omega
  have hT : T ⊆ S := filter_subset _ _
  have zero_T : ∀ a ∈ T, (group w a).card - 3 = 0 := fun a ha => by
    have := (mem_filter.mp ha).2
    omega
  have dif : (∑ a ∈ U, ((group w a).card - 3)) = 1 := by
    have hh := sum_sdiff (f := fun a => (group w a).card - 3) hT
    rw [sum_eq_zero zero_T, add_zero, hex] at hh
    exact hh
  have pos_U : ∀ a ∈ U, 1 ≤ (group w a).card - 3 := fun a ha => by
    have hs' := (mem_sdiff.mp ha).1
    have hns : (group w a).card ≠ 3 := fun eq =>
      (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hs', eq⟩)
    have := size a hs'
    omega
  have U_le : U.card ≤ 1 := by
    simpa [dif] using sum_le_sum pos_U
  have U_pos : 0 < U.card := by
    by_contra! hu
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)] at dif
    simp at dif
  obtain ⟨q, hq⟩ := card_eq_one.mp (by omega : U.card = 1)
  have hqm : q ∈ U := by rw [hq]; exact mem_singleton_self _
  have hqT := (mem_sdiff.mp hqm).2
  have hsize : (group w q).card = 4 := by
    rw [hq, sum_singleton] at dif
    omega
  have hunion : S = insert q T := by
    have h := sdiff_union_of_subset hT
    change U ∪ T = S at h
    simpa [hq, singleton_union] using h.symm
  have triple_card : T.card = 3 := by rw [hunion, card_insert_of_notMem hqT] at hS; omega
  obtain ⟨P⟩ := triple_packing_exists balance hT (fun a ha => (mem_filter.mp ha).2)
  have bound := P.packing.2.1 triple_card
  have at13 (he : k = 13) : n = 5 := by
    have even := even_all (by omega)
    rw [he] at even
    norm_num [Nat.mul_add] at even
    omega
  exact ⟨⟨active_eq, by omega, hn, bound, at13, T, triple_card, q, hqT, hsize, hunion, P⟩⟩

end Packing

private abbrev Pair := ℕ × ℕ

private def pairs (z : ℕ) : List Pair :=
  (List.range' 6 6).flatMap fun x =>
    ((List.range' 6 6).filter fun y => x < y && x + y == z).map (x, ·)

private def packings : List (Pair × Pair × Pair) :=
  ((pairs 16).product ((pairs 17).product (pairs 18))).filter fun (a, b, c) =>
    [a.1, a.2, b.1, b.2, c.1, c.2].Nodup

private def signs : List (ℤ × ℤ × ℤ × ℤ) :=
  ((signedSites 5).product ((signedSites 5).product
    ((signedSites 5).product ((List.range' 1 5).map (fun i : ℕ => (i : ℤ)))))).filter
      fun (a, b, c, q) => a + b + c == 0 && decide ([a.natAbs, b.natAbs, c.natAbs, q.natAbs].Nodup)

private def profileWeight (p : Pair × Pair × Pair) (s : ℤ × ℤ × ℤ × ℤ) (x : ℤ) : ℤ :=
  let (a, b, c, q) := s
  let x := x.toNat
  if x == 16 then -a
  else if x == 17 then -b
  else if x == 18 then -c
  else if x == 12 || x == 15 then q
  else if x == 13 || x == 14 then -q
  else if x == p.1.1 || x == p.1.2 then a
  else if x == p.2.1.1 || x == p.2.1.2 then b
  else c

/-- An arc and the current weight determine the next label. A walk must stay in
the label interval and avoid immediate backtracking or loops. -/
private def trace (w : ℤ → ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, _, _ => true
  | fuel + 1, a, b =>
    let c := a - w b
    (6 ≤ c) && (c ≤ 18) && (a != c) && (b != c) && trace w fuel b c

private def passesTrace (w : ℤ → ℤ) : Bool :=
  [18, 17, 8, 7].all fun a => (List.range' 6 13).any fun (b : ℕ) =>
    a != (b : ℤ) && trace w 12 a b

private def assignments : List ((Pair × Pair × Pair) × (ℤ × ℤ × ℤ × ℤ)) :=
  packings.product signs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Every signed packing fails the trace test, using one representative of global reversal. -/
private theorem check_order_thirteen :
    (assignments.all fun (p, s) => !passesTrace (profileWeight p s)) = true := by
  decide +kernel

section Thirteen

open Classical

variable {W : Type} [Fintype W]

private abbrev QuartetVertex (e : W ≃ Fin 13) (i : Fin 4) : W :=
  e.symm ⟨i.val + 6, by omega⟩

omit [Fintype W] in
private theorem quartet_label (e : W ≃ Fin 13) (i : Fin 4) :
    ActualLabel 5 e (QuartetVertex e i) = 12 + i.val := by
  simp [DDMOGThreeNodeOrnaments.label]
  omega

private theorem quartet_weights {e : W ≃ Fin 13} {w : W → ℤ} {q : ℕ}
    (hq : 0 < q) (balance : Balanced 5 e w) (hm : q ∈ magnitudes w)
    (quartet_iff : ∀ x, x ∈ group w q ↔ 12 ≤ ActualLabel 5 e x ∧ ActualLabel 5 e x ≤ 15) :
    (w (QuartetVertex e 0)).natAbs = q ∧
    w (QuartetVertex e 3) = w (QuartetVertex e 0) ∧
    w (QuartetVertex e 1) = -w (QuartetVertex e 0) ∧
    w (QuartetVertex e 2) = -w (QuartetVertex e 0) ∧
    (∑ x ∈ group w q, w x) = 0 := by
  let u : Fin 4 ↪ W := ⟨QuartetVertex e, fun a b h => by
    have eq := e.symm.injective h
    apply Fin.ext
    have := congrArg Fin.val eq
    dsimp at this
    omega⟩
  let L := ActualLabel 5 e
  have cover : univ.map u = group w q := by
    ext x
    rw [quartet_iff]
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      change 12 ≤ ActualLabel 5 e (QuartetVertex e i) ∧ ActualLabel 5 e (QuartetVertex e i) ≤ 15
      rw [quartet_label]
      have := i.isLt
      omega
    · intro hx
      change 12 ≤ L x ∧ L x ≤ 15 at hx
      let i : Fin 4 := ⟨L x - 12, by omega⟩
      refine mem_map.mpr ⟨i, mem_univ _, ?_⟩
      apply label_injective 5 e
      change ActualLabel 5 e (QuartetVertex e i) = L x
      rw [quartet_label]
      dsimp [i]
      omega
  have abs_val (i : Fin 4) : (w (u i)).natAbs = q := by
    have hi : u i ∈ group w q := cover ▸ mem_map_of_mem u (mem_univ i)
    exact (mem_filter.mp hi).2
  let bit (i : Fin 4) : Bool := decide (w (u i) = (q : ℤ))
  have read (i : Fin 4) : w (u i) = if bit i then (q : ℤ) else -(q : ℤ) := by
    rcases Int.natAbs_eq_iff.mp (abs_val i) with he | he
    · simp [bit, he]
    · have neq : -(q : ℤ) ≠ (q : ℤ) := by omega
      simp [bit, he, neq]
  have plus : (univ.map u).filter (fun x => w x = (q : ℤ)) = positive w q := by
    rw [cover]
    ext x
    simp +contextual [group, positive]
  have minus : (univ.map u).filter (fun x => w x ≠ (q : ℤ)) = negative w q := by
    rw [cover]
    ext x
    simp only [group, negative, mem_filter, mem_univ, true_and, Int.natAbs_eq_iff]
    constructor
    · exact fun ⟨hv, hn⟩ => hv.resolve_left hn
    · intro hv
      exact ⟨Or.inr hv, by rw [hv]; omega⟩
  have hbal := balance q hm
  rw [← plus, ← minus, sum_filter, sum_filter, sum_map, sum_map] at hbal
  have uLabel (i : Fin 4) : ActualLabel 5 e (u i) = 12 + i.val := quartet_label e i
  change (∑ i, if w (u i) = (q : ℤ) then ActualLabel 5 e (u i) else 0) =
    (∑ i, if w (u i) ≠ (q : ℤ) then ActualLabel 5 e (u i) else 0) at hbal
  have hbits : (∑ i, if bit i then 12 + i.val else 0) =
      (∑ i, if bit i then 0 else 12 + i.val) := by
    simpa only [uLabel, bit, decide_eq_true_eq, ite_not] using hbal
  have balanced_bits : ∀ b : Fin 4 → Bool,
      (∑ i, if b i then 12 + i.val else 0) = (∑ i, if b i then 0 else 12 + i.val) →
      b 3 = b 0 ∧ b 1 = !b 0 ∧ b 2 = !b 0 := by
    decide +kernel
  obtain ⟨h3, h1, h2⟩ := balanced_bits bit hbits
  change (w (u 0)).natAbs = q ∧ w (u 3) = w (u 0) ∧
    w (u 1) = -w (u 0) ∧ w (u 2) = -w (u 0) ∧ _
  have e3 : w (u 3) = w (u 0) := by rw [read 3, read 0, h3]
  have e1 : w (u 1) = -w (u 0) := by
    rw [read 1, read 0, h1]
    cases bit 0 <;> simp
  have e2 : w (u 2) = -w (u 0) := by
    rw [read 2, read 0, h2]
    cases bit 0 <;> simp
  refine ⟨abs_val 0, e3, e1, e2, ?_⟩
  rw [← cover, sum_map, Fin.sum_univ_four, e1, e2, e3]
  omega

private theorem quartet_labels {e : W ≃ Fin 13} {w : W → ℤ} (P : SmallPacking 5 e w) :
    ∀ x, x ∈ group w P.quartet ↔ 12 ≤ ActualLabel 5 e x ∧ ActualLabel 5 e x ≤ 15 := by
  let L := ActualLabel 5 e
  have all : active w = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [P.active_card, Fintype.card_congr e])
  obtain ⟨pairs_in, pairs_cover, last_in, last_cover⟩ := P.packing.packing.2.2 P.triple_card rfl rfl
  have belongs (i : P.triples) (x : W) (hx : x ∈ group w i.val) :
      L x ∈ Ico 6 12 ∨ L x ∈ Ico 16 19 := by
    rcases (P.packing.cover i x).mp hx with rfl | rfl | rfl
    · exact Or.inl (pairs_in i).1
    · exact Or.inl (pairs_in i).2
    · exact Or.inr (last_in i)
  have triple (x : W) (hx : L x ∈ Ico 6 12 ∨ L x ∈ Ico 16 19) :
      (w x).natAbs ∈ P.triples := by
    have use (i : P.triples) {y : W} (eq : L y = L x) (hy : y ∈ group w i.val) :
        (w x).natAbs ∈ P.triples := by
      have he := label_injective 5 e eq
      have hv := (mem_filter.mp (he ▸ hy)).2
      rw [hv]
      exact i.property
    rcases hx with hlo | hhi
    · obtain ⟨i, he | he⟩ := pairs_cover _ hlo
      · exact use i he ((P.packing.cover i _).mpr (Or.inl rfl))
      · exact use i he ((P.packing.cover i _).mpr (Or.inr (Or.inl rfl)))
    · obtain ⟨i, he⟩ := last_cover _ hhi
      exact use i he ((P.packing.cover i _).mpr (Or.inr (Or.inr rfl)))
  intro x
  have bounds : 6 ≤ L x ∧ L x ≤ 18 := label_bounds e x
  change x ∈ group w P.quartet ↔ 12 ≤ L x ∧ L x ≤ 15
  constructor
  · intro hx
    have hv := (mem_filter.mp hx).2
    by_contra! he
    have hm := triple x (by simp only [mem_Ico]; omega)
    exact P.quartet_separate (hv ▸ hm)
  · intro hx
    have hne := (mem_active w x).mp (all.symm ▸ mem_univ x)
    have hm : (w x).natAbs ∈ (magnitudes w).erase 0 :=
      mem_erase.mpr ⟨by simpa using hne, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
    rw [P.sites, mem_insert] at hm
    rcases hm with hq | ht
    · exact mem_filter.mpr ⟨mem_univ _, hq⟩
    · have h := belongs ⟨_, ht⟩ x (mem_filter.mpr ⟨mem_univ _, rfl⟩)
      simp only [mem_Ico] at h
      omega

private theorem saturated_successor {W : Type} [Fintype W] {H : Digraph W} {h : W → ℤ}
    (oriented : Std.Asymm H.Adj) (high : ∀ x, (5 : ℤ) < h x)
    (bounded : ∀ x, |weight H h x| ≤ 5) (all : active (weight H h) = univ)
    (budget : edgeCount H ≤ (active (weight H h)).card) :
    ∃ σ : Equiv.Perm W,
      (∀ x, σ x ≠ x) ∧ (∀ x, σ (σ x) ≠ x) ∧
      ∀ x, weight H h x = h (σ.symm x) - h (σ x) := by
  obtain ⟨_, unique, _⟩ := degree_saturation high bounded budget
  have has (x : W) := unique x (all.symm ▸ mem_univ x)
  choose next step using fun x => (has x).1.exists
  have hinj : Function.Injective next := by
    intro x y eq
    have hy := step y
    rw [← eq] at hy
    exact (has (next x)).2.unique (step x) hy
  let σ : Equiv.Perm W := Equiv.ofBijective next (Finite.injective_iff_bijective.mp hinj)
  have arc (x : W) : H.Adj x (σ x) := step x
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro x eq
    have self : H.Adj x x := by simpa only [eq] using arc x
    exact oriented.asymm _ _ self self
  · intro x eq
    have back : H.Adj (σ x) x := by simpa only [eq] using arc (σ x)
    exact oriented.asymm _ _ (arc x) back
  · intro x
    have pred : H.Adj (σ.symm x) x := by simpa only [σ.apply_symm_apply] using arc (σ.symm x)
    have hin (y : W) : H.Adj y x ↔ y = σ.symm x :=
      ⟨fun hy => (has x).2.unique hy pred, fun eq => eq.symm ▸ pred⟩
    have hout (y : W) : H.Adj x y ↔ y = σ x :=
      ⟨fun hy => (has x).1.unique hy (arc x), fun eq => eq.symm ▸ arc x⟩
    have inc : inNeighbors H x = {σ.symm x} := by ext y; simp [inNeighbors, hin]
    have out : outNeighbors H x = {σ x} := by ext y; simp [outNeighbors, hout]
    rw [weight_eq_neighbor_sums H h, inc, out, sum_singleton, sum_singleton]

private theorem passes_of_successor {W : Type} (L : W → ℤ) (σ : Equiv.Perm W) (f : ℤ → ℤ)
    (inj : Function.Injective L) (bounds : ∀ x, 6 ≤ L x ∧ L x ≤ 18)
    (surj : ∀ z : ℤ, 6 ≤ z → z ≤ 18 → ∃ x, L x = z)
    (noLoop : ∀ x, σ x ≠ x) (noReverse : ∀ x, σ (σ x) ≠ x)
    (weight_eq : ∀ x, f (L x) = L (σ.symm x) - L (σ x)) : passesTrace f = true := by
  have walks (fuel : ℕ) (x : W) : trace f fuel (L x) (L (σ x)) = true := by
    induction fuel generalizing x with
    | zero => rfl
    | succ fuel ih =>
      have step : L x - f (L (σ x)) = L (σ (σ x)) := by
        rw [weight_eq, σ.symm_apply_apply]
        omega
      have xy : L x ≠ L (σ (σ x)) := fun eq => noReverse x (inj eq).symm
      have yz : L (σ x) ≠ L (σ (σ x)) := fun eq => noLoop (σ x) (inj eq).symm
      simp [trace, step, (bounds _).1, (bounds _).2, xy, yz, ih]
  unfold passesTrace
  apply List.all_eq_true.mpr
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨x, rfl⟩ := surj a (by rcases ha with rfl | rfl | rfl | rfl <;> decide)
    (by rcases ha with rfl | rfl | rfl | rfl <;> decide)
  have hb := bounds (σ x)
  refine List.any_eq_true.mpr ⟨(L (σ x)).toNat, ?_, ?_⟩
  · exact List.mem_range'.mpr ⟨(L (σ x)).toNat - 6, by omega, by omega⟩
  · rw [show ((L (σ x)).toNat : ℤ) = L (σ x) by omega]
    have neq : L x ≠ L (σ x) := fun eq => noLoop x (inj eq).symm
    simp [neq, walks]

private theorem pairs_mem {x y z : ℕ} (hx : x ∈ Ico 6 12) (hy : y ∈ Ico 6 12)
    (hlt : x < y) (hsum : x + y = z) : (x, y) ∈ pairs z := by
  have mem (a : ℕ) (ha : a ∈ Ico 6 12) : a ∈ List.range' 6 6 := by
    have := mem_Ico.mp ha
    exact List.mem_range'.mpr ⟨a - 6, by omega, by omega⟩
  unfold pairs
  exact List.mem_flatMap.mpr ⟨x, mem x hx, List.mem_map.mpr
    ⟨y, List.mem_filter.mpr ⟨mem y hy, by simp [hlt, hsum]⟩, rfl⟩⟩

private theorem TriplePacking.sum_weight {e : W ≃ Fin 13} {w : W → ℤ} {T : Finset ℕ}
    (P : TriplePacking 5 e w T) (i : T) : (∑ x ∈ group w i.val, w x) = P.sign i := by
  have cover : group w i.val = {P.first i, P.second i, P.last i} := by
    ext x
    simp [P.cover i x]
  let L := ActualLabel 5 e
  have h1 : L (P.first i) < L (P.second i) := P.ordered i
  have h2 : L (P.second i) < L (P.last i) := by
    have : 6 ≤ L (P.first i) := (label_bounds e _).1
    have : L (P.first i) + L (P.second i) = L (P.last i) := P.add i
    omega
  have hab : P.first i ≠ P.second i := fun eq => h1.ne (congrArg L eq)
  have hbc : P.second i ≠ P.last i := fun eq => h2.ne (congrArg L eq)
  have hac : P.first i ≠ P.last i := fun eq => (h1.trans h2).ne (congrArg L eq)
  rw [cover, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
    P.first_weight, P.second_weight, P.last_weight]
  omega

private theorem profiles_complete {e : W ≃ Fin 13} {w : W → ℤ}
    (P : SmallPacking 5 e w) (balance : Balanced 5 e w)
    (fit : ∀ x, (w x).natAbs ≤ 5) (total : ∑ x, w x = 0) :
    ∃ p s, (p, s) ∈ assignments ∧
      ((∀ x, profileWeight p s (ActualLabel 5 e x : ℤ) = w x) ∨
       (∀ x, profileWeight p s (ActualLabel 5 e x : ℤ) = -w x)) := by
  let L := ActualLabel 5 e
  let Q := P.packing
  let q := P.quartet
  have qmem : q ∈ (magnitudes w).erase 0 := by rw [P.sites]; exact mem_insert_self _ _
  have bounds_q := site_bounds fit qmem
  have valid_i (i : P.triples) : i.val ∈ (magnitudes w).erase 0 := by
    rw [P.sites]
    exact mem_insert_of_mem i.property
  obtain ⟨pair_in, _, _, last_cover⟩ := Q.packing.2.2 P.triple_card rfl rfl
  obtain ⟨i, hi⟩ := last_cover 16 (by decide)
  obtain ⟨j, hj⟩ := last_cover 17 (by decide)
  obtain ⟨k, hk⟩ := last_cover 18 (by decide)
  change L (Q.last i) = 16 at hi
  change L (Q.last j) = 17 at hj
  change L (Q.last k) = 18 at hk
  have compare {a b : P.triples} (eq : a.val = b.val) :
      L (Q.last a) = L (Q.last b) := congrArg (L ∘ Q.last) (Subtype.ext eq)
  have ij : i.val ≠ j.val := fun he => by have := compare he; omega
  have ik : i.val ≠ k.val := fun he => by have := compare he; omega
  have jk : j.val ≠ k.val := fun he => by have := compare he; omega
  have tri : ({i.val, j.val, k.val} : Finset ℕ) = P.triples := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, i.property, j.property, k.property]
    · simp [P.triple_card, ij, ik, jk]
  obtain ⟨qabs, q3, q1, q2, qsum⟩ :=
    quartet_weights bounds_q.1 balance (mem_erase.mp qmem).2 (quartet_labels P)
  have qOutside : q ∉ P.triples := P.quartet_separate
  have sites : (magnitudes w).erase 0 = {q, i.val, j.val, k.val} := by
    rw [P.sites, tri]
  have raw_sum : Q.sign i + Q.sign j + Q.sign k = 0 := by
    have sum_all := sum_groups w w
    have zeros : ∑ x ∈ group w 0, w x = 0 := sum_eq_zero fun x hx => by
      have hw := (mem_filter.mp hx).2
      simpa [Int.natAbs_eq_zero] using hw
    have nz_sum : (∑ a ∈ (magnitudes w).erase 0, ∑ x ∈ group w a, w x) = 0 := by
      by_cases hz : 0 ∈ magnitudes w
      · have he := sum_erase_add (magnitudes w) (fun a => ∑ x ∈ group w a, w x) hz
        rwa [zeros, add_zero, sum_all, total] at he
      · rw [erase_eq_of_notMem hz, sum_all, total]
    have qne (a : P.triples) : q ≠ a.val := fun he => qOutside (he.symm ▸ a.property)
    rw [sites, sum_insert (by simp [qne]), sum_insert (by simp [ij, ik]),
      sum_insert (by simp [jk]), sum_singleton, qsum, Q.sum_weight i, Q.sum_weight j,
      Q.sum_weight k] at nz_sum
    omega
  let coords (a : P.triples) := (L (Q.first a), L (Q.second a))
  let p := (coords i, coords j, coords k)
  have same_site {a b : P.triples} {x y : W} (hx : x ∈ group w a.val) (hy : y ∈ group w b.val)
      (eq : L x = L y) : a.val = b.val := by
    have he := label_injective 5 e eq
    exact (mem_filter.mp hx).2.symm.trans (he ▸ (mem_filter.mp hy).2)
  have fmem (a : P.triples) := (Q.cover a (Q.first a)).mpr (Or.inl rfl)
  have smem (a : P.triples) := (Q.cover a (Q.second a)).mpr (Or.inr (Or.inl rfl))
  have pair_ne {a b : P.triples} (ne : a.val ≠ b.val) :
      L (Q.first a) ≠ L (Q.first b) ∧ L (Q.first a) ≠ L (Q.second b) ∧
      L (Q.second a) ≠ L (Q.first b) ∧ L (Q.second a) ≠ L (Q.second b) :=
    ⟨fun eq => ne (same_site (fmem a) (fmem b) eq),
     fun eq => ne (same_site (fmem a) (smem b) eq),
     fun eq => ne (same_site (smem a) (fmem b) eq),
     fun eq => ne (same_site (smem a) (smem b) eq)⟩
  have ⟨ijff, ijfs, ijsf, ijss⟩ := pair_ne ij
  have ⟨ikff, ikfs, iksf, ikss⟩ := pair_ne ik
  have ⟨jkff, jkfs, jksf, jkss⟩ := pair_ne jk
  have hp : p ∈ packings := by
    have hpair (a : P.triples) : coords a ∈ pairs (L (Q.last a)) :=
      pairs_mem (pair_in a).1 (pair_in a).2 (Q.ordered a) (Q.add a)
    unfold packings
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · exact List.mem_product.mpr ⟨hi ▸ hpair i,
        List.mem_product.mpr ⟨hj ▸ hpair j, hk ▸ hpair k⟩⟩
    · have distinct (a : P.triples) : L (Q.first a) ≠ L (Q.second a) := (Q.ordered a).ne
      simp [p, coords, distinct,
        ijff, ijfs, ijsf, ijss, ikff, ikfs, iksf, ikss, jkff, jkfs, jksf, jkss]
  let ε : ℤ := if w (QuartetVertex e 0) = q then 1 else -1
  let s := (ε * Q.sign i, ε * Q.sign j, ε * Q.sign k, (q : ℤ))
  have εabs : ε.natAbs = 1 := by dsimp [ε]; split <;> decide
  have abs_i (a : P.triples) : (ε * Q.sign a).natAbs = a.val := by
    rw [Int.natAbs_mul, εabs, Q.magnitude, one_mul]
  have positive_q : ε * w (QuartetVertex e 0) = q := by
    dsimp [ε]
    rcases Int.natAbs_eq_iff.mp qabs with hh | hh
    · simp [hh]
    · have hne : -(q : ℤ) ≠ q := by exact_mod_cast (show (-(q : ℤ)) ≠ (q : ℤ) by omega)
      simp [hh, hne]
  have hs : s ∈ signs := by
    have hm (a : P.triples) : ε * Q.sign a ∈ signedSites 5 := by
      obtain ⟨lo, hi⟩ := site_bounds fit (valid_i a)
      exact signedSite_mem (by rwa [abs_i]) (by rwa [abs_i])
    have hqmem : (q : ℤ) ∈ (List.range' 1 5).map (fun t : ℕ => (t : ℤ)) :=
      List.mem_map.mpr ⟨q, List.mem_range'.mpr ⟨q - 1, by omega, by omega⟩, rfl⟩
    have prod : ε * Q.sign i + ε * Q.sign j + ε * Q.sign k = 0 := by
      rw [← mul_add, ← mul_add, raw_sum, mul_zero]
    have qne (a : P.triples) : a.val ≠ q := fun he => qOutside (he ▸ a.property)
    unfold signs
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · exact List.mem_product.mpr ⟨hm i, List.mem_product.mpr
        ⟨hm j, List.mem_product.mpr ⟨hm k, hqmem⟩⟩⟩
    · simp [s, prod, abs_i, ij, ik, jk, qne]
  have q_label_weight (b : Fin 4) (x : W) (hx : L x = 12 + b.val) :
      w x = w (QuartetVertex e b) := by
    congr 1
    exact label_injective 5 e (hx.trans (quartet_label e b).symm)
  have agreed (x : W) : profileWeight p s (L x : ℤ) = ε * w x := by
    have bounds := label_bounds (n := 5) e x
    change 6 ≤ L x ∧ L x ≤ 18 at bounds
    unfold profileWeight
    dsimp only [p, s, coords]
    simp only [Int.toNat_natCast, Bool.or_eq_true, beq_iff_eq]
    have last_weight (a : P.triples) (eq : L x = L (Q.last a)) : w x = -Q.sign a := by
      rw [label_injective 5 e eq, Q.last_weight]
    have first_weight (a : P.triples) (eq : L x = L (Q.first a)) : w x = Q.sign a := by
      rw [label_injective 5 e eq, Q.first_weight]
    have second_weight (a : P.triples) (eq : L x = L (Q.second a)) : w x = Q.sign a := by
      rw [label_injective 5 e eq, Q.second_weight]
    split_ifs with h16 h17 h18 hqp hqn hpi hpj
    · rw [last_weight i (h16.trans hi.symm), mul_neg]
    · rw [last_weight j (h17.trans hj.symm), mul_neg]
    · rw [last_weight k (h18.trans hk.symm), mul_neg]
    · rcases hqp with h12 | h15
      · rw [q_label_weight 0 x (by simpa using h12), positive_q]
      · rw [q_label_weight 3 x (by simpa using h15), q3, positive_q]
    · rcases hqn with h13 | h14
      · rw [q_label_weight 1 x (by simpa using h13), q1, mul_neg, positive_q]
      · rw [q_label_weight 2 x (by simpa using h14), q2, mul_neg, positive_q]
    · rcases hpi with hf | hs
      · rw [first_weight i hf]
      · rw [second_weight i hs]
    · rcases hpj with hf | hs
      · rw [first_weight j hf]
      · rw [second_weight j hs]
    · obtain ⟨_, pair_cover, _, _⟩ := Q.packing.2.2 P.triple_card rfl rfl
      have hlo : L x ∈ Ico 6 12 := by simp only [mem_Ico]; omega
      obtain ⟨a, ha⟩ := pair_cover _ hlo
      have subset : P.triples ⊆ ({i.val, j.val, k.val} : Finset ℕ) := le_of_eq tri.symm
      have hal := subset a.property
      simp only [mem_insert, mem_singleton] at hal
      rcases hal with he | he | he
      · have he' : a = i := Subtype.ext he
        subst a
        exact (hpi (ha.imp Eq.symm Eq.symm)).elim
      · have he' : a = j := Subtype.ext he
        subst a
        exact (hpj (ha.imp Eq.symm Eq.symm)).elim
      · have he' : a = k := Subtype.ext he
        subst a
        rcases ha with hf | hs
        · rw [first_weight k hf.symm]
        · rw [second_weight k hs.symm]
  refine ⟨p, s, List.mem_product.mpr ⟨hp, hs⟩, ?_⟩
  by_cases he : w (QuartetVertex e 0) = q
  · exact Or.inl fun x => by simpa [ε, he] using agreed x
  · exact Or.inr fun x => by simpa [ε, he] using agreed x

private theorem order_thirteen_ge_fourteen {H : Digraph W} {h : W → ℤ} (e : W ≃ Fin 13)
    (P : SmallPacking 5 e (weight H h)) (oriented : Std.Asymm H.Adj)
    (actual : ∀ x, h x = (ActualLabel 5 e x : ℤ))
    (balance : Balanced 5 e (weight H h)) (fit : ∀ x, (weight H h x).natAbs ≤ 5) :
    14 ≤ edgeCount H := by
  by_contra! short
  let w := weight H h
  have active_card : (active w).card = 13 := P.active_card
  have all : active w = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [active_card, Fintype.card_congr e])
  have bound (x : W) : 6 ≤ h x ∧ h x ≤ 18 := by
    rw [actual]
    obtain ⟨lo, hi⟩ := label_bounds (n := 5) e x
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  have abs_bound (x : W) : |w x| ≤ 5 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast fit x
  have budget : edgeCount H ≤ (active (weight H h)).card := by
    change edgeCount H ≤ (active w).card
    omega
  obtain ⟨σ, noLoop, noReverse, recurrence⟩ :=
    saturated_successor oriented (fun x => by have := (bound x).1; omega) abs_bound all budget
  have total : ∑ x, w x = 0 := by
    simp only [w, recurrence, sum_sub_distrib]
    rw [Equiv.sum_comp σ.symm h, Equiv.sum_comp σ h, sub_self]
  obtain ⟨p, s, member, profile⟩ := profiles_complete P balance fit total
  have inject : Function.Injective h := by
    intro x y eq
    rw [actual x, actual y] at eq
    apply label_injective 5 e
    exact_mod_cast eq
  have surj (z : ℤ) (lo : 6 ≤ z) (hi : z ≤ 18) : ∃ x, h x = z := by
    refine ⟨e.symm ⟨(z - 6).toNat, by omega⟩, ?_⟩
    rw [actual]
    simp only [ActualLabel, DDMOGThreeNodeOrnaments.label, Equiv.apply_symm_apply]
    omega
  have possible : passesTrace (profileWeight p s) = true := by
    rcases profile with fwd | rev
    · apply passes_of_successor h σ _ inject bound surj noLoop noReverse
      intro x
      rw [actual x, fwd, recurrence]
    · apply passes_of_successor h σ.symm _ inject bound surj
      · intro x eq
        exact noLoop (σ.symm x) ((σ.apply_symm_apply x).trans eq.symm)
      · intro x eq
        exact noReverse (σ.symm (σ.symm x)) (by simpa only [σ.apply_symm_apply] using eq.symm)
      · intro x
        rw [actual x, rev, recurrence, Equiv.symm_symm, neg_sub]
  have impossible := List.all_eq_true.mp check_order_thirteen (p, s) member
  simp [possible] at impossible

end Thirteen

private def seed13Arcs : Finset (Fin 13 × Fin 13) :=
  {(0, 4), (1, 10), (2, 5), (3, 4), (4, 8), (5, 0), (6, 9), (7, 11),
    (8, 7), (9, 3), (10, 2), (11, 12), (12, 1), (12, 6)}

private def seed14Arcs : Finset (Fin 14 × Fin 14) :=
  {(0, 3), (3, 1), (1, 6), (6, 4), (4, 2), (2, 0),
    (5, 8), (8, 7), (7, 10), (10, 5), (9, 12), (12, 13), (13, 9)}

private def baseLabel (i : Fin 5) : ℤ := (i.val : ℤ) + 1

private def ofArcs {k : ℕ} (arcs : Finset (Fin k × Fin k)) : Digraph (Fin k) :=
  ⟨fun u v => (u, v) ∈ arcs⟩

private def arcWeight {k : ℕ} (arcs : Finset (Fin k × Fin k)) (i : Fin k) : ℤ :=
  (∑ j, if (j, i) ∈ arcs then label 5 j else 0) -
    (∑ j, if (i, j) ∈ arcs then label 5 j else 0)

private theorem seed_attachment {k : ℕ} {arcs : Finset (Fin k × Fin k)}
    (oriented : ∀ u v : Fin k, (u, v) ∈ arcs → (v, u) ∈ arcs → False)
    (bounded : ∀ i, arcWeight arcs i = 0 ∨ ∃ v, |arcWeight arcs i| = baseLabel v)
    (balance : ∀ v, (∑ i, if arcWeight arcs i = baseLabel v then label 5 i else 0) =
      ∑ i, if arcWeight arcs i = -baseLabel v then label 5 i else 0)
    (sites : ((univ.image fun i => |arcWeight arcs i|).erase 0).card = 4) :
    UnshiftedAttachment 4 ⊥ baseLabel (ofArcs arcs) (label 5) := by
  have weight_eq (i : Fin k) : weight (ofArcs arcs) (label 5) i = arcWeight arcs i := by
    unfold weight arcWeight
    simp only [Set.mem_ofPred_eq, ofArcs]
    congr 1 <;> apply sum_congr rfl <;> intro j _ <;> exact ite_cond_congr rfl
  refine (unshiftedAttachment_iff (edgeless_ddm 5)).mpr
    ⟨by simpa using label_bijOn 5 k, asymm_def.mpr (by simp), ⟨oriented⟩, ?_, ?_, ?_⟩
  · simpa only [weight_eq, baseLabel] using bounded
  · intro v
    simp only [weight_eq]
    convert balance v using 1 <;>
      apply sum_congr rfl <;> intro i _ <;> exact ite_cond_congr rfl
  · simpa only [weight_eq] using sites

private theorem edgeCount_ofArcs {k : ℕ} (arcs : Finset (Fin k × Fin k)) :
    edgeCount (ofArcs arcs) = arcs.card := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  congr 1
  ext p
  simp [ofArcs]

/-- An original unshifted four-site ornament has order at least thirteen.
At order thirteen the minimum is fourteen internal arcs, and at every order
from fourteen onward the minimum is thirteen. Both minima are realized with
consecutive labels on the edgeless five-vertex base. -/
theorem four_sites_order_profile :
    (∀ {W V : Type} [Fintype W] [Fintype V] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g → UnshiftedAttachment 4 G g H h →
      13 ≤ Fintype.card W ∧ (if Fintype.card W = 13 then 14 else 13) ≤ edgeCount H) ∧
    (∀ k : ℕ, 13 ≤ k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 5)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 4 (⊥ : Digraph (Fin 5)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 6) ∧ edgeCount H = (if k = 13 then 14 else 13)) := by
  classical
  constructor
  · intro W V fW fV G g H h hg ha
    by_cases large : 14 ≤ Fintype.card W
    · refine ⟨by omega, ?_⟩
      simpa [show Fintype.card W ≠ 13 by omega] using four_sites_thirteen_le hg ha
    · obtain ⟨labels, _, oriented, admissible, balance, sites⟩ := (unshiftedAttachment_iff hg).mp ha
      obtain ⟨e, actual⟩ := highLabelEquiv rfl labels
      obtain ⟨bal, fit⟩ := balances hg admissible balance e actual
      obtain ⟨P⟩ := small_packing e (weight H h) bal fit (by omega)
        ((card_magnitudes _).trans sites)
      have card : Fintype.card W = 13 := by have := P.order_lower; omega
      have hn := P.base_at_thirteen card
      refine ⟨card.ge, ?_⟩
      rw [ite_eq_left card]
      revert e actual bal fit P
      rw [card, hn]
      intro e actual bal fit P
      exact order_thirteen_ge_fourteen e P oriented actual bal fit
  · intro k hk
    by_cases h13 : k = 13
    · subst k
      rw [ite_eq_left rfl]
      refine ⟨ofArcs seed13Arcs, edgeless_ddm 5, ?_, ?_⟩
      · exact seed_attachment (arcs := seed13Arcs)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · rw [edgeCount_ofArcs]
        decide +kernel
    · rw [ite_eq_right h13]
      have h14 : 14 ≤ k := by omega
      have seed_attaches : UnshiftedAttachment 4 ⊥ baseLabel (ofArcs seed14Arcs) (label 5) :=
        seed_attachment (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel)
      obtain ⟨attaches, count⟩ := pad_attachment (edgeless_ddm 5) seed_attaches h14
      refine ⟨pad (ofArcs seed14Arcs) (Fin.castLEEmb h14), edgeless_ddm 5, attaches, ?_⟩
      rw [count, edgeCount_ofArcs]
      decide +kernel

#print axioms four_sites_order_profile

namespace Packing

export DDMOGWeightedFourSites
  (sum_minimum sum_Ico_offset ActualLabel label_bounds site_bounds TriplePacking triple_packing_exists)

export DDMOGWeightedFourSites.TriplePacking
  (first second last sign magnitude first_weight second_weight last_weight ordered add cover)

end Packing

namespace ArcData

export DDMOGWeightedFourSites (ofArcs edgeCount_ofArcs)

end ArcData

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
