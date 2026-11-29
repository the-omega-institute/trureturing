/- GID: D5/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PowerGraphs/RabieiConnectedCayleyDensity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Connected intersection density for a rank-two primary factor and a coprime cyclic factor. -/

import D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.LocalWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

open AddSubgroup Finset
attribute [local instance] Classical.propDecidable

section Layers

variable {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The displacement has nonzero reduction modulo p in the primary factor. -/
private abbrev Primitive (s : Group p q u v a) : Prop :=
  s.1 ∉ divisible p 1 (Primary p u v)

private theorem card_group : Fintype.card (Group p q u v a) = groupSize p q u v a := by
  simp [Fintype.card_prod, ZMod.card, pow_add]

private theorem weight_le_size (s : Group p q u v a) : weight s ≤ groupSize p q u v a := by
  rw [← card_group (p := p) (q := q) (u := u) (v := v) (a := a), ← card_univ]
  exact card_filter_le _ _

private theorem weight_neg {A : Type*} [AddCommGroup A] [Fintype A] (s : A) :
    weight (-s) = weight s := by
  unfold weight
  refine card_bij' (fun x _ => x - s) (fun x _ => x + s) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, sub_add_cancel]
    simpa only [sub_eq_add_neg] using (mem_filter.mp hx).2.symm
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, add_neg_cancel_right]
    exact (mem_filter.mp hx).2.symm
  · intros; exact sub_add_cancel _ _
  · intros; exact add_sub_cancel_right _ _

omit [Fact p.Prime] in
private theorem divisible_zero (z : Primary p u v) : z ∈ divisible p 0 (Primary p u v) :=
  ⟨z, by simp⟩

private theorem primary_type_exists (huv : u ≤ v) {z : Primary p u v} (hz : z ≠ 0) :
    ∃ r ∈ Icc 1 v, ∃ h ∈ Icc 0 (v - 1), addOrderOf z = p ^ r ∧
      z ∈ divisible p h (Primary p u v) ∧ z ∉ divisible p (h + 1) (Primary p u v) := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, hrv, hr⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primary_killed huv z))
  have hr0 : 1 ≤ r := by
    by_contra hn
    have he : r = 0 := by omega
    have := (addOrderOf_dvd_iff_nsmul_eq_zero (x := z) (n := 1)).mp (by simp [hr, he])
    exact hz (by simpa using this)
  have hv0 : z ∉ divisible p v (Primary p u v) := by
    rintro ⟨x, rfl⟩
    exact hz (primary_killed huv x)
  let H := (Icc 0 (v - 1)).filter (fun h => z ∈ divisible p h (Primary p u v))
  have hne : H.Nonempty := ⟨0, mem_filter.mpr ⟨mem_Icc.mpr (by omega), divisible_zero z⟩⟩
  let h := H.max' hne
  obtain ⟨hh, hz'⟩ := mem_filter.mp (max'_mem H hne)
  refine ⟨r, mem_Icc.mpr ⟨hr0, hrv⟩, h, hh, hr, hz', ?_⟩
  intro hn
  have hle := (mem_Icc.mp hh).2
  by_cases he : h + 1 = v
  · have he' := congrArg (fun j => z ∈ divisible p j (Primary p u v)) he
    exact hv0 (Eq.mp he' hn)
  · have hmem : h + 1 ∈ H := mem_filter.mpr ⟨mem_Icc.mpr (by omega), hn⟩
    exact (Nat.not_succ_le_self h) (le_max' H _ hmem)

private theorem weight_primitive_bound (hpq : p ≠ q) (huv : u ≤ v) {s : Group p q u v a}
    (hs : Primitive s) : weight s ≤ primitiveBound p q v a := by
  obtain ⟨r, hr, h, _, hor, hh, hh'⟩ := primary_type_exists huv
    (show s.1 ≠ 0 from fun hz => hs (hz ▸ (divisible p 1 (Primary p u v)).zero_mem))
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed s.2))
  have h0 : h = 0 := by
    by_contra hn
    exact hs (divisible_antitone p (Nat.pos_of_ne_zero hn) hh)
  subst h
  rw [show s = (s.1, s.2) from rfl,
    weight_layer hpq huv (mem_Icc.mp hr).1 hor hh hh' hb, layerWeight]
  apply Nat.sub_le_of_le_add
  apply le_trans _ (Nat.le_add_right _ _)
  simp only [primaryWeight, Icc_eq_empty (by decide : ¬ 1 ≤ 0), sum_empty, mul_zero, add_zero]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (mem_Icc.mp hr).2)).trans_eq (Nat.mul_comm _ _)

private def HasType (s : Group p q u v a) (i : Layer) : Prop :=
  addOrderOf s.1 = p ^ i.1 ∧ s.1 ∈ divisible p i.2.1 (Primary p u v) ∧
    s.1 ∉ divisible p (i.2.1 + 1) (Primary p u v) ∧ addOrderOf s.2 = q ^ i.2.2

private theorem type_unique {s : Group p q u v a} {i j : Layer}
    (hi : HasType s i) (hj : HasType s j) : i = j := by
  have he : i.1 = j.1 := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    (hi.1.symm.trans hj.1)
  have hb : i.2.2 = j.2.2 := Nat.pow_right_injective (Fact.out : q.Prime).one_lt
    (hi.2.2.2.symm.trans hj.2.2.2)
  have hh : i.2.1 = j.2.1 := by
    apply le_antisymm
    · exact le_of_not_gt fun ht => hj.2.2.1 (divisible_antitone p ht hi.2.1)
    · exact le_of_not_gt fun ht => hi.2.2.1 (divisible_antitone p ht hj.2.1)
  exact Prod.ext he (Prod.ext hh hb)

omit [Fact p.Prime] in
private theorem mem_layers_iff {i : Layer} :
    i ∈ layers p u v a ↔
      (1 ≤ i.1 ∧ i.1 ≤ v) ∧ (1 ≤ i.2.1 ∧ i.2.1 < v) ∧ i.2.2 ≤ a ∧
        0 < multiplicity p u v i.1 i.2.1 := by
  simp only [layers, mem_filter, mem_product, mem_Icc, zero_le, true_and]
  omega

private theorem weight_type (hpq : p ≠ q) (huv : u ≤ v) {s : Group p q u v a} {i : Layer}
    (hi : i ∈ layers p u v a) (hs : HasType s i) :
    weight s = layerWeight p q u v a i.1 i.2.1 i.2.2 :=
  weight_layer hpq huv (mem_layers_iff.mp hi).1.1 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

private theorem card_hasType (huv : u ≤ v) {i : Layer} (hr : 1 ≤ i.1) (hb : i.2.2 ≤ a) :
    #{s ∈ (univ : Finset (Group p q u v a)) | HasType s i} =
      multiplicity p u v i.1 i.2.1 * cyclicMultiplicity q i.2.2 := by
  rw [← card_order_height (p := p) (u := u) (v := v) (h := i.2.1) hr huv,
    ← card_cyclic_order (p := q) (v := a) hb, ← card_product]
  apply congrArg Finset.card
  ext s
  constructor
  · intro hs
    have htype := (mem_filter.mp hs).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, htype.1, htype.2.1, htype.2.2.1⟩,
      mem_filter.mpr ⟨mem_univ _, htype.2.2.2⟩⟩
  · intro hs
    obtain ⟨h₁, h₂⟩ := mem_product.mp hs
    obtain ⟨hr, hh, hh'⟩ := (mem_filter.mp h₁).2
    exact mem_filter.mpr ⟨mem_univ _, hr, hh, hh', (mem_filter.mp h₂).2⟩

private theorem type_exists (huv : u ≤ v) {s : Group p q u v a} (hs : s.1 ≠ 0)
    (hs' : ¬ Primitive s) : ∃ i ∈ layers p u v a, HasType s i := by
  obtain ⟨r, hr, h, hh, ho, hh', hh''⟩ := primary_type_exists huv hs
  obtain ⟨b, hb, ho'⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed s.2))
  have hh0 : 1 ≤ h := by
    by_contra hn
    have he : h = 0 := by omega
    exact hs' (by simpa only [he, Nat.zero_add] using hh'')
  have hmu : 0 < multiplicity p u v r h := by
    rw [← card_order_height (p := p) (u := u) (v := v) (h := h) (mem_Icc.mp hr).1 huv]
    exact card_pos.mpr ⟨s.1, mem_filter.mpr ⟨mem_univ _, ho, hh', hh''⟩⟩
  refine ⟨(r, h, b), mem_layers_iff.mpr ⟨mem_Icc.mp hr, ⟨hh0, ?_⟩, hb, hmu⟩, ho, hh', hh'', ho'⟩
  change h < v
  have := (mem_Icc.mp hh).2
  omega

private theorem exists_of_mem_layers (huv : u ≤ v) {i : Layer}
    (hi : i ∈ layers p u v a) : ∃ s : Group p q u v a, HasType s i := by
  rcases mem_layers_iff.mp hi with ⟨hr, _, hb, hmu⟩
  have hν : 0 < cyclicMultiplicity q i.2.2 := by
    have hq : q.Prime := Fact.out
    by_cases he : i.2.2 = 0
    · simp [cyclicMultiplicity, he]
    · rw [cyclicMultiplicity, ite_eq_right he]
      exact Nat.mul_pos (Nat.sub_pos_of_lt hq.one_lt) (pow_pos hq.pos _)
  have hcard : 0 < #{s ∈ (univ : Finset (Group p q u v a)) | HasType s i} := by
    rw [card_hasType huv hr.1 hb]
    exact Nat.mul_pos hmu hν
  obtain ⟨s, hs⟩ := card_pos.mp hcard
  exact ⟨s, (mem_filter.mp hs).2⟩

/-- All nonzero displacements whose weights are at least the stated threshold. -/
private def highSet (p q u v a : ℕ) [Fact p.Prime] [Fact q.Prime] (t : ℕ) : Finset (Group p q u v a) :=
  univ.filter (fun s => s ≠ 0 ∧ t ≤ weight s)

private theorem high_neg {s : Group p q u v a} {t : ℕ} (hs : s ∈ highSet p q u v a t) :
    -s ∈ highSet p q u v a t := by
  simp only [highSet, mem_filter, mem_univ, true_and, neg_ne_zero, weight_neg] at hs ⊢
  exact hs

private theorem weight_mem_thresholds (hpq : p ≠ q) (huv : u ≤ v) {s : Group p q u v a}
    (hw : primitiveBound p q v a < weight s) :
    weight s ∈ thresholds p q u v a := by
  by_cases hz : s.1 = 0
  · rw [show s = (0, s.2) from Prod.ext hz rfl, weight_pure_cyclic hpq huv]
    exact mem_insert_self _ _
  · have hn : ¬ Primitive s := fun hp => hw.not_ge (weight_primitive_bound hpq huv hp)
    obtain ⟨i, hi, htype⟩ := type_exists huv hz hn
    have he := weight_type hpq huv hi htype
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨i, hi, he.symm⟩, hw⟩)

/-- Layer profiles give the actual cardinality and total weight of the high set. -/
private theorem high_totals (hpq : p ≠ q) (huv : u ≤ v) {t : ℕ}
    (ht : primitiveBound p q v a < t) (ht' : t ≤ groupSize p q u v a) :
    (highSet p q u v a t).card = (thresholdTotals p q u v a t).1 ∧
    (∑ s ∈ highSet p q u v a t, weight s) = (thresholdTotals p q u v a t).2 := by
  let H := highSet p q u v a t
  let C := H.filter (fun s => s.1 = 0)
  let T := H.filter (fun s => s.1 ≠ 0)
  let I := (layers p u v a).filter (fun i => t ≤ layerWeight p q u v a i.1 i.2.1 i.2.2)
  have hC : C.card = q ^ a - 1 := by
    rw [← ZMod.card (q ^ a), ← card_univ, ← card_erase_of_mem (mem_univ (0 : ZMod (q ^ a)))]
    refine card_bij' (fun s _ => s.2) (fun y _ => (0, y)) ?_ ?_ ?_ ?_
    · intro s hs
      rcases mem_filter.mp hs with ⟨hm, hz⟩
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro he
      exact (mem_filter.mp hm).2.1 (Prod.ext hz he)
    · intro y hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun he =>
        (mem_erase.mp hy).1 (congrArg Prod.snd he), (weight_pure_cyclic hpq huv y) ▸ ht'⟩, rfl⟩
    · intro s hs
      exact Prod.ext (mem_filter.mp hs).2.symm rfl
    · intros; rfl
  have hCsum : (∑ s ∈ C, weight s) = groupSize p q u v a * (q ^ a - 1) := by
    rw [sum_const_nat (m := groupSize p q u v a) (fun s hs => by
      have hz := (mem_filter.mp hs).2
      rw [show s = (0, s.2) from Prod.ext hz rfl, weight_pure_cyclic hpq huv]),
      hC, Nat.mul_comm]
  have htype (s : Group p q u v a) (hs : s ∈ T) : ∃ i ∈ I, HasType s i := by
    rcases mem_filter.mp hs with ⟨hh, hn⟩
    have hw := (mem_filter.mp hh).2.2
    have hp' : ¬ Primitive s := fun hp => (lt_of_lt_of_le ht hw).not_ge
      (weight_primitive_bound hpq huv hp)
    obtain ⟨i, hi, hsi⟩ := type_exists huv hn hp'
    refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩, hsi⟩
    rwa [← weight_type hpq huv hi hsi]
  let idx := fun s : Group p q u v a => if hs : s ∈ T then (htype s hs).choose else (0, 0, 0)
  have hidx (s : Group p q u v a) (hs : s ∈ T) :
      idx s ∈ I ∧ HasType s (idx s) := by simpa only [idx, dite_eq_left hs] using (htype s hs).choose_spec
  have hmap : Set.MapsTo idx (↑T : Set (Group p q u v a)) (↑I : Set Layer) :=
    fun s hs => (hidx s hs).1
  have hfiber (i : Layer) (hi : i ∈ I) :
      T.filter (fun s => idx s = i) = univ.filter (fun s => HasType s i) := by
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hs, he⟩
      exact he ▸ (hidx s hs).2
    · intro hs
      have hz : s.1 ≠ 0 := by
        intro hzero
        have hp : p.Prime := Fact.out
        have hr := (mem_layers_iff.mp (mem_filter.mp hi).1).1.1
        have hn := Nat.one_lt_pow (by omega : i.1 ≠ 0) hp.one_lt
        have horder := hs.1
        simp [hzero] at horder
        omega
      have hH : s ∈ H := mem_filter.mpr ⟨mem_univ _, fun h => hz (congrArg Prod.fst h),
        (weight_type hpq huv (mem_filter.mp hi).1 hs).symm ▸ (mem_filter.mp hi).2⟩
      have hT : s ∈ T := mem_filter.mpr ⟨hH, hz⟩
      exact ⟨hT, type_unique (hidx s hT).2 hs⟩
  have hfcard (i : Layer) (hi : i ∈ I) :
      (T.filter (fun s => idx s = i)).card =
        multiplicity p u v i.1 i.2.1 * cyclicMultiplicity q i.2.2 := by
    have hmem := mem_layers_iff.mp (mem_filter.mp hi).1
    rw [hfiber i hi, card_hasType huv hmem.1.1 hmem.2.2.1]
  have hTsum : (∑ s ∈ T, weight s) = ∑ i ∈ I,
      multiplicity p u v i.1 i.2.1 * cyclicMultiplicity q i.2.2 *
        layerWeight p q u v a i.1 i.2.1 i.2.2 := by
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro i hi
    rw [sum_const_nat (m := layerWeight p q u v a i.1 i.2.1 i.2.2) (fun s hs => by
      have hs' : s ∈ (univ : Finset (Group p q u v a)).filter (fun s => HasType s i) :=
        hfiber i hi ▸ hs
      exact weight_type hpq huv (mem_filter.mp hi).1 (mem_filter.mp hs').2), hfcard i hi]
  refine ⟨?_, ?_⟩
  · rw [← card_filter_add_card_filter_not (s := H) (p := fun s => s.1 = 0)]
    change C.card + T.card = _
    rw [hC, card_eq_sum_card_fiberwise hmap, sum_congr rfl hfcard]
    rfl
  · rw [← sum_filter_add_sum_filter_not H (fun s => s.1 = 0) weight]
    change (∑ s ∈ C, weight s) + (∑ s ∈ T, weight s) = _
    rw [hCsum, hTsum]
    rfl

/-- Every threshold is above the primitive bound and at most the group size. -/
private theorem threshold_bounds (hpq : p ≠ q) (huv : u ≤ v) (hu : 1 ≤ u) {t : ℕ}
    (ht : t ∈ thresholds p q u v a) :
    primitiveBound p q v a < t ∧ t ≤ groupSize p q u v a := by
  rcases mem_insert.mp ht with rfl | ht
  · have hp : p.Prime := Fact.out
    refine ⟨?_, le_rfl⟩
    unfold primitiveBound groupSize
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega))
      (pow_pos (Fact.out : q.Prime).pos _)
  · rcases mem_filter.mp ht with ⟨him, hlow⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp him
    obtain ⟨s, hs⟩ := exists_of_mem_layers (q := q) huv hi
    exact ⟨hlow, (weight_type hpq huv hi hs) ▸ weight_le_size s⟩

end Layers

section Generators

variable {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]

private def reduce (d : ℕ) (hd : 1 ≤ d) : ZMod (p ^ d) →+ ZMod p :=
  (ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)).toAddMonoidHom

omit [Fact p.Prime] in
private theorem reduce_nat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    reduce (p := p) d hd (n : ZMod (p ^ d)) = (n : ZMod p) := by
  exact map_natCast (ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)) n

omit [Fact p.Prime] in
private theorem reduce_surj (d : ℕ) (hd : 1 ≤ d) : Function.Surjective (reduce (p := p) d hd) :=
  ZMod.castHom_surjective (dvd_pow_self p (by omega : d ≠ 0))

private theorem reduce_zero_iff (d : ℕ) (hd : 1 ≤ d) (x : ZMod (p ^ d)) :
    reduce (p := p) d hd x = 0 ↔ x ∈ divisible p 1 (ZMod (p ^ d)) := by
  constructor
  · intro h
    have hv := congrArg (reduce (p := p) d hd) (ZMod.natCast_zmod_val x)
    rw [reduce_nat, h, CharP.cast_eq_zero_iff] at hv
    obtain ⟨k, hk⟩ := hv
    refine ⟨(k : ZMod (p ^ d)), ?_⟩
    change p ^ 1 • (k : ZMod (p ^ d)) = x
    rw [pow_one, nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨z, rfl⟩
    change reduce (p := p) d hd (p ^ 1 • z) = 0
    rw [map_nsmul, pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private def reduction (hu : 1 ≤ u) (hv : 1 ≤ v) : Group p q u v a →+ ZMod p × ZMod p :=
  ((reduce (p := p) u hu).prodMap (reduce (p := p) v hv)).comp
    (AddMonoidHom.fst (Primary p u v) (ZMod (q ^ a)))

omit [Fact p.Prime] [Fact q.Prime] in
private theorem reduction_surj (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Function.Surjective (reduction (p := p) (q := q) (a := a) hu hv) := by
  rintro ⟨x, y⟩
  obtain ⟨r, hr⟩ := reduce_surj (p := p) u hu x
  obtain ⟨s, hs⟩ := reduce_surj (p := p) v hv y
  exact ⟨((r, s), 0), Prod.ext hr hs⟩

omit [Fact q.Prime] in
private theorem primitive_iff_reduction (hu : 1 ≤ u) (hv : 1 ≤ v)
    (s : Group p q u v a) : Primitive s ↔ reduction hu hv s ≠ 0 := by
  apply not_congr
  constructor
  · rintro ⟨z, hz⟩
    apply Prod.ext
    · apply (reduce_zero_iff u hu _).mpr
      exact ⟨z.1, congrArg Prod.fst hz⟩
    · apply (reduce_zero_iff v hv _).mpr
      exact ⟨z.2, congrArg Prod.snd hz⟩
  · intro h
    obtain ⟨x, hx⟩ := (reduce_zero_iff u hu _).mp (congrArg Prod.fst h)
    obtain ⟨y, hy⟩ := (reduce_zero_iff v hv _).mp (congrArg Prod.snd h)
    exact ⟨(x, y), Prod.ext hx hy⟩

private def determinant (x : ZMod p × ZMod p) : (ZMod p × ZMod p) →+ ZMod p where
  toFun y := x.1 * y.2 - x.2 * y.1
  map_zero' := by simp
  map_add' y z := by simp only [Prod.fst_add, Prod.snd_add]; ring

omit [Fact p.Prime] in
private theorem determinant_self (x : ZMod p × ZMod p) : determinant x x = 0 := by
  change x.1 * x.2 - x.2 * x.1 = 0
  rw [mul_comm x.1 x.2, sub_self]

private theorem exists_outside_kernel {A B : Type*} [AddGroup A] [AddGroup B]
    (S : Finset A) (hS : AddSubgroup.closure (S : Set A) = ⊤)
    (f : A →+ B) (x : A) (hx : f x ≠ 0) : ∃ s ∈ S, f s ≠ 0 := by
  by_contra! h
  have hle : AddSubgroup.closure (S : Set A) ≤ f.ker :=
    (AddSubgroup.closure_le f.ker).mpr h
  rw [hS] at hle
  exact hx (hle (mem_top x))

omit [Fact q.Prime] in
private theorem independent_pair (hu : 1 ≤ u) (hv : 1 ≤ v)
    {S : Finset (Group p q u v a)} (hS : admissible S) :
    ∃ x ∈ S, ∃ y ∈ S, determinant (reduction hu hv x) (reduction hu hv y) ≠ 0 := by
  let f : Group p q u v a →+ ZMod p × ZMod p := reduction hu hv
  have hsurj := reduction_surj (p := p) (q := q) (a := a) hu hv
  have hp : p.Prime := Fact.out
  obtain ⟨x₀, hx₀⟩ := hsurj (1, 0)
  have hn : ((1, 0) : ZMod p × ZMod p) ≠ 0 := by
    intro he
    exact one_ne_zero (congrArg Prod.fst he)
  obtain ⟨x, hx, hx'⟩ := exists_outside_kernel S hS.2.2 f x₀ (hx₀ ▸ hn)
  have hdet : ∃ y : ZMod p × ZMod p, determinant (f x) y ≠ 0 := by
    by_cases hfirst : (f x).1 = 0
    · refine ⟨(1, 0), ?_⟩
      have hsnd : (f x).2 ≠ 0 := fun hsnd => hx' (Prod.ext hfirst hsnd)
      simpa [determinant] using hsnd
    · exact ⟨(0, 1), by simpa [determinant] using hfirst⟩
  obtain ⟨y₀, hy₀⟩ := hdet
  obtain ⟨y₁, hy₁⟩ := hsurj y₀
  obtain ⟨y, hy, hy'⟩ := exists_outside_kernel S hS.2.2 ((determinant (f x)).comp f) y₁
    (by
      change determinant (f x) (f y₁) ≠ 0
      have he : f y₁ = y₀ := hy₁
      rwa [he])
  exact ⟨x, hx, y, hy, hy'⟩

/-- The inverse orbit of a displacement. -/
private def inverseOrbit {G : Type*} [AddGroup G] (s : G) : Finset G := {s, -s}

private theorem orbit_neg {G : Type*} [AddGroup G] {x y : G}
    (hy : y ∈ inverseOrbit x) : -y ∈ inverseOrbit x := by
  simp only [inverseOrbit, mem_insert, mem_singleton] at hy ⊢
  rcases hy with rfl | rfl <;> simp

private theorem orbit_card {G : Type*} [AddGroup G] (x : G) :
    (inverseOrbit x).card = if x = -x then 1 else 2 := by
  by_cases h : x = -x
  · rw [ite_eq_left h, inverseOrbit, insert_eq_of_mem (mem_singleton.mpr h), card_singleton]
  · rw [ite_eq_right h, inverseOrbit, card_insert_of_notMem (fun hn => h (mem_singleton.mp hn)),
      card_singleton]

private theorem orbit_sum {G : Type*} [AddCommGroup G] [Fintype G] (x : G) :
    ∑ s ∈ inverseOrbit x, weight s = (inverseOrbit x).card * weight x := by
  apply sum_const_nat
  intro y hy
  simp only [inverseOrbit, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · rfl
  · exact weight_neg x

omit [Fact p.Prime] [Fact q.Prime] in
private theorem orbit_disjoint {x y : Group p q u v a} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (h : determinant (reduction hu hv x) (reduction hu hv y) ≠ 0) :
    Disjoint (inverseOrbit x) (inverseOrbit y) := by
  rw [disjoint_left]
  intro s hs hs'
  simp only [inverseOrbit, mem_insert, mem_singleton] at hs hs'
  have hxy : y = x ∨ y = -x := by
    rcases hs with rfl | rfl <;> rcases hs' with h₀ | h₀
    · exact Or.inl h₀.symm
    · exact Or.inr ((by simpa using congrArg Neg.neg h₀.symm))
    · exact Or.inr h₀.symm
    · exact Or.inl (neg_injective h₀.symm)
  rcases hxy with rfl | rfl
  · exact h (determinant_self _)
  · exact h (by rw [map_neg, map_neg, determinant_self, neg_zero])

private theorem involution_reduction {s : Group p q u v a} (hpq : p ≠ q) (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v)
    (hs : s = -s) (hp : Primitive s) :
    p = 2 ∧ u = 1 ∧ (reduction hu (by omega : 1 ≤ v) s).2 = 0 ∧
      addOrderOf s.1 = 2 ∧ s.2 = 0 := by
  have hp' : p.Prime := Fact.out
  have hq' : q.Prime := Fact.out
  have hs2 : 2 • s = 0 := by
    rw [two_nsmul, add_eq_zero_iff_eq_neg]
    exact hs
  have hpd : addOrderOf s.1 ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrArg Prod.fst hs2)
  have hqd : addOrderOf s.2 ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrArg Prod.snd hs2)
  obtain ⟨r, hr, _, _, ho, _, _⟩ := primary_type_exists huv
    (show s.1 ≠ 0 from fun hz => hp (hz ▸ (divisible p 1 (Primary p u v)).zero_mem))
  have hr' := (mem_Icc.mp hr).1
  have h2 : p ^ r = 2 := by
    rw [ho] at hpd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hpd
    have hlt := Nat.one_lt_pow (by omega : r ≠ 0) hp'.one_lt
    omega
  have hpp : p = 2 := by
    have hle := Nat.pow_le_pow_right hp'.pos hr'
    rw [pow_one, h2] at hle
    exact le_antisymm hle hp'.two_le
  have coord {d : ℕ} (h : 2 ≤ d) {z : ZMod (p ^ d)} (hz : 2 • z = 0) :
      z ∈ divisible p 1 (ZMod (p ^ d)) := by
    have hdiv : p ^ d ∣ 2 * z.val := by
      apply (CharP.cast_eq_zero_iff (ZMod (p ^ d)) (p ^ d) _).mp
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul] using hz
    have hdiv' : p ∣ z.val := by
      have hh := (pow_dvd_pow p h).trans hdiv
      rw [pow_two, ← hpp] at hh
      exact Nat.dvd_of_mul_dvd_mul_left hp'.pos hh
    obtain ⟨k, hk⟩ := hdiv'
    exact ⟨(k : ZMod (p ^ d)), by
      change p ^ 1 • (k : ZMod (p ^ d)) = z
      rw [pow_one, nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩
  have hfst : 2 • s.1.1 = 0 := congrArg (fun x : Group p q u v a => x.1.1) hs2
  have hsnd : 2 • s.1.2 = 0 := congrArg (fun x : Group p q u v a => x.1.2) hs2
  have hb := coord hv hsnd
  have hu' : u = 1 := by
    by_contra h
    obtain ⟨x, hx⟩ := coord (by omega : 2 ≤ u) hfst
    obtain ⟨y, hy⟩ := hb
    exact hp ⟨(x, y), Prod.ext hx hy⟩
  have hq2 : q ≠ 2 := by
    intro hq
    exact hpq (hpp.trans hq.symm)
  have hy : s.2 = 0 := by
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq').mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed s.2))
    by_cases h : b = 0
    · exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa [h] using hb)
    · have hd : q ∣ 2 := (dvd_pow_self q h).trans (hb ▸ hqd)
      exact False.elim (hq2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hq'.two_le))
  exact ⟨hpp, hu', (reduce_zero_iff v (by omega) _).mpr hb, ho.trans h2, hy⟩


omit [Fact p.Prime] [Fact q.Prime] in
private theorem primitive_neg {s : Group p q u v a} (hs : Primitive s) : Primitive (-s) := by
  intro h
  exact hs (by simpa only [neg_neg, Prod.fst_neg] using (divisible p 1 (Primary p u v)).neg_mem h)

private theorem primitive_weight_pure (hpq : p ≠ q) (huv : u ≤ v)
    {s : Group p q u v a} (hs : Primitive s) (hy : s.2 = 0) {r : ℕ} (hr : 0 < r)
    (hor : addOrderOf s.1 = p ^ r) : weight s = p ^ r * q ^ a := by
  rw [show s = (s.1, s.2) from rfl,
    weight_layer hpq huv hr hor ⟨s.1, by simp⟩ hs (by simp [hy] : addOrderOf s.2 = q ^ 0)]
  simp [layerWeight, primaryWeight, cyclicStrict, Nat.mul_comm]

private theorem involution_weight (hpq : p ≠ q) (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v)
    {s : Group p q u v a} (hs : s = -s) (hprim : Primitive s) :
    weight s = 2 * q ^ a := by
  obtain ⟨hp, _, _, hor, hy⟩ := involution_reduction hpq hu huv hv hs hprim
  have hw := primitive_weight_pure hpq huv hprim hy (r := 1) (by decide) (by simpa [hp] using hor)
  simpa [hp] using hw

/-- Every admissible set has a primitive subset with one allowed orbit cardinality
and at most its stated weight. -/
private theorem selected_generators (hpq : p ≠ q) (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v)
    {S : Finset (Group p q u v a)} (hS : admissible S) :
    ∃ B ∈ generatorPatterns p q u v a, ∃ R ⊆ S,
      (∀ s ∈ R, Primitive s) ∧ R.card = B.1 ∧ (∑ s ∈ R, weight s) ≤ B.2 := by
  have hv' : 1 ≤ v := by omega
  obtain ⟨x, hx, y, hy, hdet⟩ := independent_pair hu hv' hS
  have hx' : Primitive x := (primitive_iff_reduction hu hv' _).mpr fun he =>
    hdet (by simp [he, determinant])
  have hy' : Primitive y := (primitive_iff_reduction hu hv' _).mpr fun he =>
    hdet (he ▸ map_zero _)
  let R := inverseOrbit x ∪ inverseOrbit y
  have hdis := orbit_disjoint hu hv' hdet
  have hR : R ⊆ S := by
    intro s hs
    simp only [R, mem_union, inverseOrbit, mem_insert, mem_singleton] at hs
    rcases hs with (he | he) | (he | he) <;> subst s
    · exact hx
    · exact hS.2.1 _ hx
    · exact hy
    · exact hS.2.1 _ hy
  have hprim : ∀ s ∈ R, Primitive s := by
    intro s hs
    simp only [R, mem_union, inverseOrbit, mem_insert, mem_singleton] at hs
    rcases hs with (he | he) | (he | he) <;> subst s
    · exact hx'
    · exact primitive_neg hx'
    · exact hy'
    · exact primitive_neg hy'
  have hsum : (∑ s ∈ R, weight s) =
      (inverseOrbit x).card * weight x + (inverseOrbit y).card * weight y := by
    rw [sum_union hdis, orbit_sum, orbit_sum]
  have hcard := card_union_of_disjoint hdis
  have hxW := weight_primitive_bound hpq huv hx'
  have hyW := weight_primitive_bound hpq huv hy'
  rcases em (x = -x) with hxi | hxi <;> rcases em (y = -y) with hyi | hyi
  · obtain ⟨_, _, hx₂, _, _⟩ := involution_reduction hpq hu huv hv hxi hx'
    obtain ⟨_, _, hy₂, _, _⟩ := involution_reduction hpq hu huv hv hyi hy'
    exact False.elim (hdet (by simp [determinant, hx₂, hy₂]))
  · obtain ⟨hp, hu', _, _, _⟩ := involution_reduction hpq hu huv hv hxi hx'
    simp only [orbit_card, ite_eq_left hxi, ite_eq_right hyi] at hcard hsum
    refine ⟨(3, 2 * primitiveBound p q v a + 2 * q ^ a), by simp [generatorPatterns, hp, hu'],
      R, hR, hprim, hcard, ?_⟩
    rw [hsum, involution_weight hpq hu huv hv hxi hx']
    omega
  · obtain ⟨hp, hu', _, _, _⟩ := involution_reduction hpq hu huv hv hyi hy'
    simp only [orbit_card, ite_eq_right hxi, ite_eq_left hyi] at hcard hsum
    refine ⟨(3, 2 * primitiveBound p q v a + 2 * q ^ a), by simp [generatorPatterns, hp, hu'],
      R, hR, hprim, hcard, ?_⟩
    rw [hsum, involution_weight hpq hu huv hv hyi hy']
    omega
  · simp only [orbit_card, ite_eq_right hxi, ite_eq_right hyi] at hcard hsum
    refine ⟨(4, 4 * primitiveBound p q v a), mem_insert_self _ _, R, hR, hprim, hcard, ?_⟩
    rw [hsum]
    omega

private theorem neg_fixed_dvd_two {A : Type*} [AddGroup A] {x : A} (hx : x = -x) :
    addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [two_nsmul, add_eq_zero_iff_eq_neg]
      exact hx)

private theorem basis_closure {S : Finset (Group p q u v a)}
    (hx : ((1, 0), 0) ∈ closure (S : Set (Group p q u v a)))
    (hy : ((0, 1), 0) ∈ closure (S : Set (Group p q u v a)))
    (hz : ((0, 0), 1) ∈ closure (S : Set (Group p q u v a))) :
    closure (S : Set (Group p q u v a)) = ⊤ := by
  apply top_unique
  intro x _
  have he : x = x.1.1.val • (((1, 0), 0) : Group p q u v a) +
      x.1.2.val • (((0, 1), 0) : Group p q u v a) +
      x.2.val • (((0, 0), 1) : Group p q u v a) := by
    apply Prod.ext
    · apply Prod.ext <;>
        simp [nsmul_eq_mul]
    · simp [nsmul_eq_mul]
  rw [he]
  let H := closure (S : Set (Group p q u v a))
  exact H.add_mem (H.add_mem (H.nsmul_mem hx _) (H.nsmul_mem hy _)) (H.nsmul_mem hz _)

/-- Each generator pattern is realized by a pure primary subset which generates
together with the high set at every allowed threshold. -/
private theorem realizes_pattern (hpq : p ≠ q) (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v)
    (ha : 1 ≤ a) {t : ℕ} (ht : t ∈ thresholds p q u v a) {B : ℕ × ℕ}
    (hB : B ∈ generatorPatterns p q u v a) :
    ∃ R : Finset (Group p q u v a), Disjoint (highSet p q u v a t) R ∧
      R.card = B.1 ∧ (∑ s ∈ R, weight s) = B.2 ∧ admissible (highSet p q u v a t ∪ R) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hv' : 1 ≤ v := by omega
  let x : Group p q u v a := ((0, 1), 0)
  let y : Group p q u v a := ((1, 1), 0)
  let z : Group p q u v a := ((1, 0), 0)
  let g : Group p q u v a := ((0, 0), 1)
  have hw := threshold_bounds (q := q) hpq huv hu ht
  have hxred : reduction hu hv' x = (0, 1) := by
    change (reduce u hu 0, reduce v hv' 1) = (0, 1)
    rw [map_zero, ← Nat.cast_one (R := ZMod (p ^ v)), reduce_nat, Nat.cast_one]
  have hyred : reduction hu hv' y = (1, 1) := by
    change (reduce u hu 1, reduce v hv' 1) = (1, 1)
    rw [← Nat.cast_one (R := ZMod (p ^ u)), ← Nat.cast_one (R := ZMod (p ^ v)),
      reduce_nat, reduce_nat, Nat.cast_one]
  have hzred : reduction hu hv' z = (1, 0) := by
    change (reduce u hu 1, reduce v hv' 0) = (1, 0)
    rw [map_zero, ← Nat.cast_one (R := ZMod (p ^ u)), reduce_nat, Nat.cast_one]
  have hxprim : Primitive x := (primitive_iff_reduction hu hv' _).mpr (by
    rw [hxred]
    exact fun he => one_ne_zero (congrArg Prod.snd he))
  have hyprim : Primitive y := (primitive_iff_reduction hu hv' _).mpr (by
    rw [hyred]
    exact fun he => one_ne_zero (congrArg Prod.snd he))
  have hzprim : Primitive z := (primitive_iff_reduction hu hv' _).mpr (by
    rw [hzred]
    exact fun he => one_ne_zero (congrArg Prod.fst he))
  have hoX : addOrderOf x.1 = p ^ v := by
    simp [x, Prod.addOrderOf_mk, ZMod.addOrderOf_one]
  have hoY : addOrderOf y.1 = p ^ v := by
    simp [y, Prod.addOrderOf_mk, ZMod.addOrderOf_one, Nat.lcm_eq_right (pow_dvd_pow p huv)]
  have hoZ : addOrderOf z.1 = p ^ u := by
    simp [z, Prod.addOrderOf_mk, ZMod.addOrderOf_one]
  have hcardX : (inverseOrbit x).card = 2 := by
    have hne : x ≠ -x := by
      intro he
      have hdiv := neg_fixed_dvd_two (congrArg Prod.fst he)
      rw [hoX] at hdiv
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      have hlt := Nat.pow_lt_pow_right hp.one_lt (show 1 < v by omega)
      rw [pow_one] at hlt
      exact (hp.two_le.trans_lt hlt).not_ge hle
    rw [orbit_card, ite_eq_right hne]
  have hcardY : (inverseOrbit y).card = 2 := by
    have hne : y ≠ -y := by
      intro he
      have hdiv := neg_fixed_dvd_two (congrArg Prod.fst he)
      rw [hoY] at hdiv
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
      have hlt := Nat.pow_lt_pow_right hp.one_lt (show 1 < v by omega)
      rw [pow_one] at hlt
      exact (hp.two_le.trans_lt hlt).not_ge hle
    rw [orbit_card, ite_eq_right hne]
  have hxw := primitive_weight_pure hpq huv hxprim rfl hv' hoX
  have hyw := primitive_weight_pure hpq huv hyprim rfl hv' hoY
  have hg : g ∈ highSet p q u v a t := by
    have hqpow := Nat.one_lt_pow (by omega : a ≠ 0) hq.one_lt
    have : Fact (1 < q ^ a) := ⟨hqpow⟩
    refine mem_filter.mpr ⟨mem_univ _, fun he => one_ne_zero (congrArg Prod.snd he), ?_⟩
    exact (weight_pure_cyclic hpq huv (1 : ZMod (q ^ a))) ▸ hw.2
  have build (s : Group p q u v a) (hs : Primitive s)
      (hd : determinant (reduction hu hv' x) (reduction hu hv' s) ≠ 0)
      (hzgen : ∀ H : AddSubgroup (Group p q u v a), x ∈ H → s ∈ H → z ∈ H)
      (hcs : (inverseOrbit s).card = B.1 - 2) (hk : 2 ≤ B.1)
      (hws : 2 * primitiveBound p q v a + (inverseOrbit s).card * weight s = B.2) :
      ∃ R : Finset (Group p q u v a), Disjoint (highSet p q u v a t) R ∧
        R.card = B.1 ∧ (∑ s ∈ R, weight s) = B.2 ∧ admissible (highSet p q u v a t ∪ R) := by
    let R := inverseOrbit x ∪ inverseOrbit s
    let H := highSet p q u v a t
    have hd' := orbit_disjoint hu hv' hd
    have hprim : ∀ w ∈ R, Primitive w := by
      intro w hw
      simp only [R, mem_union, inverseOrbit, mem_insert, mem_singleton] at hw
      rcases hw with (he | he) | (he | he) <;> subst w
      · exact hxprim
      · exact primitive_neg hxprim
      · exact hs
      · exact primitive_neg hs
    have hxmem : x ∈ H ∪ R := mem_union_right _ (mem_union_left _ (by simp [inverseOrbit]))
    have hsmem : s ∈ H ∪ R := mem_union_right _ (mem_union_right _ (by simp [inverseOrbit]))
    refine ⟨R, disjoint_left.mpr ?_, ?_, ?_, ?_⟩
    · intro w hh hr
      exact hw.1.not_ge ((mem_filter.mp hh).2.2.trans (weight_primitive_bound hpq huv (hprim w hr)))
    · rw [card_union_of_disjoint hd', hcardX, hcs]
      omega
    · rw [sum_union hd', orbit_sum, orbit_sum, hcardX, hxw]
      exact hws
    · refine ⟨fun he => ?_, ?_, ?_⟩
      · rcases mem_union.mp he with hi | hi
        · exact (mem_filter.mp hi).2.1 rfl
        · exact hprim 0 hi (AddSubgroup.zero_mem _)
      · intro w hw
        rcases mem_union.mp hw with hi | hi
        · exact mem_union_left _ (high_neg hi)
        · exact mem_union_right _ <| (mem_union.mp hi).elim
            (fun h => mem_union_left _ (orbit_neg h)) (fun h => mem_union_right _ (orbit_neg h))
      · exact basis_closure
          (hzgen _ (subset_closure hxmem) (subset_closure hsmem))
          (subset_closure hxmem) (subset_closure (mem_union_left _ hg))
  rcases mem_insert.mp hB with hB | hB
  · subst B
    apply build y hyprim
    · rw [hxred, hyred]
      simp [determinant]
    · intro K hX hY
      have he : y - x = z := by simp [x, y, z]
      exact he ▸ K.sub_mem hY hX
    · exact hcardY
    · omega
    · rw [hcardY, hyw]
      change 2 * primitiveBound p q v a + 2 * primitiveBound p q v a = 4 * primitiveBound p q v a
      omega
  · by_cases h : p = 2 ∧ u = 1
    · have hB' : B = (3, 2 * primitiveBound p q v a + 2 * q ^ a) := by
        simpa only [ite_eq_left h, mem_singleton] using hB
      subst B
      have ho : addOrderOf z = 2 := by
        simp [z, Prod.addOrderOf_mk, ZMod.addOrderOf_one, h.1, h.2]
      have hneg : z = -z := by
        have h2 := (addOrderOf_dvd_iff_nsmul_eq_zero (x := z) (n := 2)).mp
          (by rw [ho])
        rwa [two_nsmul, add_eq_zero_iff_eq_neg] at h2
      have hzcard : (inverseOrbit z).card = 1 := by rw [orbit_card, ite_eq_left hneg]
      apply build z hzprim
      · rw [hxred, hzred]
        simp [determinant]
      · intro _ _ hZ
        exact hZ
      · exact hzcard
      · omega
      · rw [hzcard, one_mul, primitive_weight_pure hpq huv hzprim rfl hu hoZ, h.1, h.2]
        simp
    · simp only [ite_eq_right h, notMem_empty] at hB

end Generators

/-- The remaining range of Rabiei and Iranmanesh's open problem on printed page 14. -/
def claim : Prop :=
  ∀ (p q u v a : ℕ) [Fact p.Prime] [Fact q.Prime],
    p ≠ q → 1 ≤ u → u ≤ v → ∀ (_ : 2 ≤ v), 1 ≤ a →
    haveI : Fact (1 < p ^ v) := ⟨Nat.one_lt_pow (by omega : v ≠ 0) (Fact.out : p.Prime).one_lt⟩
    connectedDensity (G := Group p q u v a) = closedDensity p q u v a ∧
    (candidateIndices p q u v a).card ≤ 2 * (1 + v * (v - 1) * (a + 1))

private theorem candidateIndices_card (p q u v a : ℕ) :
    (candidateIndices p q u v a).card ≤ 2 * (1 + v * (v - 1) * (a + 1)) := by
  have hL : (layers p u v a).card ≤ v * ((v - 1) * (a + 1)) := by
    unfold layers
    exact (card_filter_le _ _).trans_eq (by simp [card_product, Nat.card_Icc])
  have ht : (thresholds p q u v a).card ≤ 1 + v * (v - 1) * (a + 1) := by
    unfold thresholds
    calc
      _ ≤ _ + 1 := card_insert_le _ _
      _ ≤ (layers p u v a).card + 1 :=
        Nat.add_le_add_right ((card_filter_le _ _).trans card_image_le) _
      _ ≤ _ := by rw [Nat.mul_assoc, Nat.add_comm 1]; exact Nat.add_le_add_right hL _
  have hB : (generatorPatterns p q u v a).card ≤ 2 := by
    unfold generatorPatterns
    refine (card_insert_le _ _).trans ?_
    split <;> simp
  rw [candidateIndices, card_product, Nat.mul_comm 2]
  exact Nat.mul_le_mul ht hB

private theorem candidate_eq_density {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]
    {t : ℕ} {B : ℕ × ℕ} {R : Finset (Group p q u v a)}
    (hpq : p ≠ q) (huv : u ≤ v) (hu : 1 ≤ u) (ht : t ∈ thresholds p q u v a)
    (hdis : Disjoint (highSet p q u v a t) R) (hRc : R.card = B.1)
    (hRw : (∑ s ∈ R, weight s) = B.2) :
    density (highSet p q u v a t ∪ R) = candidate p q u v a (t, B) := by
  have hb := threshold_bounds (q := q) hpq huv hu ht
  have ht' := high_totals hpq huv hb.1 hb.2
  unfold density candidate
  rw [card_group, card_union_of_disjoint hdis, ← Nat.cast_sum, sum_union hdis, hRc, hRw,
    ht'.1, ht'.2, Nat.cast_add, Nat.cast_add]

private theorem pattern_card_pos {p q u v a : ℕ} {B : ℕ × ℕ}
    (hB : B ∈ generatorPatterns p q u v a) : 0 < B.1 := by
  rcases mem_insert.mp hB with rfl | hB
  · omega
  · split at hB
    · have he := mem_singleton.mp hB
      rw [he]
      omega
    · simp at hB

private theorem density_eq_by_excess {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (hn : 0 < S.card) (A : ℚ) :
    A / Fintype.card G ≤ density S ↔ 0 ≤ ∑ s ∈ S, ((weight s : ℚ) - A) := by
  have hN : (0 : ℚ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℚ) < S.card := by exact_mod_cast hn
  rw [density, div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hN,
    le_div_iff₀ hS, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sub_nonneg, mul_comm A]

private theorem density_le_one {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (S : Finset (Group p q u v a)) : density S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [density]
  · have hN : (0 : ℚ) < Fintype.card (Group p q u v a) := by exact_mod_cast Fintype.card_pos
    have hS : (0 : ℚ) < S.card := by exact_mod_cast hne.card_pos
    rw [density, div_le_iff₀ (mul_pos hN hS), one_mul, mul_comm]
    calc
      _ ≤ ∑ _ ∈ S, (groupSize p q u v a : ℚ) := sum_le_sum fun s _ => by
        exact_mod_cast weight_le_size s
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_group]

private theorem highSet_at_average {p q u v a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (huv : u ≤ v) {A : ℚ} (hW : (primitiveBound p q v a : ℚ) < A)
    (hN : A ≤ groupSize p q u v a) :
    ∃ t ∈ thresholds p q u v a, ∀ s : Group p q u v a,
      s ∈ highSet p q u v a t ↔ s ≠ 0 ∧ A ≤ weight s := by
  let L := (thresholds p q u v a).filter (fun t : ℕ => A ≤ (t : ℚ))
  have hL : L.Nonempty := ⟨groupSize p q u v a, mem_filter.mpr
    ⟨mem_insert_self _ _, hN⟩⟩
  let t := L.min' hL
  have ht := mem_filter.mp (min'_mem L hL)
  refine ⟨t, ht.1, fun s => ?_⟩
  simp only [highSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hn, hle⟩
    exact ⟨hn, ht.2.trans (by exact_mod_cast hle)⟩
  · rintro ⟨hn, hle⟩
    have hw : primitiveBound p q v a < weight s := by
      exact_mod_cast hW.trans_le hle
    exact ⟨hn, min'_le L _ (mem_filter.mpr ⟨weight_mem_thresholds hpq huv hw, hle⟩)⟩

private theorem density_formula (p q u v a : ℕ) [Fact p.Prime] [Fact q.Prime]
    [Nontrivial (Group p q u v a)] (hpq : p ≠ q)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v) (ha : 1 ≤ a) :
    connectedDensity (G := Group p q u v a) = closedDensity p q u v a := by
  let N : ℕ := groupSize p q u v a
  let W : ℕ := primitiveBound p q v a
  have hN : (0 : ℚ) < N := by
    dsimp only [N]
    rw [← card_group (p := p) (q := q) (u := u) (v := v) (a := a)]
    exact_mod_cast Fintype.card_pos (α := Group p q u v a)
  have hNW : W < N := (threshold_bounds (q := q) hpq huv hu (mem_insert_self N _)).1
  have hlow : closedDensity p q u v a ≤ connectedDensity (G := Group p q u v a) := by
    apply (sup'_le_iff _ (candidate p q u v a)).mpr
    intro i hi
    obtain ⟨ht, hB⟩ := mem_product.mp hi
    obtain ⟨R, hdis, hRc, hRw, hadm⟩ := realizes_pattern hpq hu huv hv ha ht hB
    rw [← candidate_eq_density hpq huv hu ht hdis hRc hRw]
    exact le_sup' density (mem_filter.mpr ⟨mem_univ _, hadm⟩)
  refine le_antisymm ?_ hlow
  obtain ⟨S, hS, hmax⟩ := exists_mem_eq_sup' (f := density)
    (s := (univ : Finset (Finset (Group p q u v a))).filter admissible) _
  have hρ : connectedDensity (G := Group p q u v a) = density S := hmax
  have hAdm := (mem_filter.mp hS).2
  have hWlt : (W : ℚ) / N < connectedDensity (G := Group p q u v a) := by
    let B : ℕ × ℕ := (4, 4 * W)
    have hB : B ∈ generatorPatterns p q u v a := mem_insert_self _ _
    have ht : N ∈ thresholds p q u v a := mem_insert_self _ _
    obtain ⟨R, hdis, hRc, hRw, hAd⟩ := realizes_pattern hpq hu huv hv ha ht hB
    let H := highSet p q u v a N
    have hHigh (s : Group p q u v a) (hs : s ∈ H) : weight s = N :=
      le_antisymm (weight_le_size s) (mem_filter.mp hs).2.2
    have hHighPos : 0 < H.card := by
      have hq : q.Prime := Fact.out
      have : Fact (1 < q ^ a) := ⟨Nat.one_lt_pow (by omega : a ≠ 0) hq.one_lt⟩
      refine card_pos.mpr ⟨(0, 1), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
      · exact fun he => one_ne_zero (congrArg Prod.snd he)
      · exact (weight_pure_cyclic hpq huv (1 : ZMod (q ^ a))) ▸ le_rfl
    have hbase : (W : ℚ) / N < density (H ∪ R) := by
      have hUH : (0 : ℚ) < ((H ∪ R).card : ℚ) := by
        exact_mod_cast card_pos.mpr (hHighPos |> card_pos.mp |>.mono subset_union_left)
      have hp : (0 : ℚ) < (H.card : ℚ) := by exact_mod_cast hHighPos
      have hn : (W : ℚ) < N := by exact_mod_cast hNW
      have hprod := mul_pos hp (sub_pos.mpr hn)
      rw [density, card_group, lt_div_iff₀ (mul_pos hN hUH), ← mul_assoc,
        div_mul_cancel₀ _ hN.ne', ← Nat.cast_sum, sum_union hdis,
        sum_const_nat hHigh, hRw, card_union_of_disjoint hdis, hRc]
      dsimp only [B, Prod.fst, Prod.snd]
      push_cast
      change (W : ℚ) * ((H.card : ℚ) + 4) < (H.card : ℚ) * N + 4 * W
      linarith
    exact hbase.trans_le (le_sup' density (mem_filter.mpr ⟨mem_univ _, hAd⟩))
  let A : ℚ := N * density S
  have hWA : (W : ℚ) < A := by
    rw [hρ, div_lt_iff₀ hN] at hWlt
    simpa [A, mul_comm] using hWlt
  have hAN : A ≤ N := by
    exact (mul_le_mul_of_nonneg_left (density_le_one S) hN.le).trans_eq (mul_one _)
  obtain ⟨t, ht, hset⟩ := highSet_at_average hpq huv hWA hAN
  obtain ⟨B, hB, R, hRS, hRP, hRc, hRw⟩ := selected_generators hpq hu huv hv hAdm
  obtain ⟨R', hdis, hRc', hRw', hAd'⟩ := realizes_pattern hpq hu huv hv ha ht hB
  let H := highSet p q u v a t
  let excess := fun s : Group p q u v a => (weight s : ℚ) - A
  have hsum_S : 0 ≤ ∑ s ∈ S, excess s := by
    have hpos : 0 < S.card := (pattern_card_pos hB).trans_le (hRc ▸ card_le_card hRS)
    apply (density_eq_by_excess S hpos A).mp
    rw [card_group]
    exact (mul_div_cancel_left₀ _ hN.ne').le
  have hHnonneg (s : Group p q u v a) (hs : s ∈ H) : 0 ≤ excess s :=
    sub_nonneg.mpr ((hset s).mp hs).2
  have houtside (s : Group p q u v a) (hs : s ∈ S) (hh : s ∉ H) : excess s ≤ 0 := by
    have hn : s ≠ 0 := fun he => hAdm.1 (he ▸ hs)
    exact sub_nonpos.mpr (le_of_not_ge fun h => hh ((hset s).mpr ⟨hn, h⟩))
  have hRoutside : R ⊆ S \ H := by
    intro s hs
    refine mem_sdiff.mpr ⟨hRS hs, ?_⟩
    intro hh
    have hle : (weight s : ℚ) ≤ W := by
      exact_mod_cast weight_primitive_bound hpq huv (hRP s hs)
    exact hWA.not_ge (((hset s).mp hh).2.trans hle)
  have hsumR : (∑ s ∈ R, excess s) ≤ ∑ s ∈ R', excess s := by
    simp only [excess, sum_sub_distrib, sum_const, nsmul_eq_mul, hRc, hRc']
    rw [← Nat.cast_sum, ← Nat.cast_sum, hRw']
    exact sub_le_sub_right (by exact_mod_cast hRw) _
  have hHS : (∑ s ∈ S ∩ H, excess s) ≤ ∑ s ∈ H, excess s :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun s hs _ => hHnonneg s hs)
  have hRS' : (∑ s ∈ S \ H, excess s) ≤ ∑ s ∈ R, excess s :=
    sum_le_sum_of_subset_of_nonpos hRoutside (fun s hs _ =>
      houtside s (mem_sdiff.mp hs).1 (mem_sdiff.mp hs).2)
  have hPartition : S = (S ∩ H) ∪ (S \ H) := by ext s; simp; tauto
  have hDisj : Disjoint (S ∩ H) (S \ H) := by
    rw [disjoint_left]
    exact fun s hs hns => (mem_sdiff.mp hns).2 (mem_inter.mp hs).2
  have hFinal : 0 ≤ ∑ s ∈ H ∪ R', excess s := by
    rw [sum_union hdis]
    calc
      _ ≤ ∑ s ∈ S, excess s := hsum_S
      _ = (∑ s ∈ S ∩ H, excess s) + ∑ s ∈ S \ H, excess s := by
        nth_rw 1 [hPartition]
        exact sum_union hDisj
      _ ≤ _ := add_le_add hHS (hRS'.trans hsumR)
  have hpos : 0 < (H ∪ R').card := (pattern_card_pos hB).trans_le
    (hRc' ▸ card_le_card subset_union_right)
  have hδ := (density_eq_by_excess (H ∪ R') hpos A).mpr hFinal
  rw [card_group, show A / (N : ℚ) = density S from mul_div_cancel_left₀ _ hN.ne',
    candidate_eq_density hpq huv hu ht hdis hRc' hRw'] at hδ
  rw [hρ]
  exact hδ.trans (le_sup' (candidate p q u v a) (mem_product.mpr ⟨ht, hB⟩))

/-- The exact remaining-range density and the candidate bound of the parameter formula. -/
theorem result : claim := by
  intro p q u v a _ _ hpq hu huv hv ha
  let : Fact (1 < p ^ v) := ⟨Nat.one_lt_pow (by omega : v ≠ 0) (Fact.out : p.Prime).one_lt⟩
  exact ⟨density_formula p q u v a hpq hu huv hv ha, candidateIndices_card p q u v a⟩

#print axioms result

end D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity
