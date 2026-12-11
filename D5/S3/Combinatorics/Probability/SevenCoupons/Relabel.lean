/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Relabel
   generality: I
   mirror-B: none(waiver:explained-by-seven-coupon-optimum-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Reduction to a fixed disjoint pair by permuting coupons. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.SupportReduction
import Mathlib.Logic.Equiv.Fintype

/-! Coupon relabeling reduces the certificate to a fixed disjoint pair. -/

open Finset
open scoped BigOperators

namespace ZderzhikovSupport

set_option linter.deprecated false

/-- Relabel the coupons in a draw. -/
def relabel (e : Equiv.Perm (Fin 7)) : Triple ≃ Triple where
  toFun A := ⟨A.val.map e.toEmbedding, by rw [card_map, A.property]⟩
  invFun A := ⟨A.val.map e.symm.toEmbedding, by rw [card_map, A.property]⟩
  left_inv A := by
    apply Subtype.ext
    ext i
    simp [mem_map_equiv]
  right_inv A := by
    apply Subtype.ext
    ext i
    simp [mem_map_equiv]

@[simp] theorem relabel_val (e : Equiv.Perm (Fin 7)) (A : Triple) :
    (relabel e A).val = A.val.map e.toEmbedding := rfl

@[simp] theorem covers_relabel (e : Equiv.Perm (Fin 7)) (A B C : Triple) :
    Covers (relabel e A) (relabel e B) (relabel e C) ↔ Covers A B C := by
  simp only [Covers, relabel_val, ← map_union]
  nth_rw 1 [← map_univ_equiv e]
  exact (map_injective e.toEmbedding).eq_iff

theorem rectangle_relabel (e : Equiv.Perm (Fin 7)) (S : Finset Triple) :
    Rectangle S → Rectangle (S.map (relabel e).toEmbedding) := by
  rintro ⟨p, q, D, E, hpq, hDE, hD, hE, hpD, hqD, hpE, hqE,
    A, B, C, F, hA, hB, hC, hF, hsA, hsB, hsC, hsF⟩
  refine ⟨e p, e q, D.map e.toEmbedding, E.map e.toEmbedding, e.injective.ne hpq,
    (map_injective e.toEmbedding).ne hDE, by simpa, by simpa,
    by simpa [mem_map_equiv], by simpa [mem_map_equiv],
    by simpa [mem_map_equiv], by simpa [mem_map_equiv],
    relabel e A, relabel e B, relabel e C, relabel e F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [relabel_val, hA, map_insert]
    rfl
  · rw [relabel_val, hB, map_insert]
    rfl
  · rw [relabel_val, hC, map_insert]
    rfl
  · rw [relabel_val, hF, map_insert]
    rfl
  · exact mem_map.mpr ⟨A, hsA, rfl⟩
  · exact mem_map.mpr ⟨B, hsB, rfl⟩
  · exact mem_map.mpr ⟨C, hsC, rfl⟩
  · exact mem_map.mpr ⟨F, hsF, rfl⟩

/-- An ordered disjoint pair of draws can be sent to any other such pair. -/
theorem exists_relabel_disjoint_pair {A B A' B' : Triple}
    (h : Disjoint A.val B.val) (h' : Disjoint A'.val B'.val) :
    ∃ e : Equiv.Perm (Fin 7), relabel e A = A' ∧ relabel e B = B' := by
  let ea := Finset.equivOfCardEq (A.property.trans A'.property.symm)
  let eb := Finset.equivOfCardEq (B.property.trans B'.property.symm)
  let g := (Equiv.Finset.union _ _ h).symm.trans
    ((ea.sumCongr eb).trans (Equiv.Finset.union _ _ h'))
  let e := g.extendSubtype
  have ha : ∀ i ∈ A.val, e i ∈ A'.val := by
    intro i hi
    have hiu : i ∈ A.val ∪ B.val := mem_union_left _ hi
    rw [Equiv.extendSubtype_apply_of_mem g i hiu]
    change (g ⟨i, hiu⟩).val ∈ A'.val
    simp [g, Equiv.Finset.union_symm_left h hi hiu]
  have hb : ∀ i ∈ B.val, e i ∈ B'.val := by
    intro i hi
    have hiu : i ∈ A.val ∪ B.val := mem_union_right _ hi
    rw [Equiv.extendSubtype_apply_of_mem g i hiu]
    change (g ⟨i, hiu⟩).val ∈ B'.val
    simp [g, Equiv.Finset.union_symm_right h hi hiu]
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    apply eq_of_subset_of_card_le (fun i hi => ?_) (by rw [relabel_val, card_map, A.property, A'.property])
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact ha j hj
  · apply Subtype.ext
    apply eq_of_subset_of_card_le (fun i hi => ?_) (by rw [relabel_val, card_map, B.property, B'.property])
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact hb j hj

/-- First draw in the disjoint pair used by the finite classification. -/
def fixedFirst : Triple := ⟨{0, 1, 2}, by decide⟩

/-- Second draw in the disjoint pair used by the finite classification. -/
def fixedSecond : Triple := ⟨{3, 4, 5}, by decide⟩

set_option maxHeartbeats 1200000 in
/-- The certificate only needs the pair-complete, rectangle-free supports containing
the fixed pair. The conclusion has arbitrary real simplex weights. -/
theorem upper_bound_of_fixed_pair
    (h : ∀ w ∈ stdSimplex ℝ Triple, PairCompletion (support w) →
      (¬ Rectangle (support w)) → fixedFirst ∈ support w → fixedSecond ∈ support w →
      probability w ≤ 1 / 3) :
    ∀ x ∈ stdSimplex ℝ Triple, probability x ≤ 1 / 3 := by
  apply upper_bound_of_reduced
  intro x hx hp hr hd
  obtain ⟨A, hA, B, hB, hAB⟩ := hd
  have hfixed : Disjoint fixedFirst.val fixedSecond.val := by decide
  obtain ⟨e, heA, heB⟩ := exists_relabel_disjoint_pair hAB hfixed
  let r := relabel e
  let w := fun C => x (r.symm C)
  have hw : w ∈ stdSimplex ℝ Triple := ⟨fun _ => hx.1 _, (r.symm.sum_comp x).trans hx.2⟩
  have hsupport : support w = (support x).map r.toEmbedding := by
    ext C
    simp [w, mem_map_equiv]
  have hcov (I J K : Triple) : Covers (r I) (r J) (r K) ↔ Covers I J K :=
    covers_relabel e I J K
  have hprob : probability w = probability x := by
    unfold probability
    symm
    apply Fintype.sum_equiv r
    intro I
    apply Fintype.sum_equiv r
    intro J
    apply Fintype.sum_equiv r
    intro K
    simp only [hcov, w, Equiv.symm_apply_apply]
  have hpw : PairCompletion (support w) := by
    rw [hsupport]
    intro I hI J hJ hIJ
    obtain ⟨I', hI', hi⟩ := mem_map.mp hI
    obtain ⟨J', hJ', hj⟩ := mem_map.mp hJ
    subst I
    subst J
    obtain ⟨K, hK, hc⟩ := hp I' hI' J' hJ' (fun h => hIJ (congrArg r h))
    exact ⟨r K, mem_map.mpr ⟨K, hK, rfl⟩, (hcov I' J' K).mpr hc⟩
  have hrw : ¬ Rectangle (support w) := by
    intro hh
    apply hr
    have hh' := rectangle_relabel e.symm _ hh
    have hback : (support w).map (relabel e.symm).toEmbedding = support x := by
      rw [hsupport]
      ext C
      simp only [mem_map_equiv]
      change r.symm (r C) ∈ support x ↔ C ∈ support x
      rw [Equiv.symm_apply_apply]
    exact hback ▸ hh'
  rw [← hprob]
  apply h w hw hpw hrw
  · rw [← heA, hsupport]
    exact mem_map.mpr ⟨A, hA, rfl⟩
  · rw [← heB, hsupport]
    exact mem_map.mpr ⟨B, hB, rfl⟩

end ZderzhikovSupport
