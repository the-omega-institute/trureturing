/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/ScaleGroups
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scale normalization and a union bound across distinct scales. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.ExplicitHosts

/-! Scale normalization and a union bound across distinct scales. -/

namespace MouOrderPolytope
open scoped Pointwise

open scoped Classical in
noncomputable def copyUnion (A : Finset Homothet) : Finset Space :=
  A.biUnion Homothet.copy

theorem copyUnion_subset_iff (A : Finset Homothet) (S : Finset Space) :
    copyUnion A ⊆ S ↔ ∀ p ∈ A, p.copy ⊆ S := by
  simp only [copyUnion, Finset.biUnion_subset]

open scoped Classical in
/-- Cancellation of the common positive scale, with no restriction on the real translations. -/
theorem equal_scale_normalization (A : Finset Homothet) (s : ℝ) (hs : 0 < s)
    (hA : ∀ p ∈ A, p.scale = s) :
    ∃ B : Finset Space, B.card = A.card ∧
      (B + vertices).card = (copyUnion A).card := by
  let B := A.image (fun p => s⁻¹ • p.shift)
  refine ⟨B, Finset.card_image_of_injOn ?_, ?_⟩
  · intro p hp q hq h
    have ht := smul_right_injective Space (inv_ne_zero hs.ne') h
    have hu := (hA p hp).trans (hA q hq).symm
    cases p
    cases q
    congr
  · let e : Space ↪ Space := ⟨fun x => s⁻¹ • x,
      smul_right_injective Space (inv_ne_zero hs.ne')⟩
    suffices he : B + vertices = (copyUnion A).map e by rw [he, Finset.card_map]
    ext x
    rw [Finset.mem_add, Finset.mem_map]
    constructor
    · rintro ⟨b, hb, v, hv, rfl⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨p.point v, Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩, ?_⟩
      · exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      · change s⁻¹ • p.point v = s⁻¹ • p.shift + v
        rw [Homothet.point, hA p hp, smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hzp
      refine ⟨s⁻¹ • p.shift, Finset.mem_image.mpr ⟨p, hp, rfl⟩, v, hv, ?_⟩
      change s⁻¹ • p.shift + v = s⁻¹ • p.point v
      rw [Homothet.point, hA p hp, smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The family of all copies in a finite host is finite, via two ordered landmark points. -/
private theorem finite_fitting (S : Finset Space) : {p : Homothet | p.copy ⊆ S}.Finite := by
  let landmark : Space := vertex (2, 0, 0)
  let f : Homothet → Space × Space := fun p => (p.shift, p.point landmark)
  have hShift (p : Homothet) : p.shift ∈ p.copy := by
    refine mem_copy.mpr ⟨(0, 0, 0), ?_⟩
    change p.shift + p.scale • (0 : Space) = p.shift
    simp
  have hInj : Function.Injective f := by
    intro p q hpq
    have ht := congrArg Prod.fst hpq
    have hv := congrArg (fun u : Space × Space => u.2.1.1) hpq
    change p.shift = q.shift at ht
    change p.shift.1.1 + p.scale * 1 = q.shift.1.1 + q.scale * 1 at hv
    rw [ht] at hv
    simp only [mul_one, add_right_inj] at hv
    cases p
    cases q
    congr
  refine Set.Finite.of_finite_image (f := f) ?_ hInj.injOn
  · apply Set.Finite.subset (S.finite_toSet.prod S.finite_toSet)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hp (hShift p), hp (mem_copy.mpr ⟨(2, 0, 0), rfl⟩)⟩

noncomputable def fittingCopies (S : Finset Space) : Finset Homothet :=
  (finite_fitting S).toFinset

theorem mem_fittingCopies (S : Finset Space) (p : Homothet) :
    p ∈ fittingCopies S ↔ p.copy ⊆ S := Set.Finite.mem_toFinset _

open scoped Classical in
private theorem card_inter_biUnion_le (A B : Finset Homothet)
    (h : ∀ p ∈ A, ∀ q ∈ B, p.scale ≠ q.scale) :
    (copyUnion A ∩ copyUnion B).card ≤ A.card * B.card := by
  let T := (A.product B).biUnion (fun t => t.1.copy ∩ t.2.copy)
  have hs : copyUnion A ∩ copyUnion B ⊆ T := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hxa
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hxb
    exact Finset.mem_biUnion.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp,hq⟩,
      Finset.mem_inter.mpr ⟨hxp,hxq⟩⟩
  calc
    _ ≤ T.card := Finset.card_le_card hs
    _ ≤ ∑ t ∈ A.product B, (t.1.copy ∩ t.2.copy).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ A.product B, 1 := by
      apply Finset.sum_le_sum
      intro t ht
      exact card_inter_copy_le_one (h t.1 (Finset.mem_product.mp ht).1
        t.2 (Finset.mem_product.mp ht).2)
    _ = A.card * B.card := by simp

open scoped Classical in
theorem cross_scale_union_bound (A B : Finset Homothet)
    (h : ∀ p ∈ A, ∀ q ∈ B, p.scale ≠ q.scale) :
    (copyUnion A).card + (copyUnion B).card ≤
      (copyUnion (A ∪ B)).card + A.card * B.card := by
  have he : copyUnion (A ∪ B) = copyUnion A ∪ copyUnion B := Finset.union_biUnion
  have hcard := Finset.card_union_add_card_inter (s := copyUnion A) (t := copyUnion B)
  have hi := card_inter_biUnion_le A B h
  rw [he]
  omega

open scoped Classical in
/-- The one-scale estimate suffices for arbitrary positive scales. -/
theorem threshold_of_single_scale
    (hsingle : ∀ B : Finset Space, B.card ≤ 7 →
      threshold B.card ≤ (B + vertices).card)
    (A : Finset Homothet) (hA : A.card ≤ 7) :
    threshold A.card ≤ (copyUnion A).card := by
  have thresholdSplit (a b : Fin 8) :
      0 < a.val → 0 < b.val → a.val + b.val ≤ 7 →
      threshold (a.val + b.val) + a.val * b.val ≤ threshold a.val + threshold b.val := by
    fin_cases a <;> fin_cases b <;> decide
  generalize hn : A.card = n at *
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases he : n = 0
    · simp [he, threshold]
    have hpos : 0 < A.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    let U := A.filter (fun q => q.scale = p.scale)
    let V := A.filter (fun q => q.scale ≠ p.scale)
    have hU (q : Homothet) (hq : q ∈ U) : q.scale = p.scale := (Finset.mem_filter.mp hq).2
    have hV (q : Homothet) (hq : q ∈ V) : q.scale ≠ p.scale := (Finset.mem_filter.mp hq).2
    have hu : p ∈ U := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have huV : U ∪ V = A := Finset.filter_union_filter_not_eq _ _
    have hsum : U.card + V.card = n := by
      have hdis : Disjoint U V := Finset.disjoint_left.mpr
        (fun q hq hq' => hV q hq' (hU q hq))
      rw [← Finset.card_union_of_disjoint hdis, huV, hn]
    have hposU : 0 < U.card := Finset.card_pos.mpr ⟨p, hu⟩
    obtain ⟨C, hc, hcover⟩ := equal_scale_normalization U p.scale p.positive hU
    have hlowU := hsingle C (by omega : C.card ≤ 7)
    rw [hc, hcover] at hlowU
    by_cases hv : V.card = 0
    · have hv' : V = ∅ := Finset.card_eq_zero.mp hv
      rw [hv', Finset.union_empty] at huV
      simpa [huV, hn] using hlowU
    · have hlowV := ih V.card (by omega) V rfl (by omega)
      have hposV : 0 < V.card := by omega
      have hl : U.card + V.card ≤ 7 := by omega
      have hsplit := thresholdSplit
        ⟨U.card, by omega⟩ ⟨V.card, by omega⟩ hposU hposV hl
      change threshold (U.card + V.card) + U.card * V.card ≤
        threshold U.card + threshold V.card at hsplit
      rw [hsum] at hsplit
      have hcross := cross_scale_union_bound U V
        (fun a ha b hb h => hV b hb (h.symm.trans (hU a ha)))
      rw [huV] at hcross
      omega

end MouOrderPolytope
