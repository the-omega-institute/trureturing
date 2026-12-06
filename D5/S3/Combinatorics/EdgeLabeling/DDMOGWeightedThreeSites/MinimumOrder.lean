/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Three occupied sites in an unshifted weighted attachment require eleven ornament vertices. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

/-! The minimum vertex order for three occupied sites in the original unshifted attachment. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

open Finset
open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (Balanced group magnitudes triple even_label_sum_of_balanced)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

open private highLabelEquiv attachmentBalanced active mem_active baseOrder_ge_three
  active_card_ge_nine groups_card_eq_three six_eq_three from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites

private theorem nine_active_impossible {W : Type} [Fintype W] {n k : ℕ}
    {w : W → ℤ} {h : W → ℤ} (offset : W ≃ Fin k)
    (labels : ∀ x, h x = (DDMOGThreeNodeOrnaments.label n offset x : ℤ))
    (bal : Balanced n offset w) (fit : ∀ x, (w x).natAbs ≤ n)
    (sites : ((magnitudes w).erase 0).card = 3) (activeCount : (active w).card ≤ 9)
    (orderBound : k ≤ 10) : False := by
  classical
  let site : Fin 3 ≃ (magnitudes w).erase 0 := (Finset.equivFinOfCardEq sites).symm
  have siteEq {i j : Fin 3} {x : W}
      (hi : x ∈ group w (site i).val) (hj : x ∈ group w (site j).val) : i = j :=
    site.injective (Subtype.ext ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have triples (i : Fin 3) := triple offset w bal (mem_erase.mp (site i).property).2
    (by have := (mem_erase.mp (site i).property).1; omega)
    (groups_card_eq_three offset bal sites activeCount _ (site i).property)
  choose a b c ha hb hc hab hadd _ using triples
  have hInj : Function.Injective h := by
    intro x y hxy
    apply offset.injective
    apply Fin.ext
    simp only [labels, DDMOGThreeNodeOrnaments.label, Nat.cast_add] at hxy
    omega
  let summands : Fin 3 ⊕ Fin 3 → W := Sum.elim a b
  have summandsInjective : Function.Injective summands := by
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
  have singletonsInjective : Function.Injective c := fun i j e =>
    siteEq (hc i) (e.symm ▸ hc j)
  let L := univ.image (h ∘ summands)
  let U := univ.image (h ∘ c)
  have hL : L.card = 6 := by simp [L, card_image_of_injective _ (hInj.comp summandsInjective)]
  have hU : U.card = 3 := by simp [U, card_image_of_injective _ (hInj.comp singletonsInjective)]
  have bounds (x : W) : (n : ℤ) + 1 ≤ h x ∧ h x ≤ (n : ℤ) + 10 := by
    have := (offset x).isLt
    rw [labels, DDMOGThreeNodeOrnaments.label]
    push_cast
    omega
  have lo : ∀ x ∈ L, (n : ℤ) + 1 ≤ x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (bounds (summands v)).1
  have hi : ∀ x ∈ U, x ≤ (n : ℤ) + 10 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (bounds (c i)).2
  have equalSums : ∑ x ∈ L, x = ∑ x ∈ U, x := by
    unfold L U
    rw [sum_image (fun _ _ _ _ e => hInj.comp summandsInjective e),
      sum_image (fun _ _ _ _ e => hInj.comp singletonsInjective e)]
    simp only [Fintype.sum_sum_type, Function.comp_apply, summands, Sum.elim_inl, Sum.elim_inr,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [labels]
    exact_mod_cast hadd i
  -- The wider eleven-label interval already forces the six least labels.
  obtain ⟨order, exactSummands, _⟩ :=
    six_eq_three (baseOrder_ge_three fit sites) hL hU lo (fun x hx => by have := hi x hx; omega)
      equalSums
  have lower : 6 * (n : ℤ) + 21 ≤ ∑ x ∈ L, x := by
    subst n
    rw [exactSummands]
    decide +kernel
  -- Retain the upper bound in the original interval of at most ten labels.
  let u := U.orderEmbOfFin hU
  have u01 : u 0 < u 1 := u.strictMono (by decide)
  have u12 : u 1 < u 2 := u.strictMono (by decide)
  have u2 := hi (u 2) (U.orderEmbOfFin_mem hU 2)
  have upper : ∑ x ∈ U, x ≤ 3 * (n : ℤ) + 27 := by
    rw [← U.image_orderEmbOfFin_univ hU,
      sum_image (f := fun x : ℤ => x) (g := u) (fun _ _ _ _ e => u.injective e)]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change u 0 + (u 1 + u 2) ≤ _
    omega
  omega

/-- Every unshifted weighted attachment with three occupied base sites has at least
eleven ornament vertices. -/
theorem eleven_le_ornament_order {V W : Type} [Fintype V] [Fintype W]
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 3 G g H h) :
    11 ≤ Fintype.card W := by
  classical
  by_contra! order
  have hh := ((unshiftedAttachment_iff hg).mp ha).1
  obtain ⟨offset, labels⟩ := highLabelEquiv rfl hh
  obtain ⟨bal, fit, sites⟩ := attachmentBalanced hg ha offset labels
  have atLeastNine := active_card_ge_nine offset bal sites
  have activeBound : (active (weight H h)).card ≤ Fintype.card W := card_le_univ _
  by_cases nine : (active (weight H h)).card = 9
  · exact nine_active_impossible offset labels bal fit sites nine.le (by omega)
  have ten : Fintype.card W = 10 := by omega
  have activeAll : active (weight H h) = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ]
    omega)
  have positiveMagnitude (x : W) : 0 < (weight H h x).natAbs := by
    have hx := (mem_active _ x).mp (by rw [activeAll]; exact mem_univ x)
    simpa using hx
  have evenSum := even_label_sum_of_balanced offset (weight H h) positiveMagnitude bal
  rw [ten] at evenSum
  obtain ⟨a, ha⟩ := evenSum
  omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites
