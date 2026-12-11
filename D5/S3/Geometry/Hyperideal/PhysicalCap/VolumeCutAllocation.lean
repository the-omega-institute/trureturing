/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/VolumeCutAllocation
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/VolumeCutAllocation
   mirror-E: none(waiver:ordered-field-peripheral-cut-allocation)
   anchors: []
   utility: none
   digest: Two opposed length tests and the exact weighted cutoff target determine a sharp squared distortion budget. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace CFMPVolumeCutAllocation
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Squared tangential scales form intervals. One common interpolation is
both a constructive allocator and an exact feasibility certificate. -/
theorem weighted_box_iff {ι : Type*} (s : Finset ι) (w lo hi : ι → R) (Y : R)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, lo i ≤ hi i) :
    (∃ q : ι → R, (∀ i ∈ s, lo i ≤ q i ∧ q i ≤ hi i) ∧
      (∑ i ∈ s, w i*q i) = Y) ↔
    (∑ i ∈ s, w i*lo i) ≤ Y ∧ Y ≤ ∑ i ∈ s, w i*hi i := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hq i hi).1 (hw i hi)),
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hq i hi).2 (hw i hi))⟩
  · rintro ⟨hl,hh⟩
    let L := ∑ i ∈ s, w i*lo i
    let U := ∑ i ∈ s, w i*hi i
    change L ≤ Y at hl
    change Y ≤ U at hh
    by_cases he : L = U
    · refine ⟨lo, fun i hi => ⟨le_rfl,hb i hi⟩, ?_⟩
      change L = Y
      exact le_antisymm hl (by rw [he]; exact hh)
    · have hgap : 0 < U-L := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) he)
      let t := (Y-L)/(U-L)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hgap.le
      have ht' : t ≤ 1 := (div_le_iff₀ hgap).mpr (by linarith)
      have htD : t*(U-L) = Y-L := div_mul_cancel₀ _ hgap.ne'
      refine ⟨fun i => lo i+t*(hi i-lo i), ?_, ?_⟩
      · intro i hi'
        have hz := sub_nonneg.mpr (hb i hi')
        constructor
        · linarith [mul_nonneg ht hz]
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht') hz]
      · calc
          (∑ i ∈ s, w i*(lo i+t*(hi i-lo i))) =
              ∑ i ∈ s, (w i*lo i+t*(w i*hi i-w i*lo i)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
          _ = L + t*(U-L) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_sub_distrib]
          _ = Y := by rw [htD]; ring

/-- Exact square-budget test for rectangular peripheral length ratios:
a common budget is feasible iff it covers every aspect ratio and both
global weighted cutoff obstructions. -/
theorem exact_cut_budget {ι : Type*} (s : Finset ι) (w ρ : ι → R) (Y m : R)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hm : 0 < m) :
    (∃ q : ι → R, (∀ i ∈ s, ρ i ^ 2 / m ≤ q i ∧ q i ≤ m) ∧
          (∑ i ∈ s, w i*q i) = Y) ↔
    (∀ i ∈ s, ρ i ≤ m) ∧
      (∑ i ∈ s, w i*ρ i^2) ≤ Y*m ∧ Y ≤ m*(∑ i ∈ s, w i) := by
  have hlower : (∑ i ∈ s, w i*(ρ i^2/m)) = (∑ i ∈ s, w i*ρ i^2)/m := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_div_assoc]
  have hupper : (∑ i ∈ s, w i*m) = m*(∑ i ∈ s, w i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hFor (i : ι) (hi : i ∈ s) : ρ i^2/m ≤ m ↔ ρ i ≤ m := by
    rw [div_le_iff₀ hm]
    constructor
    · intro h
      nlinarith [mul_nonneg (hρ i hi) hm.le]
    · intro h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hρ i hi) hm.le)]
  constructor
  · rintro ⟨q,hq,hv⟩
    have hb : ∀ i ∈ s, ρ i^2/m ≤ m := fun i hi => (hq i hi).1.trans (hq i hi).2
    have H := (weighted_box_iff s w (fun i => ρ i^2/m) (fun _ => m) Y hw hb).mp
      ⟨q,hq,hv⟩
    rw [hlower,hupper,div_le_iff₀ hm] at H
    exact ⟨fun i hi => (hFor i hi).mp (hb i hi), H⟩
  · rintro ⟨ha,hb,hc⟩
    have hbox : ∀ i ∈ s, ρ i^2/m ≤ m := fun i hi => (hFor i hi).mpr (ha i hi)
    apply (weighted_box_iff s w (fun i => ρ i^2/m) (fun _ => m) Y hw hbox).mpr
    rw [hlower,hupper,div_le_iff₀ hm]
    exact ⟨hb,hc⟩

/-- In the large-volume tail regime the low-budget obstruction is dominated
by the peripheral maximum, exactly and without an asymptotic approximation. -/
theorem high_target_dominates_inverse {ι : Type*}
    (s : Finset ι) (w ρ : ι → R) (Y m : R) (hm : 0 ≤ m)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (ha : ∀ i ∈ s, ρ i ≤ m) (hY : (∑ i ∈ s, w i*ρ i) ≤ Y) :
    (∑ i ∈ s, w i*ρ i^2) ≤ Y*m := by
  calc
    _ ≤ ∑ i ∈ s, ((w i*ρ i)*m) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha i hi) (mul_nonneg (hw i hi) (hρ i hi))
    _ = (∑ i ∈ s, w i*ρ i)*m := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hY hm

/-- If the two positive tangential factors lie on opposite sides of one,
their product (the radial derivative) lies between them. -/
theorem radial_product_between (A B : R)
    (hA : 0 ≤ A) (hA' : A ≤ 1) (hB : 1 ≤ B) :
    A ≤ A*B ∧ A*B ≤ B := by
  constructor
  · simpa using (mul_le_mul_of_nonneg_left hB hA)
  · simpa using (mul_le_mul_of_nonneg_right hA' (by linarith : 0 ≤ B))

/-- Minimax optimum for each positive target. The low and high cut-volume
obstructions coexist with the largest peripheral aspect ratio. -/
theorem least_exact_budget {ι : Type*} (s : Finset ι) (w ρ : ι → R)
    (Y rmax : R) (hY : 0 < Y) (hx : 0 < ∑ i ∈ s, w i)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hρ : ∀ i ∈ s, 0 ≤ ρ i)
    (hmax : ∀ i ∈ s, ρ i ≤ rmax)
    (hatt : ∃ i ∈ s, ρ i = rmax) :
    IsLeast {m : R | 0 < m ∧ ∃ q : ι → R,
      (∀ i ∈ s, ρ i^2/m ≤ q i ∧ q i ≤ m) ∧ (∑ i ∈ s, w i*q i) = Y}
      (max rmax (max (Y / (∑ i ∈ s, w i)) ((∑ i ∈ s, w i*ρ i^2)/Y))) := by
  let X := ∑ i ∈ s, w i
  let B := ∑ i ∈ s, w i*ρ i^2
  let m₀ := max rmax (max (Y/X) (B/Y))
  change IsLeast _ m₀
  have hpos : 0 < m₀ := (div_pos hY hx).trans_le
    ((le_max_left (Y/X) (B/Y)).trans (le_max_right _ _))
  constructor
  · refine ⟨hpos,(exact_cut_budget s w ρ Y m₀ hw hρ hpos).mpr ?_⟩
    refine ⟨fun i hi => (hmax i hi).trans (le_max_left _ _), ?_, ?_⟩
    · change B ≤ Y*m₀
      rw [mul_comm]
      exact (div_le_iff₀ hY).mp ((le_max_right (Y/X) (B/Y)).trans (le_max_right _ _))
    · change Y ≤ m₀*X
      exact (div_le_iff₀ hx).mp ((le_max_left (Y/X) (B/Y)).trans (le_max_right _ _))
  · intro m hm
    rcases hm with ⟨hm0,hq⟩
    obtain ⟨ha,hb,hc⟩ := (exact_cut_budget s w ρ Y m hw hρ hm0).mp hq
    obtain ⟨i,hi,he⟩ := hatt
    apply max_le (he ▸ ha i hi)
    apply max_le ((div_le_iff₀ hx).mpr hc)
    apply (div_le_iff₀ hY).mpr
    simpa only [mul_comm] using hb

/-- With either ordering of the aspects, the true four ratios of squared
periods collapse to the same two-sided budget. -/
theorem four_ratio_square (α q : R) (ha : 0 < α) (hq : 0 < q) :
    max (max q (1/q)) (max (α^2/q) (q/α^2)) =
      max (q/(min 1 α)^2) ((max 1 α)^2/q) := by
  have hα : 0 < α^2 := pow_pos ha _
  by_cases h : α ≤ 1
  · rw [min_eq_right h, max_eq_left h]
    norm_num only [one_pow]
    have h₂ : α^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha.le zero_le_one)]
    have h₃ : q ≤ q/α^2 := by
      rw [le_div_iff₀ hα]
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h₂)]
    have h₄ : α^2/q ≤ 1/q := div_le_div_of_nonneg_right h₂ hq.le
    exact le_antisymm
      (max_le (max_le (h₃.trans (le_max_left _ _)) (le_max_right _ _))
        (max_le (h₄.trans (le_max_right _ _)) (le_max_left _ _)))
      (max_le ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _)))
  · have h' := le_of_not_ge h
    rw [min_eq_left h', max_eq_right h']
    norm_num only [one_pow, div_one]
    have h₂ : 1 ≤ α^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg ha.le zero_le_one)]
    have h₃ : q/α^2 ≤ q := by
      rw [div_le_iff₀ hα]
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr h₂)]
    have h₄ : 1/q ≤ α^2/q := div_le_div_of_nonneg_right h₂ hq.le
    exact le_antisymm
      (max_le (max_le (le_max_left _ _) (h₄.trans (le_max_right _ _)))
        (max_le (le_max_right _ _) (h₃.trans (le_max_left _ _))))
      (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))

#print axioms four_ratio_square
#print axioms least_exact_budget
#print axioms weighted_box_iff
#print axioms exact_cut_budget
#print axioms high_target_dominates_inverse
#print axioms radial_product_between
end CFMPVolumeCutAllocation
