/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalMixedCap
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalMixedCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict negative-Gram criterion throughout the physical capped box, from its 64 corners. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalCorner
import Mathlib.Tactic.Tauto

namespace PhysicalGramCube
open CFMPPhysicalCorner

private def End (x : ℝ) : Prop := x = 1 ∨ x = 3
private def Box (x : ℝ) : Prop := 1 ≤ x ∧ x ≤ 3
private theorem endLower {x : ℝ} (h : End x) : 1 ≤ x := by
  rcases h with rfl | rfl <;> norm_num
private theorem mix (f : ℝ → ℝ) (y : ℝ) (hy : Box y) {P : Prop}
    (h : (1-(y-1)/2)*f 1+((y-1)/2)*f 3 ≤ f y)
    (l : 0 ≤ f 1 ∧ (1 < (1 : ℝ) ∧ P → 0 < f 1))
    (u : 0 ≤ f 3 ∧ (1 < (3 : ℝ) ∧ P → 0 < f 3)) :
    0 ≤ f y ∧ (1 < y ∧ P → 0 < f y) := by
  have A : 0 ≤ 1-(y-1)/2 := by linarith only [hy.2]
  have B : 0 ≤ (y-1)/2 := by linarith only [hy.1]
  refine ⟨le_trans (add_nonneg (mul_nonneg A l.1) (mul_nonneg B u.1)) h, ?_⟩
  rintro ⟨Y,H⟩
  have hB : 0 < (y-1)/2 := by linarith only [Y]
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg A l.1)
    (mul_pos hB (u.2 ⟨by norm_num,H⟩))) h

private theorem line (o a b d e y : ℝ) (ho : 1 ≤ o) (hy : Box y) :
    (1-(y-1)/2)*gramMinus 1 o a b d e + ((y-1)/2)*gramMinus 3 o a b d e ≤
      gramMinus y o a b d e := by
  have ht : 0 ≤ (y-1)/2 := by linarith only [hy.1]
  have ht' : (y-1)/2 ≤ 1 := by linarith only [hy.2]
  have hx : (1-(y-1)/2)*1+((y-1)/2)*3=y := by ring
  simpa only [hx] using gram_own_concave o a b d e 1 3 ((y-1)/2) ho ht ht'

private def Good (x o a b d e : ℝ) : Prop :=
  0 ≤ gramMinus x o a b d e ∧
    ((1<x ∧ 1<o ∧ 1<a ∧ 1<b ∧ 1<d ∧ 1<e) → 0 < gramMinus x o a b d e)

private theorem corner (x o a b d e : ℝ)
    (hx : End x) (ho : End o) (ha : End a) (hb : End b) (hd : End d) (he : End e) :
    Good x o a b d e := by
  rcases hx with rfl | rfl <;> rcases ho with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;>
    norm_num [Good, gramMinus]

private theorem step0 (x o a b d e : ℝ) (hx : Box x) (ho : End o) (ha : End a) (hb : End b) (hd : End d) (he : End e) :
    Good x o a b d e := by
  have hloc : (1-(x-1)/2)*gramMinus 1 o a b d e + ((x-1)/2)*gramMinus 3 o a b d e ≤ gramMinus x o a b d e := by
    exact line o a b d e x (endLower ho) hx
  have hl := corner 1 o a b d e (by left; rfl) ho ha hb hd he
  have hu := corner 3 o a b d e (by right; rfl) ho ha hb hd he
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus z o a b d e) x hx (P := 1<o ∧ 1<a ∧ 1<b ∧ 1<d ∧ 1<e) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

private theorem step1 (x o a b d e : ℝ) (hx : Box x) (ho : Box o) (ha : End a) (hb : End b) (hd : End d) (he : End e) :
    Good x o a b d e := by
  have hloc : (1-(o-1)/2)*gramMinus x 1 a b d e + ((o-1)/2)*gramMinus x 3 a b d e ≤ gramMinus x o a b d e := by
    rw [(gram_swap_property x 1 a b d e).1]
    rw [(gram_swap_property x 3 a b d e).1]
    rw [(gram_swap_property x o a b d e).1]
    exact line x a d b e o hx.1 ho
  have hl := step0 x 1 a b d e hx (by left; rfl) ha hb hd he
  have hu := step0 x 3 a b d e hx (by right; rfl) ha hb hd he
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus x z a b d e) o ho (P := 1<x ∧ 1<a ∧ 1<b ∧ 1<d ∧ 1<e) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

private theorem step2 (x o a b d e : ℝ) (hx : Box x) (ho : Box o) (ha : Box a) (hb : End b) (hd : End d) (he : End e) :
    Good x o a b d e := by
  have hloc : (1-(a-1)/2)*gramMinus x o 1 b d e + ((a-1)/2)*gramMinus x o 3 b d e ≤ gramMinus x o a b d e := by
    rw [(gram_swap_property x o 1 b d e).2.1]
    rw [(gram_swap_property x o 3 b d e).2.1]
    rw [(gram_swap_property x o a b d e).2.1]
    exact line e x b d o a (endLower he) ha
  have hl := step1 x o 1 b d e hx ho (by left; rfl) hb hd he
  have hu := step1 x o 3 b d e hx ho (by right; rfl) hb hd he
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus x o z b d e) a ha (P := 1<x ∧ 1<o ∧ 1<b ∧ 1<d ∧ 1<e) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

private theorem step3 (x o a b d e : ℝ) (hx : Box x) (ho : Box o) (ha : Box a) (hb : Box b) (hd : End d) (he : End e) :
    Good x o a b d e := by
  have hloc : (1-(b-1)/2)*gramMinus x o a 1 d e + ((b-1)/2)*gramMinus x o a 3 d e ≤ gramMinus x o a b d e := by
    rw [(gram_swap_property x o a 1 d e).2.2.1]
    rw [(gram_swap_property x o a 3 d e).2.2.1]
    rw [(gram_swap_property x o a b d e).2.2.1]
    exact line d x a e o b (endLower hd) hb
  have hl := step2 x o a 1 d e hx ho ha (by left; rfl) hd he
  have hu := step2 x o a 3 d e hx ho ha (by right; rfl) hd he
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus x o a z d e) b hb (P := 1<x ∧ 1<o ∧ 1<a ∧ 1<d ∧ 1<e) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

private theorem step4 (x o a b d e : ℝ) (hx : Box x) (ho : Box o) (ha : Box a) (hb : Box b) (hd : Box d) (he : End e) :
    Good x o a b d e := by
  have hloc : (1-(d-1)/2)*gramMinus x o a b 1 e + ((d-1)/2)*gramMinus x o a b 3 e ≤ gramMinus x o a b d e := by
    rw [(gram_swap_property x o a b 1 e).2.2.2.1]
    rw [(gram_swap_property x o a b 3 e).2.2.2.1]
    rw [(gram_swap_property x o a b d e).2.2.2.1]
    exact line b x e a o d hb.1 hd
  have hl := step3 x o a b 1 e hx ho ha hb (by left; rfl) he
  have hu := step3 x o a b 3 e hx ho ha hb (by right; rfl) he
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus x o a b z e) d hd (P := 1<x ∧ 1<o ∧ 1<a ∧ 1<b ∧ 1<e) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

private theorem step5 (x o a b d e : ℝ) (hx : Box x) (ho : Box o) (ha : Box a) (hb : Box b) (hd : Box d) (he : Box e) :
    Good x o a b d e := by
  have hloc : (1-(e-1)/2)*gramMinus x o a b d 1 + ((e-1)/2)*gramMinus x o a b d 3 ≤ gramMinus x o a b d e := by
    rw [(gram_swap_property x o a b d 1).2.2.2.2]
    rw [(gram_swap_property x o a b d 3).2.2.2.2]
    rw [(gram_swap_property x o a b d e).2.2.2.2]
    exact line a x d b o e ha.1 he
  have hl := step4 x o a b d 1 hx ho ha hb hd (by left; rfl)
  have hu := step4 x o a b d 3 hx ho ha hb hd (by right; rfl)
  unfold Good at hl hu ⊢
  obtain ⟨hn,hp⟩ := mix (fun z => gramMinus x o a b d z) e he (P := 1<x ∧ 1<o ∧ 1<a ∧ 1<b ∧ 1<d) hloc
    ⟨hl.1, by intro h; linarith only [h.1]⟩
    ⟨hu.1, by intro h; apply hu.2; revert h; tauto⟩
  exact ⟨hn, by intro h; apply hp; revert h; tauto⟩

/-- Throughout the actual positive closed-top cap cube, the negative physical
Gram determinant is strictly positive, not merely positive on the 64 corners. -/
theorem gram_cube_positive (x o a b d e : ℝ)
    (hx : 1 < x ∧ x ≤ 3) (ho : 1 < o ∧ o ≤ 3) (ha : 1 < a ∧ a ≤ 3)
    (hb : 1 < b ∧ b ≤ 3) (hd : 1 < d ∧ d ≤ 3) (he : 1 < e ∧ e ≤ 3) :
    0 < gramMinus x o a b d e :=
  (step5 x o a b d e ⟨hx.1.le,hx.2⟩ ⟨ho.1.le,ho.2⟩ ⟨ha.1.le,ha.2⟩
    ⟨hb.1.le,hb.2⟩ ⟨hd.1.le,hd.2⟩ ⟨he.1.le,he.2⟩).2
      ⟨hx.1,ho.1,ha.1,hb.1,hd.1,he.1⟩

/-- The true length-angle cosine lies strictly between -1 and 1
throughout the positive capped box. -/
theorem physical_box_cosine_ordinary (x o a b d e : ℝ)
    (hx : 1 < x ∧ x ≤ 3) (ho : 1 < o ∧ o ≤ 3) (ha : 1 < a ∧ a ≤ 3)
    (hb : 1 < b ∧ b ≤ 3) (hd : 1 < d ∧ d ≤ 3) (he : 1 < e ∧ e ≤ 3) :
    |linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e)| < 1 := by
  let N := linP x o a b d e
  let D := linkQ x a b * linkQ x d e
  have hD : 0 < D :=
    mul_pos (linkQ_pos x a b hx.1.le ha.1.le hb.1.le) (linkQ_pos x d e hx.1.le hd.1.le he.1.le)
  have hx2 : 0 < x^2-1 := by nlinarith only [hx.1, sq_nonneg (x-1)]
  have hg : 0 < gap 1 x o a b d e := by
    rw [cosine_gap_eq_scaled_gram]
    exact mul_pos hx2 (gram_cube_positive x o a b d e hx ho ha hb hd he)
  have hs : N^2 < D := by
    unfold gap at hg
    simpa only [one_pow, one_mul, sub_pos] using hg
  have hs' : |N| < Real.sqrt D :=
    (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by
      simpa only [sq_abs, Real.sq_sqrt hD.le] using hs)
  change |N / Real.sqrt D| < 1
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one (Real.sqrt_pos.mpr hD)]
  exact hs'

#print axioms physical_box_cosine_ordinary

#print axioms gram_cube_positive
end PhysicalGramCube
