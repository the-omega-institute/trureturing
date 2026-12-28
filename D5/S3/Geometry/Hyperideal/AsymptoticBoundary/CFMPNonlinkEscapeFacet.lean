/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPNonlinkEscapeFacet
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPNonlinkEscapeFacet
   mirror-E: none(waiver:cfmp-nonlink-escape-facet)
   anchors: []
   utility: none
   digest: Actual literal nonlink facet ordinary diverging/shrinking Gram and bounded flat certificate. -/

import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier
import D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPNonlinkEscapeFacet

open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPLiteralBoundaryCarrier

theorem opposite_block_det (r o : ℝ) :
    (gram r 2 2 o 2 2).det = (1+r)*(1+o)*((r-1)*(o-1)-16) := by
  norm_num [gram, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

theorem marked_escape_ordinary {R k : ℝ} (hR : 1 < R) (hk : 0 < k) (hk' : k < 16) :
    (gram R 2 2 (1+k/R) 2 2).det < 0 := by
  have hRp : 0 < R := by linarith
  have hkp : 0 < k/R := div_pos hk hRp
  have he : (R-1)*((1+k/R)-1) = k-k/R := by
    field_simp [hRp.ne']
    ring
  rw [opposite_block_det, he]
  have pos : 0 < (1+R)*(1+(1+k/R)) := by positivity
  exact mul_neg_of_pos_of_neg pos (by linarith)

theorem unmarked_escape_ordinary {R k : ℝ} (hR : 1 < R) (hk : 0 < k) (hk' : k < 16) :
    (gram 2 2 2 (1+k/R) 2 2).det < 0 := by
  have hRp : 0 < R := by linarith
  have hkp : 0 < k/R := div_pos hk hRp
  have hkle : k/R < 16 := (div_lt_iff₀ hRp).2 (by nlinarith)
  rw [opposite_block_det]
  have pos : 0 < (1+2 : ℝ)*(1+(1+k/R)) := by positivity
  exact mul_neg_of_pos_of_neg pos (by linarith)

noncomputable def escapeOwner (R : ℝ) (k : Owner → ℝ) (e : Owner) : ℝ :=
  if e=0 then R else if e=5 ∨ e=6 ∨ e=7 then 1+k e/R else 2

set_option maxHeartbeats 2400000 in
theorem literal_escape_local_ordinary (R : ℝ) (k : Owner → ℝ)
    (hR : 1 < R) (hk : ∀ e, 0 < k e) (hk' : ∀ e, k e < 16) (t : Cell) :
    (gram (escapeOwner R k (labels t 0)) (escapeOwner R k (labels t 1))
      (escapeOwner R k (labels t 2)) (escapeOwner R k (labels t 3))
      (escapeOwner R k (labels t 4)) (escapeOwner R k (labels t 5))).det < 0 := by
  fin_cases t
  · change (gram R 2 2 (1+k 5/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram R 2 2 (1+k 5/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram 2 2 2 (1+k 5/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram 2 2 2 (1+k 6/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram 2 2 2 (1+k 6/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram 2 2 2 (1+k 6/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram 2 2 2 (1+k 7/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 7) (hk' 7)
  · change (gram R 2 2 (1+k 7/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 7) (hk' 7)
  · change (gram 2 2 2 (1+k 7/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 7) (hk' 7)
  · change (gram 2 2 2 (1+k 5/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram 2 2 2 (1+k 5/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram 2 2 2 (1+k 5/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 5) (hk' 5)
  · change (gram R 2 2 (1+k 6/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram R 2 2 (1+k 6/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram R 2 2 (1+k 6/R) 2 2).det < 0
    exact marked_escape_ordinary hR (hk 6) (hk' 6)
  · change (gram 2 2 2 (1+k 7/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 7) (hk' 7)
  · change (gram 2 2 2 (1+k 7/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 7) (hk' 7)
  · change (gram 2 2 2 (1+k 7/R) 2 2).det < 0
    exact unmarked_escape_ordinary hR (hk 7) (hk' 7)

theorem bounded_marked_boundary_det :
    (gram 17 2 2 2 2 2).det = 0 := by
  rw [opposite_block_det]
  norm_num

theorem bounded_marked_below_ordinary {r : ℝ} (hr : 1 < r) (hr' : r < 17) :
    (gram r 2 2 2 2 2).det < 0 := by
  rw [opposite_block_det]
  have hp : 0 < (1+r)*(1+2) := by positivity
  exact mul_neg_of_pos_of_neg hp (by linarith)

theorem bounded_marked_above_nonordinary {r : ℝ} (hr : 17 < r) :
    0 < (gram r 2 2 2 2 2).det := by
  rw [opposite_block_det]
  have hp : 0 < (1+r)*(1+2) := by positivity
  exact mul_pos hp (by linarith)

theorem bounded_boundary_selected_cosine_data :
    N 17 2 2 2 2 2 = -(432 : ℝ) ∧ D1 17 2 2 = 432 ∧ D2 17 2 2 = 432 ∧
    N 2 2 2 17 2 2 = -(27 : ℝ) ∧ D1 2 2 2 = 27 ∧ D2 2 2 2 = 27 ∧
    N 2 17 2 2 2 2 = 108 ∧ D1 2 17 2 = 432 ∧ D2 2 2 2 = 27 := by
  norm_num [N,D1,D2]

theorem shrinking_selected_numerator (R k : ℝ) (hR : R ≠ 0) :
    N (1+k/R) 2 2 R 2 2 = 16-2*k+(8*k-k^2)/R := by
  unfold N
  field_simp [hR]
  ring

theorem unmarked_zero_edge_angle_data :
    N 2 2 2 1 2 2 = 21 ∧ D1 2 2 2 = 27 ∧ D2 2 2 2 = 27 ∧
    N 2 2 2 2 1 2 = 12 ∧ D1 2 2 2 = 27 ∧ D2 2 2 1 = 16 := by
  norm_num [N,D1,D2]

theorem marked_slot_count :
    (Finset.univ.filter fun t : Cell => labels t 0=0).card=6 := by decide

theorem marked_opposite_counts (e : Owner) :
    (Finset.univ.filter fun t : Cell => labels t 0=0 ∧ labels t 3=e).card =
      (![0,0,0,0,0,2,3,1,0,0] : Owner → ℕ) e := by
  fin_cases e <;> decide

theorem unmarked_owner_coverage (e : Owner) :
    (∃ t : Cell, ∃ j : Fin 6, labels t 0≠0 ∧ labels t j=e) ↔ e≠0 := by
  fin_cases e <;> decide

theorem pinned_gram_expansion (r a b o c d : ℝ) :
    (gram r a b o c d).det =
    (o^2-1)*r^2-2*r*(a*d+b*c+o*(a*c+b*d))+
      1-(a^2+b^2+o^2+c^2+d^2)-2*(a*b*o+c*d*o)+(a*c-b*d)^2 := by
  norm_num [gram, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Matrix.of_apply,
    Matrix.cons_val_zero', Matrix.cons_val_one, Matrix.cons_val_succ',
    Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.reduceEq, Fin.reduceFinMk,
    Fin.castSucc, Fin.castLE, Fin.cast, Fin.val_zero, Nat.succ_eq_add_one, Nat.reduceAdd]
  ring

private theorem interval_mul_bound {x y : ℝ}
    (_hx : 3/2 ≤ x) (hx' : x ≤ 5/2) (hy : 3/2 ≤ y) (hy' : y ≤ 5/2) :
    x*y ≤ 25/4 := by
  have hyp : 0 ≤ y := by linarith
  have ht := mul_le_mul hx' hy' hyp (by norm_num : 0 ≤ (5/2 : ℝ))
  norm_num at ht ⊢
  exact ht

theorem pinned_neighborhood_gram_lower {r a b o c d : ℝ}
    (hr : 0 ≤ r)
    (ha : 3/2 ≤ a) (ha' : a ≤ 5/2)
    (hb : 3/2 ≤ b) (hb' : b ≤ 5/2)
    (ho : 3/2 ≤ o) (ho' : o ≤ 5/2)
    (hc : 3/2 ≤ c) (hc' : c ≤ 5/2)
    (hd : 3/2 ≤ d) (hd' : d ≤ 5/2) :
    (5/4)*r^2-(175/2)*r-375/4 ≤ (gram r a b o c d).det := by
  have had := interval_mul_bound ha ha' hd hd'
  have hbc := interval_mul_bound hb hb' hc hc'
  have hac := interval_mul_bound ha ha' hc hc'
  have hbd := interval_mul_bound hb hb' hd hd'
  have hab := interval_mul_bound ha ha' hb hb'
  have hcd := interval_mul_bound hc hc' hd hd'
  have hsum : 0 ≤ a*c+b*d := by
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hm := mul_le_mul ho' (show a*c+b*d ≤ 25/2 by linarith) hsum (by norm_num : 0 ≤ (5/2 : ℝ))
  have hlinear : a*d+b*c+o*(a*c+b*d) ≤ 175/4 := by linarith
  have hlinearR := mul_le_mul_of_nonneg_left hlinear (show 0 ≤ 2*r by positivity)
  have ha2 : a^2 ≤ 25/4 := by simpa only [pow_two] using interval_mul_bound ha ha' ha ha'
  have hb2 : b^2 ≤ 25/4 := by simpa only [pow_two] using interval_mul_bound hb hb' hb hb'
  have ho2 : o^2 ≤ 25/4 := by simpa only [pow_two] using interval_mul_bound ho ho' ho ho'
  have hc2 : c^2 ≤ 25/4 := by simpa only [pow_two] using interval_mul_bound hc hc' hc hc'
  have hd2 : d^2 ≤ 25/4 := by simpa only [pow_two] using interval_mul_bound hd hd' hd hd'
  have habo := mul_le_mul hab ho' (show 0 ≤ o by linarith) (by norm_num : 0 ≤ (25/4 : ℝ))
  have hcdo := mul_le_mul hcd ho' (show 0 ≤ o by linarith) (by norm_num : 0 ≤ (25/4 : ℝ))
  have hlead : 5/4 ≤ o^2-1 := by nlinarith [sq_nonneg (o-3/2)]
  have hleadR := mul_le_mul_of_nonneg_right hlead (sq_nonneg r)
  rw [pinned_gram_expansion]
  nlinarith only [hlinearR,ha2,hb2,ho2,hc2,hd2,habo,hcdo,hleadR,sq_nonneg (a*c-b*d)]

theorem pinned_neighborhood_nonordinary {r a b o c d : ℝ}
    (hr : 72 ≤ r)
    (ha : 3/2 ≤ a) (ha' : a ≤ 5/2)
    (hb : 3/2 ≤ b) (hb' : b ≤ 5/2)
    (ho : 3/2 ≤ o) (ho' : o ≤ 5/2)
    (hc : 3/2 ≤ c) (hc' : c ≤ 5/2)
    (hd : 3/2 ≤ d) (hd' : d ≤ 5/2) :
    345/4 ≤ (gram r a b o c d).det := by
  have h := pinned_neighborhood_gram_lower (show 0 ≤ r by linarith) ha ha' hb hb' ho ho' hc hc' hd hd'
  have hp := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (5/4)*(r+72)-175/2 by linarith)
  nlinarith only [h,hp]

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPNonlinkEscapeFacet
