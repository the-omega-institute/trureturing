/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticPairedProductRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual signed balance and equal complementary products force paired witnesses and exact strict-order alternatives. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticPairedProductRigidity

private theorem unordered_of_sum_product {a b c d : ℝ}
    (hsum : a + b = c + d) (hprod : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hm : (a-c)*(a-d) = 0 := by
    calc
      (a-c)*(a-d) = a*(a+b-(c+d)) + c*d-a*b := by ring
      _ = 0 := by rw [hsum,hprod]; ring
  rcases mul_eq_zero.mp hm with h|h
  · exact Or.inl ⟨by linarith only [h], by linarith only [h,hsum]⟩
  · exact Or.inr ⟨by linarith only [h], by linarith only [h,hsum]⟩

private theorem ordered_of_diff_product {a b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hdiff : a - b = c - d) (hprod : a * b = c * d) :
    a = c ∧ b = d := by
  have h : a-c = b-d := by linarith only [hdiff]
  have hm : (a-c)*(b+c) = 0 := by
    calc
      (a-c)*(b+c) = (a-c)*b+c*(a-c) := by ring
      _ = (a-c)*b+c*(b-d) := by rw [h]
      _ = a*b-c*d := by ring
      _ = 0 := by rw [hprod]; ring
  have hbc : b+c ≠ 0 := ne_of_gt (add_pos hb hc)
  have hac : a-c = 0 := (mul_eq_zero.mp hm).resolve_right hbc
  exact ⟨by linarith only [hac], by linarith only [hac,hdiff]⟩

/-- Equal complementary products and a literal signed balance with equal
within-pair relative parities force a cross-pairing of the actual four
positive magnitudes. This is the algebraic core of the adjacent-defect and
degree-one complementary-matching exclusion arguments. -/
theorem complementary_equal_products_force_cross_pair
    (p s : Fin 4 → ℝ)
    (hp : ∀ i, 0 < p i)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hs0 : s 0 = 1)
    (hz : ∑ i, s i * p i = 0)
    (hpar : s 0 * s 1 = s 2 * s 3)
    (hprod : p 0 * p 1 = p 2 * p 3) :
    (p 0 = p 2 ∧ p 1 = p 3) ∨
      (p 0 = p 3 ∧ p 1 = p 2) := by
  have z : p 0 + s 1 * p 1 + s 2 * p 2 + s 3 * p 3 = 0 := by
    simpa [Fin.sum_univ_succ,hs0,add_assoc] using hz
  have q : s 1 = s 2 * s 3 := by simpa [hs0] using hpar
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  rcases hs 1 with a|a <;> rcases hs 2 with b|b <;> rcases hs 3 with c|c <;>
    rw [a,b,c] at z q <;> norm_num at z q
  all_goals first
  | exfalso; linarith only [z,h0,h1,h2,h3]
  | exact unordered_of_sum_product (by linarith only [z]) hprod
  | exact Or.inl (ordered_of_diff_product h1 h2 (by linarith only [z]) hprod)
  | exact Or.inr (ordered_of_diff_product h1 h3 (by linarith only [z]) (by
      simpa [mul_comm] using hprod))

/-- With equal sums and no opposite-side equality, the largest and smallest
actual magnitudes necessarily lie on the same side of the balanced cut.
The four exact strict-order alternatives include possible within-side ties. -/
theorem balanced_two_pairs_strict_extremes
    (p : Fin 4 → ℝ)
    (hsum : p 0 + p 1 = p 2 + p 3)
    (h02 : p 0 ≠ p 2) (h03 : p 0 ≠ p 3) :
    (p 0 < p 2 ∧ p 0 < p 3 ∧ p 2 < p 1 ∧ p 3 < p 1) ∨
    (p 1 < p 2 ∧ p 1 < p 3 ∧ p 2 < p 0 ∧ p 3 < p 0) ∨
    (p 2 < p 0 ∧ p 2 < p 1 ∧ p 0 < p 3 ∧ p 1 < p 3) ∨
    (p 3 < p 0 ∧ p 3 < p 1 ∧ p 0 < p 2 ∧ p 1 < p 2) := by
  rcases lt_or_gt_of_ne h02 with h02|h02 <;>
    rcases lt_or_gt_of_ne h03 with h03|h03
  · exact Or.inl ⟨h02,h03,by linarith only [h03,hsum],by linarith only [h02,hsum]⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h03,by linarith only [h02,hsum],
        h02,by linarith only [h03,hsum]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h02,by linarith only [h03,hsum],
        h03,by linarith only [h02,hsum]⟩))
  · exact Or.inr (Or.inl ⟨by linarith only [h03,hsum],by linarith only [h02,hsum],
        h02,h03⟩)

/-- For the singleton-versus-three positive balance, the singleton actual
magnitude is strictly larger than every other magnitude. -/
theorem singleton_balance_strictly_largest
    (p : Fin 4 → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : p 0 = p 1 + p 2 + p 3) :
    p 1 < p 0 ∧ p 2 < p 0 ∧ p 3 < p 0 := by
  exact ⟨by linarith only [hp 2,hp 3,hsum],
    by linarith only [hp 1,hp 3,hsum],
    by linarith only [hp 1,hp 2,hsum]⟩

private theorem nonzero_sign_defect_abs (t r c : ℝ)
    (ht : 0 < t) (hr : r = 1 ∨ r = -1) (hc : c = 1 ∨ c = -1)
    (hne : r ≠ c) : |2 * (c-r) * t| = 4*t := by
  rcases hr with hr|hr <;> rcases hc with hc|hc <;>
    rw [hr,hc] at hne <;> norm_num at hne
  all_goals rw [hr,hc]
  all_goals norm_num [abs_mul, abs_of_pos ht]

/-- Two actual nonzero signed wedge defects with equal or opposite values
have equal underlying positive rectangle products. The parities in each
defect are independent local signs. -/
theorem two_signed_defects_force_equal_products
    (a b r c r' c' : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hr : r = 1 ∨ r = -1) (hc : c = 1 ∨ c = -1)
    (hr' : r' = 1 ∨ r' = -1) (hc' : c' = 1 ∨ c' = -1)
    (hne : r ≠ c) (hne' : r' ≠ c')
    (heq : 2 * (c-r) * a = 2 * (c'-r') * b ∨
      2 * (c-r) * a = -(2 * (c'-r') * b)) : a = b := by
  have h1 := nonzero_sign_defect_abs a r c ha hr hc hne
  have h2 := nonzero_sign_defect_abs b r' c' hb hr' hc' hne'
  have h3 : |2 * (c-r) * a| = |2 * (c'-r') * b| := by
    rcases heq with h|h
    · rw [h]
    · rw [h,abs_neg]
  linarith only [h1,h2,h3]


#print axioms complementary_equal_products_force_cross_pair
#print axioms balanced_two_pairs_strict_extremes
#print axioms singleton_balance_strictly_largest
#print axioms two_signed_defects_force_equal_products

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticPairedProductRigidity
