/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/WeightedCapMarginals
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/WeightedCapMarginals
   mirror-E: none(waiver:literal-signed-diamond-transfer-law)
   anchors: []
   utility: none
   digest: Exact finite weighted cap marginals and association across a heterogeneous positive-activity box. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.WeightedCapMarginals
def A (m : ℚ) := m * (m-1) * (128*m-158)
def B (m : ℚ) := 252*(m-1)
def C : ℚ := 324
def det (m s q : ℚ) : ℚ := (A m+B m*s+C*(s^2-q)/2)*C-(B m+C*s)^2

theorem det_expand (m s q : ℚ) :
    det m s q = A m*C-(B m)^2-B m*C*s-C^2*(s^2+q)/2 := by
  unfold det; ring

theorem det_uniform (m t : ℚ) :
    det m ((m-2)*t) ((m-2)*t^2) =
    648*(m-1)*(m-2)*(64*m-(9*t+7)^2) := by
  unfold det A B C; ring

theorem det_antitone_moments (m s S q Q : ℚ)
    (hm : 1 ≤ m) (hs : 0 ≤ s) (hS : s ≤ S) (hq : q ≤ Q) :
    det m S Q ≤ det m s q := by
  have h1 : 0 ≤ m-1 := by linarith
  have hd : 0 ≤ (m-1)*(S-s) := mul_nonneg h1 (by linarith)
  have hsq : 0 ≤ S^2-s^2 := by
    have hx := mul_nonneg (show 0 ≤ S-s by linarith) (show 0 ≤ S+s by linarith)
    nlinarith only [hx]
  rw [det_expand,det_expand]
  unfold B C
  nlinarith only [hd,hsq,hq]

/-- Entire heterogeneous box: the worst remaining sites are uniformly at 3/4.
For m actual sites the stated moment bounds follow termwise. -/
theorem positive_box (m s q : ℚ)
    (hm : 3 ≤ m) (hs : 0 ≤ s)
    (hS : s ≤ (m-2)*(3/4)) (hq : q ≤ (m-2)*(3/4)^2) :
    0 < det m s q := by
  apply lt_of_lt_of_le _ (det_antitone_moments m s _ q _ (by linarith) hs hS hq)
  rw [det_uniform]
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < m-2 := by linarith
  have h3 : 0 < 64*m-(9*(3/4)+7)^2 := by norm_num; linarith
  positivity

open scoped BigOperators in
theorem positive_finite_box (n : ℕ) (hn : 1 ≤ n) (x : Fin n → ℚ)
    (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ 3/4) :
    0 < det ((n : ℚ)+2) (∑ i, x i) (∑ i, (x i)^2) := by
  have hnQ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  apply positive_box _ _ _ (by linarith)
  · exact Finset.sum_nonneg fun i _ => hlo i
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
       (f := x) (g := fun _ => (3/4 : ℚ)) (fun i _ => hhi i)
    simpa [nsmul_eq_mul] using h
  · have hpoint (i : Fin n) : x i ^ 2 ≤ (3/4 : ℚ)^2 := by
      have h := mul_nonneg (show 0 ≤ 3/4-x i by linarith [hhi i])
                (show 0 ≤ 3/4+x i by linarith [hlo i])
      nlinarith only [h]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
       (f := fun i => x i ^ 2) (g := fun _ => (3/4 : ℚ)^2) (fun i _ => hpoint i)
    simpa [nsmul_eq_mul] using h

#print axioms positive_finite_box

#print axioms det_expand
#print axioms det_uniform
#print axioms det_antitone_moments
#print axioms positive_box

/-- Coefficients through degree two of the product of the free-cap factors.
Processing a site distributes either its absent contribution or its present
activity, but can never add more than two cap marks in this chart. -/
def first : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + first xs

def second : List ℚ → ℚ
  | [] => 0
  | x :: xs => x * first xs + second xs

def squares : List ℚ → ℚ
  | [] => 0
  | x :: xs => x^2 + squares xs

theorem degree_two_coefficient (xs : List ℚ) :
    2*second xs = (first xs)^2 - squares xs := by
  induction xs with
  | nil => norm_num [first,second,squares]
  | cons x xs ih =>
    simp only [first,second,squares]
    linear_combination ih

/-- With the two measured activities a,b, this is the exact unnormalised
joint-cell determinant after summing over all remainder cap labels. -/
theorem weighted_cell_det (m a b : ℚ) (xs : List ℚ) :
    (A m+B m*first xs+C*second xs)*(a*b*C) -
      (a*(B m+C*first xs))*(b*(B m+C*first xs)) =
        a*b*det m (first xs) (squares xs) := by
  have h := degree_two_coefficient xs
  unfold det
  linear_combination ((a*b*C^2)/2)*h

theorem probability_covariance
    (u v w z total : ℚ) (h : total=u+v+w+z) (ht : total≠0) :
    z/total-((w+z)/total)*((v+z)/total) = (u*z-v*w)/total^2 := by
  field_simp
  rw [h]
  ring

/-- The coefficient recurrence itself supplies the box bounds. -/
theorem list_moment_box (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 3/4) :
    0 ≤ first xs ∧ first xs ≤ (xs.length : ℚ)*(3/4) ∧
    squares xs ≤ (xs.length : ℚ)*(3/4)^2 := by
  induction xs with
  | nil => norm_num [first,squares]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    have hs := mul_nonneg (show 0 ≤ 3/4-x by linarith [hx.2])
                  (show 0 ≤ 3/4+x by linarith [hx.1])
    have shq : x^2 ≤ (3/4 : ℚ)^2 := by nlinarith only [hs]
    simp only [first,squares,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith [hxs.1,hx.1],
      by linarith [hxs.2.1,hx.2], by linarith [hxs.2.2,shq]⟩

theorem exact_covariance_positive_low_activities
    (xs : List ℚ) (hn : 1 ≤ xs.length)
    (hbox : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 3/4)
    (a b total : ℚ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < total)
    (hZ : total = (A ((xs.length : ℚ)+2)+B ((xs.length : ℚ)+2)*first xs+C*second xs) +
        b*(B ((xs.length : ℚ)+2)+C*first xs) +
        a*(B ((xs.length : ℚ)+2)+C*first xs) + a*b*C) :
    0 < (a*b*C)/total -
      ((a*(B ((xs.length : ℚ)+2)+C*first xs)+a*b*C)/total) *
      ((b*(B ((xs.length : ℚ)+2)+C*first xs)+a*b*C)/total) := by
  rw [probability_covariance _ _ _ _ _ hZ ht.ne']
  rw [mul_comm (b*(B ((xs.length : ℚ)+2)+C*first xs))
    (a*(B ((xs.length : ℚ)+2)+C*first xs)),weighted_cell_det]
  have hm : (1:ℚ) ≤ (xs.length : ℚ) := by exact_mod_cast hn
  obtain ⟨hs,hS,hQ⟩ := list_moment_box xs hbox
  have hd : 0 < det ((xs.length : ℚ)+2) (first xs) (squares xs) :=
    positive_box _ _ _ (by linarith) hs (by linarith) (by linarith)
  positivity

#print axioms exact_covariance_positive_low_activities

#print axioms degree_two_coefficient
#print axioms weighted_cell_det
#print axioms probability_covariance
end D5.S3.Combinatorics.FacialRandomEmbeddings.WeightedCapMarginals
