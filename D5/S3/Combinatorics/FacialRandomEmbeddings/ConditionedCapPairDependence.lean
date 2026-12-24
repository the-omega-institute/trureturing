/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapPairDependence
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapPairDependence
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: Exact covariance after cap pinning has threshold four and rules out conditional negative association throughout the upper branch. -/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence

def pairs (m : ℚ) : ℚ := m*(m-1)/2

def triples (m : ℚ) : ℚ := m*(m-1)*(m-2)/6

/-- After pinning at least two caps, there is no one-cap correction. At
residual deficit ten, the three types are two fives or three, three, four.
In the two-five branch the original fourteen through choices and eighteen
cap choices are kept distinct. All counts divide out the common 8^(m-2). -/
def weightNone (m : ℚ) : ℚ := 14^2*pairs m + 768*triples m

def weightOne (m : ℚ) : ℚ := 2*18*14*pairs m

def weightTwo (m : ℚ) : ℚ := 18^2*pairs m

def total (m : ℚ) : ℚ := weightNone m + weightOne m + weightTwo m

def oneFixed (m : ℚ) : ℚ := 18*(14+18)*(m-1)

def twoFixed : ℚ := 18^2

theorem total_factored (m : ℚ) : total m = 128*m*(m-1)*(m+2) := by
  unfold total weightNone weightOne weightTwo pairs triples
  ring

/-- Without divisions this is the exact pair covariance numerator. -/
theorem covariance_numerator (m : ℚ) :
    twoFixed*total m - oneFixed m^2 = 41472*(m-1)*(m-2)*(m-4) := by
  rw [total_factored]
  unfold oneFixed twoFixed
  ring

def covariance (m : ℚ) : ℚ := twoFixed / total m - (oneFixed m / total m)^2

theorem covariance_formula (m : ℚ) (hm : 2 ≤ m) :
    covariance m = 81*(m-2)*(m-4)/(32*m^2*(m-1)*(m+2)^2) := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < m+2 := by linarith
  have ht : 0 < total m := by rw [total_factored]; positivity
  unfold covariance
  calc
    _ = (twoFixed*total m - oneFixed m^2)/(total m)^2 := by field_simp
    _ = _ := by
      rw [covariance_numerator,total_factored]
      field_simp
      ring

theorem fixed_pair_positive (m : ℚ) (hm : 4 < m) :
    0 < covariance m := by
  rw [covariance_formula m (by linarith)]
  have ha : 0 < m := by linarith
  have hb : 0 < m-1 := by linarith
  have hc : 0 < m-2 := by linarith
  have hd : 0 < m-4 := by linarith
  have he : 0 < m+2 := by linarith
  positivity

theorem small_exact_signs :
    covariance 2 = 0 ∧ covariance 3 < 0 ∧ covariance 4 = 0 := by
  norm_num [covariance,total,oneFixed,twoFixed,weightNone,weightOne,weightTwo,pairs,triples]

/-- The diagonal discriminant already finds a stability obstruction before
the pair covariance becomes positive. Dividing all three weights by the same
positive pair count leaves the normalized binomial quadratic. -/
theorem diagonal_discriminant (m : ℚ) :
    weightOne m ^ 2 - 4*weightNone m*weightTwo m =
      -331776*(m-2)*(pairs m)^2 := by
  unfold weightOne weightNone weightTwo pairs triples
  ring

theorem diagonal_discriminant_negative (m : ℚ) (hm : 2 < m) :
    weightOne m ^ 2 - 4*weightNone m*weightTwo m < 0 := by
  rw [diagonal_discriminant]
  have h0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < m-2 := by linarith
  have hp : 0 < pairs m := by unfold pairs; positivity
  have hsq : 0 < (pairs m)^2 := by positivity
  have h := mul_pos (by norm_num : (0 : ℚ) < 331776) (mul_pos h2 hsq)
  linarith only [h, show -331776*(m-2)*(pairs m)^2 =
    -(331776*((m-2)*(pairs m)^2)) by ring]

/-- Complete the square: for three or more unpinned sites, the diagonal
count polynomial is strictly positive at every real-rational argument. -/
theorem diagonal_has_no_rational_zero (m x : ℚ) (hm : 2 < m) :
    0 < weightNone m + weightOne m*x + weightTwo m*x^2 := by
  have hn := diagonal_discriminant_negative m hm
  have h0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have hB : 0 < weightTwo m := by unfold weightTwo pairs; positivity
  have hsq : 0 ≤ (2*weightTwo m*x + weightOne m)^2 := sq_nonneg _
  have hpos : 0 < 4*weightTwo m*(weightNone m + weightOne m*x + weightTwo m*x^2) := by
    rw [show 4*weightTwo m*(weightNone m + weightOne m*x + weightTwo m*x^2) =
      (2*weightTwo m*x + weightOne m)^2 -
      (weightOne m^2 - 4*weightNone m*weightTwo m) by ring]
    linarith
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Exact conditional positive association: this pair violates the defining
two-coordinate inequality of negative association under the stated law. -/
theorem conditioning_obstructs_negative_assoc (m : ℚ) (hm : 4 < m) :
    (oneFixed m / total m)^2 < twoFixed / total m :=
  sub_pos.mp (fixed_pair_positive m hm)

end D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapPairDependence
