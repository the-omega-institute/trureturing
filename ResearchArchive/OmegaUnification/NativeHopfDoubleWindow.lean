import NativeHopfPairWindow

namespace NativeHopfDoubleWindow
open NativeWords NativeHopfPairWindow Finset
noncomputable section

def response (a n h : ℕ) (d : ℝ) :=
  symmetricMean (effect a d) n h - symmetricMean (effect (a+1) d) n h

def edge (a n h : ℕ) (d : ℝ) (i : ℕ) :=
  if a+2 ≤ n+i ∧ n+i-(a+2) < h then 128*d else 0

theorem telescope (a n h : ℕ) (d : ℝ) :
    response a n h d = (edge a n h d h - edge a n h d 0)/(h:ℝ)^2 := by
  rw [response,symmetricMean,symmetricMean,← sub_div,← sum_sub_distrib]
  have e (i : ℕ) :
      (∑ j ∈ range h, effect a d (n+i-j)) -
      (∑ j ∈ range h, effect (a+1) d (n+i-j)) =
      edge a n h d (i+1) - edge a n h d i := by
    rw [row,row]
    unfold edge
    congr 1
    split_ifs <;> first | rfl | omega
  simp only [e,sum_range_sub]

theorem upper (a n h : ℕ) (d : ℝ) :
    |response a n h d| ≤ 128*|d|/(h:ℝ)^2 := by
  rw [telescope, abs_div,abs_of_nonneg (sq_nonneg (h:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold edge
  split_ifs <;> simp [abs_mul]

theorem attained (a h : ℕ) (d : ℝ) (hh : 0 < h) :
    response a (a+1) h d = 128*d/(h:ℝ)^2 := by
  rw [telescope,edge,edge,ite_eq_left (by omega),ite_eq_right (by omega),sub_zero]

def separated (a n h : ℕ) (d : ℝ) :=
  symmetricMean (effect a d) n h - symmetricMean (effect (a+2) d) n h

theorem decompose (a n h : ℕ) (d : ℝ) :
    separated a n h d = response a n h d + response (a+1) n h d := by
  unfold separated response
  ring

theorem separated_bound (a n h : ℕ) (d : ℝ) :
    |separated a n h d| ≤ 256*|d|/(h:ℝ)^2 := by
  rw [decompose]
  apply (abs_add_le _ _).trans
  exact (add_le_add (upper a n h d) (upper (a+1) n h d)).trans (le_of_eq (by ring))

theorem separated_peak (a h : ℕ) (d : ℝ) (hh : 2 ≤ h) :
    separated a (a+1) h d = 256*d/(h:ℝ)^2 := by
  rw [decompose,attained a h d (by omega),telescope,edge,edge,
    ite_eq_left (by omega),ite_eq_right (by omega)]
  ring

#print axioms separated_bound
#print axioms separated_peak
#print axioms telescope
#print axioms upper
#print axioms attained
end
end NativeHopfDoubleWindow
