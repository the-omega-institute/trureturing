import NativeHopfMinimax
namespace NativeHopfOptimal
open NativeHopfMinimax Finset
noncomputable section

def atom (i j : ℕ) : ℝ := if i = j then 1 else 0

def coeff (N : ℕ) (w : ℕ → ℝ) (i : ℕ) := readout N w (diff (atom i))

theorem expand (N : ℕ) (w e : ℕ → ℝ) :
    readout N w (diff e) = ∑ i ∈ range (N+2), coeff N w i * e i := by
  have a (j : ℕ) (h : j < N+2) : ∑ i ∈ range (N+2), atom i j * e i = e j := by
    simp [atom,ite_mul,h]
  unfold coeff readout
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  simp only [diff,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib]
  rw [a j (by omega),a (j+1) (by omega),a (j+2) (by omega)]

theorem integer (N : ℕ) (w : ℕ → ℝ) (hr : respects N w) (i : ℕ) :
    ∃ z : ℤ, coeff N w i = z := by
  let k := fun j : ℕ => if i = j then (1:ℤ) else 0
  obtain ⟨z,h⟩ := hr (fun _ => 0) (fun j => (k j-k (j+1))-(k (j+1)-k (j+2)))
  refine ⟨z,?_⟩
  simp only [readout,mul_zero,sum_const_zero,zero_add] at h
  have a (j : ℕ) : (k j:ℝ) = atom i j := by simp [k,atom]
  simp only [Int.cast_sub,a,← mul_assoc] at h
  unfold coeff readout
  apply mul_left_cancel₀ (show (256:ℝ) ≠ 0 by norm_num)
  rw [← h,mul_sum]
  exact sum_congr rfl fun j _ => by unfold diff; ring

theorem mass (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) (h : ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) →
      |readout N w (diff e)| ≤ 4) :
    ∑ i ∈ range (N+2), |coeff N w i| = 4 := by
  let e := fun i => if 0 ≤ coeff N w i then (1:ℝ) else -1
  have a (i : ℕ) : coeff N w i * e i = |coeff N w i| := by
    unfold e
    split
    · next u => rw [mul_one,abs_of_nonneg u]
    · next u => rw [mul_neg_one,abs_of_neg (lt_of_not_ge u)]
  apply le_antisymm
  · have t := (le_abs_self _).trans (h e (by intro j; unfold e; split <;> norm_num))
    rw [expand] at t
    simpa only [a] using t
  · obtain ⟨f,hf,b⟩ := lower N w hn hw hr 1 (by norm_num)
    rw [mul_one,expand] at b
    apply b.trans
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

theorem structure_bound (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) (h : ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) →
      |readout N w (diff e)| ≤ 4) :
    ((range (N+2)).filter fun i => coeff N w i ≠ 0).card ≤ 4 ∧
    (∑ i ∈ range (N+2), max (coeff N w i) 0) = 2 ∧
    (∑ i ∈ range (N+2), max (-coeff N w i) 0) = 2 ∧
    (∑ i ∈ range (N+2), coeff N w i * (i:ℝ)) = 0 := by
  have m := mass N w hn hw hr h
  have z : ∑ i ∈ range (N+2), coeff N w i = 0 := by
    simpa [readout,diff] using (expand N w (fun _ => 1)).symm
  refine ⟨?_,?_,?_,?_⟩
  · let s := (range (N+2)).filter fun i => coeff N w i ≠ 0
    have b : (s.card:ℝ) ≤ 4 := by
      rw [← m] 
      calc
        _ = ∑ _i ∈ s, (1:ℝ) := by simp
        _ ≤ ∑ i ∈ s, |coeff N w i| := by
          refine sum_le_sum fun i hi => ?_
          have hu := (mem_filter.mp hi).2
          obtain ⟨k,hk⟩ := integer N w hr i
          rw [hk] at hu ⊢
          have hk' : k ≠ 0 := by exact_mod_cast hu
          have hp := abs_pos.mpr hk'
          exact_mod_cast (show (1:ℤ) ≤ |k| by omega)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    exact_mod_cast b
  · have a (x : ℝ) : max x 0 = (|x|+x)/2 := by
      rcases le_total 0 x with u|u
      · rw [max_eq_left u,abs_of_nonneg u]; ring
      · rw [max_eq_right u,abs_of_nonpos u]; ring
    simp only [a,div_eq_mul_inv,← sum_mul,sum_add_distrib,m,z]
    norm_num
  · have a (x : ℝ) : max (-x) 0 = (|x|-x)/2 := by
      rcases le_total 0 x with u|u
      · rw [max_eq_right (by linarith : -x ≤ 0),abs_of_nonneg u]; ring
      · rw [max_eq_left (by linarith : 0 ≤ -x),abs_of_nonpos u]; ring
    simp only [a,div_eq_mul_inv,← sum_mul,sum_sub_distrib,m,z]
    norm_num
  · rw [← expand N w (fun i => (i:ℝ))]
    have a (j : ℕ) : diff (fun i => (i:ℝ)) j = 0 := by
      unfold diff
      push_cast
      ring
    simp [readout,a]

theorem criterion (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) :
    (∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → |readout N w (diff e)| ≤ 4) ↔
    ∑ i ∈ range (N+2), |coeff N w i| = 4 := by
  refine ⟨mass N w hn hw hr,?_⟩
  intro h e he
  rw [expand,← h]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (he i)

#print axioms criterion
#print axioms structure_bound
#print axioms integer
#print axioms mass
end
end NativeHopfOptimal
