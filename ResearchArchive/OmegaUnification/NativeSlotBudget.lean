import NativeSlotGraph
namespace NativeSlotBudget
open NativeSlotRows NativeSlotSpectrum NativeSlotExact NativeSlotGraph
noncomputable section

theorem reduceLoad {m : ℕ} {r a : ℝ} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}
    (base : r*a = ∑ i ∈ Finset.range m, x i)
    (triple : ∀ i j, i < j → j < m → r*y i j * W i j m = x i + 2*x j) (i : ℕ) (hi : i < m) :
    r*(a + ∑ j ∈ Finset.range m, edge y i j) = ∑ j ∈ Finset.range m, block m i j * x j := by
  let D := ∑ k ∈ Finset.range m, diag m i k
  have term (j : ℕ) (hj : j ∈ Finset.range m) :
      block m i j * x j =
      (x j + r * edge y i j - diag m i j * x i) + (if i = j then D*x i else 0) := by
    have b := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with l|l|l
    · have e := triple i j l b
      simp only [block,edge,diag,ite_eq_right l.ne,ite_eq_left l,min_eq_left l.le,max_eq_right l.le]
      have p := (positive i j m).ne'
      field_simp
      linear_combination -e
    · subst j
      simp [block,edge,D,diag]
      ring
    · have e := triple j i l hi
      simp only [block,edge,diag,ite_eq_right l.ne',ite_eq_right l.not_gt,ite_eq_left l,
        min_eq_right l.le,max_eq_left l.le]
      have p := (positive j i m).ne'
      field_simp
      linear_combination -2*e
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr hi),← base]
  unfold D
  ring

theorem allocate (v : List ℕ) (hv : v ∈ vectors) (hm : 0 < v.length)
    (r : ℝ) (hr : 0 < r) (cap : 220298626/10000000 ≤ r^2) :
    ∃ (a : ℝ) (z : ℕ → ℝ) (y : ℕ → ℕ → ℝ),
      0 < a ∧ r*a = ∑ i ∈ Finset.range v.length, z i ∧
      (∀ i < v.length, 0 < z i ∧ a + ∑ j ∈ Finset.range v.length, edge y i j < r*z i) ∧
      ∀ i j, i < j → j < v.length → 0 < y i j ∧
        r*y i j * W i j v.length = z i + 2*z j := by
  let z := fun i => (x v i : ℝ)
  let a := (∑ i ∈ Finset.range v.length, z i)/r
  let y := fun i j => (z i + 2*z j)/(r * W i j v.length)
  have pos (i : ℕ) (hi : i < v.length) : 0 < z i := by
    have t := (rows.2 v hv i (List.mem_range.mpr hi)).1
    unfold z x
    exact_mod_cast t
  have base : r*a = ∑ i ∈ Finset.range v.length, z i := mul_div_cancel₀ _ hr.ne'
  have tri (i j : ℕ) (_ : i < j) (_ : j < v.length) :
      r*y i j * W i j v.length = z i + 2*z j := by
    unfold y
    have w := positive i j v.length
    field_simp
  refine ⟨a,z,y,div_pos (Finset.sum_pos (fun i e => pos i (Finset.mem_range.mp e))
    ⟨0,Finset.mem_range.mpr hm⟩) hr,base,?_,?_⟩
  · intro i hi
    refine ⟨pos i hi,?_⟩
    apply lt_of_mul_lt_mul_left _ hr.le
    rw [reduceLoad base tri i hi,← mul_assoc,← sq]
    have h := (rows.2 v hv i (List.mem_range.mpr hi)).2.1
    rw [← check v hv i (List.mem_range.mpr hi)] at h
    change _ < (220298626/10000000:ℚ) * x v i at h
    have t := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at t
    apply lt_of_le_of_lt _ (t.trans_le (mul_le_mul_of_nonneg_right cap (pos i hi).le))
    apply Finset.sum_le_sum
    intro j hj
    have d := dominate v.length i j
    rw [Complex.norm_real,Real.norm_eq_abs] at d
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans d) (pos j (Finset.mem_range.mp hj)).le
  · intro i j l b
    exact ⟨div_pos (add_pos (pos i (l.trans b)) (mul_pos (by norm_num) (pos j b)))
      (mul_pos hr (positive i j _)),tri i j l b⟩

#print axioms allocate
end
end NativeSlotBudget
