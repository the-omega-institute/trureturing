import NativeSlotExact
namespace NativeSlotGraph
open NativeSlotRows NativeSlotExact
noncomputable section

def diag (m i j : ℕ) : ℝ :=
  if i < j then 1 / W i j m else if j < i then 4 / W j i m else 0

def edge (y : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if i < j then y i j else if j < i then 2*y j i else 0

structure Mode (m : ℕ) (r a : ℝ) (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) : Prop where
  base : r*a = ∑ i ∈ Finset.range m, x i
  pair : ∀ i < m, r*x i = a + ∑ j ∈ Finset.range m, edge y i j
  triple : ∀ i j, i < j → j < m → r*y i j * W i j m = x i + 2*x j
  nz : a ≠ 0 ∨ (∃ i < m, x i ≠ 0) ∨ ∃ i j, i < j ∧ j < m ∧ y i j ≠ 0

variable {m : ℕ} {r a : ℝ} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}

theorem positive (i j m : ℕ) : 0 < W i j m :=
  (weights i j m).1.trans_le (weights i j m).2

theorem survives (h : Mode m r a x y) (hr : r ≠ 0) : ∃ i < m, x i ≠ 0 := by
  by_contra! z
  rcases h.nz with t|t|⟨i,j,l,b,n⟩
  · exact (mul_ne_zero hr t) (h.base.trans (Finset.sum_eq_zero fun i e => z i (Finset.mem_range.mp e)))
  · obtain ⟨i,b,n⟩ := t
    exact n (z i b)
  · have e := h.triple i j l b
    rw [z i (l.trans b),z j b,mul_zero,add_zero] at e
    exact mul_ne_zero (mul_ne_zero hr n) (positive i j m).ne' e

theorem eliminate (h : Mode m r a x y) (i : ℕ) (hi : i < m) :
    r^2*x i = ∑ j ∈ Finset.range m, block m i j * x j := by
  let D := ∑ k ∈ Finset.range m, diag m i k
  have term (j : ℕ) (hj : j ∈ Finset.range m) :
      block m i j * x j =
      (x j + r * edge y i j - diag m i j * x i) + (if i = j then D*x i else 0) := by
    have b := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with l|l|l
    · have e := h.triple i j l b
      simp only [block,edge,diag,ite_eq_right l.ne,ite_eq_left l,min_eq_left l.le,max_eq_right l.le]
      have p := (positive i j m).ne'
      field_simp
      linear_combination -e
    · subst j
      simp [block,edge,D,diag]
      ring
    · have e := h.triple j i l hi
      simp only [block,edge,diag,ite_eq_right l.ne',ite_eq_right l.not_gt,ite_eq_left l,
        min_eq_right l.le,max_eq_left l.le]
      have p := (positive j i m).ne'
      field_simp
      linear_combination -2*e
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr hi),← h.base,sq,mul_assoc,h.pair i hi]
  unfold D
  ring

theorem graphBound (v : List ℕ) (hv : v ∈ vectors) (h : Mode v.length r a x y) :
    r^2 < (220298626/10000000 : ℝ) := by
  by_cases hr : r = 0
  · rw [hr]; norm_num
  obtain ⟨k,hk,n⟩ := survives h hr
  have e := exactBound v hv (fun j => (x j : ℂ)) ⟨k,hk,by exact_mod_cast n⟩
    ((r^2 : ℝ) : ℂ) (by
      intro i hi
      simpa using congrArg Complex.ofReal (eliminate h i hi))
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at e

#print axioms graphBound
#print axioms eliminate
end
end NativeSlotGraph
