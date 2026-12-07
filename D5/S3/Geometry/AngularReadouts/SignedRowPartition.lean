/- GID: D5/S3/Geometry/AngularReadouts/SignedRowPartition
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedRowPartition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common negative multiplier on selected entries of one data row separates two nonnegative matching masses and gives an exact cancellation threshold. -/
import D5.S3.Geometry.AngularReadouts.GridEdgePermanent

namespace D5.S3.Geometry.AngularReadouts.SignedRowPartition
open D5.S3.Geometry.AngularReadouts
open GridPortPartition GridIncidence
open Finset
open scoped Matrix
set_option autoImplicit false
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def matrix (A : M n) (r : Fin n) (S : Finset (Fin n)) (t : ℚ) : M n :=
  Matrix.of fun i j => if i = r ∧ j ∈ S then -t*A i j else A i j

def uses (r : Fin n) (S : Finset (Fin n)) (p : Equiv.Perm (Fin n)) : Bool :=
  decide (p.symm r ∈ S)

def mass (A : M n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) : ℚ :=
  ∑ p : Equiv.Perm (Fin n), if uses r S p = b then ∏ j, A (p j) j else 0

private theorem term (A : M n) (r : Fin n) (S : Finset (Fin n)) (t : ℚ) (p : Equiv.Perm (Fin n)) :
    ∏ j, matrix A r S t (p j) j = (if uses r S p then -t else 1) * ∏ j, A (p j) j := by
  classical
  let k := p.symm r
  let s (j : Fin n) := if j = k then (if uses r S p then -t else 1) else 1
  have single (j : Fin n) : matrix A r S t (p j) j = s j * A (p j) j := by
    by_cases h : j = k
    · subst j
      by_cases inS : p.symm r ∈ S <;> simp [k,matrix,s,uses,inS]
    · have ne : p j ≠ r := fun eq => h (p.eq_symm_apply.mpr eq)
      simp [matrix,ne,s,h]
  simp only [single,Finset.prod_mul_distrib]
  congr 1
  simp [s]

/-- Each permutation uses the chosen row exactly once. -/
theorem partition_affine (A : M n) (r : Fin n) (S : Finset (Fin n)) (t : ℚ) :
    partition (fun c : Cell n => matrix A r S t c.1 c.2) =
      mass A r S false - t * mass A r S true := by
  rw [GridEdgePermanent.partition_eq_permanent (matrix A r S t)]
  simp only [Matrix.permanent,term,mass,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases uses r S p <;> simp

/-- The positivity tests use only the support and the sign at the chosen row. -/
theorem mass_pos_iff (A : M n) (hA : ∀ i j, 0 ≤ A i j) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    0 < mass A r S b ↔ ∃ p : Equiv.Perm (Fin n), uses r S p = b ∧ ∀ j, A (p j) j ≠ 0 := by
  classical
  have h (p : Equiv.Perm (Fin n)) : 0 ≤ ∏ j, A (p j) j := Finset.prod_nonneg (fun j _ => hA _ j)
  have pos (p : Equiv.Perm (Fin n)) : (0 < ∏ j, A (p j) j) ↔ ∀ j, A (p j) j ≠ 0 := by
    rw [lt_iff_le_and_ne]
    rw [and_iff_right (h p),ne_comm,Finset.prod_ne_zero_iff]
    simp
  unfold mass
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ,true_and]
    apply exists_congr
    intro p
    by_cases yes : uses r S p = b <;> simp [yes,pos]
  · intro p _
    split_ifs <;> simp [h p]

theorem mass_nonneg (A : M n) (hA : ∀ i j, 0 ≤ A i j) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    0 ≤ mass A r S b := Finset.sum_nonneg fun p _ => by
  split_ifs
  · exact Finset.prod_nonneg (fun j _ => hA _ j)
  · rfl

theorem zero_iff_ratio (A : M n) (r : Fin n) (S : Finset (Fin n)) (t : ℚ)
    (h : mass A r S true ≠ 0) :
    partition (fun c : Cell n => matrix A r S t c.1 c.2) = 0 ↔
      t = mass A r S false / mass A r S true := by
  rw [partition_affine,sub_eq_zero,eq_div_iff h,eq_comm]

/-- If both kinds of matching exist, there is exactly one positive rational scale
at which the signed partition vanishes. At twice that scale its sign is negative. -/
theorem mixed_threshold (A : M n) (hA : ∀ i j, 0 ≤ A i j) (r : Fin n) (S : Finset (Fin n))
    (both : ∀ b, ∃ p : Equiv.Perm (Fin n), uses r S p = b ∧ ∀ j, A (p j) j ≠ 0) :
    ∃ t : ℚ, 0 < t ∧
      (∀ u, partition (fun c : Cell n => matrix A r S u c.1 c.2) = 0 ↔ u = t) ∧
      partition (fun c : Cell n => matrix A r S (2*t) c.1 c.2) < 0 := by
  have a := (mass_pos_iff A hA r S false).mpr (both false)
  have b := (mass_pos_iff A hA r S true).mpr (both true)
  refine ⟨_,div_pos a b,fun u => zero_iff_ratio _ _ _ u b.ne',?_⟩
  rw [partition_affine,mul_assoc,div_mul_cancel₀ _ b.ne']
  linarith

/-- Support alone certifies nonvanishing for every positive scale exactly when
one of the two row-restricted support graphs has a perfect matching and the other does not. -/
theorem all_scales_nonzero_iff (A : M n) (hA : ∀ i j, 0 ≤ A i j) (r : Fin n) (S : Finset (Fin n)) :
    (∀ t : ℚ, 0 < t → partition (fun c : Cell n => matrix A r S t c.1 c.2) ≠ 0) ↔
      ∃ b : Bool, (∃ p : Equiv.Perm (Fin n), uses r S p = b ∧ ∀ j, A (p j) j ≠ 0) ∧
        ¬ ∃ p : Equiv.Perm (Fin n), uses r S p = !b ∧ ∀ j, A (p j) j ≠ 0 := by
  simp_rw [← mass_pos_iff A hA,partition_affine]
  have a := mass_nonneg A hA r S false
  have b := mass_nonneg A hA r S true
  constructor
  · intro all
    by_cases ha : mass A r S false = 0
    · refine ⟨true,?_,by simp [ha]⟩
      have h := all 1 (by norm_num)
      simp [ha] at h
      exact lt_of_le_of_ne b (Ne.symm h)
    · refine ⟨false,lt_of_le_of_ne a (Ne.symm ha),?_⟩
      intro hb
      have pos : 0 < mass A r S true := hb
      have h := all _ (div_pos (lt_of_le_of_ne a (Ne.symm ha)) pos)
      exact h (by rw [div_mul_cancel₀ _ pos.ne',sub_self])
  · rintro ⟨k,h,g⟩ t ht
    cases k
    · have z : mass A r S true = 0 := le_antisymm (le_of_not_gt g) b
      simpa [z] using h.ne'
    · have z : mass A r S false = 0 := le_antisymm (le_of_not_gt g) a
      simp [z,ht.ne',h.ne']

/-- Keep the positive support outside the selected row. Within that row,
retain exactly the allowed columns for the requested matching class. -/
def support (A : M n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) (i j : Fin n) : Bool :=
  decide (A i j ≠ 0 ∧ (i = r → decide (j ∈ S) = b))

theorem mass_pos_iff_matching (A : M n) (hA : ∀ i j, 0 ≤ A i j)
    (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    0 < mass A r S b ↔ ∃ p : Equiv.Perm (Fin n), ∀ j, support A r S b (p j) j = true := by
  rw [mass_pos_iff A hA]
  apply exists_congr
  intro p
  simp only [support,decide_eq_true_eq]
  constructor
  · rintro ⟨h,hp⟩ j
    refine ⟨hp j,fun hj => ?_⟩
    have eq := p.eq_symm_apply.mpr hj
    simpa only [eq,uses] using h
  · intro hp
    exact ⟨(hp (p.symm r)).2 (p.apply_symm_apply r),fun j => (hp j).1⟩

theorem all_scales_two_matchings (A : M n) (hA : ∀ i j, 0 ≤ A i j) (r : Fin n) (S : Finset (Fin n)) :
    (∀ t : ℚ, 0 < t → partition (fun c : Cell n => matrix A r S t c.1 c.2) ≠ 0) ↔
      ∃ b : Bool, (∃ p : Equiv.Perm (Fin n), ∀ j, support A r S b (p j) j = true) ∧
        ¬ ∃ p : Equiv.Perm (Fin n), ∀ j, support A r S (!b) (p j) j = true := by
  simp_rw [all_scales_nonzero_iff A hA,← mass_pos_iff A hA,← mass_pos_iff_matching A hA]

theorem column_affine (A : M n) (j : Fin n) (S : Finset (Fin n)) (t : ℚ) :
    partition (fun c : Cell n => matrix Aᵀ j S t c.2 c.1) =
      mass Aᵀ j S false - t * mass Aᵀ j S true := by
  change partition (fun c : Cell n => (matrix Aᵀ j S t)ᵀ c.1 c.2) = _
  rw [GridEdgePermanent.partition_eq_permanent (matrix Aᵀ j S t)ᵀ,Matrix.permanent_transpose]
  exact (GridEdgePermanent.partition_eq_permanent (matrix Aᵀ j S t)).symm.trans (partition_affine Aᵀ j S t)

end D5.S3.Geometry.AngularReadouts.SignedRowPartition
