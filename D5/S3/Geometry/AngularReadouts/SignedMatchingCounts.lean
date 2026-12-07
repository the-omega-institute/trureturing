/- GID: D5/S3/Geometry/AngularReadouts/SignedMatchingCounts
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SignedMatchingCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clearing positive denominators rowwise turns fixed-scale cancellation into equality of finite counts with input-dependent binary bounds. -/
import D5.S3.Geometry.AngularReadouts.SignedRowPartition
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.Perm

namespace D5.S3.Geometry.AngularReadouts.SignedMatchingCounts
open D5.S3.Geometry.AngularReadouts
open SignedRowPartition GridPortPartition GridIncidence Finset
set_option autoImplicit false
variable {n : ℕ}

abbrev Entries (n : ℕ) := Fin n → Fin n → ℕ
def rational (a d : Entries n) : M n := Matrix.of fun i j => (a i j : ℚ) / d i j
def rowFactor (d : Entries n) (i : Fin n) := ∏ j, d i j
def integer (a d : Entries n) (i j : Fin n) := a i j * ∏ k ∈ univ.erase j, d i k

theorem entry_clear (a d : Entries n) (hd : ∀ i j, 0 < d i j) (i j : Fin n) :
    (integer a d i j : ℚ) = rowFactor d i * rational a d i j := by
  have nz : (d i j : ℚ) ≠ 0 := by exact_mod_cast (hd i j).ne'
  unfold integer rowFactor rational
  rw [← Finset.mul_prod_erase univ (d i) (mem_univ j)]
  simp only [Nat.cast_mul,Nat.cast_prod,Matrix.of_apply]
  field_simp

def count (w : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) : ℕ :=
  ∑ p : Equiv.Perm (Fin n), if uses r S p = b then ∏ j, w (p j) j else 0

/-- A witness consists of a permutation of the required class and one of w_ij
colors for each selected entry. A zero entry permits no color. -/
abbrev Witness (w : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :=
  (p : {p : Equiv.Perm (Fin n) // uses r S p = b}) × ((j : Fin n) → Fin (w (p.val j) j))

theorem witness_card (w : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    Fintype.card (Witness w r S b) = count w r S b := by
  classical
  unfold Witness count
  simp only [Fintype.card_sigma,Fintype.card_pi,Fintype.card_fin]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (univ.filter (fun p => uses r S p = b)) (fun _ => by simp) (fun p => ∏ j, w (p j) j)).symm

theorem count_clear (a d : Entries n) (hd : ∀ i j, 0 < d i j) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    (count (integer a d) r S b : ℚ) = (∏ i, (rowFactor d i : ℚ)) * mass (rational a d) r S b := by
  classical
  simp only [count,mass,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [Nat.cast_prod,entry_clear a d hd,Finset.prod_mul_distrib]
    rw [Equiv.prod_comp p (fun i => (rowFactor d i : ℚ))]
  · simp

theorem fixed_zero_iff (a d : Entries n) (hd : ∀ i j, 0 < d i j) (r : Fin n) (S : Finset (Fin n)) :
    partition (fun c : Cell n => matrix (rational a d) r S 1 c.1 c.2) = 0 ↔
      Fintype.card (Witness (integer a d) r S false) = Fintype.card (Witness (integer a d) r S true) := by
  have scale : (∏ i, (rowFactor d i : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun j _ => (hd i j).ne') : rowFactor d i ≠ 0))
  rw [partition_affine,one_mul,sub_eq_zero,witness_card,witness_card,← Nat.cast_inj (R := ℚ)]
  simp only [count_clear a d hd,mul_right_inj' scale]

/-- Keep exactly the chosen class of columns at the marked row. -/
def masked (w : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) : M n :=
  Matrix.of fun i j => if i = r ∧ decide (j ∈ S) ≠ b then 0 else (w i j : ℚ)

theorem masked_permanent (w : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    (masked w r S b).permanent = (count w r S b : ℚ) := by
  classical
  simp only [Matrix.permanent,count,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : uses r S p = b
  · simp only [h,ite_true,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j _
    have ok : ¬(p j = r ∧ decide (j ∈ S) ≠ b) := by
      rintro ⟨hr,bad⟩
      apply bad
      rw [p.eq_symm_apply.mpr hr]
      exact h
    exact ite_eq_right ok
  · simp only [h,ite_false,Nat.cast_zero]
    apply Finset.prod_eq_zero (mem_univ (p.symm r))
    exact ite_eq_left ⟨p.apply_symm_apply _,h⟩

/-- The sum of numerator and denominator magnitude lengths in a row. Separators
and sign information in a concrete binary encoding can only increase its length. -/
def rowBits (a d : Entries n) (i : Fin n) := ∑ j, ((a i j).size + (d i j).size)

theorem integer_bits (a d : Entries n) (i j : Fin n) :
    (integer a d i j).size ≤ rowBits a d i := by
  let cap (k : Fin n) := 2 ^ ((a i k).size + (d i k).size)
  have small (x : ℕ) : x < 2^x.size := Nat.size_le.mp le_rfl
  have entry (k : Fin n) : d i k ≤ cap k := by
    have h : (d i k).size ≤ (a i k).size + (d i k).size := Nat.le_add_left _ _
    exact (small _).le.trans (Nat.pow_le_pow_right (by decide) h)
  have top : a i j < cap j := (small _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  rw [Nat.size_le]
  change a i j * (∏ k ∈ univ.erase j, d i k) < 2^rowBits a d i
  have H : (∏ k, cap k) = 2^rowBits a d i := Finset.prod_pow_eq_pow_sum _ _ _
  rw [← H,← Finset.mul_prod_erase univ cap (mem_univ j)]
  refine (Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun k _ => entry k))).trans_lt ?_
  exact Nat.mul_lt_mul_of_pos_right top (Finset.prod_pos (fun k _ => Nat.pow_pos (by decide)))

theorem count_bound (a d : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    count (integer a d) r S b ≤ n.factorial * 2^(∑ i, rowBits a d i) := by
  classical
  unfold count
  have per (p : Equiv.Perm (Fin n)) : (∏ j, integer a d (p j) j) ≤ 2^(∑ i, rowBits a d i) := by
    have h := Finset.prod_le_prod (s := univ) (fun j _ => (Nat.size_le.mp (integer_bits a d (p j) j)).le)
    exact h.trans_eq ((Equiv.prod_comp p (fun i => 2 ^ rowBits a d i)).trans (Finset.prod_pow_eq_pow_sum _ _ _))
  have total := Finset.sum_le_sum (s := univ) (fun p _ => show
    (if uses r S p = b then ∏ j, integer a d (p j) j else 0) ≤ 2^(∑ i, rowBits a d i) by
      split_ifs <;> first | exact per p | exact Nat.zero_le _)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul] using total

end D5.S3.Geometry.AngularReadouts.SignedMatchingCounts
