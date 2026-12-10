/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRationalBoardClearing
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRationalBoardClearing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clear a rational matrix one column at a time, preserving the permanent up to a known positive denominator. Bound the cleared entries by the total input magnitude bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidue

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing
open Finset
set_option autoImplicit false
variable {k : ℕ}

def column (A : Matrix (Fin k) (Fin k) ℚ) (j : Fin k) : ℕ := ∏ i, (A i j).den
def denominator (A : Matrix (Fin k) (Fin k) ℚ) : ℕ := ∏ j, column A j
def cleared (A : Matrix (Fin k) (Fin k) ℚ) := Matrix.of fun i j =>
  (A i j).num*(∏ u ∈ univ.erase i, (A u j).den : ℕ)

def entryBits (q : ℚ) := q.num.natAbs.size+q.den.size
def inputBits (A : Matrix (Fin k) (Fin k) ℚ) : ℕ := ∑ j, ∑ i, entryBits (A i j)

theorem denominator_pos (A : Matrix (Fin k) (Fin k) ℚ) : 0 < denominator A :=
  prod_pos (fun j _ => prod_pos (fun i _ => (A i j).den_pos))

theorem entry_eq (A : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    ((cleared A i j : ℤ) : ℚ)=A i j*column A j := by
  have col := Finset.mul_prod_erase univ (fun u => (A u j).den) (mem_univ i)
  have clear : A i j*(A i j).den=(A i j).num :=
    (eq_div_iff (by exact_mod_cast (A i j).den_ne_zero)).mp (Rat.num_div_den _).symm
  rw [show column A j=(A i j).den*(∏ u ∈ univ.erase i, (A u j).den) from col.symm]
  simp only [cleared,Matrix.of_apply,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,←mul_assoc,clear]

theorem permanent (A : Matrix (Fin k) (Fin k) ℚ) :
    ((cleared A).permanent : ℚ)=A.permanent*denominator A := by
  simp only [Matrix.permanent,denominator,Int.cast_sum,Int.cast_prod,entry_eq,Nat.cast_prod,
    prod_mul_distrib,sum_mul]

private theorem columnBound (A : Matrix (Fin k) (Fin k) ℚ) (j : Fin k) :
    column A j≤2^(∑ i, entryBits (A i j)) := by
  rw [←Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))

theorem denominator_bound (A : Matrix (Fin k) (Fin k) ℚ) : denominator A≤2^inputBits A := by
  unfold denominator inputBits
  rw [←Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod (fun j _ => columnBound A j)

theorem entry_bound (A : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    (cleared A i j).natAbs≤2^inputBits A := by
  let bits := fun u : Fin k => entryBits (A u j)
  have num : (A i j).num.natAbs ≤ 2^bits i :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have den (u : Fin k) : (A u j).den ≤ 2^bits u :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have rest := Finset.prod_le_prod (s:=univ.erase i) (fun u _ => den u)
  have colBits : ∑ u, bits u ≤ inputBits A := Finset.single_le_sum (f:=fun col => ∑ u, entryBits (A u col)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have mul := Nat.mul_le_mul num rest
  rw [Finset.prod_pow_eq_pow_sum,←pow_add,Finset.add_sum_erase _ _ (mem_univ i)] at mul
  exact (show (cleared A i j).natAbs≤2^(∑ u, bits u) by
    change ((A i j).num*((∏ u ∈ univ.erase i, (A u j).den : ℕ) : ℤ)).natAbs≤_
    rw [Int.natAbs_mul]
    exact mul).trans
    (Nat.pow_le_pow_right (by decide) colBits)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalBoardClearing
