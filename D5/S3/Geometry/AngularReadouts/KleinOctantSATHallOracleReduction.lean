/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallOracleReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational permanent is an explicit affine combination of nonadaptive full Hall polynomial evaluations on doubled matrices. Only 2n times (n squared plus one) queries are used, and their inner interpolation weights are bounded integers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPaddedQueries
import D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleReduction
set_option autoImplicit false

open Finset Polynomial KleinOctantSATHallEdgeSieve KleinOctantSATHallSieveInterpolation
open KleinOctantSATHallPaddedQueries InterpolationBinaryWeights
variable {n : ℕ}

private noncomputable def binom (k : ℕ) : ℚ[X] := C ((k.factorial:ℚ)⁻¹)*descPochhammer ℚ k

private theorem at_nat (k d : ℕ) : (binom k).eval (d:ℚ)=d.choose k := by
  rw [binom,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,div_eq_inv_mul]

private theorem at_minus (k : ℕ) : (binom k).eval (-1)=(-1:ℚ)^k := by
  have h (j : ℕ) : (descPochhammer ℚ j).eval (-1)=(-1:ℚ)^j*(j.factorial:ℚ) := by
    induction j with
    | zero => simp
    | succ j ih => rw [descPochhammer_succ_eval,ih,pow_succ,Nat.factorial_succ]; push_cast; ring
  rw [binom,eval_mul,eval_C,h,mul_left_comm,inv_mul_cancel₀,mul_one]
  exact_mod_cast k.factorial_ne_zero

private noncomputable def curve (A : Board n) (z : ℚ) :=
  ∑ t ∈ range (2*n),C (slice A t z)*binom (t+1)

private theorem curve_bound (A : Board n) (z : ℚ) : (curve A z).natDegree≤2*n := by
  apply natDegree_sum_le_of_forall_le
  intro t ht
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_C_mul_le ..).trans
  rw [descPochhammer_natDegree]
  exact mem_range.mp ht

private theorem sample (A : Board n) (z : ℚ) (d : ℕ) (h : d≤2*n) :
    (curve A z).eval (d:ℚ)=answer A z (free n d) := by
  rw [triangular A z h,curve,eval_finsetSum]
  simp only [eval_mul,eval_C,at_nat]
  conv_lhs => arg 2; ext t; rw [mul_comm]
  symm
  apply sum_subset (range_mono h)
  intro t _ out
  simp only [mem_range] at out
  simp [Nat.choose_eq_zero_of_lt (show d<t+1 by omega)]

private theorem last_slice (A : Board n) (z : ℚ) : slice A (2*n) z=1 := by
  have sz : (univ : Finset (Vert n)).card=2*n := by simp [Vert,two_mul]
  unfold KleinOctantSATHallSieveInterpolation.slice
  rw [←sz,powersetCard_self]
  simp [maskProduct,survives]

theorem at_node (A : Board n) (z : ℚ) :
    (sieve A).eval z = 1-∑ d : Fin (2*n),(weight (Fin.succ d):ℚ)*answer A z (free n (d.val+1)) := by
  have atNeg := SignedPermanentInterpolation.at_neg_one (curve A z) (curve_bound A z)
  simp only [coefficient_eq,SignedPermanentInterpolation.node] at atNeg
  have readings (d : Fin (2*n+1)) : (curve A z).eval (d.val:ℚ)=answer A z (free n d.val) := sample A z d.val (by omega)
  simp_rw [readings] at atNeg
  rw [Fin.sum_univ_succ] at atNeg
  have zero := triangular A z (d:=0) (by omega)
  simp only [sum_range_zero] at zero
  simp only [Fin.val_zero,Fin.val_succ,zero,mul_zero,zero_add] at atNeg
  rw [←atNeg,curve,eval_finsetSum,by_size,sum_range_succ,last_slice]
  simp only [eval_mul,eval_C,at_minus,pow_succ,mul_neg,mul_one,sum_neg_distrib,sub_neg_eq_add]
  have even : (-1:ℚ)^(2*n)=1 := by rw [pow_mul]; norm_num
  rw [even,add_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  ring

theorem reduction (A : Board n) : A.permanent =
    ∑ j : Fin (n*n+1),multiplier j *
      (1-∑ d : Fin (2*n),(weight (Fin.succ d):ℚ)*
        answer A (SignedPermanentInterpolation.node j) (free n (d.val+1))) := by
  rw [read_layers]
  apply sum_congr rfl
  intro j _
  rw [←by_size,at_node]

theorem queries (n : ℕ) : Fintype.card (Fin (n*n+1) × Fin (2*n))=2*n*(n*n+1) := by
  simp [Nat.mul_comm]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallOracleReduction
