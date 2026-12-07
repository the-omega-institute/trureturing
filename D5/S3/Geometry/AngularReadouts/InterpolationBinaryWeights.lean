/- GID: D5/S3/Geometry/AngularReadouts/InterpolationBinaryWeights
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/InterpolationBinaryWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Interpolation at minus one on consecutive natural nodes has integral signed binomial coefficients of at most n+1 magnitude bits. -/
import D5.S3.Geometry.AngularReadouts.SignedPermanentInterpolation
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Bounds

namespace D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights
open Finset Polynomial SignedPermanentInterpolation
set_option autoImplicit false
variable {n : ℕ}

/-- The exact integer transmitted at a root edge before multiplication by its source weight. -/
def weight (j : Fin (n+1)) : ℤ := (-1)^j.val * ((n+1).choose (j.val+1) : ℕ)

theorem coefficient_eq (j : Fin (n+1)) : coefficient j = (weight j : ℚ) := by
  let P := Lagrange.basis univ node j
  have inj : Function.Injective (@node n) := fun a b h => Fin.ext (Nat.cast_injective h)
  have deg : P.natDegree < n+1 := by simp [P,Lagrange.natDegree_basis inj.injOn]
  have zero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg) (-1 : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at zero
  let term (k : ℕ) : ℚ := (-1 : ℚ)^(n+1-k) * ((n+1).choose k : ℚ) * P.eval ((-1 : ℚ) + (k : ℚ))
  have van : (∑ k ∈ range (n+2), term k) = 0 := by
    simpa [term,zsmul_eq_mul,nsmul_eq_mul] using zero
  have tail (k : ℕ) (hk : k < n+1) : term (k+1) =
      if k = j.val then (-1 : ℚ)^(n-j.val) * ((n+1).choose (j.val+1) : ℚ) else 0 := by
    have arg : (-1 : ℚ) + ((k+1 : ℕ) : ℚ) = node (⟨k,hk⟩ : Fin (n+1)) := by simp [node]
    by_cases e : k = j.val
    · subst k
      simp only [term,arg]
      simp [P,Lagrange.eval_basis_self inj.injOn]
    · have ne : j ≠ (⟨k,hk⟩ : Fin (n+1)) := fun hh => e (congrArg Fin.val hh).symm
      simp only [term,arg]
      simp [P,Lagrange.eval_basis_of_ne ne,e]
  rw [sum_range_succ'] at van
  have rest := sum_congr (s₁ := range (n+1)) rfl (fun k hk => tail k (mem_range.mp hk))
  rw [rest] at van
  simp only [sum_ite_eq',mem_range,j.isLt,ite_true] at van
  have atZero : term 0 = (-1 : ℚ)^(n+1) * coefficient j := by simp [term,P,coefficient]
  rw [atZero] at van
  have split : n+1 = (n-j.val) + (j.val+1) := by omega
  rw [show (-1 : ℚ)^(n+1) = (-1 : ℚ)^(n-j.val) * ((-1 : ℚ)^j.val * (-1)) by
    conv_lhs => rw [split,pow_add,pow_succ]] at van
  have nz : (-1 : ℚ)^(n-j.val) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h : ((n+1).choose (j.val+1) : ℚ) - (-1 : ℚ)^j.val * coefficient j = 0 := by
    apply (mul_eq_zero.mp _).resolve_left nz
    linear_combination van
  have sq : (-1 : ℚ)^j.val * (-1 : ℚ)^j.val = 1 := by rw [← mul_pow]; norm_num
  simp only [weight,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  linear_combination -(-1 : ℚ)^j.val * h - coefficient j * sq

theorem weight_bits (j : Fin (n+1)) : (weight j).natAbs.size ≤ n+1 := by
  rw [Nat.size_le]
  simpa [weight,Int.natAbs_mul,Int.natAbs_pow] using Nat.choose_lt_two_pow (n+1) (j.val+1) (by omega)

end D5.S3.Geometry.AngularReadouts.InterpolationBinaryWeights
