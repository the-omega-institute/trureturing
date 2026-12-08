/- GID: D5/S3/Geometry/AngularReadouts/RayWitnessDegree
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayWitnessDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over the rationals the counted sum of row degrees is exact for nonzero ray terms; it bounds the full finite sum, with equality in the absence of coefficient cancellation. -/
import D5.S3.Geometry.AngularReadouts.PackedSlotQueries
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace D5.S3.Geometry.AngularReadouts.RayWitnessDegree
open PackedSlotQueries IntervalSlotReader MvPolynomial
set_option autoImplicit false
noncomputable section

variable {σ ι : Type*}
abbrev Rows (σ : Type*) := List (WeightedRun (MvPolynomial σ ℚ))

def budget : Rows σ → ℕ
  | [] => 0
  | (f,g,n)::rs => n*(f (slot g)).totalDegree+budget rs

private theorem power_exact (p : MvPolynomial σ ℚ) (n : ℕ) (h : p^n≠0) :
    (p^n).totalDegree=n*p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h ⊢
    have both := mul_ne_zero_iff.mp h
    rw [totalDegree_mul_of_isDomain both.1 both.2,ih both.1,Nat.succ_mul]

theorem term_exact (rs : Rows σ) (h : runProduct rs≠0) :
    (runProduct rs).totalDegree=budget rs := by
  induction rs with
  | nil => simp [runProduct,budget]
  | cons r rs ih =>
    obtain ⟨f,g,n⟩ := r
    change (f (slot g))^n*runProduct rs≠0 at h
    obtain ⟨hf,hr⟩ := mul_ne_zero_iff.mp h
    exact (totalDegree_mul_of_isDomain hf hr).trans (by rw [power_exact _ _ hf,ih hr]; rfl)

def witnessSum (s : Finset ι) (rows : ι → Rows σ) : MvPolynomial σ ℚ :=
  ∑ i ∈ s, runProduct (rows i)

/-- Zero evaluations impose no budget, including when their formal rows have large degree. -/
theorem sum_le (s : Finset ι) (rows : ι → Rows σ) (D : ℕ)
    (bounds : ∀ i ∈ s, runProduct (rows i)≠0 → budget (rows i)≤D) :
    (witnessSum s rows).totalDegree≤D := by
  apply totalDegree_finsetSum_le
  intro i hi
  by_cases h : runProduct (rows i)=0
  · simp [h]
  · rw [term_exact _ h]
    exact bounds i hi h

/-- Nonnegative coefficients let each nonzero term retain its whole support in the sum. -/
theorem positive_iff (s : Finset ι) (rows : ι → Rows σ) (D : ℕ)
    (positive : ∀ i ∈ s, ∀ m, 0≤(runProduct (rows i)).coeff m) :
    (witnessSum s rows).totalDegree≤D ↔ ∀ i ∈ s, runProduct (rows i)≠0 → budget (rows i)≤D := by
  refine ⟨?_,sum_le s rows D⟩
  intro total i hi nonzero
  rw [← term_exact _ nonzero]
  apply le_trans (totalDegree_le_of_support_subset _) total
  intro m hm
  rw [mem_support_iff] at hm ⊢
  have pos := lt_of_le_of_ne (positive i hi m) (Ne.symm hm)
  have below := Finset.single_le_sum (f := fun j => (runProduct (rows j)).coeff m)
    (fun j hj => positive j hj m) hi
  unfold witnessSum
  rw [coeff_sum]
  exact (pos.trans_le below).ne'

end
end D5.S3.Geometry.AngularReadouts.RayWitnessDegree
