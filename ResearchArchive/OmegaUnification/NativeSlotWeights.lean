import NativeSlotCosine
namespace NativeSlotWeights
open Real NativeSlotCosine NativeSlotSpectralOrbit
noncomputable section

def slope (k : ℤ) := -(ev (cos2 k) + 2*ev (cos2 (2*k)) +
  3*ev (cos2 (3*k)) + 4*ev (cos2 (4*k)) + 5*ev (cos2 (5*k)) +
  3*ev (cos2 (6*k)))

theorem oddSlope (k : ℤ) (hk : k ∈ [1,3,5,7,9,11]) : 1 ≤ slope k := by
  have t : √3 ≤ 7/4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h := Real.sqrt_nonneg 3
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [slope,ev,cos2] <;> linarith

def coeff (k : ℤ) := 2*log 2*ev (cos2 (2*k)) +
  3*log 3*ev (cos2 (3*k)) + 4*log 4*ev (cos2 (4*k)) +
  5*log 5*ev (cos2 (5*k)) + 3*log 6*ev (cos2 (6*k))

theorem gap (k : ℤ) (hk : k ∈ [2,4,8,10]) :
    log (3/2) ≤ coeff k - coeff 6 := by
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 3*2^30)
    (by norm_num : (3:ℝ)*2^30 ≤ 2*5^15)
  have b := Real.log_le_log (by norm_num : (0:ℝ) < 3*2^30)
    (by norm_num : (3:ℝ)*2^30 ≤ 2*(3^12*5^5))
  simp only [Real.log_mul (by positivity : (3:ℝ) ≠ 0) (by positivity : (2:ℝ)^30 ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (5:ℝ)^15 ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (3:ℝ)^12*5^5 ≠ 0),
    Real.log_mul (by positivity : (3:ℝ)^12 ≠ 0) (by positivity : (5:ℝ)^5 ≠ 0),
    Real.log_pow] at a b
  norm_num at a b
  have f : log 4 = 2*log 2 := by
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have s : log 6 = log 2 + log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> norm_num [coeff,ev,cos2,f,s] <;> linarith

open Filter

theorem floors (Z : ℝ) (hz : 0 < Z) (D L : ℕ → ℝ) (w : ℤ → ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n ∧ 0 < L n)
    (he : ∀ k ∈ ([2,4,8,10] : List ℤ), Tendsto (fun n => w k n / D n)
      atTop (nhds ((coeff k - coeff 6)/(48*Z))))
    (ho : ∀ k ∈ ([1,3,5,7,9,11] : List ℤ), Tendsto (fun n => w k n / (D n * L n))
      atTop (nhds (slope k/(48*Z)))) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ w k n) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*L n) ≤ w k n) := by
  have aux (k : ℤ) (x y : ℝ) (f : ℕ → ℝ) (hx : 0 < x) (h : x ≤ y)
      (hf : ∀ᶠ n in atTop, 0 < f n)
      (ht : Tendsto (fun n => w k n / f n) atTop (nhds (y/(48*Z)))) :
      ∀ᶠ n in atTop, x/(96*Z)*f n ≤ w k n := by
    have lt : x/(96*Z) < y/(48*Z) := by field_simp; linarith
    filter_upwards [hf, ht.eventually (lt_mem_nhds lt)] with n hn t
    exact (le_div_iff₀ hn).mp (le_of_lt t)
  apply Filter.Eventually.and
  · apply (Filter.eventually_all_finite (List.finite_toSet _)).mpr
    intro k hk
    exact aux k _ _ D (Real.log_pos (by norm_num)) (gap k hk)
      (hd.mono fun _ h => h.1) (he k hk)
  · apply (Filter.eventually_all_finite (List.finite_toSet _)).mpr
    intro k hk
    exact aux k _ _ (fun n => D n*L n) one_pos (oddSlope k hk)
      (hd.mono fun _ h => mul_pos h.1 h.2) (ho k hk)

#print axioms floors
#print axioms oddSlope
#print axioms gap
end
end NativeSlotWeights
