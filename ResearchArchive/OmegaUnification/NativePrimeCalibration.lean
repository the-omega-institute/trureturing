import NativePrimeRadius
import NativePrimeDistinct
namespace NativePrimeCalibration
open NativePrimeRadius NativeWords NativeRatioReach Filter
noncomputable section

def fixed (n : ℕ) (E h r : ℝ) :=
  h ≠ 0 ∧ ∀ i ≥ n, ∃ y : ℝ, |y-squareError i^2| ≤ E ∧ y/h = r

theorem positive (n : ℕ) : 0 < peak n := by
  by_contra! b
  have z (i : ℕ) (hi : n ≤ i) : squareError i = 0 := by
    nlinarith [(below hi).trans b]
  have := NativePrimeDistinct.injective (n+1) (n+2) (by omega) (by omega)
    ((z _ (by omega)).trans (z _ (by omega)).symm)
  omega

theorem convertFixed (n : ℕ) (E h r : ℝ) (he : 0 ≤ E) (hh : h ≠ 0) :
    fixed n E h r ↔ common n E 0 (r*h) := by
  unfold common
  simp only [exactRange _ _ _ _ _ one_ne_zero he le_rfl zero_lt_one, zero_mul, add_zero]
  constructor
  · intro f i hi
    obtain ⟨y,a,b⟩ := f.2 i hi
    rwa [← (div_eq_iff hh).mp b]
  · exact fun a => ⟨hh,fun i hi => ⟨_,a i hi,mul_div_cancel_right₀ _ hh⟩⟩

theorem exactCost (n : ℕ) (E h r : ℝ) (he : 0 ≤ E) (hh : h ≠ 0) :
    fixed n E h r ↔ peak n/2 + |r*h-peak n/2| ≤ E := by
  rw [convertFixed n E h r he hh]
  constructor
  · intro a
    simpa [radius] using stability he le_rfl zero_lt_one a
  · intro a
    rw [endpoints n E 0 _ he le_rfl zero_lt_one,zero_mul,add_zero,abs_le]
    have b := abs_le.mp (show |r*h-peak n/2| ≤ E-peak n/2 by linarith)
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [peak_nn n]

theorem unique (n : ℕ) (h r : ℝ) (hh : h ≠ 0) :
    fixed n (peak n/2) h r ↔ r = (peak n/2)/h := by
  rw [exactCost n _ h r (by linarith [positive n]) hh,eq_div_iff hh]
  simp [sub_eq_zero]

theorem feasible (n : ℕ) (E h : ℝ) (he : 0 ≤ E) (hh : h ≠ 0) :
    (∃ r, fixed n E h r) ↔ peak n/2 ≤ E := by
  constructor
  · rintro ⟨r,a⟩
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((exactCost n E h r he hh).mp a)
  · intro a
    refine ⟨(peak n/2)/h, ?_⟩
    rwa [exactCost n E h _ he hh,div_mul_cancel₀ _ hh,sub_self,abs_zero,add_zero]

theorem separation (n : ℕ) (η : ℝ) (ht : 0 < η) (hu : η < 1) :
    common n (radius n η) η (peak n/2) ∧
    ∀ h r, ¬fixed n (radius n η) h r := by
  refine ⟨(critical n η _ ht.le hu).mpr rfl, ?_⟩
  intro h r a
  have p := positive n
  have he : 0 ≤ radius n η := mul_nonneg (sub_pos.mpr hu).le (by positivity)
  have b := (feasible n _ h he a.1).mp ⟨r,a⟩
  unfold radius at b
  nlinarith

theorem fixedRH (h : ℕ → ℝ) (hh : ∀ n, h n ≠ 0) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ r, fixed n ((C*windowRate n)^2) (h n) r) ↔
    RiemannHypothesis := by
  rw [← radiusRH 0 le_rfl zero_lt_one]
  simp only [feasible _ _ _ (sq_nonneg _) (hh _),radius,sub_zero,one_mul]

#print axioms exactCost
#print axioms unique
#print axioms separation
#print axioms fixedRH
end
end NativePrimeCalibration
