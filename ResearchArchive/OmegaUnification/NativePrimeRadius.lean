import NativePrimeClasses
namespace NativePrimeRadius
open NativeWords NativeGainRH NativeRatioReach NativePrimeClasses Filter
noncomputable section

def values (n : ℕ) := {x : ℝ | ∃ i ≥ n, x = squareError i ^ 2}
def peak (n : ℕ) := sSup (values n)
def radius (n : ℕ) (η : ℝ) := (1-η)*(peak n/2)
def common (n : ℕ) (E η r : ℝ) :=
  ∀ i ≥ n, possible (squareError i^2) 1 E η r

theorem below {n i : ℕ} (hi : n ≤ i) : squareError i^2 ≤ peak n := by
  apply le_csSup _ (show squareError i^2 ∈ values n from ⟨i,hi,rfl⟩)
  apply (vanishes.pow 2).bddAbove_range.mono
  rintro x ⟨j,_,rfl⟩
  exact ⟨j,rfl⟩

theorem peak_nn (n : ℕ) : 0 ≤ peak n :=
  (sq_nonneg _).trans (below (le_refl n))

theorem endpoints (n : ℕ) (E η r : ℝ) (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1) :
    common n E η r ↔ |r| ≤ E+η*|r| ∧ peak n-r ≤ E+η*|r| := by
  unfold common
  simp only [exactRange _ _ _ _ _ one_ne_zero he ht hu]
  constructor
  · intro h
    constructor
    · have a : |r-(0:ℝ)^2| ≤ E+η*|r| := by
        apply le_of_tendsto ((tendsto_const_nhds (x := r)).sub (vanishes.pow 2)).abs
        filter_upwards [eventually_ge_atTop n] with i hi using h i hi
      simpa using a
    · rw [sub_le_iff_le_add]
      apply csSup_le (show (values n).Nonempty from ⟨_,n,le_rfl,rfl⟩)
      rintro x ⟨i,hi,rfl⟩
      linarith [(abs_le.mp (h i hi)).1]
  · rintro ⟨a,b⟩ i hi
    rw [abs_le]
    constructor <;> linarith [below hi, sq_nonneg (squareError i), le_abs_self r]

theorem stability {n : ℕ} {E η r : ℝ} (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1)
    (h : common n E η r) :
    radius n η + (1-η)*|r-peak n/2| ≤ E := by
  obtain ⟨a,b⟩ := (endpoints n E η r he ht hu).mp h
  have p := sub_pos.mpr hu
  have d := mul_le_mul_of_nonneg_left (le_abs_self r) p.le
  have f := mul_le_mul_of_nonneg_left a ht
  have g := mul_le_mul_of_nonneg_left b p.le
  unfold radius
  rcases le_total (peak n/2) r with u|u
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr u)]
    linarith

theorem midpoint (n : ℕ) (E η : ℝ) (ht : 0 ≤ η) (hu : η < 1)
    (h : radius n η ≤ E) : common n E η (peak n/2) := by
  have a := peak_nn n
  unfold radius at h
  have he := (mul_nonneg (sub_pos.mpr hu).le (div_nonneg a (by norm_num : (0:ℝ) ≤ 2))).trans h
  rw [endpoints n E η _ he ht hu, abs_of_nonneg (by linarith : 0 ≤ peak n/2)]
  constructor <;> linarith

theorem critical (n : ℕ) (η r : ℝ) (ht : 0 ≤ η) (hu : η < 1) :
    common n (radius n η) η r ↔ r = peak n/2 := by
  constructor
  · intro h
    have he : 0 ≤ radius n η := mul_nonneg (sub_pos.mpr hu).le (div_nonneg (peak_nn n) (by norm_num))
    have b := stability he ht hu h
    by_contra ne
    linarith [mul_pos (sub_pos.mpr hu) (abs_pos.mpr (sub_ne_zero.mpr ne))]
  · rintro rfl
    exact midpoint n _ η ht hu le_rfl

theorem sharp (n : ℕ) (E η : ℝ) (he : 0 ≤ E) (ht : 0 ≤ η) (hu : η < 1) :
    (∀ i ≥ n, ∀ j ≥ n, link E η i j) ↔ radius n η ≤ E := by
  constructor
  · intro h
    have a := stability (n := n) (r := E/(1-η)) he ht hu ((shared n E η he ht hu).mp h)
    exact (le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hu).le (abs_nonneg _))).trans a
  · intro h i hi j hj
    have b := midpoint n E η ht hu h
    exact ⟨_,b i hi,b j hj⟩

theorem radiusRH (η : ℝ) (ht : 0 ≤ η) (hu : η < 1) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, radius n η ≤ (C*windowRate n)^2) ↔
    RiemannHypothesis := by
  rw [← tailRH η ht hu]
  simp only [sharp _ _ _ (sq_nonneg _) ht hu]

#print axioms endpoints
#print axioms stability
#print axioms critical
#print axioms sharp
#print axioms radiusRH
end
end NativePrimeRadius
