/- GID: D5/S3/Observer/Conditioning/OddSineClockDrift
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/OddSineClockDrift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first n odd sine moments identify n directed clock flows at pairwise distinct doubled-cosine nodes with nonzero fundamental sines. -/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace D5.S3.Observer.Conditioning.OddSineClockDrift

/-- Integer odd harmonic of an adjacent clock gap. -/
def harmonic (t : ℝ) (j : ℕ) : ℝ := Real.sin ((2*(j:ℝ)+1)*t)

/-- A sine readout at one odd harmonic, weighted by the directed cut fluxes. -/
def reading {n : ℕ} (angles drift : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i, drift i * harmonic (angles i) j

private theorem product (x y : ℝ) :
    2*Real.cos y*Real.sin x = Real.sin (x+y) + Real.sin (x-y) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

private theorem lower (t : ℝ) : 2*Real.cos (2*t)*harmonic t 0 = harmonic t 1-harmonic t 0 := by
  simp only [harmonic, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, one_mul]
  rw [product, show t-2*t = -t by ring, Real.sin_neg]
  congr 2
  ring

private theorem higher (t : ℝ) (j : ℕ) :
    2*Real.cos (2*t)*harmonic t (j+1) = harmonic t (j+2)+harmonic t j := by
  unfold harmonic
  rw [product]
  congr 2 <;> push_cast <;> ring

private theorem power_rows {n : ℕ} (a d : Fin n → ℝ)
    (h : ∀ j : Fin n, reading a d j = 0) (k j : ℕ) (hk : k+j<n) :
    ∑ i, d i*(2*Real.cos (2*a i))^k*harmonic (a i) j = 0 := by
  induction k generalizing j with
  | zero => simpa [reading] using h ⟨j, by omega⟩
  | succ k ih =>
    simp_rw [pow_succ]
    cases j with
    | zero =>
      have h₁ := ih 1 (by omega)
      have h₀ := ih 0 (by omega)
      calc
        _ = ∑ i, (d i*(2*Real.cos (2*a i))^k*harmonic (a i) 1-
              d i*(2*Real.cos (2*a i))^k*harmonic (a i) 0) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = (d i*(2*Real.cos (2*a i))^k)*(2*Real.cos (2*a i)*harmonic (a i) 0) := by ring
            _ = _ := by rw [lower]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, h₁, h₀, sub_zero]
    | succ m =>
      have h₂ := ih (m+2) (by omega)
      have h₀ := ih m (by omega)
      calc
        _ = ∑ i, (d i*(2*Real.cos (2*a i))^k*harmonic (a i) (m+2)+
              d i*(2*Real.cos (2*a i))^k*harmonic (a i) m) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = (d i*(2*Real.cos (2*a i))^k)*(2*Real.cos (2*a i)*harmonic (a i) (m+1)) := by ring
            _ = _ := by rw [higher]; ring
        _ = 0 := by rw [Finset.sum_add_distrib, h₂, h₀, add_zero]

/-- All measured odd sine coordinates of a joint angle and flux array. -/
def spectrum {n : ℕ} (point : (Fin n → ℝ) × (Fin n → ℝ)) : ℕ → ℝ := reading point.1 point.2

/-- Vanishing of the first n odd sine readings is equivalent to zero cut drift
on n gaps with distinct doubled cosines and nonzero fundamental sines. -/
theorem silent_iff_zero {n : ℕ} (point : (Fin n → ℝ) × (Fin n → ℝ))
    (distinct : Function.Injective (fun i => 2*Real.cos (2*point.1 i)))
    (visible : ∀ i, Real.sin (point.1 i) ≠ 0) :
    (∀ j : Fin n, spectrum point j = 0) ↔ point.2 = 0 := by
  constructor
  · intro h
    have powers : ∀ j : Fin n, ∑ i, (point.2 i*Real.sin (point.1 i)) *
        (2*Real.cos (2*point.1 i))^(j:ℕ) = 0 := by
      intro j
      have row := power_rows point.1 point.2 h j 0 (by simp)
      simp only [harmonic, Nat.cast_zero, mul_zero, zero_add, one_mul] at row
      simpa only [mul_right_comm (point.2 _)] using row
    have erased := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct powers
    funext i
    exact (mul_eq_zero.mp (congrFun erased i)).resolve_right (visible i)
  · intro hz j
    simp [spectrum, reading, hz]

end D5.S3.Observer.Conditioning.OddSineClockDrift
