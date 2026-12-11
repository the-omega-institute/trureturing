/- GID: D5/S3/Quantum/Analysis/NullConeGravity/FiniteProductSampling
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/FiniteProductSampling
   mirror-E: none(waiver:finite-real-inequality)
   anchors: []
   utility: none
   digest: Product samples and positive rectangle increments bound an additive difference. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Omega original.

A three-by-three grid bounds an additive difference from product observations
when each wide rectangle has a positive increment. One extra row and column
supply the two families of thin increments from the center, indexed by one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling

/-- Absolute product of the sum and difference samples at one point. -/
def productMagnitude (sample : ℝ × ℝ) : ℝ := |sample.1 * sample.2|

private theorem two_large_increments (f : Fin 3 → ℝ) {gap : ℝ} (hgap : 0 < gap)
    (h01 : gap ≤ f 1 - f 0) (h12 : gap ≤ f 2 - f 1) :
    ∃ i j : Fin 3, i < j ∧ gap / 2 ≤ |f i| ∧ gap / 2 ≤ |f j| := by
  by_cases h0 : gap / 2 ≤ |f 0|
  · by_cases h1 : gap / 2 ≤ |f 1|
    · exact ⟨0, 1, by decide, h0, h1⟩
    · have h1' := abs_lt.mp (lt_of_not_ge h1)
      refine ⟨0, 2, by decide, h0, ?_⟩
      exact (show gap / 2 ≤ f 2 by linarith).trans (le_abs_self _)
  · have h0' := abs_lt.mp (lt_of_not_ge h0)
    refine ⟨1, 2, by decide, ?_, ?_⟩
    · exact (show gap / 2 ≤ f 1 by linarith).trans (le_abs_self _)
    · exact (show gap / 2 ≤ f 2 by linarith).trans (le_abs_self _)

private theorem anchor_bound {p₀ p₁ n₀ n₁ gap θ ε : ℝ} (hgap : 0 < gap)
    (hinc : gap / 2 ≤ |p₁ - p₀|) (hthin : |n₁ - n₀| ≤ θ)
    (h₀ : |p₀ * n₀| ≤ ε) (h₁ : |p₁ * n₁| ≤ ε) :
    |n₀| ≤ θ + 4 * ε / gap := by
  have hθ : 0 ≤ θ := (abs_nonneg _).trans hthin
  have hsum : gap / 2 ≤ |p₀| + |p₁| := by
    linarith only [hinc.trans (abs_sub _ _)]
  have hdivide {p n : ℝ} (hp : gap / 4 ≤ |p|) (hn : |p * n| ≤ ε) :
      |n| ≤ 4 * ε / gap := by
    rw [abs_mul] at hn
    have hmul := (mul_le_mul_of_nonneg_right hp (abs_nonneg n)).trans hn
    exact (le_div_iff₀ hgap).2 (by linarith only [hmul])
  by_cases hp₀ : gap / 4 ≤ |p₀|
  · linarith only [hdivide hp₀ h₀, hθ]
  · have hp₁ : gap / 4 ≤ |p₁| := by linarith only [hsum, lt_of_not_ge hp₀]
    have hn : |n₀| ≤ |n₁| + |n₁ - n₀| := by
      calc
        |n₀| = |n₁ - (n₁ - n₀)| := by rw [sub_sub_cancel]
        _ ≤ _ := abs_sub _ _
    linarith only [hdivide hp₁ h₁, hthin, hn]

/-- The center difference is controlled by the product noise and three positive increment bounds.

The wide grid has coordinates zero, one and two. The thin samples use coordinate three.
The product hypothesis uses nine wide samples and six thin samples. -/
theorem finite_product_noise_lower_bound :
    let observe := productMagnitude
    ∀ (P N : ℕ → ℕ → ℝ) (Lx Ly B θx θy ε : ℝ),
      0 < Lx → 0 < Ly → 0 < B →
      (∀ i j : Fin 3, N i j = N i 1 + N 1 j - N 1 1) →
      (∀ j : Fin 3, |N 3 j - N 1 j| ≤ θx) →
      (∀ i : Fin 3, |N i 3 - N i 1| ≤ θy) →
      (∀ j : Fin 2, Lx ≤
        (P 3 (j.val + 1) - P 1 (j.val + 1)) - (P 3 j - P 1 j)) →
      (∀ i : Fin 2, Ly ≤
        (P (i.val + 1) 3 - P (i.val + 1) 1) - (P i 3 - P i 1)) →
      (∀ i i' j j' : Fin 3, i < i' → j < j' →
        B ≤ P i' j' - P i' j - P i j' + P i j) →
      (∀ i j : ℕ, i < 4 → j < 4 → (i < 3 ∨ j < 3) →
        observe (P i j, N i j) ≤ ε) →
      max 0 (|N 1 1| - θx - θy) / (4 / B + 4 / Lx + 4 / Ly) ≤ ε := by
  intro observe P N Lx Ly B θx θy ε hLx hLy hB hadd hthinX hthinY hgapX hgapY hwide hmeasure
  have hdata (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i < 3 ∨ j < 3) :
      |P i j * N i j| ≤ ε := hmeasure i j hi hj hij
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hdata 1 1 (by decide) (by decide) (.inl (by decide)))
  let incX (j : Fin 3) := P 3 j - P 1 j
  let incY (i : Fin 3) := P i 3 - P i 1
  obtain ⟨j₀, j₁, hj, hj₀, hj₁⟩ := two_large_increments incX hLx (hgapX 0) (hgapX 1)
  obtain ⟨i₀, i₁, hi, hi₀, hi₁⟩ := two_large_increments incY hLy (hgapY 0) (hgapY 1)
  have row (j : Fin 3) (h : Lx / 2 ≤ |incX j|) : |N 1 j| ≤ θx + 4 * ε / Lx :=
    anchor_bound hLx h (hthinX j)
      (hdata 1 j (by decide) (by omega) (.inl (by decide)))
      (hdata 3 j (by decide) (by omega) (.inr j.isLt))
  have col (i : Fin 3) (h : Ly / 2 ≤ |incY i|) : |N i 1| ≤ θy + 4 * ε / Ly :=
    anchor_bound hLy h (hthinY i)
      (hdata i 1 (by omega) (by decide) (.inr (by decide)))
      (hdata i 3 (by omega) (by decide) (.inl i.isLt))
  let bottom := |N 1 1| - θx - θy - 4 * ε / Lx - 4 * ε / Ly
  have corner (i j : Fin 3) (hiy : Ly / 2 ≤ |incY i|) (hjx : Lx / 2 ≤ |incX j|) :
      bottom ≤ |N i j| := by
    have hcenter : |N 1 1| ≤ |N i 1| + |N 1 j| + |N i j| := by
      calc
        |N 1 1| = |(N i 1 + N 1 j) - N i j| := by rw [hadd i j, sub_sub_cancel]
        _ ≤ |N i 1 + N 1 j| + |N i j| := abs_sub _ _
        _ ≤ _ := add_le_add_left (abs_add_le _ _) _
    linarith only [hcenter, row j hjx, col i hiy]
  have hbottom : bottom ≤ 4 * ε / B := by
    by_cases hpos : 0 < bottom
    · have corner_mul (i j : Fin 3) (hiy : Ly / 2 ≤ |incY i|) (hjx : Lx / 2 ≤ |incX j|) :
          |P i j| * bottom ≤ ε := by
        have h := hdata i j (by omega) (by omega) (.inl i.isLt)
        rw [abs_mul] at h
        exact (mul_le_mul_of_nonneg_left (corner i j hiy hjx) (abs_nonneg _)).trans h
      have hs : B ≤ |P i₁ j₁| + |P i₁ j₀| + |P i₀ j₁| + |P i₀ j₀| := by
        have h := hwide i₀ i₁ j₀ j₁ hi hj
        linarith only [h, le_abs_self (P i₁ j₁), neg_le_abs (P i₁ j₀),
          neg_le_abs (P i₀ j₁), le_abs_self (P i₀ j₀)]
      have hm := mul_le_mul_of_nonneg_right hs hpos.le
      have hb : bottom * B ≤ 4 * ε := by
        linarith only [hm, corner_mul i₀ j₀ hi₀ hj₀, corner_mul i₀ j₁ hi₀ hj₁,
          corner_mul i₁ j₀ hi₁ hj₀, corner_mul i₁ j₁ hi₁ hj₁]
      exact (le_div_iff₀ hB).2 hb
    · exact (le_of_not_gt hpos).trans (by positivity)
  refine (div_le_iff₀ (by positivity)).2 (max_le ?_ ?_)
  · positivity
  · dsimp [bottom] at hbottom
    calc
      _ ≤ 4 * ε / B + 4 * ε / Lx + 4 * ε / Ly := by linarith only [hbottom]
      _ = _ := by ring

end D5.S3.Quantum.Analysis.NullConeGravity.FiniteProductSampling
