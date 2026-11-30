/- GID: D5/S3/Topology/Measures/AdjacentGridReadout
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjacentGridReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact local criterion for finite mean-matched grid readout error. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace D5.S3.Topology.Measures.AdjacentGridReadout

noncomputable section

private theorem forward (f : ℕ → ℂ) (C : ℝ)
    (h : ∀ j, ‖(f (j+2) - f (j+1)) - (f (j+1) - f j)‖ ≤ 2*C) (n : ℕ) :
    ‖f n - (f 0 + (n : ℂ)*(f 1-f 0))‖ ≤ (n : ℝ)*(n-1)*C ∧
    ‖(f (n+1)-f n) - (f 1-f 0)‖ ≤ 2*n*C := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    constructor
    · calc
        _ = ‖(f n-(f 0+(n:ℂ)*(f 1-f 0))) + ((f (n+1)-f n)-(f 1-f 0))‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := (add_le_add ih.1 ih.2).trans (by ring_nf; rfl)
    · calc
        _ = ‖((f (n+2)-f (n+1))-(f (n+1)-f n)) + ((f (n+1)-f n)-(f 1-f 0))‖ := by
          congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := (add_le_add (h n) ih.2).trans (by ring_nf; rfl)

private theorem pointwise (f : ℤ → ℂ) (C : ℝ)
    (h : ∀ j, ‖(f (j+1)-f j)-(f j-f (j-1))‖ ≤ 2*C) (k i : ℤ) :
    ‖f i - (f k + ((i-k : ℤ) : ℂ)*(f (k+1)-f k))‖ ≤
      ((i-k : ℤ) : ℝ)*(((i-k : ℤ) : ℝ)-1)*C := by
  by_cases hi : k ≤ i
  · obtain ⟨n, hn⟩ := Int.le.dest hi
    have step (j : ℕ) := h (k + j + 1)
    have hf := forward (fun j : ℕ => f (k+j)) C (by
      intro j
      have hh := step j
      rw [add_sub_cancel_right] at hh
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
        show (1:ℤ)+1=2 by decide] using hh) n
    have hki : i-k = (n : ℤ) := by omega
    rw [hki]
    convert hf.1 using 1; push_cast; simp_all
  · obtain ⟨n, hn⟩ := Int.le.dest (show i ≤ k+1 by omega)
    have step (j : ℕ) := h (k - j)
    have hf := forward (fun j : ℕ => f (k+1-j)) C (by
      intro j
      have h₂ : k+1-((j+2 : ℕ) : ℤ) = k-j-1 := by push_cast; omega
      have h₁ : k+1-((j+1 : ℕ) : ℤ) = k-j := by push_cast; omega
      have h₀ : k+1-(j : ℤ) = k-j+1 := by omega
      rw [h₂, h₁, h₀]
      convert step j using 1
      congr 1
      abel) n
    have hki : i-k = 1-(n : ℤ) := by omega
    rw [hki]
    have hind : k+1-(n : ℤ) = i := by omega
    have hv := hf.1
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero, add_sub_cancel_right, hind] at hv
    convert hv using 1 <;> push_cast
    · congr 1; ring
    · ring

/-- The finite mean-matched replacement bound for an integer-grid readout.
The law has sites relative to the lower comparison site. Its mean is in the unit interval. -/
def AdjacentBound (f : ℤ → ℂ) (C : ℝ) : Prop :=
  ∀ (k : ℤ) (N : ℕ) (site : Fin N → ℤ) (p : Fin N → ℝ) (t : ℝ),
    (∀ j, 0 ≤ p j) → ∑ j, p j = 1 → (∑ j, p j * (site j : ℝ)) = t →
    0 ≤ t → t ≤ 1 →
    ‖(∑ j, (p j : ℂ)*f (k+site j)) -
      ((1-(t:ℂ))*f k + (t:ℂ)*f (k+1))‖ ≤
      (∑ j, p j * (site j : ℝ)*((site j : ℝ)-1))*C

/-- All finite mean-matched replacement errors are controlled exactly by the
centered second differences. The two neighboring half masses test sharpness. -/
theorem adjacentBound_iff_second_difference (f : ℤ → ℂ) (C : ℝ) :
    AdjacentBound f C ↔ ∀ j, ‖(f (j+1)-f j)-(f j-f (j-1))‖ ≤ 2*C := by
  constructor
  · intro bound j
    have test := bound j 2 ![-1,1] (fun _ => 1/2) 0
      (by intro l; norm_num) (by norm_num [Fin.sum_univ_two])
      (by norm_num [Fin.sum_univ_two]) (by norm_num) (by norm_num)
    norm_num [Fin.sum_univ_two] at test
    calc
      _ = ‖(2:ℂ)*((2:ℂ)⁻¹*f (j+(-1))+(2:ℂ)⁻¹*f (j+1)-f j)‖ := by
        rw [← sub_eq_add_neg]; congr 1; ring
      _ ≤ _ := by rw [norm_mul]; norm_num; linarith
  · intro localBound k n site p t hp hmass hmean _ _
    have massC : (∑ j, (p j : ℂ)) = 1 := by exact_mod_cast hmass
    have meanC : (∑ j, (p j : ℂ)*(site j : ℂ)) = (t : ℂ) := by exact_mod_cast hmean
    have affine :
        (∑ j, (p j : ℂ)*(f k+(site j : ℂ)*(f (k+1)-f k))) =
        (1-(t:ℂ))*f k+(t:ℂ)*f (k+1) := by
      simp_rw [mul_add, ← mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, massC, meanC]
      ring
    rw [← affine, ← Finset.sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ j, p j * ((site j : ℝ)*((site j : ℝ)-1)*C) := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp j)]
        apply mul_le_mul_of_nonneg_left _ (hp j)
        simpa using pointwise f C localBound k (k+site j)
      _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring

end
end D5.S3.Topology.Measures.AdjacentGridReadout
