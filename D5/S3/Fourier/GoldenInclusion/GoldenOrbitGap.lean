/- GID: D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap
   generality: G
   mirror-B: D5/B/S3/Fourier/GoldenInclusion/GoldenOrbitGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Consecutive Fibonacci steps give the sharp gap for a closed golden rotation window. -/

import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Golden rotation returns

The closed window is the image of `[a, a + w]` in the circle of circumference one.
The signed displacements at two consecutive Fibonacci times have opposite signs.
Their integer coordinates form a basis by Cassini's identity, so this also
controls every potential earlier return.
-/

namespace D5.S3.Fourier.GoldenInclusion

open Set
open scoped goldenRatio

private def windowReturns (α a w : ℝ) : Set ℤ :=
  {n | ∃ m : ℤ, (n : ℝ) * α - (m : ℝ) - a ∈ Icc 0 w}

/-- The integer times for the rotation by `φ` that visit the closed circular window
given by the image of `[a, a + w]` modulo one. -/
def goldenReturns (a w : ℝ) : Set ℤ := windowReturns φ a w

private theorem windowReturns_neg (α a w : ℝ) :
    windowReturns (-α) (-a - w) w = windowReturns α a w := by
  ext n
  change (∃ m : ℤ, (n : ℝ) * (-α) - (m : ℝ) - (-a - w) ∈ Icc 0 w) ↔
    (∃ m : ℤ, (n : ℝ) * α - (m : ℝ) - a ∈ Icc 0 w)
  constructor <;> rintro ⟨m, hm⟩ <;> refine ⟨-m, ?_⟩ <;>
    simp only [Int.cast_neg, mem_Icc] at * <;>
    constructor <;> linarith [hm.1, hm.2]

private theorem exists_phase {α l u : ℝ} (hα : Irrational α) (hlu : l < u) :
    ∃ n m : ℤ, (n : ℝ) * α - (m : ℝ) ∈ Ioo l u := by
  have hd : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  obtain ⟨x, hx, hspan⟩ :=
    hd.inter_open_nonempty (Ioo l u) isOpen_Ioo (nonempty_Ioo.mpr hlu)
  obtain ⟨n, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp hspan
  refine ⟨n, -m, ?_⟩
  simpa [zsmul_eq_mul, sub_neg_eq_add] using hx

/-- A two-column integral matrix of determinant `±1` supplies integral coordinates. -/
private theorem integer_coordinates {p q b c : ℤ}
    (hdet : p * c - q * b = 1 ∨ p * c - q * b = -1) (k m : ℤ) :
    ∃ r s : ℤ, k = r * p + s * q ∧ m = r * b + s * c := by
  let d := p * c - q * b
  have hd : d * d = 1 := by
    rcases hdet with h | h <;> change (p * c - q * b) * (p * c - q * b) = 1 <;>
      rw [h] <;> norm_num
  refine ⟨d * (c * k - q * m), d * (p * m - b * k), ?_, ?_⟩
  · calc
      k = (d * d) * k := by rw [hd, one_mul]
      _ = _ := by dsimp [d]; ring
  · calc
      m = (d * d) * m := by rw [hd, one_mul]
      _ = _ := by dsimp [d]; ring

/-- Every phase in the window can take one of the two steps or their sum. -/
private theorem step_in_window {α w A B : ℝ} {p q b c : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A)
    (hAw : A < w) (hpos : (p : ℝ) * α - b = A) (hneg : (q : ℝ) * α - c = -B)
    {x : ℝ} (hx : x ∈ Icc 0 w) :
    ∃ k m : ℤ, 0 < k ∧ k ≤ p + q ∧
      x + ((k : ℝ) * α - (m : ℝ)) ∈ Icc 0 w := by
  rcases hx with ⟨hx₀, hxw⟩
  by_cases hleft : x ≤ w - A
  · exact ⟨p, b, hp, by omega, by rw [hpos]; exact ⟨by linarith, by linarith⟩⟩
  by_cases hright : B ≤ x
  · exact ⟨q, c, hq, by omega, by rw [hneg]; exact ⟨by linarith, by linarith⟩⟩
  refine ⟨p + q, b + c, by omega, le_rfl, ?_⟩
  have hsum : ((p + q : ℤ) : ℝ) * α - ((b + c : ℤ) : ℝ) = A - B := by
    push_cast
    linarith
  rw [hsum]
  exact ⟨by linarith, by linarith⟩

/-- A phase between the two single-step regions cannot return before the sum of the steps. -/
private theorem no_early_step {α w A B x : ℝ} {p q b c k m : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (hx₁ : w - A < x) (hx₂ : x < B)
    (hpos : (p : ℝ) * α - b = A) (hneg : (q : ℝ) * α - c = -B)
    (hdet : p * c - q * b = 1 ∨ p * c - q * b = -1)
    (hk : 0 < k) (hks : k < p + q) :
    x + ((k : ℝ) * α - (m : ℝ)) ∉ Icc 0 w := by
  rintro ⟨h₀, h₁⟩
  obtain ⟨r, s, hr, hs⟩ := integer_coordinates hdet k m
  have hdisp : (k : ℝ) * α - (m : ℝ) = (r : ℝ) * A - (s : ℝ) * B := by
    rw [hr, hs]
    push_cast
    linear_combination (r : ℝ) * hpos + (s : ℝ) * hneg
  rw [hdisp] at h₀ h₁
  have hcases : (0 < r ∧ s ≤ 0) ∨ (r ≤ 0 ∧ 0 < s) := by
    by_cases hr₀ : 0 < r
    · refine Or.inl ⟨hr₀, ?_⟩
      by_contra! hs₀
      nlinarith only [hr, hks, mul_nonneg (show 0 ≤ r - 1 by omega) hp.le,
        mul_nonneg (show 0 ≤ s - 1 by omega) hq.le]
    · have hr₁ := le_of_not_gt hr₀
      refine Or.inr ⟨hr₁, ?_⟩
      by_contra! hs₀
      nlinarith only [hr, hk, mul_nonpos_of_nonpos_of_nonneg hr₁ hp.le,
        mul_nonpos_of_nonpos_of_nonneg hs₀ hq.le]
  rcases hcases with ⟨hr₀, hs₀⟩ | ⟨hr₀, hs₀⟩
  · have hr₁ : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hs₁ : (s : ℝ) ≤ 0 := by exact_mod_cast hs₀
    nlinarith [mul_nonneg (sub_nonneg.mpr hr₁) hA.le, mul_nonpos_of_nonpos_of_nonneg hs₁ hB.le]
  · have hr₁ : (r : ℝ) ≤ 0 := by exact_mod_cast hr₀
    have hs₁ : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hr₁ hA.le, mul_nonneg (sub_nonneg.mpr hs₁) hB.le]

/-- Turn a forward bound, a backward step, and one return into a bound in every block. -/
private theorem block_of_steps {R : Set ℤ} {D : ℤ}
    (hf : ∀ n ∈ R, ∃ k ∈ R, n < k ∧ k ≤ n + D)
    (hb : ∀ n ∈ R, ∃ k ∈ R, k < n) (hR : R.Nonempty) (n : ℤ) :
    ∃ k ∈ R, n ≤ k ∧ k < n + D := by
  obtain ⟨seed, hseed⟩ := hR
  have hleft (t : ℕ) : ∃ k ∈ R, k ≤ seed - (t : ℤ) := by
    induction t with
    | zero => exact ⟨seed, hseed, by omega⟩
    | succ t ih =>
      obtain ⟨k, hk, hkt⟩ := ih
      obtain ⟨m, hm, hmk⟩ := hb k hk
      exact ⟨m, hm, by omega⟩
  obtain ⟨k, hk, hkn⟩ := hleft ((seed - n + 1).toNat)
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => z ∈ R ∧ z < n)
    ⟨n, fun _ hz => hz.2.le⟩ ⟨k, hk, by omega⟩
  obtain ⟨r, hr, hmr, hrD⟩ := hf m hm.1
  exact ⟨r, hr, by
    by_contra! h
    exact (not_le_of_gt hmr) (hmax r ⟨hr, h⟩), by omega⟩

private theorem window_blocks {α a w A B : ℝ} {p q b c : ℤ}
    (hα : Irrational α) (hp : 0 < p) (hq : 0 < q)
    (hA : 0 < A) (hB : 0 < B) (hBA : B ≤ A) (hAw : A < w) (hw : w < A + B)
    (hpos : (p : ℝ) * α - b = A) (hneg : (q : ℝ) * α - c = -B)
    (hdet : p * c - q * b = 1 ∨ p * c - q * b = -1) :
    (∀ n : ℤ, ∃ k ∈ windowReturns α a w, n ≤ k ∧ k < n + (p + q)) ∧
      ∃ n ∈ windowReturns α a w, n + (p + q) ∈ windowReturns α a w ∧
        ∀ k : ℤ, n < k → k < n + (p + q) → k ∉ windowReturns α a w := by
  have step {x : ℝ} := step_in_window hp hq hA hB hBA hAw hpos hneg (x := x)
  have hf : ∀ n ∈ windowReturns α a w,
      ∃ k ∈ windowReturns α a w, n < k ∧ k ≤ n + (p + q) := by
    rintro n ⟨m, hm⟩
    obtain ⟨k, l, hk, hkD, hkl⟩ := step hm
    refine ⟨n + k, ⟨m + l, ?_⟩, by omega, by omega⟩
    convert hkl using 1
    push_cast
    ring
  have hb : ∀ n ∈ windowReturns α a w, ∃ k ∈ windowReturns α a w, k < n := by
    rintro n ⟨m, hm⟩
    let x := (n : ℝ) * α - (m : ℝ) - a
    have hx : w - x ∈ Icc 0 w := ⟨sub_nonneg.mpr hm.2, sub_le_self _ hm.1⟩
    obtain ⟨k, l, hk, _, hkl⟩ := step hx
    have hret : w - (w - x + ((k : ℝ) * α - (l : ℝ))) ∈ Icc 0 w :=
      ⟨sub_nonneg.mpr hkl.2, sub_le_self _ hkl.1⟩
    refine ⟨n - k, ⟨m - l, ?_⟩, by omega⟩
    convert hret using 1
    dsimp [x]
    push_cast
    ring
  obtain ⟨n, m, hn⟩ := exists_phase hα (show a + (w - A) < a + B by linarith)
  let x := (n : ℝ) * α - (m : ℝ) - a
  have hx₁ : w - A < x := by dsimp [x]; linarith [hn.1]
  have hx₂ : x < B := by dsimp [x]; linarith [hn.2]
  have hnR : n ∈ windowReturns α a w := ⟨m, by
    change x ∈ Icc 0 w
    exact ⟨by linarith, by linarith⟩⟩
  have hgap (k : ℤ) (hk : n < k) (hkD : k < n + (p + q)) :
      k ∉ windowReturns α a w := by
    rintro ⟨l, hl⟩
    apply no_early_step hp hq hA hB hx₁ hx₂ hpos hneg hdet
      (k := k - n) (m := l - m) (by omega) (by omega)
    convert hl using 1
    dsimp [x]
    push_cast
    ring
  obtain ⟨k, hk, hnk, hkD⟩ := hf n hnR
  have heq : k = n + (p + q) := by
    by_contra h
    exact hgap k hnk (by omega) hk
  exact ⟨block_of_steps hf hb ⟨n, hnR⟩, n, hnR, heq ▸ hk, hgap⟩

private theorem fib_determinant (j : ℕ) :
    (Nat.fib j : ℤ) * (Nat.fib (j + 2) : ℤ) - (Nat.fib (j + 1) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (j + 1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((j + 1 : ℕ) : ℤ)
  rw [show ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) by omega,
    show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega] at h
  simpa only [Int.fib_natCast, Int.natAbs_natCast, mul_comm] using h

private theorem golden_step (j : ℕ) :
    (Nat.fib j : ℝ) * φ - (Nat.fib (j + 1) : ℝ) =
      -((-1 : ℝ) ^ j * (φ⁻¹) ^ j) := by
  rw [← mul_pow, ← neg_eq_neg_one_mul, Real.inv_goldenRatio, neg_neg]
  linarith [Real.fib_succ_sub_goldenRatio_mul_fib j]

/-- Every block of `F_(j+2)` consecutive integers hits the closed golden window,
and a pair of successive returns at distance `F_(j+2)` attains the bound.
The parameter `w` is the full width of the window. -/
theorem golden_window_gap (j : ℕ) (a w : ℝ)
    (hlo : φ ^ (-(j : ℤ)) < w) (hhi : w < φ ^ (1 - (j : ℤ))) :
    (∀ n : ℤ, ∃ k ∈ goldenReturns a w, n ≤ k ∧ k < n + (Nat.fib (j + 2) : ℤ)) ∧
      ∃ n ∈ goldenReturns a w, n + (Nat.fib (j + 2) : ℤ) ∈ goldenReturns a w ∧
        ∀ k : ℤ, n < k → k < n + (Nat.fib (j + 2) : ℤ) → k ∉ goldenReturns a w := by
  cases j with
  | zero =>
    norm_num at hlo ⊢
    have hall (n : ℤ) : n ∈ goldenReturns a w := by
      refine ⟨⌊(n : ℝ) * φ - a⌋, ?_⟩
      have h₀ := Int.floor_le ((n : ℝ) * φ - a)
      have h₁ := Int.lt_floor_add_one ((n : ℝ) * φ - a)
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun n => ⟨n, hall n, by omega, by omega⟩,
      0, hall 0, hall _, fun k hk hk' => by omega⟩
  | succ j =>
    let β := φ⁻¹
    have hβ₀ : 0 < β := inv_pos.mpr Real.goldenRatio_pos
    have hβ₁ : β < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    have hβ : β + 1 = φ := by
      change φ⁻¹ + 1 = φ
      rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
      ring
    have hlow : β ^ (j + 1) < w := by
      rw [zpow_neg, zpow_natCast, ← inv_pow] at hlo
      exact hlo
    have hhigh : w < β ^ (j + 1) + β ^ (j + 2) := by
      calc
        w < φ * β ^ (j + 1) := by
          rw [zpow_sub₀ Real.goldenRatio_ne_zero, zpow_one, div_eq_mul_inv, zpow_natCast,
            ← inv_pow] at hhi
          exact hhi
        _ = β ^ (j + 1) + β ^ (j + 2) := by
          rw [← hβ, pow_succ' β (j + 1)]
          ring
    have hp : (0 : ℤ) < Nat.fib (j + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < j + 1)
    have hq : (0 : ℤ) < Nat.fib (j + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < j + 2)
    have hA : 0 < β ^ (j + 1) := pow_pos hβ₀ _
    have hB : 0 < β ^ (j + 2) := pow_pos hβ₀ _
    have hBA : β ^ (j + 2) ≤ β ^ (j + 1) := by
      rw [pow_succ]
      exact mul_le_of_le_one_right hA.le hβ₁.le
    have hsum : (Nat.fib (j + 1 + 2) : ℤ) =
        (Nat.fib (j + 1) : ℤ) + (Nat.fib (j + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := j + 1))
    have hdet : (Nat.fib (j + 1) : ℤ) * (Nat.fib (j + 3) : ℤ) -
          (Nat.fib (j + 2) : ℤ) * (Nat.fib (j + 2) : ℤ) = 1 ∨
        (Nat.fib (j + 1) : ℤ) * (Nat.fib (j + 3) : ℤ) -
          (Nat.fib (j + 2) : ℤ) * (Nat.fib (j + 2) : ℤ) = -1 := by
      rw [← pow_two, fib_determinant (j + 1)]
      exact neg_one_pow_eq_or ℤ _
    have hsign := neg_one_pow_eq_or ℝ (j + 1)
    rcases hsign with hs | hs
    · have hstep₁ := golden_step (j + 1)
      have hstep₂ := golden_step (j + 2)
      rw [hs, one_mul] at hstep₁
      rw [pow_succ (-1 : ℝ) (j + 1), hs] at hstep₂
      have hsteps := window_blocks (a := -a - w) (Real.goldenRatio_irrational.neg)
        hp hq hA hB hBA hlow hhigh
        (b := -(Nat.fib (j + 2) : ℤ)) (c := -(Nat.fib (j + 3) : ℤ))
        (by push_cast; dsimp [β]; linarith)
        (by push_cast; dsimp [β]; linarith)
        (by
          rcases hdet with h | h
          · right; linarith only [h]
          · left; linarith only [h])
      rw [windowReturns_neg] at hsteps
      simpa only [goldenReturns, hsum] using hsteps
    · have hstep₁ := golden_step (j + 1)
      have hstep₂ := golden_step (j + 2)
      rw [hs] at hstep₁
      rw [pow_succ (-1 : ℝ) (j + 1), hs] at hstep₂
      have hsteps := window_blocks (a := a) Real.goldenRatio_irrational
        hp hq hA hB hBA hlow hhigh
        (b := Nat.fib (j + 2)) (c := Nat.fib (j + 3))
        (by push_cast; dsimp [β]; linarith)
        (by push_cast; dsimp [β]; linarith)
        hdet
      simpa only [goldenReturns, hsum] using hsteps

end D5.S3.Fourier.GoldenInclusion
