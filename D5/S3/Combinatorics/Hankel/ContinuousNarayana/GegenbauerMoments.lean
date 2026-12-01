/- GID: D5/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hankel/ContinuousNarayana/GegenbauerMoments
   mirror-E: none(waiver:symbolic-gegenbauer-jacobi-moment-identity)
   anchors: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization]
   utility: none
   digest: The finite Gegenbauer Jacobi moment equals the explicit continuous Narayana row. -/

import D5.S3.Combinatorics.Hankel.ContinuousNarayana.MomentFactorization
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The continuous Narayana row as a finite Jacobi moment

For Zeng, arXiv:2610.19548v3, §3, the change of variable from the normalized
ultraspherical measure to the Jacobi matrix is `x ↦ 1 + t + 2√t x`. We verify
(3.2)–(3.3) algebraically by propagating the coefficients of the entire output
row of the finite matrix. At height `h` the row has a binomial prefactor and
parameter `θ + h`, as in the differentiated Gegenbauer moment formula.
-/

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace D5.S3.Combinatorics.Hankel.ContinuousNarayana

noncomputable section

private def rising (θ : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (θ + 1)

private theorem rising_pos {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) : 0 < rising θ n :=
  ascPochhammer_pos n (θ + 1) (by positivity)

private theorem rising_succ (θ : ℝ) (n : ℕ) :
    rising θ (n + 1) = rising θ n * (θ + (n + 1 : ℕ)) := by
  rw [rising, ascPochhammer_succ_eval, rising, Nat.cast_succ, add_right_comm, add_assoc]

/-- At height `h`, the exponents `k` and `l` count the power of `X` and the
remaining degree in the row of length `h + k + l`. -/
private def outputWeight (θ : ℝ) (h k l : ℕ) : ℝ :=
  (↑(h + k + l).factorial * rising θ (h + k + l) * rising θ h) /
    (↑h.factorial * ↑k.factorial * ↑l.factorial * rising θ (h + k) * rising θ (h + l))

private theorem outputWeight_symm (θ : ℝ) (h k l : ℕ) :
    outputWeight θ h k l = outputWeight θ h l k := by
  unfold outputWeight
  rw [Nat.add_right_comm h k l]
  ring

private theorem outputWeight_step_left {θ : ℝ} (hθ : 0 ≤ θ) (h k l : ℕ) :
    (↑(h + (k + 1) + l) * (θ + ↑(h + (k + 1) + l))) * outputWeight θ h k l =
      ((k : ℝ) + 1) * (θ + ↑(h + (k + 1))) * outputWeight θ h (k + 1) l := by
  have hm : h + (k + 1) + l = h + k + l + 1 := by omega
  rw [outputWeight, outputWeight, hm, show h + (k + 1) = h + k + 1 by omega]
  rw [Nat.factorial_succ (h + k + l), Nat.factorial_succ k, rising_succ θ (h + k + l),
    rising_succ θ (h + k)]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp [(rising_pos hθ _).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

private theorem outputWeight_step_height {θ : ℝ} (hθ : 0 ≤ θ) (h k l : ℕ) :
    (↑(h + 1 + k + l) * (θ + ↑(h + 1 + k + l))) * (θ + ↑(h + 1)) *
        outputWeight θ h k l =
      ((h : ℝ) + 1) * (θ + ↑(h + 1 + k)) * (θ + ↑(h + 1 + l)) *
        outputWeight θ (h + 1) k l := by
  rw [outputWeight, outputWeight, show h + 1 + k + l = h + k + l + 1 by omega,
    show h + 1 + k = h + k + 1 by omega, show h + 1 + l = h + l + 1 by omega]
  rw [Nat.factorial_succ (h + k + l), Nat.factorial_succ h, rising_succ θ (h + k + l),
    rising_succ θ (h + k), rising_succ θ (h + l), rising_succ θ h]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp [(rising_pos hθ _).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

private theorem outputWeight_step_down {θ : ℝ} (hθ : 0 ≤ θ) (h k l : ℕ) :
    (↑(h + (k + 1) + (l + 1)) * (θ + ↑(h + (k + 1) + (l + 1)))) * ↑(h + 1) *
        outputWeight θ (h + 1) k l =
      ((k : ℝ) + 1) * ((l : ℝ) + 1) * (θ + ↑(h + 1)) *
        outputWeight θ h (k + 1) (l + 1) := by
  rw [outputWeight, outputWeight, show h + (k + 1) + (l + 1) = h + 1 + k + l + 1 by omega,
    show h + (k + 1) = h + 1 + k by omega, show h + (l + 1) = h + 1 + l by omega]
  rw [Nat.factorial_succ (h + 1 + k + l), Nat.factorial_succ h, Nat.factorial_succ k,
    Nat.factorial_succ l, rising_succ θ (h + 1 + k + l), rising_succ θ h]
  simp only [Nat.cast_mul, Nat.cast_succ]
  field_simp [(rising_pos hθ _).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

private def outputEntry (θ : ℝ) (p h k : ℕ) : ℝ :=
  if h + k ≤ p then outputWeight θ h k (p - (h + k)) else 0

private theorem outputEntry_eq_weight (θ : ℝ) (h k l : ℕ) :
    outputEntry θ (h + k + l) h k = outputWeight θ h k l := by
  simp [outputEntry]

private theorem outputEntry_eq_zero (θ : ℝ) {p h k : ℕ} (hlt : p < h + k) :
    outputEntry θ p h k = 0 := by simp [outputEntry, not_le.mpr hlt]

private theorem rho_mul_height {θ : ℝ} (hθ : 0 ≤ θ) (h : ℕ) :
    narayanaRho θ (h + 1) * (θ + ↑(h + 1)) =
      (↑h + 1) * (2 - ↑h / (θ + ↑h)) := by
  cases h with
  | zero =>
    simp [narayanaRho]
    have h : 0 < 1 + θ := by positivity
    field_simp [h.ne']
    ring
  | succ h =>
    have hd : 0 < θ + (h : ℝ) + 1 := by positivity
    have he : 0 < θ + (h : ℝ) + 1 + 1 := by positivity
    simp only [narayanaRho, ite_eq_right (show h + 1 + 1 ≠ 1 by omega), Nat.cast_succ]
    ring_nf
    field_simp
    ring

/-- The four coefficient transitions of a Jacobi step, with the diagonal
`1 + X` supplying two terms. -/
private theorem outputEntry_succ {θ : ℝ} (hθ : 0 ≤ θ) (p h k : ℕ) :
    outputEntry θ (p + 1) h k =
      (if h = 0 then 0 else outputEntry θ p (h - 1) k) + outputEntry θ p h k +
        (if k = 0 then 0 else
          outputEntry θ p h (k - 1) +
            narayanaRho θ (h + 1) * outputEntry θ p (h + 1) (k - 1)) := by
  by_cases hb : h + k ≤ p + 1
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hb
    let scale : ℝ := (↑p + 1) * (θ + (↑p + 1))
    let a : ℝ := (h : ℝ) / (θ + h)
    have ha : a * (θ + h) = h := by
      by_cases hz : h = 0
      · simp [hz, a]
      · have hp : 0 < θ + (h : ℝ) :=
          add_pos_of_nonneg_of_pos hθ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        exact div_mul_cancel₀ _ hp.ne'
    have hscale : scale ≠ 0 := by dsimp [scale]; positivity
    have hcast : (↑p : ℝ) + 1 = ↑h + ↑k + ↑l := by exact_mod_cast hl
    have hup :
        scale * (if h = 0 then 0 else outputEntry θ p (h - 1) k) =
          (a * (θ + ((h : ℝ) + k)) * (θ + (↑h + l))) * outputWeight θ h k l := by
      cases h with
      | zero => simp [a]
      | succ h =>
        have hp : p = h + k + l := by omega
        have hd : 0 < θ + ↑(h + 1) := by positivity
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hp, outputEntry_eq_weight]
        rw [← mul_left_inj' hd.ne']
        have hr := outputWeight_step_height hθ h k l
        simp only [Nat.cast_add, Nat.cast_one] at hr ⊢
        convert hr using 1 <;>
          dsimp [scale, a] <;> simp only [hp, Nat.cast_add, Nat.cast_one] <;>
          field_simp [hd.ne']
        ring
    have hlevel₁ :
        scale * outputEntry θ p h k =
          (↑l * (θ + (↑h + l))) * outputWeight θ h k l := by
      cases l with
      | zero =>
        rw [outputEntry_eq_zero θ (by omega)]
        simp
      | succ l =>
        have hp : p = h + k + l := by omega
        rw [hp, outputEntry_eq_weight, outputWeight_symm θ h k l,
          outputWeight_symm θ h k (l + 1)]
        have hr := outputWeight_step_left hθ h l k
        simp only [Nat.cast_add, Nat.cast_one] at hr ⊢
        convert hr using 2
        simp only [scale, hp, Nat.cast_add]
        ring
    have hlevel₂ :
        scale * (if k = 0 then 0 else outputEntry θ p h (k - 1)) =
          (↑k * (θ + (↑h + k))) * outputWeight θ h k l := by
      cases k with
      | zero => simp
      | succ k =>
        have hp : p = h + k + l := by omega
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, hp, outputEntry_eq_weight]
        have hr := outputWeight_step_left hθ h k l
        simp only [Nat.cast_add, Nat.cast_one] at hr ⊢
        convert hr using 2
        simp only [scale, hp, Nat.cast_add]
        ring
    have hdown :
        scale * (if k = 0 then 0 else
          narayanaRho θ (h + 1) * outputEntry θ p (h + 1) (k - 1)) =
          ((2 - a) * ↑k * ↑l) * outputWeight θ h k l := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        cases l with
        | zero =>
          rw [outputEntry_eq_zero θ (by omega)]
          simp
        | succ l =>
          have hp : p = h + 1 + k + l := by omega
          have hh : (↑(h + 1) : ℝ) ≠ 0 := by positivity
          rw [hp, outputEntry_eq_weight, ← mul_left_inj' hh]
          have hr := outputWeight_step_down hθ h k l
          have hs :
              scale * ((h : ℝ) + 1) * outputWeight θ (h + 1) k l =
                ((k : ℝ) + 1) * ((l : ℝ) + 1) * (θ + ↑(h + 1)) *
                  outputWeight θ h (k + 1) (l + 1) := by
            convert hr using 2
            simp only [scale, hp, Nat.cast_add, Nat.cast_one]
            ring
          calc
            _ = (scale * ((h : ℝ) + 1) * outputWeight θ (h + 1) k l) *
                narayanaRho θ (h + 1) := by push_cast; ring
            _ = _ := by
              rw [hs]
              calc
                _ = (narayanaRho θ (h + 1) * (θ + ↑(h + 1))) *
                    ((k : ℝ) + 1) * ((l : ℝ) + 1) * outputWeight θ h (k + 1) (l + 1) := by ring
                _ = _ := by rw [rho_mul_height hθ]; push_cast; dsimp [a]; ring
    have hsplit : (if k = 0 then 0 else outputEntry θ p h (k - 1) +
        narayanaRho θ (h + 1) * outputEntry θ p (h + 1) (k - 1)) =
        (if k = 0 then 0 else outputEntry θ p h (k - 1)) +
          (if k = 0 then 0 else narayanaRho θ (h + 1) * outputEntry θ p (h + 1) (k - 1)) := by
      split <;> simp
    rw [hsplit, ← mul_right_inj' hscale]
    simp only [mul_add]
    rw [hup, hlevel₁, hlevel₂, hdown]
    rw [hl, outputEntry_eq_weight]
    have hsum :
        scale = a * (θ + ((h : ℝ) + k)) * (θ + (↑h + l)) +
          ↑l * (θ + (↑h + l)) + ↑k * (θ + (↑h + k)) + (2 - a) * ↑k * ↑l := by
      dsimp [scale]
      rw [hcast]
      calc
        _ = (↑h + ↑k + ↑l) * (θ + (↑h + ↑k + ↑l)) := rfl
        _ = _ := by
          linear_combination -(θ + (h : ℝ) + k + l) * ha
    rw [hsum]
    ring
  · rw [outputEntry_eq_zero θ (show p + 1 < h + k by omega),
      outputEntry_eq_zero θ (show p < h + k by omega)]
    have hup : (if h = 0 then 0 else outputEntry θ p (h - 1) k) = 0 := by
      split
      · rfl
      · exact outputEntry_eq_zero θ (by omega)
    have hshift : (if k = 0 then 0 else outputEntry θ p h (k - 1) +
        narayanaRho θ (h + 1) * outputEntry θ p (h + 1) (k - 1)) = 0 := by
      split
      · rfl
      · rw [outputEntry_eq_zero θ (by omega), outputEntry_eq_zero θ (by omega), mul_zero, add_zero]
    rw [hup, hshift, add_zero, add_zero]

private theorem jacobi_step (b : ℕ → ℝ) {N : ℕ} (j : Fin (N + 1))
    (hj : j.val + 1 < N + 1) (v : Fin (N + 1) → ℝ[X]) :
    (∑ i, v i * jacobiMatrix b (N + 1) i j) =
      (if j.val = 0 then 0 else v ⟨j.val - 1, by have := j.isLt; omega⟩) +
        v j * (1 + X) + v ⟨j.val + 1, hj⟩ * (X * C (b (j.val + 1))) := by
  classical
  let prev : Fin (N + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  let next : Fin (N + 1) := ⟨j.val + 1, hj⟩
  have hterm (i : Fin (N + 1)) :
      v i * jacobiMatrix b (N + 1) i j =
        (if j.val ≠ 0 ∧ i = prev then v prev else 0) +
          (if i = j then v j * (1 + X) else 0) +
          (if i = next then v next * (X * C (b (j.val + 1))) else 0) := by
    have hdiag : (i.val = j.val) ↔ i = j := Fin.ext_iff.symm
    have hprev : j.val = i.val + 1 ↔ j.val ≠ 0 ∧ i = prev := by
      rw [Fin.ext_iff]
      change j.val = i.val + 1 ↔ j.val ≠ 0 ∧ i.val = j.val - 1
      omega
    have hnext : i.val = j.val + 1 ↔ i = next := by
      change i.val = next.val ↔ i = next
      exact Fin.ext_iff.symm
    simp only [jacobiMatrix, Matrix.of_apply, hdiag, hprev, hnext]
    by_cases hd : i = j
    · have hp : ¬ (j.val ≠ 0 ∧ i = prev) := fun h => by
        have := hprev.mpr h
        subst i
        omega
      have hn : i ≠ next := fun h => by
        have := hnext.mpr h
        subst i
        omega
      simp only [ite_eq_left hd, ite_eq_right hp, ite_eq_right hn, zero_add, add_zero]
      rw [hd]
    · by_cases hp : j.val ≠ 0 ∧ i = prev
      · have hn : i ≠ next := fun h => by
          have := hprev.mpr hp
          have := hnext.mpr h
          omega
        simp only [ite_eq_right hd, ite_eq_left hp, ite_eq_right hn, mul_one, add_zero]
        rw [hp.2]
      · by_cases hn : i = next
        · simp only [ite_eq_right hd, ite_eq_right hp, ite_eq_left hn, add_zero, zero_add]
          rw [hn]
        · simp only [ite_eq_right hd, ite_eq_right hp, ite_eq_right hn, mul_zero, add_zero]
  by_cases hz : j.val = 0 <;> simp [hterm, Finset.sum_add_distrib, hz, prev, next]

private theorem outputEntry_zero (θ : ℝ) (h k : ℕ) :
    outputEntry θ 0 h k = if h = 0 ∧ k = 0 then 1 else 0 := by
  split_ifs with hz
  · obtain ⟨rfl, rfl⟩ := hz
    simp [outputEntry, outputWeight, rising]
  · exact outputEntry_eq_zero θ (by omega)

/-- At least one unused vertex above the maximum possible height makes the
finite column recurrence valid at every vertex that can be reached. -/
private theorem coeff_jacobiMatrix_pow {θ : ℝ} (hθ : 0 ≤ θ) (N p : ℕ) (hp : p < N)
    (j : Fin (N + 1)) (k : ℕ) :
    ((jacobiMatrix (narayanaRho θ) (N + 1) ^ p) 0 j).coeff k =
      outputEntry θ p j.val k := by
  classical
  induction p generalizing j k with
  | zero =>
    rw [pow_zero, Matrix.one_apply, outputEntry_zero]
    have hzero : (0 : Fin (N + 1)) = j ↔ j.val = 0 := by
      rw [Fin.ext_iff, Fin.val_zero, eq_comm]
    by_cases hz : j.val = 0 <;> simp [hzero, hz, Polynomial.coeff_one]
  | succ p ih =>
    by_cases hj : p + 1 < j.val
    · rw [jacobiMatrix_pow_apply_eq_zero _ _ _ _ (by simpa using hj),
        coeff_zero, outputEntry_eq_zero θ (by omega)]
    · have hj' : j.val + 1 < N + 1 := by omega
      rw [pow_succ, Matrix.mul_apply, jacobi_step _ j hj', outputEntry_succ hθ]
      simp only [coeff_add]
      have hprev :
          (if j.val = 0 then (0 : ℝ[X]) else
            (jacobiMatrix (narayanaRho θ) (N + 1) ^ p) 0
              ⟨j.val - 1, by have := j.isLt; omega⟩).coeff k =
            if j.val = 0 then 0 else outputEntry θ p (j.val - 1) k := by
        split <;> simp [ih (by omega : p < N)]
      rw [hprev]
      rw [mul_add, mul_one, coeff_add, ih (by omega : p < N)]
      cases k with
      | zero =>
        simp [← mul_assoc]
      | succ k =>
        simp only [← mul_assoc, coeff_mul_C, coeff_mul_X, ih (by omega : p < N),
          Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        ring

/-- The explicit row in Zeng's equation (3.2). -/
def zengRow (θ : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    monomial k ((n.choose k : ℝ) * (ascPochhammer ℝ n).eval (θ + 1) /
      ((ascPochhammer ℝ k).eval (θ + 1) *
        (ascPochhammer ℝ (n - k)).eval (θ + 1)))

/-- Zeng's equation (3.2) is the moment at tail zero. The sample space for the
proof uses a finite truncation at every row index. -/
theorem hankelMoment_eq_zengRow {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    hankelMoment (narayanaTailWeights θ 0) n = zengRow θ n := by
  have hweights : narayanaTailWeights θ 0 = narayanaRho θ := by
    funext h
    simp [narayanaTailWeights]
  rw [hweights, ← jacobiMatrix_pow_zero_zero _ n (n + 1) (by omega)]
  unfold zengRow
  ext k
  rw [coeff_jacobiMatrix_pow hθ _ _ (by omega), Fin.val_zero, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hk : k ≤ n
  · simp only [show k < n + 1 by omega, ite_true, outputEntry, zero_add, hk]
    rw [outputWeight, Nat.cast_choose ℝ hk]
    simp only [zero_add, show k + (n - k) = n by omega, rising, Nat.factorial_zero, Nat.cast_one, one_mul, ascPochhammer_zero,
      eval_one, mul_one]
    ring
  · simp [outputEntry, hk, show ¬k < n + 1 by omega]

/-- The two classical endpoint normalizations are checked without introducing
specialized wrappers around the source identity. -/
example (n : ℕ) :
    hankelMoment (narayanaTailWeights 0 0) n = zengRow 0 n :=
  hankelMoment_eq_zengRow (by norm_num) n

example (n : ℕ) :
    hankelMoment (narayanaTailWeights 1 0) n = zengRow 1 n :=
  hankelMoment_eq_zengRow (by norm_num) n

end

end D5.S3.Combinatorics.Hankel.ContinuousNarayana
