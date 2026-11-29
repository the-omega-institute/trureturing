/- GID: D5/S3/Quantum/ShorLowBitsFiberTies
   generality: G
   mirror-B: D5/B/S3/Quantum/ShorLowBitsFiberTies
   mirror-E: none(waiver:analytic-finite-register-proof)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds]
   utility: none
   digest: Exact extremal conditional low-bit gaps for the modular-input Shor circuit. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import D5.S3.Quantum.ShorCountingMarginal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
namespace ShorLowBitsFiberTies

private theorem positive_lags {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    (∑ j ∈ range m, ∑ i ∈ range j, f (j-i)) =
      ∑ k ∈ range m, (m-(k+1)) • f (k+1) := by
  calc
    _ = ∑ j ∈ range m, ∑ i ∈ range j, f (i+1) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_range_reflect (fun i => f (i+1)) j]
      exact sum_congr rfl fun i hi => congrArg f (by have := mem_range.mp hi; omega)
    _ = _ := by
      simpa [Nat.Ico_zero_eq_range] using
        (sum_Ico_Ico_comm' 0 m (fun i _ => f (i+1))).symm

private theorem square_lags (z : ℂ) (hz : Complex.normSq z = 1) (m : ℕ) :
    Complex.normSq (∑ i ∈ range m, z^i) =
      m + 2 * ∑ k ∈ range m, (m-(k+1)) • (z^(k+1)).re := by
  rw [← positive_lags (fun k => (z^k).re)]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_comm, Complex.normSq_add, map_pow, hz, one_pow, ih,
      map_sum, mul_sum _ _ (z^n), Complex.re_sum, sum_range_succ]
    have cross : ∀ i ∈ range n, z^n * (starRingEnd ℂ) (z^i) = z^(n-i) := by
      intro i hi
      have h := (mem_range.mp hi).le
      calc
        _ = z^(n-i) * (z^i * (starRingEnd ℂ) (z^i)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        _ = _ := by rw [Complex.mul_conj, map_pow, hz]; simp
    rw [sum_congr rfl (fun i hi => congrArg Complex.re (cross i hi))]
    push_cast
    ring

private noncomputable def normalizedFiberPower (z : ℂ) (m : ℕ) : ℝ :=
  Complex.normSq (∑ i ∈ range m, z^i) / (m:ℝ)

private theorem normalized_lags (z : ℂ) (hz : Complex.normSq z = 1) (m : ℕ) (positive : 0 < m) :
    normalizedFiberPower z m =
      1 + 2 * ∑ k ∈ range m, (((m-(k+1)):ℕ):ℝ) / (m:ℝ) * (z^(k+1)).re := by
  have nz : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  rw [normalizedFiberPower, square_lags z hz, add_div, div_self nz, mul_div_assoc,
    div_eq_mul_inv, sum_mul]
  congr 2
  apply sum_congr rfl
  intro k hk
  rw [nsmul_eq_mul]
  ring

private theorem normalized_adjacent_gap (z : ℂ) (hz : Complex.normSq z = 1) (m : ℕ) (positive : 0 < m) :
    normalizedFiberPower z (m+1) - normalizedFiberPower z m =
      (2 / ((m:ℝ)*(m+1))) * ∑ k ∈ range m, (k+1:ℕ) * (z^(k+1)).re := by
  rw [normalized_lags z hz (m+1) (Nat.zero_lt_succ _), normalized_lags z hz m positive,
    sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, add_zero]
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have le : k+1 ≤ m := mem_range.mp hk
  have nz : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have succNZ : (m:ℝ)+1 ≠ 0 := by
    have nonneg : (0:ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  rw [Nat.cast_sub (Nat.le_trans le (Nat.le_succ m)), Nat.cast_sub le]
  push_cast
  field_simp
  ring

private theorem sum_of_root_powers (u : ℂ) (len : ℕ) (root : u^len = 1) :
    (∑ j ∈ range len, u^j) = if u = 1 then (len:ℂ) else 0 := by
  by_cases same : u = 1
  · subst u
    simp
  · rw [ite_eq_right same]
    have geometric := geom_sum_mul u len
    rw [root, sub_self] at geometric
    exact (mul_eq_zero.mp geometric).resolve_right (sub_ne_zero.mpr same)

private theorem pooled_lag_real (z w : ℂ) (h t : ℕ) (root : w^h = 1) :
    (∑ b ∈ range h, ((z*w^b)^t).re) =
      if w^t = 1 then (h:ℝ)*(z^t).re else 0 := by
  have raised : (w^t)^h = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, root, one_pow]
  have term (b : Nat) : (z*w^b)^t = z^t*(w^t)^b := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b t]
  simp only [term]
  rw [← Complex.re_sum, ← mul_sum, sum_of_root_powers _ _ raised]
  split
  · rw [mul_comm]
    simp [Complex.mul_re]
  · simp

private theorem pooled_normalized_adjacent_gap (z w : ℂ) (h m : ℕ)
    (hPos : 0 < h) (mPos : 0 < m) (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (root : w^h = 1) :
    (∑ b ∈ range h, (normalizedFiberPower (z*w^b) (m+1) -
      normalizedFiberPower (z*w^b) m)) / (h:ℝ) =
      (2 / ((m:ℝ)*(m+1))) *
        ∑ k ∈ range m, if w^(k+1) = 1 then (k+1:ℕ)*(z^(k+1)).re else 0 := by
  let scale : ℝ := 2 / ((m:ℝ)*(m+1))
  have norm (b : ℕ) : Complex.normSq (z*w^b) = 1 := by
    rw [map_mul, map_pow, hz, hw, one_pow, one_mul]
  have same : (∑ b ∈ range h, (normalizedFiberPower (z*w^b) (m+1) - normalizedFiberPower (z*w^b) m)) =
      scale * ∑ k ∈ range m, (k+1:ℕ) * (∑ b ∈ range h, ((z*w^b)^(k+1)).re) := by
    calc
      _ = ∑ b ∈ range h, scale * ∑ k ∈ range m, (k+1:ℕ) * ((z*w^b)^(k+1)).re :=
        sum_congr rfl (fun b _ => normalized_adjacent_gap _ (norm b) m mPos)
      _ = _ := by rw [← mul_sum, sum_comm]; simp only [mul_sum]
  rw [same, mul_div_assoc, div_eq_mul_inv, sum_mul]
  change scale * _ = scale * _
  apply congrArg (fun s : ℝ => scale*s)
  apply sum_congr rfl
  intro k _
  rw [pooled_lag_real z w h _ root]
  have hNZ : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hPos)
  split
  · field_simp
  · simp

private theorem sum_positive_multiples {A : Type*} [AddCommMonoid A]
    (f : Nat → A) (m d : Nat) (dPos : 0 < d) :
    (∑ k ∈ range m, if d ∣ k+1 then f (k+1) else 0) =
      ∑ j ∈ range (m/d), f ((j+1)*d) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => (j+1)*d-1) ?_ ?_ ?_ ?_
  · intro j inside
    have within : j < m/d := mem_range.mp inside
    have bound : (j+1)*d ≤ m := (Nat.le_div_iff_mul_le dPos).mp (Nat.succ_le_of_lt within)
    have positive : 0 < (j+1)*d := Nat.mul_pos (by omega) dPos
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [show (j+1)*d-1+1 = (j+1)*d by omega]
    exact dvd_mul_left d (j+1)
  · intro a _ b _ eq
    have aPos : 0 < (a+1)*d := Nat.mul_pos (by omega) dPos
    have bPos : 0 < (b+1)*d := Nat.mul_pos (by omega) dPos
    have same : (a+1)*d = (b+1)*d := by omega
    have eq := Nat.eq_of_mul_eq_mul_right dPos same
    omega
  · intro k hk
    obtain ⟨within, divides⟩ := mem_filter.mp hk
    obtain ⟨j, multiple⟩ := divides
    have jPos : 0 < j := by
      by_contra empty
      have zero : j = 0 := by omega
      simp [zero] at multiple
    have bound : j ≤ m/d := (Nat.le_div_iff_mul_le dPos).mpr (by
      have inside := mem_range.mp within
      rw [Nat.mul_comm, ← multiple]
      omega)
    refine ⟨j-1, mem_range.mpr (by omega), ?_⟩
    rw [show j-1+1 = j by omega, Nat.mul_comm, ← multiple, Nat.add_sub_cancel]
  · intro j _
    have positive : 0 < (j+1)*d := Nat.mul_pos (by omega) dPos
    exact congrArg f (by omega)

private theorem pooled_adjacent_gap_of_root_order (z w : ℂ) (h m d : ℕ)
    (hPos : 0 < h) (mPos : 0 < m) (dPos : 0 < d)
    (hz : Complex.normSq z = 1) (hw : Complex.normSq w = 1)
    (root : w^h = 1) (order : ∀ t : ℕ, w^t = 1 ↔ d ∣ t) :
    (∑ b ∈ range h, (normalizedFiberPower (z*w^b) (m+1) -
      normalizedFiberPower (z*w^b) m)) / (h:ℝ) =
      (2*(d:ℝ) / ((m:ℝ)*(m+1))) *
        ∑ j ∈ range (m/d), (j+1:ℕ) * ((z^d)^(j+1)).re := by
  rw [pooled_normalized_adjacent_gap z w h m hPos mPos hz hw root]
  simp only [order]
  rw [sum_positive_multiples (fun k => (k:ℝ)*(z^k).re) m d dPos]
  have terms : (∑ j ∈ range (m/d), (↑((j+1)*d) : ℝ)*(z^((j+1)*d)).re) =
      (d:ℝ) * ∑ j ∈ range (m/d), (j+1:ℕ) * ((z^d)^(j+1)).re := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Nat.mul_comm (j+1) d, pow_mul]
    push_cast
    ring
  rw [terms]
  ring

open QuantumPhaseEstimationGeneral
open scoped ComplexConjugate

private def progressionIndex (Q a r m : ℕ) (fits : ∀ i < m, a+i*r < Q)
    (i : Fin m) : Fin Q :=
  ⟨a+i.val*r, fits i.val i.isLt⟩

private noncomputable def progressionFiber (Q a r m : ℕ) (fits : ∀ i < m, a+i*r < Q)
    (k : Fin Q) : ℂ :=
  scale m * ∑ i : Fin m, if k = progressionIndex Q a r m fits i then 1 else 0

private theorem inverseQFT_progressionFiber (Q a r m : ℕ) (fits : ∀ i < m, a+i*r < Q)
    (j : Fin Q) :
    inverseQFT Q (progressionFiber Q a r m fits) j =
      scale Q * (scale m * (phase (-(j.val * a / (Q:ℝ))) *
        ∑ i : Fin m, phase (-(j.val * r / (Q:ℝ)))^i.val)) := by
  unfold inverseQFT
  apply congrArg (fun x : ℂ => scale Q*x)
  calc
    _ = scale m * ∑ k : Fin Q, ∑ i : Fin m,
          conj (kernel Q j k) * (if k = progressionIndex Q a r m fits i then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [progressionFiber, mul_left_comm (conj (kernel Q j k)) (scale m), mul_sum]
    _ = scale m * ∑ i : Fin m, conj (kernel Q j (progressionIndex Q a r m fits i)) := by
      rw [sum_comm]
      apply congrArg (fun x : ℂ => scale m*x)
      apply sum_congr rfl
      intro i _
      simp [mul_ite]
    _ = _ := by
      apply congrArg (fun x : ℂ => scale m*x)
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [kernel, phase_conj]
      have angle : -((j.val:ℝ) * (progressionIndex Q a r m fits i).val / Q) =
          -(j.val * a / (Q:ℝ)) + i.val * (-(j.val * r / (Q:ℝ))) := by
        simp only [progressionIndex]
        push_cast
        ring
      rw [angle, phase_add, phase_nat_mul]

private theorem phase_normSq (x : ℝ) : Complex.normSq (phase x) = 1 := by
  rw [← Complex.sq_norm, phase_norm]
  norm_num

private theorem scale_normSq (q : ℕ) : Complex.normSq (scale q) = (1:ℝ)/q := by
  rw [scale, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

private theorem inverseQFT_progressionFiber_probability (Q a r m : ℕ)
    (fits : ∀ i < m, a+i*r < Q) (j : Fin Q) :
    Complex.normSq (inverseQFT Q (progressionFiber Q a r m fits) j) =
      normalizedFiberPower (phase (-(j.val*r/(Q:ℝ)))) m / (Q:ℝ) := by
  rw [inverseQFT_progressionFiber]
  simp only [map_mul, scale_normSq, phase_normSq, one_mul, normalizedFiberPower, Fin.sum_univ_eq_sum_range]
  ring

private theorem phase_neg_ratio_pow (h r t : ℕ) (positive : 0 < h) :
    phase (-(r:ℝ)/h)^t = 1 ↔ h ∣ r*t := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt positive)
  rw [← phase_nat_mul, phase_eq_one_iff]
  constructor
  · rintro ⟨k, equation⟩
    have frac : ((r*t:ℕ):ℝ)/(h:ℝ) = -(k:ℝ) := by
      calc
        _ = -((t:ℝ)*(-(r:ℝ)/(h:ℝ))) := by push_cast; ring
        _ = _ := congrArg Neg.neg equation
    have scaled := (div_eq_iff hn).mp frac
    rw [← Int.natCast_dvd_natCast]
    refine ⟨-k, ?_⟩
    exact_mod_cast scaled.trans (mul_comm (-(k:ℝ)) (h:ℝ))
  · rintro ⟨k, multiple⟩
    refine ⟨-(k:ℤ), ?_⟩
    have real : (r:ℝ)*(t:ℝ) = (h:ℝ)*(k:ℝ) := by exact_mod_cast multiple
    push_cast
    rw [← mul_div_assoc]
    apply (div_eq_iff hn).mpr
    nlinarith only [real]

private theorem root_step_order (h r : ℕ) (positive : 0 < h) :
    ∀ t : ℕ, (phase (-(r:ℝ)/h))^t = 1 ↔ h/h.gcd r ∣ t := by
  intro t
  rw [phase_neg_ratio_pow h r t positive]
  let g := h.gcd r
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ positive
  have dh : h/g*g = h := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have dr : r/g*g = r := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change h ∣ r*t ↔ h/g ∣ t
  have reduction : h ∣ r*t ↔ h/g ∣ (r/g)*t := by
    have eq : ((r/g)*t)*g = r*t := by rw [Nat.mul_right_comm, dr]
    simpa only [dh, eq] using (Nat.mul_dvd_mul_iff_right gPos (a := h/g) (b := (r/g)*t))
  rw [reduction]
  exact ⟨fun divides => (Nat.coprime_div_gcd_div_gcd gPos).dvd_of_dvd_mul_left divides,
    fun divides => dvd_mul_of_dvd_right divides _⟩

private theorem pooled_progression_gap
    (M h residue r m a b : ℕ) (mPos : 0 < m) (hPos : 0 < h) (residueBound : residue < M)
    (longFits : ∀ i < m+1, a+i*r < M*h) (shortFits : ∀ i < m, b+i*r < M*h) :
    let d := h/h.gcd r
    let j (i : Fin h) : Fin (M*h) := ⟨residue+i.val*M, by
      have bound := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
      rw [Nat.mul_succ, Nat.mul_comm M i.val] at bound
      omega⟩
    (∑ i : Fin h, Complex.normSq (inverseQFT (M*h)
      (progressionFiber (M*h) a r (m+1) longFits) (j i))) -
    (∑ i : Fin h, Complex.normSq (inverseQFT (M*h)
      (progressionFiber (M*h) b r m shortFits) (j i))) =
      (2*(d:ℝ) / ((M:ℝ)*(m:ℝ)*(m+1))) *
      ∑ k ∈ range (m/d), (k+1:ℕ) * (((phase (-(residue*r:ℕ)/(M*h:ℕ)))^d)^(k+1)).re := by
  dsimp only
  let d := h/h.gcd r
  let Q := M*h
  let z := phase (-((residue*r:ℕ):ℝ)/(Q:ℝ))
  let w := phase (-(r:ℝ)/h)
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hPos)
  have mn : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have root : w^h = 1 := (phase_neg_ratio_pow h r h hPos).mpr (dvd_mul_left h r)
  have dPos : 0 < d := Nat.div_pos (Nat.gcd_le_left _ hPos) (Nat.gcd_pos_of_pos_left _ hPos)
  have phaseFor (i : Fin h) :
      phase (-(((residue+i.val*M:ℕ):ℝ)*(r:ℝ)/(Q:ℝ))) = z*w^i.val := by
    unfold z w Q
    have angle : -(((residue+i.val*M:ℕ):ℝ)*(r:ℝ)/((M*h:ℕ):ℝ)) =
        -((residue*r:ℕ):ℝ)/((M*h:ℕ):ℝ) + (i.val:ℝ)*(-(r:ℝ)/h) := by
      push_cast
      field_simp
      ring
    rw [angle, phase_add, phase_nat_mul]
  have expression (i : Fin h) (m' a' : ℕ) (fits : ∀ k < m', a'+k*r < M*h)
      (j : Fin (M*h)) (located : j.val = residue+i.val*M) :
      Complex.normSq (inverseQFT (M*h) (progressionFiber (M*h) a' r m' fits) j) =
        normalizedFiberPower (z*w^i.val) m' / (Q:ℝ) := by
    rw [inverseQFT_progressionFiber_probability, located]
    have same : -(↑(residue + i.val*M)*↑r/↑(M*h):ℝ) =
        -((↑(residue + i.val*M):ℝ) * ↑r / ↑Q) := rfl
    rw [same, phaseFor]
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i : Fin h, (normalizedFiberPower (z*w^i.val) (m+1) -
        normalizedFiberPower (z*w^i.val) m) / (Q:ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [expression i _ _ _ _ rfl, expression i _ _ _ _ rfl, sub_div]
    _ = _ := by
      let gap (b : ℕ) := normalizedFiberPower (z*w^b) (m+1) - normalizedFiberPower (z*w^b) m
      change (∑ i : Fin h, gap i.val / (Q:ℝ)) = _
      rw [Fin.sum_univ_eq_sum_range (fun b => gap b / (Q:ℝ)) h]
      have factor : (∑ b ∈ range h, gap b / (Q:ℝ)) = (∑ b ∈ range h, gap b) / (Q:ℝ) := by
        simp only [div_eq_mul_inv, sum_mul]
      rw [factor]
      have denominator : (Q:ℝ) = (h:ℝ)*(M:ℝ) := by unfold Q; push_cast; ring
      rw [denominator, ← div_div]
      unfold gap
      rw [pooled_adjacent_gap_of_root_order z w h m d hPos mPos dPos
          (phase_normSq _) (phase_normSq _) root (root_step_order h r hPos)]
      rw [← denominator]
      change ((2*(d:ℝ) / ((m:ℝ)*(m+1))) *
        (∑ k ∈ range (m/d), (k+1:ℕ) * ((z^d)^(k+1)).re)) / (M:ℝ) =
        (2*(d:ℝ) / ((M:ℝ)*(m:ℝ)*(m+1))) *
        (∑ k ∈ range (m/d), (k+1:ℕ) * ((z^d)^(k+1)).re)
      generalize (∑ k ∈ range (m/d), (k+1:ℕ) * ((z^d)^(k+1)).re) = harmonicSum
      have mNZ : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt mPos)
      have mSuccNZ : (m:ℝ)+1 ≠ 0 := by positivity
      field_simp

private noncomputable def cosineGap (n : Nat) (w : Nat → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, w k * Real.cos ((k+1 : ℕ) * θ)

private def gapAtZero (n : Nat) (w : Nat → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, w k

private theorem signed_opposite_iff (n : Nat) (w : Nat → ℝ) (θ : ℝ)
    (nonempty : 0 < n) (positive : ∀ k, k < n → 0 < w k) :
    cosineGap n w θ = -gapAtZero n w ↔ n = 1 ∧ Real.cos θ = -1 := by
  constructor
  · intro tied
    have added : (∑ k ∈ Finset.range n, w k * (Real.cos ((k+1 : ℕ) * θ)+1)) = 0 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      change cosineGap n w θ + gapAtZero n w = 0
      rw [tied, neg_add_cancel]
    have termNonnegative (k : Nat) (present : k ∈ Finset.range n) :
        0 ≤ w k * (Real.cos ((k+1 : ℕ) * θ)+1) :=
      mul_nonneg (le_of_lt (positive k (Finset.mem_range.mp present))) (by
        have edge := Real.neg_one_le_cos ((k+1 : ℕ) * θ)
        linarith)
    have every (k : Nat) (within : k < n) : Real.cos ((k+1 : ℕ) * θ) = -1 := by
      have vanished := (Finset.sum_eq_zero_iff_of_nonneg termNonnegative).mp added k
        (Finset.mem_range.mpr within)
      have argument := (mul_eq_zero.mp vanished).resolve_left (ne_of_gt (positive k within))
      linarith only [argument]
    have first : Real.cos θ = -1 := by simpa using every 0 nonempty
    have atMost : n ≤ 1 := by
      by_contra! large
      have second : Real.cos (2*θ) = -1 := by simpa using every 1 large
      rw [Real.cos_two_mul, first] at second
      norm_num at second
    exact ⟨by omega, first⟩
  · rintro ⟨rfl, phase⟩
    simp [cosineGap, gapAtZero, phase]

private theorem signed_same_iff (n : Nat) (w : Nat → ℝ) (θ : ℝ)
    (nonempty : 0 < n) (positive : ∀ k, k < n → 0 < w k) :
    cosineGap n w θ = gapAtZero n w ↔ Real.cos θ = 1 := by
  constructor
  · intro tied
    have lost : (∑ k ∈ Finset.range n, w k * (1-Real.cos ((k+1 : ℕ) * θ))) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      change gapAtZero n w - cosineGap n w θ = 0
      rw [tied, sub_self]
    have termNonnegative (k : Nat) (present : k ∈ Finset.range n) :
        0 ≤ w k * (1-Real.cos ((k+1 : ℕ) * θ)) :=
      mul_nonneg (le_of_lt (positive k (Finset.mem_range.mp present)))
        (sub_nonneg.mpr (Real.cos_le_one _))
    have vanished := (Finset.sum_eq_zero_iff_of_nonneg termNonnegative).mp lost 0
      (Finset.mem_range.mpr nonempty)
    have argument := (mul_eq_zero.mp vanished).resolve_left (ne_of_gt (positive 0 nonempty))
    simp only [Nat.zero_add, Nat.cast_one, one_mul, sub_eq_zero] at argument
    exact argument.symm
  · intro phase
    obtain ⟨r, hr⟩ := (Real.cos_eq_one_iff θ).mp phase
    have all (k : Nat) : Real.cos ((k+1 : ℕ) * θ) = 1 := by
      rw [← hr, ← mul_assoc]
      have product : (↑(k+1) : ℝ)*↑r = (↑((↑(k+1) : ℤ)*r) : ℝ) := by norm_cast
      rw [product]
      exact Real.cos_int_mul_two_pi _
    simp only [cosineGap, all, mul_one, gapAtZero]

private theorem absolute_gap_tie (n : Nat) (w : Nat → ℝ) (θ : ℝ)
    (nonempty : 0 < n) (positive : ∀ k, k < n → 0 < w k) :
    |cosineGap n w θ| = gapAtZero n w ↔
      (∃ r : ℤ, (r : ℝ)*(2*Real.pi) = θ) ∨
        n = 1 ∧ (∃ r : ℤ, Real.pi+(r : ℝ)*(2*Real.pi) = θ) := by
  have baseNonnegative : 0 ≤ gapAtZero n w := Finset.sum_nonneg
    (fun k hk => le_of_lt (positive k (Finset.mem_range.mp hk)))
  have tie := abs_eq baseNonnegative (a := cosineGap n w θ)
  rw [tie, signed_same_iff n w θ nonempty positive, signed_opposite_iff n w θ nonempty positive,
    Real.cos_eq_one_iff, Real.cos_eq_neg_one_iff]

private theorem residue_full_turn (denominator numerator : ℤ) (nonzero : denominator ≠ 0) :
    Real.cos ((2*Real.pi)*((numerator:ℝ)/(denominator:ℝ))) = 1 ↔ denominator ∣ numerator := by
  have piNZ : (2*Real.pi) ≠ 0 := by positivity
  have denNZ : (denominator:ℝ) ≠ 0 := by exact_mod_cast nonzero
  rw [Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, phase⟩
    have fraction : (numerator:ℝ)/(denominator:ℝ) = k := by
      apply mul_left_cancel₀ piNZ
      simpa only [mul_comm (2*Real.pi) (k:ℝ)] using phase.symm
    have cast := (div_eq_iff denNZ).mp fraction
    exact ⟨k, by exact_mod_cast (cast.trans (mul_comm (k:ℝ) (denominator:ℝ)))⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    rw [mul_comm (denominator:ℝ), mul_div_cancel_right₀ _ denNZ, mul_comm (k:ℝ)]

private theorem residue_half_turn (half numerator : ℤ) (positive : 0 < half) :
    Real.cos ((2*Real.pi)*((numerator:ℝ)/((2*half:ℤ):ℝ))) = -1 ↔ half ≡ numerator [ZMOD 2*half] := by
  have piNZ : (2*Real.pi) ≠ 0 := by positivity
  have denNZ : ((2*half:ℤ):ℝ) ≠ 0 := by exact_mod_cast (by omega : (2*half:ℤ) ≠ 0)
  rw [Real.cos_eq_neg_one_iff, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, phase⟩
    have frac : (numerator:ℝ)/((2*half:ℤ):ℝ) = 1/2 + k := by
      apply mul_left_cancel₀ piNZ
      calc
        _ = Real.pi+(k:ℝ)*(2*Real.pi) := phase.symm
        _ = _ := by ring
    have evaluated : (numerator:ℝ) = (half:ℝ) + (2*(half:ℝ))*(k:ℝ) := by
      calc
        _ = (1/2 + (k:ℝ)) * ↑(2*half) := (div_eq_iff denNZ).mp frac
        _ = _ := by push_cast; ring
    have integer : numerator = half + 2*half*k := by exact_mod_cast evaluated
    exact ⟨k, by rw [integer]; ring⟩
  · rintro ⟨k, hk⟩
    have integer : numerator = half + 2*half*k := by omega
    have fraction : (numerator:ℝ)/((2*half:ℤ):ℝ) = 1/2+k := by
      apply (div_eq_iff denNZ).mpr
      rw [integer]
      push_cast
      ring
    refine ⟨k, ?_⟩
    rw [fraction]
    ring

private theorem residue_absolute_gap_tie (n half multiplier residue : ℕ) (w : Nat → ℝ)
    (nonempty : 0 < n) (halfPos : 0 < half) (coprime : (2*half).Coprime multiplier)
    (positive : ∀ k, k < n → 0 < w k) :
    let θ := (2*Real.pi)*(((multiplier*residue:ℕ):ℝ)/((2*half:ℕ):ℝ))
    |cosineGap n w θ| = gapAtZero n w ↔
      residue % (2*half) = 0 ∨ n = 1 ∧ residue % (2*half) = half := by
  let θ := (2*Real.pi)*(((multiplier*residue:ℕ):ℝ)/((2*half:ℕ):ℝ))
  have denNZ : ((2*half:ℕ):ℤ) ≠ 0 := by exact_mod_cast (by omega : (2*half:ℕ) ≠ 0)
  have full : Real.cos θ = 1 ↔ residue % (2*half) = 0 := by
    have turns := residue_full_turn ((2*half:ℕ):ℤ) ((multiplier*residue:ℕ):ℤ) denNZ
    have whole : Real.cos θ = 1 ↔ (2*half) ∣ multiplier*residue := by
      simpa only [θ, Int.cast_natCast, Int.natCast_dvd_natCast] using turns
    rw [whole]
    exact ⟨fun hd => Nat.dvd_iff_mod_eq_zero.mp (coprime.dvd_of_dvd_mul_left hd),
      fun hm => dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr hm) _⟩
  have odd : multiplier%2 = 1 := by
    by_contra even
    have multiplierEven : 2 ∣ multiplier := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have oneDvd := Nat.dvd_gcd (dvd_mul_right 2 half) multiplierEven
    rw [show (2*half).gcd multiplier = 1 from coprime] at oneDvd
    omega
  have fixed : (multiplier*half) ≡ half [MOD 2*half] := by
    apply Nat.modEq_iff_dvd.mpr
    let k := (multiplier/2 : ℕ)
    have split : multiplier = 2*k+1 := by
      have := Nat.mod_add_div multiplier 2
      simp [odd] at this
      omega
    refine ⟨-(k:ℤ), ?_⟩
    conv_lhs => rw [split]
    push_cast
    ring
  have halfTurn : Real.cos θ = -1 ↔ residue % (2*half) = half := by
    have arithmetic := residue_half_turn (half:ℤ) ((multiplier*residue:ℕ):ℤ) (by exact_mod_cast halfPos)
    have atAngle : Real.cos θ = -1 ↔ half ≡ multiplier*residue [MOD 2*half] := by
      have den : 2*(half:ℤ) = ((2*half:ℕ):ℤ) := by push_cast; rfl
      rw [den] at arithmetic
      simpa only [θ, Int.cast_natCast, Int.modEq_iff_dvd, Nat.modEq_iff_dvd] using arithmetic
    rw [atAngle]
    change _ ↔ residue % (2*half) = half
    constructor
    · intro h
      have reduced : residue ≡ half [MOD 2*half] :=
        Nat.ModEq.cancel_left_of_coprime coprime (h.symm.trans fixed.symm)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : half < 2*half)] using reduced
    · intro h
      have reduced : residue ≡ half [MOD 2*half] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : half < 2*half)] using h
      exact fixed.symm.trans (reduced.mul_left multiplier).symm
  change |cosineGap n w θ| = gapAtZero n w ↔ _
  have baseNonnegative : 0 ≤ gapAtZero n w := Finset.sum_nonneg
    (fun k hk => le_of_lt (positive k (Finset.mem_range.mp hk)))
  rw [abs_eq baseNonnegative,
    signed_same_iff n w θ nonempty positive, signed_opposite_iff n w θ nonempty positive, full, halfTurn]

private def residueIndex (M h residue : ℕ) (bound : residue < M) (i : Fin h) : Fin (M*h) :=
  ⟨residue+i.val*M, by
    have large := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ, Nat.mul_comm M i.val] at large
    omega⟩

private noncomputable def pooledProgressionProbability (M h residue r m offset : ℕ)
    (bound : residue < M) (fits : ∀ i < m, offset+i*r < M*h) : ℝ :=
  ∑ i : Fin h, Complex.normSq (inverseQFT (M*h)
    (progressionFiber (M*h) offset r m fits) (residueIndex M h residue bound i))

private theorem phase_re (t : ℝ) : (phase t).re = Real.cos (2*Real.pi*t) := by
  unfold phase
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private theorem progression_gap_cosines
    (M h residue r m a b : ℕ) (mPos : 0 < m) (hPos : 0 < h) (residueBound : residue < M)
    (longFits : ∀ i < m+1, a+i*r < M*h) (shortFits : ∀ i < m, b+i*r < M*h) :
    let d := h/h.gcd r
    let θ := (2*Real.pi)*(((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ))
    pooledProgressionProbability M h residue r (m+1) a residueBound longFits -
      pooledProgressionProbability M h residue r m b residueBound shortFits =
      (2*(d:ℝ) / ((M:ℝ)*(m:ℝ)*(m+1))) * cosineGap (m/d) (fun k => ((k+1:ℕ):ℝ)) θ := by
  dsimp only
  unfold pooledProgressionProbability residueIndex
  rw [pooled_progression_gap M h residue r m a b mPos hPos residueBound longFits shortFits]
  unfold cosineGap
  apply congrArg (fun x : ℝ => (2*((h/h.gcd r:ℕ):ℝ) / ((M:ℝ)*(m:ℝ)*(m+1)))*x)
  apply sum_congr rfl
  intro k _
  have identity : (((phase (-(residue*r:ℕ)/(M*h:ℕ)))^(h/h.gcd r))^(k+1)).re =
      Real.cos (((k+1:ℕ):ℝ) * ((2*Real.pi)*(((residue*r*(h/h.gcd r):ℕ):ℝ)/((M*h:ℕ):ℝ)))) := by
    rw [← phase_nat_mul, ← phase_nat_mul, phase_re]
    have angle : 2*Real.pi*(↑(k+1)*(↑(h/h.gcd r:ℕ)*(-↑(residue*r:ℕ)/↑(M*h:ℕ)))) =
        -(↑(k+1)*((2*Real.pi)*(↑(residue*r*(h/h.gcd r):ℕ)/↑(M*h:ℕ)))) := by
      push_cast
      ring
    rw [angle, Real.cos_neg]
  rw [identity]

open QuantumShorOrderFindingCore

/-- The target of the actual controlled cascade is the modular orbit point at
the counting index reduced modulo the multiplicative order. -/
private theorem modularPower_input (c : Parameters) (k : ℕ) :
    (c.modularOperator ^ k) c.input =
      basis (c.orbit ⟨k % c.period, Nat.mod_lt _ c.period_pos⟩) := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Nat.zero_mod]
    rw [show (⟨0, Nat.mod_lt 0 c.period_pos⟩ : Fin c.period) = 0 from rfl, c.orbit_zero]
    rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, c.modularOperator_basis, c.registerPerm_orbit]
    congr 2
    apply Fin.ext
    change (k % c.period + 1 % c.period) % c.period = (k + 1) % c.period
    rw [← Nat.add_mod]

private theorem index_in_progression_iff (Q a r m : ℕ)
    (aBound : a < r) (nextOut : Q ≤ a+m*r)
    (fits : ∀ i < m, a+i*r < Q) (k : Fin Q) :
    (∃ i : Fin m, k = progressionIndex Q a r m fits i) ↔ k.val % r = a := by
  constructor
  · rintro ⟨i, rfl⟩
    change (a+i.val*r) % r = a
    rw [Nat.mul_comm i.val r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt aBound]
  · intro h
    have eq : k.val = a+(k.val/r)*r := by
      have decomp := Nat.mod_add_div k.val r
      rw [h, Nat.mul_comm r] at decomp
      exact decomp.symm
    have bound : k.val/r < m := by
      by_contra! ge
      have := Nat.mul_le_mul_right r ge
      have := k.isLt
      omega
    exact ⟨⟨k.val/r, bound⟩, Fin.ext eq⟩

private theorem progressionIndex_injective (Q a r m : ℕ) (rPos : 0 < r)
    (fits : ∀ i < m, a+i*r < Q) :
    Function.Injective (progressionIndex Q a r m fits) := by
  intro i j eq
  have valEq := congrArg Fin.val eq
  change a+i.val*r = a+j.val*r at valEq
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_right rPos (Nat.add_left_cancel valEq)

private theorem sum_progressionIndicator {A : Type*} [AddCommMonoid A] [One A] (Q a r m : ℕ) (rPos : 0 < r) (aBound : a < r)
    (nextOut : Q ≤ a+m*r) (fits : ∀ i < m, a+i*r < Q) (k : Fin Q) :
    (∑ i : Fin m, if k = progressionIndex Q a r m fits i then (1 : A) else 0) =
      if k.val % r = a then 1 else 0 := by
  classical
  by_cases congruent : k.val % r = a
  · obtain ⟨i, hi⟩ := (index_in_progression_iff Q a r m aBound nextOut fits k).mpr congruent
    rw [ite_eq_left congruent, Finset.sum_eq_single i, ite_eq_left hi]
    · intro j _ hji
      exact ite_eq_right (fun hj => hji (progressionIndex_injective Q a r m rPos fits (hj.symm.trans hi)))
    · simp
  · rw [ite_eq_right congruent]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun eq => congruent
      ((index_in_progression_iff Q a r m aBound nextOut fits k).mp ⟨i, eq⟩))

private theorem runControlled_atOrbit (c : Parameters) (n : ℕ) (a : Fin c.period)
    (k : Fin (2 ^ n)) :
    runControlled c.modularOperator n c.input k (c.orbit a) =
      scale (2 ^ n) * (if k.val % c.period = a.val then 1 else 0) := by
  rw [runControlled, prepareControl, controlled_cascade_eq_power, map_smul,
    modularPower_input c k.val, Pi.smul_apply, smul_eq_mul, basis]
  congr 1
  have eq : (a = (⟨k.val % c.period, Nat.mod_lt _ c.period_pos⟩ : Fin c.period)) ↔
      k.val % c.period = a.val := by
    rw [Fin.ext_iff, eq_comm]
  simp only [c.orbit_injective.eq_iff, eq]

private theorem inverseQFT_scale (Q : ℕ) (z : ℂ) (v : Fin Q → ℂ) (y : Fin Q) :
    inverseQFT Q (fun k => z * v k) y = z * inverseQFT Q v y := by
  unfold inverseQFT
  rw [mul_left_comm z, Finset.mul_sum _ _ z]
  apply congrArg (fun t => scale Q * t)
  apply Finset.sum_congr rfl
  intro k _
  exact mul_left_comm _ _ _

/-- The joint circuit probability at an orbit point is the normalized
progression probability multiplied by that orbit point's weight. -/
private theorem runQPE_orbit_probability (c : Parameters) (n m : ℕ)
    (a : Fin c.period) (mPos : 0 < m)
    (nextOut : 2 ^ n ≤ a.val + m*c.period)
    (fits : ∀ i < m, a.val+i*c.period < 2 ^ n) (y : Fin (2 ^ n)) :
    Complex.normSq (runQPE c.modularOperator n c.input y (c.orbit a)) =
      (m / (2 ^ n : ℝ)) *
        Complex.normSq (inverseQFT (2 ^ n)
          (progressionFiber (2 ^ n) a.val c.period m fits) y) := by
  let Q := 2 ^ n
  let v (k : Fin Q) : ℂ := if k.val % c.period = a.val then 1 else 0
  have fiber : progressionFiber Q a.val c.period m fits = fun k => scale m * v k := by
    funext k
    unfold progressionFiber
    rw [sum_progressionIndicator Q a.val c.period m c.period_pos a.isLt nextOut fits k]
  change Complex.normSq (inverseQFT Q
      (fun k => runControlled c.modularOperator n c.input k (c.orbit a)) y) = _
  simp_rw [runControlled_atOrbit c n a]
  have castQ : (Q : ℝ) = 2 ^ n := by simp [Q]
  rw [← castQ]
  change Complex.normSq (inverseQFT Q (fun k => scale Q * v k) y) =
    (m / (Q : ℝ)) * Complex.normSq (inverseQFT Q
      (progressionFiber Q a.val c.period m fits) y)
  rw [fiber, inverseQFT_scale, inverseQFT_scale]
  simp only [map_mul, scale_normSq]
  have nonzero : (m : ℝ) ≠ 0 := by exact_mod_cast mPos.ne'
  field_simp

private theorem reducedAngle (M h residue r : ℕ) (hPos : 0 < h) :
    let g := h.gcd r
    let s := r/g
    let d := h/g
    let f := M.gcd s
    let D := M/f
    let u := s/f
    ((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ) = ((u*residue:ℕ):ℝ)/(D:ℝ) := by
  dsimp only
  let g := h.gcd r
  let s := r/g
  let d := h/g
  let f := M.gcd s
  let D := M/f
  let u := s/f
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ hPos
  have hEq : h = d*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have rEq : r = s*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have dPos : 0 < d := Nat.div_pos (Nat.gcd_le_left _ hPos) gPos
  have first : ((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ) = ((s*residue:ℕ):ℝ)/(M:ℝ) := by
    rw [hEq, rEq]
    push_cast
    rw [show (residue:ℝ)*((s:ℝ)*g)*d = (s*residue)*((d:ℝ)*g) by ring,
      mul_div_mul_right _ _ (by positivity : (d:ℝ)*g ≠ 0)]
  change _ = ((u*residue:ℕ):ℝ)/(D:ℝ)
  rw [first]
  by_cases zero : M = 0
  · simp [D, zero]
  have fPos : 0 < f := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero zero)
  have MEq : M = D*f := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have sEq : s = u*f := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  rw [MEq, sEq]
  push_cast
  rw [show (u:ℝ)*f*residue = u*residue*f by ring,
    mul_div_mul_right _ _ (by positivity : (f:ℝ) ≠ 0)]

private theorem dyadic_reduced_denominator (b s : ℕ) :
    let M := 2^b
    let f := M.gcd s
    let D := M/f
    let u := s/f
    D.Coprime u ∧ (D = 1 ∨ ∃ j, 0 < j ∧ D = 2*j) := by
  dsimp only
  let M := 2^b
  let f := M.gcd s
  let D := M/f
  let u := s/f
  have MPos : 0 < M := by dsimp [M]; positivity
  have fPos : 0 < f := Nat.gcd_pos_of_pos_left _ MPos
  change D.Coprime u ∧ _
  refine ⟨Nat.coprime_div_gcd_div_gcd fPos, ?_⟩
  have dvd : D ∣ 2^b := ⟨f, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
  obtain ⟨e, _, eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  cases e with
  | zero => exact Or.inl (by simpa using eq)
  | succ e =>
    right
    refine ⟨2^e, by positivity, ?_⟩
    change D = 2 * 2^e
    rw [eq, pow_succ, Nat.mul_comm]

private theorem dyadicPooledProgression_absoluteTie
    (b h residue r m a c : ℕ) (mPos : 0 < m) (hPos : 0 < h) (residueBound : residue < 2^b)
    (longFits : ∀ i < m+1, a+i*r < 2^b*h) (shortFits : ∀ i < m, c+i*r < 2^b*h) :
    let d := h/h.gcd r
    let D := 2^b/((2^b).gcd (r/(h.gcd r)))
    let gap (s : ℕ) (bound : s < 2^b) :=
      pooledProgressionProbability (2^b) h s r (m+1) a bound longFits -
      pooledProgressionProbability (2^b) h s r m c bound shortFits
    |gap residue residueBound| ≤ gap 0 (Nat.zero_lt_of_lt residueBound) ∧
      (|gap residue residueBound| = gap 0 (Nat.zero_lt_of_lt residueBound) ↔
        m/d = 0 ∨ residue % D = 0 ∨ m/d = 1 ∧ residue % D = D/2) := by
  dsimp only
  let M := 2^b
  let d := h/h.gcd r
  let s := r/(h.gcd r)
  let D := M/(M.gcd s)
  let u := s/(M.gcd s)
  let n := m/d
  let w (k : ℕ) : ℝ := (↑(k+1):ℝ)
  let scale : ℝ := 2*(d:ℝ)/((M:ℝ)*(m:ℝ)*(m+1))
  have zero : (2*Real.pi)*(((0*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ)) = 0 := by simp
  have zeroGap : cosineGap n w 0 = gapAtZero n w := by simp [cosineGap, gapAtZero]
  rw [progression_gap_cosines M h residue r m a c mPos hPos residueBound longFits shortFits,
    progression_gap_cosines M h 0 r m a c mPos hPos (Nat.zero_lt_of_lt residueBound) longFits shortFits]
  have reduced : ((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ) = ((u*residue:ℕ):ℝ)/(D:ℝ) :=
    reducedAngle M h residue r hPos
  have scalePos : 0 < scale := by
    have dPos : 0 < d := Nat.div_pos (Nat.gcd_le_left _ hPos) (Nat.gcd_pos_of_pos_left _ hPos)
    have MPos : 0 < M := Nat.zero_lt_of_lt residueBound
    dsimp [scale]
    positivity
  change |scale * cosineGap n w ((2*Real.pi)*(((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ)))| ≤
    scale * cosineGap n w ((2*Real.pi)*(((0*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ))) ∧
    (|scale * cosineGap n w ((2*Real.pi)*(((residue*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ)))| =
      scale * cosineGap n w ((2*Real.pi)*(((0*r*d:ℕ):ℝ)/((M*h:ℕ):ℝ))) ↔
        n = 0 ∨ residue % D = 0 ∨ n = 1 ∧ residue % D = D/2)
  simp only [zero, zeroGap, reduced, abs_mul, abs_of_pos scalePos,
    mul_le_mul_iff_right₀ scalePos, mul_right_inj' scalePos.ne']
  have positive : ∀ k < n, 0 < w k := by intro k _; dsimp [w]; positivity
  constructor
  · unfold cosineGap gapAtZero
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro k hk
    rw [abs_mul, abs_of_pos (positive k (Finset.mem_range.mp hk))]
    exact mul_le_of_le_one_right (positive k (Finset.mem_range.mp hk)).le (Real.abs_cos_le_one _)
  by_cases empty : n = 0
  · simp [cosineGap, gapAtZero, empty]
  have nPos := Nat.pos_of_ne_zero empty
  rw [or_iff_right empty]
  obtain ⟨coprime, one | ⟨half, halfPos, even⟩⟩ := dyadic_reduced_denominator b s
  · change D = 1 at one
    rw [one]
    simp only [Nat.mod_one, true_or, iff_true]
    have θ : (2*Real.pi)*(((u*residue:ℕ):ℝ)/((1:ℕ):ℝ)) =
        (((u*residue:ℕ):ℤ):ℝ)*(2*Real.pi) := by push_cast; ring
    rw [θ]
    exact (absolute_gap_tie n w _ nPos positive).mpr (Or.inl ⟨(u*residue:ℕ), rfl⟩)
  · change D = 2*half at even
    change D.Coprime u at coprime
    rw [even] at coprime ⊢
    rw [show (2*half)/2 = half by omega]
    exact residue_absolute_gap_tie n half u residue w nPos halfPos coprime positive

private theorem longOrbit_length (Q r m a : ℕ) (decompose : Q = m*r + Q%r)
    (rPos : 0 < r) (aLong : a < Q%r) :
    Q ≤ a+(m+1)*r ∧ ∀ i < m+1, a+i*r < Q := by
  have remLt := Nat.mod_lt Q rPos
  constructor
  · rw [Nat.succ_mul]
    omega
  · intro i bound
    have mulLe := Nat.mul_le_mul_right r (show i ≤ m by omega)
    omega

private theorem shortOrbit_length (Q r m a : ℕ) (decompose : Q = m*r + Q%r)
    (remLe : Q%r ≤ a) (aBound : a < r) :
    Q ≤ a+m*r ∧ ∀ i < m, a+i*r < Q := by
  constructor
  · omega
  · intro i bound
    have mulLe := Nat.mul_le_mul_right r (show i+1 ≤ m by omega)
    rw [Nat.succ_mul] at mulLe
    omega

private theorem runQPE_orbit_probability_cast (c : Parameters) (n Q m : ℕ)
    (QEq : Q = 2 ^ n) (a : Fin c.period) (mPos : 0 < m)
    (nextOut : Q ≤ a.val + m*c.period)
    (fits : ∀ i < m, a.val+i*c.period < Q) (y : Fin Q) :
    Complex.normSq (runQPE c.modularOperator n c.input (Fin.cast QEq y) (c.orbit a)) =
      (m / (Q : ℝ)) *
        Complex.normSq (inverseQFT Q (progressionFiber Q a.val c.period m fits) y) := by
  subst Q
  simpa only [Fin.cast_eq_self, Nat.cast_pow, Nat.cast_ofNat] using
    runQPE_orbit_probability c n m a mPos nextOut fits y

private theorem runQPE_orbit_weight (c : Parameters) (n Q m : ℕ)
    (QEq : Q = 2 ^ n) (a : Fin c.period)
    (nextOut : Q ≤ a.val + m*c.period)
    (fits : ∀ i < m, a.val+i*c.period < Q) :
    (∑ y : Fin (2 ^ n), Complex.normSq (runQPE c.modularOperator n c.input y (c.orbit a))) =
      (m / (Q : ℝ)) := by
  subst Q
  let Q := 2 ^ n
  change normSquared (inverseQFT Q
    (fun k => runControlled c.modularOperator n c.input k (c.orbit a))) = _
  rw [inverse_qft_norm (by positivity : 0 < Q)]
  unfold normSquared
  simp_rw [runControlled_atOrbit c n a, map_mul, scale_normSq, apply_ite Complex.normSq,
    map_one, map_zero]
  rw [← Finset.mul_sum]
  simp_rw [← sum_progressionIndicator (A := ℝ) Q a.val c.period m c.period_pos a.isLt nextOut fits]
  rw [Finset.sum_comm]
  simp [div_eq_mul_inv, mul_comm]

/-- Probability of a low-bit outcome conditional on a specified target orbit point. -/
noncomputable def pooledOrbitProbability (c : Parameters) (b t : ℕ)
    (outcome : Fin (2^b) × Fin c.period) : ℝ :=
  let residue := outcome.1
  let a := outcome.2
  (∑ i : Fin (2^t), Complex.normSq (runQPE c.modularOperator (b+t) c.input
    (Fin.cast (pow_add 2 b t).symm (residueIndex (2^b) (2^t) residue.val residue.isLt i)) (c.orbit a))) /
  ∑ y : Fin (2^(b+t)), Complex.normSq (runQPE c.modularOperator (b+t) c.input y (c.orbit a))

private theorem pooledOrbitProbability_eq_progression (c : Parameters) (b t residue m : ℕ)
    (bound : residue < 2^b) (a : Fin c.period) (mPos : 0 < m)
    (nextOut : 2^b*2^t ≤ a.val + m*c.period)
    (fits : ∀ i < m, a.val+i*c.period < 2^b*2^t) :
    pooledOrbitProbability c b t (⟨residue, bound⟩, a) =
      pooledProgressionProbability (2^b) (2^t) residue c.period m a.val bound fits := by
  unfold pooledOrbitProbability pooledProgressionProbability
  dsimp only
  rw [runQPE_orbit_weight c (b+t) (2^b*2^t) m (pow_add 2 b t).symm a nextOut fits,
    div_eq_inv_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [runQPE_orbit_probability_cast c (b+t) (2^b*2^t) m (pow_add 2 b t).symm a mPos nextOut fits]
  have QPos : (0:ℝ) < ((2^b*2^t:ℕ):ℝ) := by positivity
  have mPosReal : (0:ℝ) < m := by exact_mod_cast mPos
  field_simp

/-- The exact low-bit residues tying the magnitude of the zero-residue
probability gap between a long and a short modular-input orbit fiber. -/
theorem shor_lowBits_adjacentFiber_absoluteTie
    (c : Parameters) (b t residue : ℕ) (bound : residue < 2^b) (a z : Fin c.period)
    (mPos : 0 < (2^(b+t))/c.period) (aLong : a.val < (2^(b+t))%c.period)
    (zShort : (2^(b+t))%c.period ≤ z.val) :
    let m := (2^(b+t))/c.period
    let d := (2^t)/((2^t).gcd c.period)
    let D := (2^b)/((2^b).gcd (c.period/((2^t).gcd c.period)))
    let gap (s : ℕ) (sBound : s < 2^b) :=
      pooledOrbitProbability c b t (⟨s, sBound⟩, a) - pooledOrbitProbability c b t (⟨s, sBound⟩, z)
    |gap residue bound| ≤ gap 0 (Nat.zero_lt_of_lt bound) ∧
      (|gap residue bound| = gap 0 (Nat.zero_lt_of_lt bound) ↔
        m/d = 0 ∨ residue % D = 0 ∨ m/d = 1 ∧ residue % D = D/2) := by
  dsimp only
  let Q := 2^b*2^t
  let m := Q/c.period
  have QEq : 2^(b+t) = Q := pow_add 2 b t
  rw [QEq] at mPos aLong zShort ⊢
  have decompose : Q = m*c.period+Q%c.period := by
    dsimp [m]
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  obtain ⟨aOut, aFits⟩ := longOrbit_length Q c.period m a.val decompose c.period_pos aLong
  obtain ⟨zOut, zFits⟩ := shortOrbit_length Q c.period m z.val decompose zShort z.isLt
  have longPos : 0 < m+1 := Nat.succ_pos m
  rw [pooledOrbitProbability_eq_progression c b t residue (m+1) bound a longPos aOut aFits,
    pooledOrbitProbability_eq_progression c b t residue m bound z mPos zOut zFits,
    pooledOrbitProbability_eq_progression c b t 0 (m+1) (Nat.zero_lt_of_lt bound) a longPos aOut aFits,
    pooledOrbitProbability_eq_progression c b t 0 m (Nat.zero_lt_of_lt bound) z mPos zOut zFits]
  exact dyadicPooledProgression_absoluteTie b (2^t) residue c.period m a.val z.val mPos
    (by positivity) bound aFits zFits

end ShorLowBitsFiberTies

