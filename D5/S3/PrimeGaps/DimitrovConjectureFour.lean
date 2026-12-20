/- GID: D5/S3/PrimeGaps/DimitrovConjectureFour
   generality: I
   mirror-B: D5/B/S3/PrimeGaps/DimitrovConjectureFour
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.NumberTheory.Bertrand, mathlib/module/Mathlib.NumberTheory.PrimeCounting]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/PrimeGaps/DimitrovConjectureFour.claim; result=D5/S3/PrimeGaps/DimitrovConjectureFour.result; claim=D5/S3/PrimeGaps/DimitrovConjectureFour.claim
   digest: A bounded window of prime-counting counterexamples refutes Dimitrov's Conjecture 4. -/

import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.PrimeGaps.DimitrovConjectureFour

/-- A strict increase in a positive integer log-convex block forces quadratic
growth, even though its midpoint is bounded by the geometric mean of the endpoints. -/
private theorem finite_log_convex_bounds (b : ℕ → ℕ) (L : ℕ)
    (hpos : ∀ i ≤ 2 * L, 0 < b i) (hjump : b 0 < b 1)
    (hlocal : ∀ i, i + 1 < 2 * L → b (i + 1) ^ 2 ≤ b i * b (i + 2)) :
    2 * b 0 + L * (L + 1) ≤ 2 * b L ∧ b L ^ 2 ≤ b 0 * b (2 * L) := by
  let delta (i : ℕ) : ℤ := (b (i + 1) : ℤ) - b i
  have hdelta : ∀ i, i ≤ L → (i : ℤ) + 1 ≤ delta i := by
    intro i
    induction i with
    | zero =>
      intro _
      have h : (b 0 : ℤ) < b 1 := by exact_mod_cast hjump
      simpa [delta] using (show 1 ≤ (b 1 : ℤ) - b 0 by omega)
    | succ i ih =>
      intro hi
      have hd := ih (by omega)
      have hconv : (b (i + 1) : ℤ) ^ 2 ≤ (b i : ℤ) * b (i + 2) := by
        exact_mod_cast hlocal i (by omega)
      have hnext : delta i < delta (i + 1) := by
        by_contra! h
        have hprod := mul_nonpos_of_nonneg_of_nonpos
          (Int.natCast_nonneg (b i)) (sub_nonpos.mpr h)
        have hsq : 0 < delta i ^ 2 := sq_pos_of_pos (by omega)
        dsimp [delta] at hprod hsq
        nlinarith only [hconv, hprod, hsq]
      push_cast
      omega
  have hlower : ∀ i, i ≤ L →
      2 * (b 0 : ℤ) + (i : ℤ) * ((i : ℤ) + 1) ≤ 2 * (b i : ℤ) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hd := hdelta i (by omega)
      dsimp [delta] at hd
      push_cast
      nlinarith only [hprev, hd]
  refine ⟨by exact_mod_cast hlower L le_rfl, ?_⟩
  let B (i : ℕ) : ℝ := b i
  have hB (i : ℕ) (hi : i ≤ 2 * L) : 0 < B i := by
    dsimp only [B]
    exact_mod_cast hpos i hi
  let ratio (i : ℕ) := B (i + 1) / B i
  have hstep (i : ℕ) (hi : i + 1 < 2 * L) : ratio i ≤ ratio (i + 1) := by
    apply (div_le_div_iff₀ (hB i (by omega)) (hB (i + 1) (by omega))).2
    change B (i + 1) * B (i + 1) ≤ B (i + 2) * B i
    rw [← sq, mul_comm (B (i + 2))]
    dsimp only [B]
    exact_mod_cast hlocal i hi
  have hratios (i j : ℕ) (hij : i ≤ j) (hj : j < 2 * L) : ratio i ≤ ratio j := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases heq : i = j + 1
      · subst i
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep j hj)
  have telescope (start k : ℕ) (hk : start + k ≤ 2 * L) :
      B (start + (k + 1)) / B start =
        (B (start + k) / B start) * ratio (start + k) := by
    have hn : B (start + k) ≠ 0 := (hB _ hk).ne'
    simp only [ratio, ← Nat.add_assoc]
    rw [div_mul_div_comm, mul_comm (B (start + k)), ← mul_div_mul_right _ _ hn]
  have hblocks : ∀ k, k ≤ L → B k / B 0 ≤ B (L + k) / B L := by
    intro k
    induction k with
    | zero => simp [div_self (hB 0 (by omega)).ne', div_self (hB L (by omega)).ne']
    | succ k ih =>
      intro hk
      have htail := hratios k (L + k) (by omega) (by omega)
      have hhead := ih (by omega)
      have hstart := telescope 0 k (by omega)
      simp only [Nat.zero_add] at hstart
      rw [hstart, telescope L k (by omega)]
      exact mul_le_mul hhead htail (div_nonneg (by positivity) (by positivity))
        (div_nonneg (by positivity) (by positivity))
  have hend := hblocks L le_rfl
  have hcross := (div_le_div_iff₀ (hB 0 (by omega)) (hB L (by omega))).1 hend
  rw [← sq, ← two_mul, mul_comm (B (2 * L))] at hcross
  dsimp only [B] at hcross
  exact_mod_cast hcross

private theorem primeCounting_le (t : ℕ) : Nat.primeCounting t ≤ t := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ']
  simpa [Nat.not_prime_zero] using (Nat.count_le (fun k : ℕ => (k + 1).Prime) (n := t))

private theorem primeCounting_square_sub_one (j : ℕ) :
    Nat.primeCounting (j ^ 2 - 1) = Nat.primeCounting (j ^ 2) := by
  rw [Nat.primeCounting_sub_one, Nat.primeCounting_eq_primeCounting'_succ]
  exact (Nat.count_succ_eq_count (p := Nat.Prime) (Nat.Prime.not_prime_pow (by decide))).symm

/-- Every window with lower endpoint at least two contains a counterexample. -/
private theorem counterexamples (N : ℕ) (hN : 2 ≤ N) :
    ∃ n : ℕ, N < n ∧ n < 16 * N ∧
      Nat.primeCounting ((n - 1) ^ 2) * Nat.primeCounting ((n + 1) ^ 2) <
        Nat.primeCounting (n ^ 2 - 1) ^ 2 := by
  by_contra! h
  obtain ⟨r, hr, hNr, hrN⟩ := Nat.exists_prime_lt_and_le_two_mul (N ^ 2) (by positivity)
  let m := Nat.sqrt (r - 1)
  have hm : N ≤ m := Nat.le_sqrt'.2 (by omega)
  have hmr : m ^ 2 < r := lt_of_le_of_lt (Nat.sqrt_le' _) (by omega)
  have hrm : r ≤ (m + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (r - 1)
    change r - 1 < (m + 1) ^ 2 at h
    omega
  have hf : 11 * m < 16 * N := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).1
    have hNpos : 0 < N ^ 2 := by positivity
    nlinarith only [hmr, hrN, hNpos]
  let b (i : ℕ) := Nat.primeCounting ((m + i) ^ 2)
  have hbpos (i : ℕ) : 0 < b i := by
    apply Nat.pos_of_ne_zero
    intro he
    have hle := Nat.primeCounting_eq_zero_iff.mp he
    have hsmall : 2 ≤ m + i := by omega
    exact (by nlinarith only [hle, hsmall, sq_nonneg (m + i - 2 : ℤ)] : False)
  have hbjump : b 0 < b 1 := by
    rw [show b 0 = Nat.primeCounting (m ^ 2) by simp [b],
        show b 1 = Nat.primeCounting ((m + 1) ^ 2) by rfl]
    exact (Nat.count_monotone Nat.Prime (show m ^ 2 + 1 ≤ r by omega)).trans_lt
      (Nat.count_strict_mono hr (show r < (m + 1) ^ 2 + 1 by omega))
  have hlocal (i : ℕ) (hi : i + 1 < 2 * (5 * m)) :
      b (i + 1) ^ 2 ≤ b i * b (i + 2) := by
    have hj := h (m + (i + 1)) (by omega) (by omega)
    rw [primeCounting_square_sub_one] at hj
    simpa only [b, show m + (i + 1) - 1 = m + i by omega, Nat.add_assoc] using hj
  obtain ⟨hlow, hmid⟩ :=
    finite_log_convex_bounds b (5 * m) (fun i _ => hbpos i) hbjump hlocal
  have hlower : 11 * m ^ 2 < b (5 * m) := by
    have hm0 : 0 < m := by omega
    have hmpos : 0 < m ^ 2 := by positivity
    have hnonneg : 0 ≤ b 0 := Nat.zero_le _
    nlinarith only [hlow, hmpos, hnonneg]
  have hb0 : b 0 ≤ m ^ 2 := by simpa [b] using primeCounting_le (m ^ 2)
  have hb11 : b (2 * (5 * m)) ≤ (11 * m) ^ 2 := by
    simpa only [b, show m + 2 * (5 * m) = 11 * m by omega] using
      primeCounting_le ((11 * m) ^ 2)
  have hupper : b (5 * m) ^ 2 ≤ (11 * m ^ 2) ^ 2 := calc
    _ ≤ b 0 * b (2 * (5 * m)) := hmid
    _ ≤ m ^ 2 * (11 * m) ^ 2 := Nat.mul_le_mul hb0 hb11
    _ = _ := by ring
  exact (not_lt_of_ge hupper) (pow_lt_pow_left₀ hlower (Nat.zero_le _) (by decide))

/-- The inclusive prime count at a real cutoff. -/
noncomputable def primeCount (t : ℝ) : ℝ := (Nat.primeCounting ⌊t⌋₊ : ℝ)

/-- The full statement of Conjecture 4, arXiv:2404.17165v1, §7.3. -/
def claim : Prop :=
  ∀ p q : ℝ, 1 < p → 1 < q → 1 / p + 1 / q = 1 →
    ∃ n₀ : ℕ, ∀ x y : ℝ, (n₀ : ℝ) ≤ x → (n₀ : ℝ) ≤ y →
      primeCount (x * y) ≤ primeCount (x ^ p) ^ (1 / p) * primeCount (y ^ q) ^ (1 / q)

/-- Integer inputs violate the Hölder inequality at the conjugate pair (2, 2)
above every natural threshold. -/
private theorem counterexamples_at_two (T : ℕ) :
    ∃ x y : ℕ, T ≤ x ∧ T ≤ y ∧
      primeCount ((x : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        primeCount ((y : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) <
          primeCount ((x : ℝ) * (y : ℝ)) := by
  obtain ⟨n, hn, _, hstrict⟩ := counterexamples (max 2 T) (by omega)
  refine ⟨n - 1, n + 1, by omega, by omega, ?_⟩
  have heq : (n - 1) * (n + 1) = n ^ 2 - 1 := by
    have h₁ : n - 1 + 1 = n := by omega
    have h₂ : n ^ 2 - 1 + 1 = n ^ 2 := by
      have hn0 : 0 < n := by omega
      have : 0 < n ^ 2 := by positivity
      omega
    nlinarith only [h₁, h₂, congrArg (fun v : ℕ => v * (n + 1)) h₁]
  have hcount (k : ℕ) : primeCount (k : ℝ) = Nat.primeCounting k := by
    simp [primeCount]
  have hcast (k : ℕ) : primeCount ((k : ℝ) ^ (2 : ℝ)) = Nat.primeCounting (k ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow, hcount]
  rw [hcast, hcast, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity), ← Nat.cast_mul, ← Nat.cast_mul, heq, hcount]
  apply (Real.sqrt_lt (by positivity) (by positivity)).2
  exact_mod_cast hstrict

theorem result : ¬ claim := by
  intro h
  obtain ⟨T, hT⟩ := h 2 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, y, hx, hy, hxy⟩ := counterexamples_at_two T
  exact (not_lt_of_ge (hT x y (by exact_mod_cast hx) (by exact_mod_cast hy))) hxy

end D5.S3.PrimeGaps.DimitrovConjectureFour
