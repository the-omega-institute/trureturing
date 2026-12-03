/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/CollatzSmoothing
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collatz Smoothing. -/

module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzInvariant
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite prime smoothing for the shortcut Collatz map

The finite weighted comparison in Petojević–Tamura, arXiv:2611.39424v1,
Theorem 12.53, pp. 70–71, using the indicator transfer (12.19).
-/

namespace PetojevicTamura

open Finset

/-- Weight in the integer window `(m - H - 1, m - 1]`, with the additional cutoff `p ≤ X`.
Natural subtraction truncates the lower endpoint at zero, as the sum uses positive inputs. -/
def clippedWindow (w : ℕ → ℝ) (X H m : ℕ) : ℝ :=
  ∑ p ∈ Ioc (m - H - 1) (min X (m - 1)), w p

private theorem sum_shifts (f : ℕ → ℝ) {p X H : ℕ} (hp : p ∈ Ioc 0 X) :
    (∑ c ∈ Ioc 0 H, f (p + c)) =
      ∑ m ∈ Ioc 0 (X + H), if p < m ∧ m ≤ p + H then f m else 0 := by
  rw [← sum_filter]
  have hp' := mem_Ioc.mp hp
  refine sum_bij (fun c _ => p + c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    have hc' := mem_Ioc.mp hc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  · intro a _ b _ h
    omega
  · intro m hm
    have hm' := (mem_filter.mp hm).2
    exact ⟨m - p, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Exact reversal with the upper boundary sum exposed. This holds for arbitrary real
weights and test functions, including empty sums. -/
theorem reverse_weighted_windows (w f : ℕ → ℝ) (X H : ℕ) :
    (∑ p ∈ Ioc 0 X, w p * (∑ c ∈ Ioc 0 H, f (p + c))) =
      (∑ m ∈ Ioc 0 X, f m * clippedWindow w X H m) +
        ∑ m ∈ Ioc X (X + H), f m * clippedWindow w X H m := by
  rw [sum_Ioc_consecutive _ (Nat.zero_le X) (Nat.le_add_right X H)]
  calc
    _ = ∑ p ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X + H),
          w p * (if p < m ∧ m ≤ p + H then f m else 0) := by
      exact sum_congr rfl fun p hp => by rw [sum_shifts f hp, mul_sum]
    _ = ∑ m ∈ Ioc 0 (X + H), f m * clippedWindow w X H m := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [clippedWindow, mul_sum]
      have hfilter :
          (Ioc 0 X).filter (fun p => p < m ∧ m ≤ p + H) =
            Ioc (m - H - 1) (min X (m - 1)) := by
        ext p
        simp only [mem_filter, mem_Ioc, le_min_iff]
        omega
      rw [← hfilter, sum_filter]
      apply sum_congr rfl
      intro p _
      split <;> simp_all [mul_comm]

private theorem sum_div_const (s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem sum_weighted_sub_le {s : Finset ℕ} {w f g e : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, |f i - g i| ≤ e i) :
    |(∑ i ∈ s, w i * f i) - ∑ i ∈ s, w i * g i| ≤ ∑ i ∈ s, w i * e i := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

/-- Finite smoothing for a test function in `[0,1]`. The upper boundary has at most `H`
rows and each clipped row contains at most `H` weights. -/
private theorem smooth_compare (w f : ℕ → ℝ) {X H : ℕ} {W : ℝ} (hH : 0 < H)
    (hw : ∀ p ∈ Ioc 0 X, 0 ≤ w p ∧ w p ≤ W) (hW : 0 ≤ W)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ 1) :
    |(∑ p ∈ Ioc 0 X, w p * ((∑ c ∈ Ioc 0 H, f (p + c)) / H)) -
      ∑ m ∈ Ioc 0 X, f m| ≤
      (∑ m ∈ Ioc 0 X, |clippedWindow w X H m - H|) / H + H * W := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  simp_rw [← mul_div_assoc, ← sum_div_const]
  rw [reverse_weighted_windows, add_div]
  have hmain :
      |(∑ m ∈ Ioc 0 X, f m * clippedWindow w X H m) / H -
        ∑ m ∈ Ioc 0 X, f m| ≤
        (∑ m ∈ Ioc 0 X, |clippedWindow w X H m - H|) / H := by
    have hconst : (∑ m ∈ Ioc 0 X, f m * H) / H = ∑ m ∈ Ioc 0 X, f m := by
      simp only [sum_div_const, mul_div_cancel_right₀ _ hHr.ne']
    rw [← hconst, ← sub_div, abs_div, abs_of_pos hHr]
    apply div_le_div_of_nonneg_right _ hHr.le
    refine (sum_weighted_sub_le (fun m _ => (hf m).1) (fun _ _ => le_rfl)).trans ?_
    exact sum_le_sum fun m _ => mul_le_of_le_one_left (abs_nonneg _) (hf m).2
  have hboundary :
      |(∑ m ∈ Ioc X (X + H), f m * clippedWindow w X H m) / H| ≤ H * W := by
    have hrow (m : ℕ) : 0 ≤ clippedWindow w X H m ∧ clippedWindow w X H m ≤ H * W := by
      have hsub : Ioc (m - H - 1) (min X (m - 1)) ⊆ Ioc 0 X := by
        intro p hp
        have hp' := mem_Ioc.mp hp
        exact mem_Ioc.mpr ⟨by omega, hp'.2.trans (min_le_left _ _)⟩
      refine ⟨sum_nonneg (fun p hp => (hw p (hsub hp)).1), ?_⟩
      have hcard : #(Ioc (m - H - 1) (min X (m - 1))) ≤ H := by
        rw [Nat.card_Ioc]
        omega
      calc
        _ ≤ ∑ _p ∈ Ioc (m - H - 1) (min X (m - 1)), W :=
          sum_le_sum fun p hp => (hw p (hsub hp)).2
        _ ≤ H * W := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hW
    rw [abs_of_nonneg (div_nonneg (sum_nonneg fun m _ =>
      mul_nonneg (hf m).1 (hrow m).1) hHr.le), div_le_iff₀ hHr]
    calc
      _ ≤ ∑ _m ∈ Ioc X (X + H), (H : ℝ) * W :=
        sum_le_sum fun m _ => (mul_le_of_le_one_left (hrow m).1 (hf m).2).trans (hrow m).2
      _ = H * W * H := by simp [Nat.card_Ioc, mul_comm, mul_left_comm]
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hmain hboundary)

private noncomputable def characteristic (G : Set ℕ+) (m : ℕ) : ℝ :=
  ((fun a : ℕ+ => (a : ℕ)) '' G).indicator (fun _ => 1) m

private theorem characteristic_bounds (G : Set ℕ+) (m : ℕ) :
    0 ≤ characteristic G m ∧ characteristic G m ≤ 1 := by
  classical
  simp only [characteristic, Set.indicator_apply]
  split <;> simp

private theorem characteristic_coe (G : Set ℕ+) (a : ℕ+) :
    characteristic G (a : ℕ) = indicator G a := by
  classical
  have hmem : (a : ℕ) ∈ (fun b : ℕ+ => (b : ℕ)) '' G ↔ a ∈ G := by
    constructor
    · rintro ⟨b, hb, he⟩
      exact Subtype.val_injective he ▸ hb
    · exact fun ha => ⟨a, ha, rfl⟩
  simp [characteristic, indicator, Set.indicator_apply, hmem]

private theorem collatz_shift_error (G : Set ℕ+) {K n X H : ℕ}
    (ht : TailInvariant G K) (hH : 0 < H) (w : ℕ → ℝ) {W E : ℝ}
    (hw : ∀ p ∈ Ioc 0 X, 0 ≤ w p ∧ w p ≤ W)
    (hE : ∀ c ∈ Ioc 0 H, (∑ p ∈ Ioc 0 X, w p * characteristic (exceptional n c) p) ≤ E) :
    |(∑ p ∈ Ioc 0 X, w p * characteristic G p) -
      ∑ p ∈ Ioc 0 X, w p * ((∑ c ∈ Ioc 0 H, characteristic G (p + c)) / H)| ≤
      (min X (2 ^ n * K) : ℕ) * W + E := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let avg (A : ℕ → Set ℕ+) (p : ℕ) :=
    (∑ c ∈ Ioc 0 H, characteristic (A c) p) / (H : ℝ)
  let moved (p : ℕ) := (∑ c ∈ Ioc 0 H, characteristic G (p + c)) / (H : ℝ)
  let head (p : ℕ) : ℝ := if p ≤ 2 ^ n * K then 1 else 0
  have hpoint (p : ℕ) (hp : p ∈ Ioc 0 X) :
      |characteristic G p - moved p| ≤ head p + avg (exceptional n) p := by
    by_cases hpK : p ≤ 2 ^ n * K
    · have havg : 0 ≤ avg (exceptional n) p :=
        div_nonneg (sum_nonneg fun c _ => (characteristic_bounds _ _).1) hHr.le
      have hmove0 : 0 ≤ moved p :=
        div_nonneg (sum_nonneg fun c _ => (characteristic_bounds _ _).1) hHr.le
      have hmove1 : moved p ≤ 1 := by
        apply (div_le_iff₀ hHr).mpr
        calc
          _ ≤ ∑ _c ∈ Ioc 0 H, (1 : ℝ) :=
            sum_le_sum fun c _ => (characteristic_bounds _ _).2
          _ = 1 * H := by simp
      have hf := characteristic_bounds G p
      have hdiff : |characteristic G p - moved p| ≤ 1 := by
        apply abs_le.mpr
        exact ⟨by linarith only [hf.1, hmove1], by linarith only [hf.2, hmove0]⟩
      simpa only [head, hpK, ite_true] using hdiff.trans (le_add_of_nonneg_right havg)
    · let a : ℕ+ := ⟨p, (mem_Ioc.mp hp).1⟩
      have ha : 2 ^ n * K < (a : ℕ) := Nat.lt_of_not_ge hpK
      have hshift (c : ℕ) : characteristic G (p + c) = indicator G (shift a c) :=
        characteristic_coe G (shift a c)
      have hindex : Ioc (0 : ℕ) H = Icc 1 H := by
        ext c
        simp only [mem_Ioc, mem_Icc]
        omega
      simp only [moved, hshift, avg, head, hpK, ite_false, zero_add, hindex]
      have hcoerce (A : Set ℕ+) : characteristic A p = indicator A a :=
        characteristic_coe A a
      simp only [hcoerce]
      exact indicator_average_transfer G ht a ha hH
  change |(∑ p ∈ Ioc 0 X, w p * characteristic G p) -
    ∑ p ∈ Ioc 0 X, w p * moved p| ≤ _
  refine (sum_weighted_sub_le (fun p hp => (hw p hp).1) hpoint).trans ?_
  simp only [mul_add, sum_add_distrib]
  apply add_le_add
  · have hfilter : (Ioc 0 X).filter (fun p => p ≤ 2 ^ n * K) =
          Ioc 0 (min X (2 ^ n * K)) := by
      ext p
      simp only [mem_Ioc, mem_filter, le_min_iff]
      tauto
    simp only [head, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hfilter]
    calc
      _ ≤ ∑ _p ∈ Ioc 0 (min X (2 ^ n * K)), W := by
        refine sum_le_sum fun p hp => (hw p (mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, ?_⟩)).2
        exact (mem_Ioc.mp hp).2.trans (min_le_left _ _)
      _ = _ := by simp [nsmul_eq_mul]
  · simp only [avg]
    simp_rw [← mul_div_assoc, ← sum_div_const, mul_sum]
    rw [sum_comm]
    apply (div_le_iff₀ hHr).mpr
    calc
      _ ≤ ∑ _c ∈ Ioc 0 H, E := sum_le_sum hE
      _ = E * H := by simp [nsmul_eq_mul, mul_comm]

/-- The logarithmic prime weight, extended by zero off the primes. -/
noncomputable def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log p else 0

private theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.Prime.one_le ‹_›))
  · exact le_rfl

/-- Logarithmic prime weight in one residue class, with the prime 2 excluded. -/
noncomputable def oddPrimeClassWeight (X q r : ℕ) : ℝ :=
  ∑ p ∈ ((Ioc 0 X).filter (fun p => p ≠ 2 ∧ p % q = r)), primeWeight p

private theorem exceptional_prime_weight_le {X n c : ℕ} {R : Finset ℕ} {B : ℝ}
    (hcover : ∀ a : ℕ+, a ∈ exceptional n c → (a : ℕ) % 2 ^ n ∈ R)
    (hclass : ∀ r ∈ R, oddPrimeClassWeight X (2 ^ n) r ≤ B) :
    (∑ p ∈ Ioc 0 X, primeWeight p * characteristic (exceptional n c) p) ≤
      Real.log 2 + (R.card : ℝ) * B := by
  classical
  let A := (fun a : ℕ+ => (a : ℕ)) '' exceptional n c
  let S := (Ioc 0 X).filter (fun p => p ∈ A)
  have hsum :
      (∑ p ∈ Ioc 0 X, primeWeight p * characteristic (exceptional n c) p) =
      ∑ p ∈ S, primeWeight p := by
    simp only [S, A, characteristic, Set.indicator_apply, mul_ite, mul_one, mul_zero, sum_filter]
  rw [hsum, ← sum_filter_add_sum_filter_not S (fun p => p = 2)]
  apply add_le_add
  · have hsub : (S.filter (fun p => p = 2)) ⊆ {2} := by
      intro p hp
      exact mem_singleton.mpr (mem_filter.mp hp).2
    calc
      _ ≤ ∑ p ∈ ({2} : Finset ℕ), primeWeight p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => primeWeight_nonneg p)
      _ = Real.log 2 := by simp [primeWeight, Nat.prime_two]
  · let U := S.filter (fun p => p ≠ 2)
    have hmaps (p : ℕ) (hp : p ∈ U) : p % 2 ^ n ∈ R := by
      obtain ⟨a, ha, rfl⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
      exact hcover a ha
    change (∑ p ∈ U, primeWeight p) ≤ _
    rw [← sum_fiberwise_of_maps_to hmaps primeWeight]
    calc
      _ ≤ ∑ r ∈ R, oddPrimeClassWeight X (2 ^ n) r := by
        apply sum_le_sum
        intro r _
        apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => primeWeight_nonneg p)
        intro p hp
        obtain ⟨hpU, hr⟩ := mem_filter.mp hp
        obtain ⟨hpS, htwo⟩ := mem_filter.mp hpU
        exact mem_filter.mpr ⟨(mem_filter.mp hpS).1, htwo, hr⟩
      _ ≤ ∑ _r ∈ R, B := sum_le_sum hclass
      _ = _ := by simp [nsmul_eq_mul]

/-- The source's restricted Chebyshev sum `ϑ_G(x)`. -/
noncomputable def restrictedTheta (G : Set ℕ+) (x : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p ∈ (fun a : ℕ+ => (a : ℕ)) '' G),
    Real.log p

/-- The averaged absolute Chebyshev window discrepancy in Remark 12.54(b).
The lower endpoint is truncated at zero because the Chebyshev sum vanishes below 2. -/
noncomputable def shortIntervalError (X H : ℕ) : ℝ :=
  (∑ m ∈ Ioc 0 X, |restrictedTheta Set.univ ((m - 1 : ℕ) : ℝ) -
    restrictedTheta Set.univ ((m - H - 1 : ℕ) : ℝ) - H|) / H

private theorem restrictedTheta_eq_sum (G : Set ℕ+) (x : ℝ) :
    restrictedTheta G x = ∑ p ∈ Ioc 0 ⌊x⌋₊, primeWeight p * characteristic G p := by
  classical
  rw [restrictedTheta, Nat.primesLE_eq_filter_Ioc_zero, filter_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;>
    by_cases hg : p ∈ (fun a : ℕ+ => (a : ℕ)) '' G <;>
    simp [primeWeight, characteristic, hp, hg]

private theorem theta_univ_nat (N : ℕ) :
    restrictedTheta Set.univ (N : ℝ) = ∑ p ∈ Ioc 0 N, primeWeight p := by
  rw [restrictedTheta_eq_sum, Nat.floor_natCast]
  refine sum_congr rfl fun p hp => ?_
  let a : ℕ+ := ⟨p, (mem_Ioc.mp hp).1⟩
  have hone : characteristic Set.univ p = 1 := by
    change characteristic Set.univ (a : ℕ) = 1
    simpa [indicator] using characteristic_coe Set.univ a
  rw [hone, mul_one]

private theorem shortIntervalError_eq_clipped (X H : ℕ) :
    shortIntervalError X H = (∑ m ∈ Ioc 0 X, |clippedWindow primeWeight X H m - H|) / H := by
  unfold shortIntervalError
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have htop : m - 1 ≤ X := (Nat.sub_le _ _).trans (mem_Ioc.mp hm).2
  have hlow : m - H - 1 ≤ m - 1 := by omega
  rw [clippedWindow, min_eq_right htop, theta_univ_nat, theta_univ_nat]
  have hdiff := sum_Ioc_consecutive primeWeight (Nat.zero_le _) hlow
  have heq :
      (∑ p ∈ Ioc 0 (m - 1), primeWeight p) -
        (∑ p ∈ Ioc 0 (m - H - 1), primeWeight p) =
          ∑ p ∈ Ioc (m - H - 1) (m - 1), primeWeight p := by
    linarith only [hdiff]
  rw [heq]

private theorem count_eq_sum (G : Set ℕ+) (x : ℝ) :
    (count G x : ℝ) = ∑ p ∈ Ioc 0 ⌊x⌋₊, characteristic G p := by
  classical
  have hindex : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext p
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [count, hindex]
  simp only [characteristic, Set.indicator_apply, sum_boole]

/-- Finite weighted comparison in the proof of Theorem 12.53, at any real cutoff
`x ≥ 1` and for every set invariant above `K`. The error is independent of the set.

The covers and their cardinality bounds are the finite inputs supplied by uniform coalescence.
For each positive tolerance the asymptotic argument needs such covers for all widths
with one common depth `n ≤ L * log (2 + H) + n₀`, for constants depending on the tolerance.
The progression bound `B` excludes 2, whose contribution is charged once, and `hshort`
is the explicit averaged short-interval input. -/
theorem weighted_prime_comparison {K n H : ℕ} {x δ B S : ℝ} (hx : 1 ≤ x)
    (hH : 0 < H) (R : ℕ → Finset ℕ) (hB : 0 ≤ B)
    (hcover : ∀ c ∈ Ioc 0 H, ∀ a : ℕ+, a ∈ exceptional n c → (a : ℕ) % 2 ^ n ∈ R c)
    (hcard : ∀ c ∈ Ioc 0 H, ((R c).card : ℝ) ≤ δ * (2 ^ n : ℕ))
    (hclass : ∀ c ∈ Ioc 0 H, ∀ r ∈ R c, oddPrimeClassWeight ⌊x⌋₊ (2 ^ n) r ≤ B)
    (hshort : shortIntervalError ⌊x⌋₊ H ≤ S) :
    ∀ G : Set ℕ+, TailInvariant G K →
      |restrictedTheta G x - (count G x : ℝ)| ≤
        ((min ⌊x⌋₊ (2 ^ n * K) : ℕ) : ℝ) * Real.log x +
          (Real.log 2 + δ * (2 ^ n : ℕ) * B) + (S + H * Real.log x) := by
  intro G ht
  let X := ⌊x⌋₊
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hw : ∀ p ∈ Ioc 0 X, 0 ≤ primeWeight p ∧ primeWeight p ≤ Real.log x := by
    intro p hp
    obtain ⟨hp0, hpX⟩ := mem_Ioc.mp hp
    refine ⟨primeWeight_nonneg p, ?_⟩
    unfold primeWeight
    split
    · exact Real.log_le_log (Nat.cast_pos.mpr hp0)
        ((Nat.cast_le.mpr hpX).trans (Nat.floor_le (zero_le_one.trans hx)))
    · exact hlog
  have hexceptional (c : ℕ) (hc : c ∈ Ioc 0 H) :
      (∑ p ∈ Ioc 0 X, primeWeight p * characteristic (exceptional n c) p) ≤
        Real.log 2 + δ * (2 ^ n : ℕ) * B :=
    (exceptional_prime_weight_le (hcover c hc) (hclass c hc)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hcard c hc) hB) _)
  have htransfer := collatz_shift_error G ht hH primeWeight hw hexceptional
  have hsmooth := smooth_compare primeWeight (characteristic G) hH hw hlog
    (characteristic_bounds G)
  rw [shortIntervalError_eq_clipped] at hshort
  rw [restrictedTheta_eq_sum, count_eq_sum]
  exact (abs_sub_le _ _ _).trans
    (add_le_add htransfer (hsmooth.trans (add_le_add_left hshort _)))

end PetojevicTamura
