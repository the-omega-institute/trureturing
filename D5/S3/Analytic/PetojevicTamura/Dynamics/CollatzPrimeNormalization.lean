/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/CollatzPrimeNormalization
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collatz Prime Normalization. -/

module
public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzSmoothing
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform removal of the prime logarithm weight in Petojević–Tamura,
Theorem 12.53 and Problem 14.4 (arXiv:2611.39424v1). -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace PetojevicTamura

open Filter Finset
open scoped Topology

/-- The asymptotic form of the weighted estimate, with the threshold uniform in the set. -/
def UniformWeightedComparison : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∀ G : Set ℕ+, TailInvariant G K → |restrictedTheta G x - (count G x : ℝ)| ≤ ε * x

/-- The deficit on a prime subset is bounded by the deficit on all primes. -/
theorem prime_log_deficit (G : Set ℕ+) {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ (primeCount G x : ℝ) * Real.log x - restrictedTheta G x ∧
    (primeCount G x : ℝ) * Real.log x - restrictedTheta G x ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x := by
  classical
  let primes := Nat.primesLE ⌊x⌋₊
  let selected := primes.filter (fun p => p ∈ (fun a : ℕ+ => (a : ℕ)) '' G)
  let deficit (p : ℕ) := Real.log x - Real.log (p : ℝ)
  have hnonneg (p : ℕ) (hp : p ∈ primes) : 0 ≤ deficit p := by
    obtain ⟨hpx, hpprime⟩ := Nat.mem_primesLE.mp hp
    have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hpprime.pos
    have hle : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr hpx).trans (Nat.floor_le (by linarith))
    exact sub_nonneg.mpr (Real.log_le_log hpos hle)
  have hsub : selected ⊆ primes := filter_subset _ _
  have hsum (s : Finset ℕ) :
      ∑ p ∈ s, deficit p = (s.card : ℝ) * Real.log x - ∑ p ∈ s, Real.log (p : ℝ) := by
    simp [deficit, sum_sub_distrib, nsmul_eq_mul]
  have hzero := sum_nonneg (fun p hp => hnonneg p (hsub hp))
  have hbound : ∑ p ∈ selected, deficit p ≤ ∑ p ∈ primes, deficit p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)
  rw [hsum] at hzero
  rw [hsum, hsum] at hbound
  rw [Chebyshev.theta_eq_sum_primesLE]
  change 0 ≤ (selected.card : ℝ) * Real.log x - ∑ p ∈ selected, Real.log (p : ℝ) ∧
    (selected.card : ℝ) * Real.log x - ∑ p ∈ selected, Real.log (p : ℝ) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - ∑ p ∈ primes, Real.log (p : ℝ)
  simpa only [primes, Nat.primesLE_card_eq_primeCounting] using And.intro hzero hbound

private theorem prime_ratio_bounds (G : Set ℕ+) (x : ℝ) :
    0 ≤ (primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
    (primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 1 := by
  have hcard : primeCount G x ≤ Nat.primeCounting ⌊x⌋₊ := by
    classical
    rw [primeCount, ← Nat.primesLE_card_eq_primeCounting]
    exact card_filter_le _ _
  exact ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.mpr hcard) (by positivity)⟩

/-- The error from replacing the normalized weighted prime sum by the prime proportion
has a bound independent of the subset. -/
theorem prime_ratio_sub_theta_le (G : Set ℕ+) {x : ℝ} (hx : 2 ≤ x) :
    |(primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) - restrictedTheta G x / x| ≤
      |1 - (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x| +
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x) / x := by
  let π : ℝ := Nat.primeCounting ⌊x⌋₊
  let q : ℝ := primeCount G x
  let θ := restrictedTheta G x
  have hxpos : 0 < x := by linarith
  have hπ : 0 < π := by
    have hfloor : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr
      (by exact_mod_cast hx)
    apply Nat.cast_pos.mpr
    exact Nat.pos_of_ne_zero (fun h => (by omega : ¬ ⌊x⌋₊ ≤ 1)
      (Nat.primeCounting_eq_zero_iff.mp h))
  have hsplit :
      q / π - θ / x = q / π * (1 - π * Real.log x / x) + (q * Real.log x - θ) / x := by
    field_simp [hπ.ne', hxpos.ne']
    ring
  change |q / π - θ / x| ≤ |1 - π * Real.log x / x| +
    (π * Real.log x - Chebyshev.theta x) / x
  obtain ⟨hzero, hfull⟩ := prime_log_deficit G hx
  obtain ⟨hq0, hq1⟩ := prime_ratio_bounds G x
  rw [hsplit]
  calc
    _ ≤ |q / π * (1 - π * Real.log x / x)| + |(q * Real.log x - θ) / x| := abs_add_le _ _
    _ ≤ |1 - π * Real.log x / x| + (π * Real.log x - Chebyshev.theta x) / x := by
      rw [abs_mul, abs_of_nonneg hq0, abs_of_nonneg (div_nonneg hzero hxpos.le)]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hq1)
        (div_le_div_of_nonneg_right hfull hxpos.le)

/-- The two PNT normalizations and a uniform weighted estimate give the exact
all-set endpoint, with the model's finite-defect and largest-exception cutoff. -/
theorem uniformComparison_of_weighted_of_tendsto
    (hweighted : UniformWeightedComparison)
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1))
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1)) :
    UniformComparison := by
  have herror : Tendsto (fun x : ℝ => |1 - (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x| +
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, zero_add, ← sub_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hπ).abs.add (hπ.sub hθ)
  intro K ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hevent : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧
      ∀ G : Set ℕ+, (∃ h : FiniteDefect G, cutoff G h ≤ K) →
        |(primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) - (count G x : ℝ) / x| < ε := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hweighted K (ε / 2) hhalf,
      (tendsto_order.mp herror).2 (ε / 2) hhalf] with x hx hw he
    refine ⟨hx, fun G hG => ?_⟩
    have hxpos : 0 < x := by linarith
    have ht := (finite_cutoff_iff_tail G K).mp hG
    have hweighted' : |restrictedTheta G x / x - (count G x : ℝ) / x| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
      exact hw G ht
    have hnorm := (prime_ratio_sub_theta_le G hx).trans_lt he
    exact (abs_sub_le _ (restrictedTheta G x / x) _).trans_lt (by linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hevent
  exact ⟨X, (hX X le_rfl).1, fun x hx => (hX x hx).2⟩

private theorem mem_positive_nat_image_univ {p : ℕ} (hp : 0 < p) :
    p ∈ (fun a : ℕ+ => (a : ℕ)) '' (Set.univ : Set ℕ+) :=
  ⟨⟨p, hp⟩, Set.mem_univ _, rfl⟩

private theorem theta_univ_eq (x : ℝ) : restrictedTheta Set.univ x = Chebyshev.theta x := by
  classical
  rw [restrictedTheta, Chebyshev.theta_eq_sum_primesLE, filter_eq_self.mpr]
  intro p hp
  exact mem_positive_nat_image_univ (Nat.mem_primesLE.mp hp).2.pos

private theorem count_univ_eq (x : ℝ) : count Set.univ x = ⌊x⌋₊ := by
  classical
  rw [count, filter_eq_self.mpr]
  · simp
  · intro p hp
    exact mem_positive_nat_image_univ (mem_Icc.mp hp).1

/-- The weighted assertion already contains the Chebyshev PNT by taking the full set. -/
private theorem theta_normalized_of_weighted (hweighted : UniformWeightedComparison) :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have ht : TailInvariant Set.univ 0 := by intro a _; simp
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.theta x - ⌊x⌋₊) / x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hweighted 0 (ε / 2) (half_pos hε)] with x hx hw
    have h := hw Set.univ ht
    rw [theta_univ_eq, count_univ_eq] at h
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx]
    exact ((div_le_iff₀ hx).mpr h).trans_lt (by linarith)
  have hfloor := tendsto_nat_floor_div_atTop (R := ℝ)
  have hlimit := hdiff.add hfloor
  simp only [zero_add] at hlimit
  apply hlimit.congr'
  filter_upwards with x
  rw [sub_div, sub_add_cancel]

/-- Mathlib's global Chebyshev error bound gives the counting normalization from
the Chebyshev normalization. -/
private theorem prime_count_normalized
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have h := Chebyshev.primeCounting_sub_theta_div_log_isBigO.mul
    (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x / x) atTop)
  have hmodel : Tendsto (fun x : ℝ => (x / Real.log x ^ 2) * (Real.log x / x)) atTop (𝓝 0) := by
    apply (Real.tendsto_log_atTop.const_div_atTop (1 : ℝ)).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    field_simp [(Real.log_pos hx).ne', (by linarith : x ≠ 0)]
  have herror := h.trans_tendsto hmodel
  have hlimit := herror.add hθ
  simp only [zero_add] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  field_simp [(Real.log_pos hx).ne', (by linarith : x ≠ 0)]
  ring

/-- Exact Problem 14.4 endpoint from the uniform weighted estimate alone. -/
theorem uniformComparison_of_weighted (hweighted : UniformWeightedComparison) :
    UniformComparison := by
  have hθ := theta_normalized_of_weighted hweighted
  exact uniformComparison_of_weighted_of_tendsto hweighted hθ (prime_count_normalized hθ)

/-- Set-independent inputs and error budget for the finite smoothing inequality.
At each sufficiently large endpoint, the same depth works for every shift in the window.
The residue covers, the odd-prime class bound and the averaged short-interval bound
must jointly meet the displayed budget. -/
def SmoothingInputs : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ (n H : ℕ) (δ B S : ℝ) (R : ℕ → Finset ℕ),
      0 < H ∧ 0 ≤ B ∧
      (∀ c ∈ Ioc 0 H, ∀ a : ℕ+, a ∈ exceptional n c → (a : ℕ) % 2 ^ n ∈ R c) ∧
      (∀ c ∈ Ioc 0 H, ((R c).card : ℝ) ≤ δ * (2 ^ n : ℕ)) ∧
      (∀ c ∈ Ioc 0 H, ∀ r ∈ R c, oddPrimeClassWeight ⌊x⌋₊ (2 ^ n) r ≤ B) ∧
      shortIntervalError ⌊x⌋₊ H ≤ S ∧
      ((min ⌊x⌋₊ (2 ^ n * K) : ℕ) : ℝ) * Real.log x +
        (Real.log 2 + δ * (2 ^ n : ℕ) * B) + (S + H * Real.log x) ≤ ε * x

/-- Apply the finite smoothing estimate and then remove the prime weights. -/
theorem uniformComparison_of_smoothing (hinputs : SmoothingInputs) : UniformComparison := by
  apply uniformComparison_of_weighted
  intro K ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinputs K ε hε] with x hx hin
  obtain ⟨n, H, δ, B, S, R, hH, hB, hcover, hcard, hclass, hshort, hbudget⟩ := hin
  intro G ht
  exact (weighted_prime_comparison hx hH R hB hcover hcard hclass hshort G ht).trans hbudget

end PetojevicTamura
