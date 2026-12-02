/- GID: D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling
   generality: I
   mirror-B: D5/B/S3/Arith/Robin/Primorial/SquareIndexThetaSampling
   mirror-E: none(waiver:general-asymptotic-analysis)
   anchors: []
   utility: none
   digest: Transfer one-sided Chebyshev bounds from the square-indexed primes to all real cutoffs. -/
import D5.S3.Arith.Robin.EulerLayerRootCorrection
import Mathlib.Data.Nat.Sqrt

/-! Bounds for the Chebyshev error on the square-indexed primes. -/

open Filter Set
open scoped BigOperators Interval Topology

namespace D5.S3.Arith.Robin.PrimorialRobinSlope

noncomputable section

set_option autoImplicit false

/-- The j²-th prime, with the first prime indexed by one. -/
def squareIndexPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j ^ 2 - 1)

theorem primeCounting_squareIndexPrime {j : ℕ} (hj : 0 < j) :
    Nat.primeCounting (squareIndexPrime j) = j ^ 2 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (j ^ 2 - 1) + 1) = j ^ 2
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  have hsq : 0 < j ^ 2 := by positivity
  omega

private theorem theta_sub_le_prime_count {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) ≤
      ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * Real.log (b : ℝ) := by
  have hsub := Nat.primesLE_mono hab
  have hsum :
      (∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (p : ℝ)) +
        ∑ p ∈ Nat.primesLE a, Real.log (p : ℝ) =
          ∑ p ∈ Nat.primesLE b, Real.log (p : ℝ) := Finset.sum_sdiff hsub
  rw [Chebyshev.theta_eq_sum_primesLE_log b, Chebyshev.theta_eq_sum_primesLE_log a]
  calc
    _ = ∑ p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (p : ℝ) := by
      linarith only [hsum]
    _ ≤ ∑ _p ∈ (Nat.primesLE b \ Nat.primesLE a), Real.log (b : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
      exact Real.log_le_log (by exact_mod_cast hmem.2.pos) (by exact_mod_cast hmem.1)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- At a positive excursion one may move to the preceding square-index prime.
The loss charges only the omitted prime logarithms. -/
theorem theta_signed_error_le_preceding_squareIndex {x : ℕ} (hx : 2 ≤ x) :
    let j := (Nat.primeCounting x).sqrt
    let p := squareIndexPrime j
    0 < j ∧ p ≤ x ∧
      Chebyshev.theta (x : ℝ) - x - (2 * (j : ℝ)) * Real.log (x : ℝ) ≤
        Chebyshev.theta (p : ℝ) - p := by
  dsimp only
  let k := Nat.primeCounting x
  let j := k.sqrt
  let p := squareIndexPrime j
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    have hxle := Nat.primeCounting_eq_zero_iff.mp h
    omega
  have hj : 0 < j := Nat.le_sqrt'.2 (by norm_num; omega : 1 ^ 2 ≤ k)
  have hlow : j ^ 2 ≤ k := Nat.sqrt_le' k
  have hp : p ≤ x := by
    apply Nat.lt_succ_iff.mp
    change Nat.nth Nat.Prime (j ^ 2 - 1) < x + 1
    apply Nat.nth_lt_of_lt_count
    change j ^ 2 - 1 < k
    have hj2 : 0 < j ^ 2 := by positivity
    omega
  have hdiff : Nat.primeCounting x - Nat.primeCounting p ≤ 2 * j := by
    rw [primeCounting_squareIndexPrime hj]
    change k - j ^ 2 ≤ 2 * j
    have h := Nat.sqrt_le_add k
    change k ≤ j * j + j + j at h
    rw [pow_two]
    omega
  have hθ := theta_sub_le_prime_count hp
  have hweight : ((Nat.primeCounting x - Nat.primeCounting p : ℕ) : ℝ) *
      Real.log (x : ℝ) ≤ (2 * (j : ℝ)) * Real.log (x : ℝ) := by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast hdiff
    · exact Real.log_natCast_nonneg x
  refine ⟨hj, hp, ?_⟩
  have hp' : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hp
  linarith only [hθ, hweight, hp']

/-- At a negative excursion one may move to the following square-index
prime provided it has been reached by the count at twice the cutoff. -/
theorem theta_signed_error_le_following_squareIndex {x : ℕ}
    (hreach : ((Nat.primeCounting x).sqrt + 1) ^ 2 ≤ Nat.primeCounting (2 * x)) :
    let j := (Nat.primeCounting x).sqrt
    let p := squareIndexPrime (j + 1)
    x < p ∧ p ≤ 2 * x ∧
      (x : ℝ) - Chebyshev.theta (x : ℝ) -
          (2 * (j : ℝ) + 1) * Real.log ((2 * x : ℕ) : ℝ) ≤
        (p : ℝ) - Chebyshev.theta (p : ℝ) := by
  dsimp only
  let k := Nat.primeCounting x
  let j := k.sqrt
  let p := squareIndexPrime (j + 1)
  have hsmall : j ^ 2 ≤ k := Nat.sqrt_le' k
  have hlarge : k < (j + 1) ^ 2 := Nat.lt_succ_sqrt' k
  have hp_gt : x < p := by
    change x + 1 ≤ Nat.nth Nat.Prime ((j + 1) ^ 2 - 1)
    apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1
    change k ≤ (j + 1) ^ 2 - 1
    omega
  have hp_le : p ≤ 2 * x := by
    apply Nat.lt_succ_iff.mp
    change Nat.nth Nat.Prime ((j + 1) ^ 2 - 1) < 2 * x + 1
    apply Nat.nth_lt_of_lt_count
    change ((j + 1) ^ 2 - 1) < Nat.primeCounting (2 * x)
    change (j + 1) ^ 2 ≤ Nat.primeCounting (2 * x) at hreach
    omega
  have hdiff : Nat.primeCounting p - Nat.primeCounting x ≤ 2 * j + 1 := by
    change Nat.primeCounting (squareIndexPrime (j + 1)) - k ≤ 2 * j + 1
    rw [primeCounting_squareIndexPrime (by omega : 0 < j + 1)]
    have hs : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    omega
  have hθ := theta_sub_le_prime_count hp_gt.le
  have hweight : ((Nat.primeCounting p - Nat.primeCounting x : ℕ) : ℝ) *
      Real.log (p : ℝ) ≤ (2 * (j : ℝ) + 1) * Real.log ((2 * x : ℕ) : ℝ) := by
    apply mul_le_mul
    · exact_mod_cast hdiff
    · exact Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hp_gt)) (by exact_mod_cast hp_le)
    · exact Real.log_natCast_nonneg p
    · positivity
  refine ⟨hp_gt, hp_le, ?_⟩
  have hp' : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
  linarith only [hθ, hweight, hp']

/-- Eventually the next square-index prime after a cutoff has already
appeared by twice the cutoff. The proof uses a dyadic theta increment. -/
theorem eventually_following_squareIndex_reached :
    ∀ᶠ x : ℕ in atTop,
      ((Nat.primeCounting x).sqrt + 1) ^ 2 ≤ Nat.primeCounting (2 * x) := by
  have htheta := EulerLayerRootCorrection.prime_number_limits.2
  have hband : ∀ᶠ y : ℝ in atTop,
      (7 / 8 : ℝ) < Chebyshev.theta y / y ∧
      Chebyshev.theta y / y < (9 / 8 : ℝ) :=
    ((tendsto_order.1 htheta).1 _ (by norm_num)).and
      ((tendsto_order.1 htheta).2 _ (by norm_num))
  have hlog : Tendsto (fun y : ℝ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).tendsto_div_nhds_zero
  have hlogBound : ∀ᶠ y : ℝ in atTop, Real.log y / Real.sqrt y < (1 / 40 : ℝ) :=
    (tendsto_order.1 hlog).2 _ (by norm_num)
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdouble : Tendsto (fun x : ℕ => ((2 * x : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hcast.eventually hband,
    hdouble.eventually hband, hdouble.eventually hlogBound] with x hx hxθ h2xθ h2log
  let j := (Nat.primeCounting x).sqrt
  let X : ℝ := x
  let Y : ℝ := (2 * x : ℕ)
  have hX : 1 ≤ X := by
    change (1 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hY : Y = 2 * X := by simp [X, Y]
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hθX : Chebyshev.theta X < (9 / 8 : ℝ) * X :=
    (div_lt_iff₀ hXpos).mp hxθ.2
  have hθY : (7 / 8 : ℝ) * Y < Chebyshev.theta Y :=
    (lt_div_iff₀ hYpos).mp h2xθ.1
  have hmass : X / 2 < Chebyshev.theta Y - Chebyshev.theta X := by
    linarith only [hθX, hθY, hY, hX]
  have hpi : Nat.primeCounting x ≤ x + 1 := Nat.count_le Nat.Prime
  have hj : j ^ 2 ≤ x + 1 := (Nat.sqrt_le' _).trans hpi
  have hjReal : (j : ℝ) ^ 2 ≤ X + 1 := by
    change (j : ℝ) ^ 2 ≤ (x : ℝ) + 1
    exact_mod_cast hj
  have hsX : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt hXpos.le
  have hsY : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hsLower : 1 ≤ Real.sqrt X := by
    simpa using Real.sqrt_le_sqrt hX
  have hjSqrt : (j : ℝ) ≤ 2 * Real.sqrt X := by
    by_contra! h
    have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt X)
      (Nat.cast_nonneg j)).2 h
    nlinarith only [hsq, hjReal, hsX, hX]
  have hYSqrt : Real.sqrt Y ≤ 2 * Real.sqrt X := by
    by_contra! h
    have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt X)
      (Real.sqrt_nonneg Y)).2 h
    nlinarith only [hsq, hY, hsX, hsY, hX]
  have hlogY : Real.log Y ≤ Real.sqrt X / 20 :=
    ((div_lt_iff₀ (Real.sqrt_pos.2 hYpos)).mp h2log).le.trans (by linarith only [hYSqrt])
  have hlogYnonneg : 0 ≤ Real.log Y := Real.log_nonneg (by linarith only [hY, hX])
  have hloss : (2 * (j : ℝ) + 1) * Real.log Y ≤ X / 4 := calc
    _ ≤ (5 * Real.sqrt X) * (Real.sqrt X / 20) :=
      mul_le_mul (by linarith only [hjSqrt, hsLower]) hlogY hlogYnonneg (by positivity)
    _ = _ := by nlinarith only [hsX]
  by_contra! hfail
  have hj2 : j ^ 2 ≤ Nat.primeCounting x := Nat.sqrt_le' _
  have hdiff : Nat.primeCounting (2 * x) - Nat.primeCounting x ≤ 2 * j + 1 := by
    have hexpand : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
    change Nat.primeCounting (2 * x) < (j + 1) ^ 2 at hfail
    omega
  have hdiffReal : ((Nat.primeCounting (2 * x) - Nat.primeCounting x : ℕ) : ℝ) ≤
      2 * (j : ℝ) + 1 := by exact_mod_cast hdiff
  have hNat : x ≤ 2 * x := by omega
  have hupper := (theta_sub_le_prime_count hNat).trans
    ((mul_le_mul_of_nonneg_right hdiffReal hlogYnonneg).trans hloss)
  linarith only [hmass, hupper, hX]

/-- The signed order of magnitude of the Chebyshev error at the sampled primes. -/
def SampledThetaBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    let p := (squareIndexPrime j : ℝ)
    η * (Chebyshev.theta p - p) ≤ C * (Real.sqrt p * Real.log p ^ 2)

theorem squareIndexPrime_tendsto : Tendsto squareIndexPrime atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (max n 1)] with j hj
  have h := Nat.add_two_le_nth_prime (j ^ 2 - 1)
  have hj1 : 1 ≤ j := (le_max_right n 1).trans hj
  have hj2 : j ≤ j ^ 2 := by nlinarith
  change j ^ 2 - 1 + 2 ≤ squareIndexPrime j at h
  omega

def thetaScale (x : ℝ) : ℝ := Real.sqrt x * Real.log x ^ 2

private theorem thetaScale_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    thetaScale x ≤ thetaScale y := by
  unfold thetaScale
  exact mul_le_mul (Real.sqrt_le_sqrt hxy)
    (pow_le_pow_left₀ (Real.log_nonneg hx)
      (Real.log_le_log (zero_lt_one.trans_le hx) hxy) 2)
    (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem thetaScale_double {x : ℝ} (hx : 2 ≤ x) :
    thetaScale (2 * x) ≤ 8 * thetaScale x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (show x ≠ 0 by linarith)]
    linarith only [Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hx]
  have hs : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_right
      (by simpa using (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)))
      (Real.sqrt_nonneg x)
  unfold thetaScale
  calc
    _ ≤ (2 * Real.sqrt x) * (2 * Real.log x) ^ 2 :=
      mul_le_mul hs (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem primeCounting_sqrt_bound {x : ℕ} (hx : 1 ≤ x) :
    ((Nat.primeCounting x).sqrt : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
  have hj : (Nat.primeCounting x).sqrt ^ 2 ≤ x + 1 :=
    (Nat.sqrt_le' _).trans (Nat.count_le Nat.Prime)
  have hj' : ((Nat.primeCounting x).sqrt : ℝ) ^ 2 ≤ (x : ℝ) + 1 := by
    exact_mod_cast hj
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ x by positivity)
  by_contra! h
  have hsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt (x : ℝ))
    (Nat.cast_nonneg (Nat.primeCounting x).sqrt)).2 h
  nlinarith only [hsq, hj', hs, hx']

private theorem primeCounting_sqrt_tendsto :
    Tendsto (fun x : ℕ => (Nat.primeCounting x).sqrt) atTop atTop := by
  refine tendsto_atTop.2 fun b =>
    (Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (b ^ 2))).mono ?_
  intro x hx
  exact Nat.le_sqrt'.2 hx

/-- Square-index control implies the same signed pointwise order of magnitude
of the Chebyshev theta error at all sufficiently large natural arguments. -/
theorem sampledThetaBound_natural {η : ℝ} (hη : η = 1 ∨ η = -1)
    (h : SampledThetaBound η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      η * (Chebyshev.theta (x : ℝ) - x) ≤ C * thetaScale (x : ℝ) := by
  obtain ⟨C, hC, hCbound⟩ := h
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hnext : Tendsto (fun x : ℕ => (Nat.primeCounting x).sqrt + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => (tendsto_atTop.1 primeCounting_sqrt_tendsto b).mono ?_
    intro x hb
    exact hb.trans (Nat.le_succ _)
  refine ⟨8 * C + 10, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog,
    primeCounting_sqrt_tendsto.eventually hCbound,
    hnext.eventually hCbound, eventually_following_squareIndex_reached]
    with x hx hlogX hprev hnext hreach
  let j := (Nat.primeCounting x).sqrt
  let X : ℝ := x
  have hX : 2 ≤ X := by
    change (2 : ℝ) ≤ (x : ℝ)
    exact_mod_cast hx
  have hlog : 1 ≤ Real.log X := hlogX
  have hj : (j : ℝ) ≤ 2 * Real.sqrt X := primeCounting_sqrt_bound (by omega)
  have hs : 1 ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt (show 1 ≤ X by linarith)
  have hlogs : Real.log X ≤ Real.log X ^ 2 := by nlinarith only [hlog]
  have hnonneg : 0 ≤ thetaScale X := by unfold thetaScale; positivity
  rcases hη with rfl | rfl
  · obtain ⟨_, hp, htransfer⟩ := theta_signed_error_le_preceding_squareIndex hx
    let p := squareIndexPrime j
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime (j ^ 2 - 1)).one_lt.le
    have hpX : (p : ℝ) ≤ X := by
      change (p : ℝ) ≤ (x : ℝ)
      exact_mod_cast hp
    have hscale := thetaScale_mono hp1 hpX
    have hsamp : Chebyshev.theta (p : ℝ) - p ≤ C * thetaScale (p : ℝ) := by
      simpa only [one_mul, thetaScale, p, j] using hprev
    have hterm := hsamp.trans (mul_le_mul_of_nonneg_left hscale hC)
    have hloss : (2 * (j : ℝ)) * Real.log X ≤ 4 * thetaScale X := calc
      _ ≤ (4 * Real.sqrt X) * Real.log X ^ 2 :=
        mul_le_mul (by linarith only [hj]) hlogs (by linarith) (by positivity)
      _ = _ := by unfold thetaScale; ring
    change 1 * (Chebyshev.theta X - X) ≤ (8 * C + 10) * thetaScale X
    change Chebyshev.theta X - X - (2 * (j : ℝ)) * Real.log X ≤
      Chebyshev.theta (p : ℝ) - p at htransfer
    nlinarith only [htransfer, hterm, hloss, mul_nonneg hC hnonneg, hnonneg]
  · obtain ⟨_, hp, htransfer⟩ := theta_signed_error_le_following_squareIndex hreach
    let p := squareIndexPrime (j + 1)
    have hp1 : (1 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_nth_prime ((j + 1) ^ 2 - 1)).one_lt.le
    have hpX : (p : ℝ) ≤ 2 * X := by
      change (p : ℝ) ≤ 2 * (x : ℝ)
      exact_mod_cast hp
    have hscale := (thetaScale_mono hp1 hpX).trans (thetaScale_double hX)
    have hsamp : (p : ℝ) - Chebyshev.theta (p : ℝ) ≤ C * thetaScale (p : ℝ) := by
      simpa only [neg_mul, one_mul, neg_sub, thetaScale, p, j] using hnext
    have hterm := hsamp.trans (mul_le_mul_of_nonneg_left hscale hC)
    have hlog2 : Real.log (2 * X) ≤ 2 * Real.log X ^ 2 := by
      rw [Real.log_mul (by norm_num) (show X ≠ 0 by linarith)]
      linarith only [hlogs, Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hX]
    have hloss : (2 * (j : ℝ) + 1) * Real.log (2 * X) ≤ 10 * thetaScale X := calc
      _ ≤ (5 * Real.sqrt X) * (2 * Real.log X ^ 2) :=
        mul_le_mul (by linarith only [hj, hs]) hlog2
          (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by unfold thetaScale; ring
    have hcast : ((2 * x : ℕ) : ℝ) = 2 * X := by simp [X]
    rw [hcast] at htransfer
    change X - Chebyshev.theta X -
      (2 * (j : ℝ) + 1) * Real.log (2 * X) ≤
      (p : ℝ) - Chebyshev.theta (p : ℝ) at htransfer
    change (-1) * (Chebyshev.theta X - X) ≤ (8 * C + 10) * thetaScale X
    linarith only [htransfer, hterm, hloss]

theorem sampledThetaBound_realPsi {η : ℝ} (hη : η = 1 ∨ η = -1)
    (h : SampledThetaBound η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      η * (Chebyshev.psi x - x) ≤ C * thetaScale x := by
  obtain ⟨C, hC, hnat⟩ := sampledThetaBound_natural hη h
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hηabs : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hfloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  refine ⟨C + |B| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hfloor.eventually (eventually_ge_atTop (1 : ℕ)), hfloor.eventually hnat]
    with x hx hlog hn hbound
  let n := ⌊x⌋₊
  have hn1 : (1 : ℝ) ≤ n := by
    change (1 : ℝ) ≤ (⌊x⌋₊ : ℝ)
    exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hgap : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have htheta : Chebyshev.theta x = Chebyshev.theta (n : ℝ) :=
    Chebyshev.theta_eq_theta_coe_floor x
  have htail0 : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have htail : Chebyshev.psi x - Chebyshev.theta x ≤ |B| * Real.sqrt x :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg x))
  have hdiff : |(Chebyshev.psi x - x) - (Chebyshev.theta (n : ℝ) - n)| ≤
      |B| * Real.sqrt x + 1 := by
    rw [← htheta, show (Chebyshev.psi x - x) - (Chebyshev.theta x - (n : ℝ)) =
        (Chebyshev.psi x - Chebyshev.theta x) + ((n : ℝ) - x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg htail0, abs_of_nonpos (sub_nonpos.mpr hnx)]
    linarith only [htail, hgap]
  have hsign :
      η * (Chebyshev.psi x - x) - η * (Chebyshev.theta (n : ℝ) - n) ≤
        |B| * Real.sqrt x + 1 := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hηabs, one_mul]
  have hsamp := hbound.trans (mul_le_mul_of_nonneg_left (thetaScale_mono hn1 hnx) hC)
  have hS : Real.sqrt x ≤ thetaScale x := by
    unfold thetaScale
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show 1 ≤ Real.log x ^ 2 by nlinarith only [hlog])
        (Real.sqrt_nonneg x)
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hBbound := mul_le_mul_of_nonneg_left hS (abs_nonneg B)
  have h1bound := hs1.trans hS
  linarith only [hsign, hsamp, hBbound, h1bound]

end

end D5.S3.Arith.Robin.PrimorialRobinSlope
