/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadeBounds
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Uniform CTLN cascade resolvent bounds and exact integer padding. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeCoordinateBounds
import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
A row bound controls the resolvent at large shifts. Together with the
bounded-shift estimates, it gives a uniform bound for the weighted scalar
in the padded quotient. The exponential size estimates give integer
padding of every target size above the stated threshold.
-/

namespace CtlnCascadeRowWeightBounds
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade

open private base tower hit from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

private theorem hit_zero_or_one {k : ℕ} (a j : CoreIndex k) :
    hit a j = 0 ∨ hit a j = 1 := by
  by_cases h : j = a
  · exact Or.inr (by simp [hit, h])
  · exact Or.inl (by simp [hit, h])

private theorem hit_add_zero_or_one {k : ℕ} {a b j : CoreIndex k} (hab : a ≠ b) :
    hit a j + hit b j = 0 ∨ hit a j + hit b j = 1 := by
  by_cases h : j = a
  · subst j
    exact Or.inr (by simp [hit, hab])
  · simpa only [hit, ite_eq_right h, zero_add] using hit_zero_or_one b j

private theorem nodeA_ne_nodeP (k ℓ : ℕ) : nodeA k ℓ ≠ nodeP k ℓ := by
  by_cases h : 2 ≤ ℓ ∧ ℓ < k
  · simp [nodeA, nodeP, h, tower]
  · simp [nodeA, nodeP, h, nodeFour, nodeThree, base]

/-- Every entry of the cascade non-edge matrix is zero or one. -/
theorem nonedge_zero_or_one (k : ℕ) (i j : CoreIndex k) :
    nonedge k i j = 0 ∨ nonedge k i j = 1 := by
  rcases i with ⟨⟩ | (i | ⟨i, q⟩)
  · simpa only [nonedge, Matrix.of_apply] using
      hit_add_zero_or_one (j := j) (nodeA_ne_nodeP k (k - 1))
  · fin_cases i
    · simpa [nonedge] using hit_zero_or_one (hub k) j
    · simpa [nonedge] using hit_zero_or_one (nodeTwo k) j
    · simpa [nonedge] using
        hit_add_zero_or_one (j := j) (show hub k ≠ nodeOne k by simp [hub, nodeOne, base])
    · simpa [nonedge] using hit_zero_or_one (nodeFive k) j
    · simpa [nonedge] using
        hit_add_zero_or_one (j := j) (show nodeOne k ≠ nodeFive k by simp [nodeOne, nodeFive, base])
  · fin_cases q
    · simpa [nonedge] using hit_zero_or_one (nodeTwo k) j
    · simpa [nonedge] using hit_add_zero_or_one (j := j) (nodeA_ne_nodeP k (i.val + 1))
    · simpa [nonedge] using hit_zero_or_one (tower k i 1) j

/-- A cascade entry is bounded by its column weight plus the hub indicator. -/
private theorem cascadeT_entry_norm_le (k : ℕ) (_hk : 3 ≤ k) (i j : CoreIndex k) :
    ‖cascadeT k i j‖ ≤ (weight k j : ℝ) + (if j = hub k then 1 else 0) := by
  have hweight : ‖nonedge k i j * (weight k j : ℂ)‖ ≤ (weight k j : ℝ) := by
    rcases nonedge_zero_or_one k i j with h | h
    · rw [h, zero_mul, norm_zero]
      exact Nat.cast_nonneg _
    · rw [h, one_mul, Complex.norm_natCast]
  have hhub : ‖hit (hub k) j‖ = (if j = hub k then 1 else 0 : ℝ) := by
    by_cases h : j = hub k <;> simp [hit, h]
  calc
    ‖cascadeT k i j‖ ≤ ‖nonedge k i j * (weight k j : ℂ)‖ + ‖hit (hub k) j‖ :=
      norm_sub_le _ _
    _ ≤ (weight k j : ℝ) + (if j = hub k then 1 else 0) := by
      rw [← hhub]
      exact add_le_add hweight le_rfl

/-- With `S` the total natural-valued weight, every row has sum of norms at most `S + 1`. -/
private theorem cascadeT_row_norm_sum_le (k : ℕ) (hk : 3 ≤ k) (i : CoreIndex k) :
    (∑ j : CoreIndex k, ‖cascadeT k i j‖) ≤
      ((∑ j : CoreIndex k, weight k j : ℕ) : ℝ) + 1 := by
  calc
    _ ≤ ∑ j : CoreIndex k, ((weight k j : ℝ) + (if j = hub k then 1 else 0)) :=
      Finset.sum_le_sum (fun j _ => cascadeT_entry_norm_le k hk i j)
    _ = _ := by simp [Finset.sum_add_distrib, Nat.cast_sum]

end CtlnCascadeRowWeightBounds

namespace CtlnLargeRadiusResolvent
open Matrix

/-- A solution of the shifted system with right-hand side one is bounded by
`2 / ‖t‖` in every coordinate when `‖t‖` is at least twice the row-sum bound. -/
private theorem norm_mul_norm_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (z : ι → ℂ) (t : ℂ) (D : ℝ)
    (hsolve : (t • (1 : Matrix ι ι ℂ) - T) *ᵥ z = (1 : ι → ℂ))
    (hrows : ∀ i, (∑ j, ‖T i j‖) ≤ D)
    (hradius : 2 * D ≤ ‖t‖) (ht : 0 < ‖t‖) (i : ι) :
    ‖t‖ * ‖z i‖ ≤ 2 := by
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖z j‖)
    ⟨i, Finset.mem_univ i⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsolve
  have hcoord := congrFun hsolve k
  change t * z k - (T *ᵥ z) k = 1 at hcoord
  have hrow : ‖(T *ᵥ z) k‖ ≤ D * ‖z k‖ := by
    unfold Matrix.mulVec dotProduct
    calc
      ‖∑ j, T k j * z j‖ ≤ ∑ j, ‖T k j * z j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖T k j‖ * ‖z k‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j, ‖T k j‖) * ‖z k‖ := Finset.sum_mul .. |>.symm
      _ ≤ D * ‖z k‖ := mul_le_mul_of_nonneg_right (hrows k) (norm_nonneg _)
  have hmaxRow : ‖t‖ * ‖z k‖ ≤ 1 + D * ‖z k‖ := by
    calc
      ‖t‖ * ‖z k‖ = ‖t * z k‖ := (norm_mul _ _).symm
      _ = ‖1 + (T *ᵥ z) k‖ := congrArg (fun x : ℂ => ‖x‖) (sub_eq_iff_eq_add.mp hcoord)
      _ ≤ ‖(1 : ℂ)‖ + ‖(T *ᵥ z) k‖ := norm_add_le _ _
      _ ≤ 1 + D * ‖z k‖ := by
        simpa only [norm_one, add_comm] using add_le_add_left hrow 1
  have hscaledRadius := mul_le_mul_of_nonneg_right hradius (norm_nonneg (z k))
  calc
    ‖t‖ * ‖z i‖ ≤ ‖t‖ * ‖z k‖ :=
      mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) ht.le
    _ ≤ 2 := by linarith only [hmaxRow, hscaledRadius]

end CtlnLargeRadiusResolvent

namespace CtlnCascadeUniformResolvent
open Matrix
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade
  (CoreIndex Nonhub R M W₀ U weight cascadeT cascadeShift cascadeP cascade_charpoly)

/-- The radius covers twice the row-sum bound obtained from the total core weight. -/
private theorem two_mul_weight_sum_add_one_le (k : ℕ) (hk : 3 ≤ k) :
    2 * (((∑ i : CoreIndex k, weight k i : ℕ) : ℝ) + 1) ≤
      16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ) := by
  classical
  let u := U k (k - 1)
  have hk₁ : 1 ≤ k := by omega
  have hR : 1 ≤ R := by norm_num [R]
  have hM : 1 ≤ M k := by
    unfold M
    exact one_le_pow₀ hR
  have hW : 1 ≤ W₀ k := by
    unfold W₀
    exact one_le_mul_of_one_le_of_one_le hR (Nat.lcmUpto_pos _)
  have hbase : M k * W₀ k ≤ u := by
    change M k * W₀ k ≤ (M k * W₀ k) * R ^ (k - 1 - 1)
    exact le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hR)
  have hMle : M k ≤ u := (le_mul_of_one_le_right (Nat.zero_le _) hW).trans hbase
  have hWle : W₀ k ≤ u := (le_mul_of_one_le_left (Nat.zero_le _) hM).trans hbase
  have hu : 1 ≤ u := hM.trans hMle
  have hkU : u ≤ k * u := le_mul_of_one_le_left (Nat.zero_le _) hk₁
  have hU (j : ℕ) (hj : j ≤ k - 1) : U k j ≤ u := by
    change M k * W₀ k * R ^ (j - 1) ≤ M k * W₀ k * R ^ (k - 1 - 1)
    exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hR (by omega))
  have hweight (i : CoreIndex k) : weight k i ≤ k * u := by
    rcases i with ⟨⟩ | (i | ⟨j, q⟩)
    · exact hu.trans hkU
    · by_cases hOne : i = 1
      · simpa only [weight, ite_eq_left hOne] using hMle.trans hkU
      by_cases hThree : i = 3
      · simp only [weight, ite_eq_right hOne, ite_eq_left hThree]
        calc
          (k * M k - 1) * W₀ k ≤ (k * M k) * W₀ k :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = k * (M k * W₀ k) := Nat.mul_assoc _ _ _
          _ ≤ k * u := Nat.mul_le_mul_left _ hbase
      by_cases hFour : i = 4
      · simpa only [weight, ite_eq_right hOne, ite_eq_right hThree, ite_eq_left hFour]
          using hWle.trans hkU
      · simpa only [weight, ite_eq_right hOne, ite_eq_right hThree, ite_eq_right hFour]
          using hu.trans hkU
    · let ℓ := j.val + 2
      have hℓ : ℓ ≤ k - 1 := by
        have hj := j.isLt
        dsimp only [ℓ]
        omega
      change (if q = 0 then (k - ℓ) * (U k ℓ / ℓ) else if q = 1 then 1 else U k ℓ) ≤ k * u
      by_cases hP : q = 0
      · rw [ite_eq_left hP]
        exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.div_le_self _ _).trans (hU ℓ hℓ))
      by_cases hB : q = 1
      · simpa only [ite_eq_right hP, ite_eq_left hB] using hu.trans hkU
      · simpa only [ite_eq_right hP, ite_eq_right hB] using (hU ℓ hℓ).trans hkU
  have hcard : Fintype.card (CoreIndex k) = 3 * k := by
    simp only [CoreIndex, Nonhub, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_fin]
    omega
  have hsum : (∑ i : CoreIndex k, weight k i) ≤ 3 * k ^ 2 * u := by
    calc
      (∑ i : CoreIndex k, weight k i) ≤ ∑ _i : CoreIndex k, k * u :=
        Finset.sum_le_sum fun i _ => hweight i
      _ = 3 * k ^ 2 * u := by
        rw [Finset.sum_const, Finset.card_univ, hcard, Nat.nsmul_eq_mul]
        ring
  have hku : 1 ≤ k ^ 2 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) hu
  have hsize : 2 * ((∑ i : CoreIndex k, weight k i) + 1) ≤ 16 * k ^ 2 * u := by
    rw [Nat.mul_assoc 3] at hsum
    rw [Nat.mul_assoc 16]
    omega
  exact_mod_cast hsize

/-- The actual cascade pencil is invertible on `Re t ≤ -1/k`. For its solution `z` with
right-hand side one, the weighted scalar `‖t * (w ⬝ᵥ z)‖` is strictly below the clone weight
whenever `K ≥ 10 * 32^k * L^14`. -/
theorem cascade_uniform_resolvent (k : ℕ) (hk : 3 ≤ k) (K : ℝ) :
    let L : ℝ := 16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)
    10 * (32 : ℝ) ^ k * L ^ 14 ≤ K →
      ∀ t : ℂ, t.re ≤ -(1 / (k : ℝ)) →
        (cascadeShift k t).det ≠ 0 ∧
          ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ
            ((cascadeShift k t)⁻¹ *ᵥ (1 : CoreIndex k → ℂ)))‖ < K := by
  classical
  intro L hK t ht
  let S : ℝ := ((∑ i : CoreIndex k, weight k i : ℕ) : ℝ)
  let X : ℝ := (32 : ℝ) ^ k * L ^ 4
  have hsize : 2 * (S + 1) ≤ L := two_mul_weight_sum_add_one_le k hk
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hSL : S ≤ L := by linarith only [hsize, hS]
  have hL₁ : 1 ≤ L := by linarith only [hsize, hS]
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have htLower : 1 / (k : ℝ) ≤ ‖t‖ := calc
    _ ≤ -t.re := by linarith only [ht]
    _ ≤ |t.re| := neg_le_abs _
    _ ≤ ‖t‖ := Complex.abs_re_le_norm t
  have htpos : 0 < ‖t‖ := (div_pos zero_lt_one hkpos).trans_le htLower
  have htne : t ≠ 0 := norm_pos_iff.mp htpos
  obtain ⟨ω, _hbrackets, _hfactor, hdenom⟩ :=
    CtlnCascadeDenominator.cascadeP_denominator_bound k hk
  have hprod : 0 < ∏ i : Fin k, max (‖t‖ ^ 2) (ω i ^ 2) :=
    Finset.prod_pos fun i _ => (pow_pos htpos 2).trans_le (le_max_left _ (ω i ^ 2))
  have hdenom_pos : 0 < (4 : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 * L :=
    mul_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos hkpos _)) hL
  have hP : (cascadeP k).eval t ≠ 0 :=
    norm_pos_iff.mp ((div_pos hprod hdenom_pos).trans_le (hdenom t ht))
  have hdet : (cascadeShift k t).det ≠ 0 := by
    rw [cascadeShift, ← Matrix.eval_charpoly, cascade_charpoly k hk,
      Polynomial.eval_mul, Polynomial.eval_X_pow]
    exact mul_ne_zero (pow_ne_zero _ htne) hP
  refine ⟨hdet, ?_⟩
  let z := (cascadeShift k t)⁻¹ *ᵥ (1 : CoreIndex k → ℂ)
  change ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ z)‖ < K
  have hsolve : cascadeShift k t *ᵥ z = (1 : CoreIndex k → ℂ) := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hscaled (i : CoreIndex k) : ‖t‖ * ‖z i‖ ≤ 9 * L ^ 9 * X := by
    by_cases htL : ‖t‖ ≤ L
    · have hcoord : ‖z i‖ ≤ 9 * L ^ 8 * X :=
        CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound k hk t ht z hsolve htL i
      calc
        _ ≤ L * (9 * L ^ 8 * X) := mul_le_mul htL hcoord (norm_nonneg _) hL.le
        _ = _ := by ring
    · have hsolve' : (t • (1 : Matrix (CoreIndex k) (CoreIndex k) ℂ) - cascadeT k) *ᵥ z =
          (1 : CoreIndex k → ℂ) := by
        simpa only [cascadeShift, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hsolve
      have hradius : 2 * (S + 1) ≤ ‖t‖ := hsize.trans (le_of_lt (lt_of_not_ge htL))
      have hlarge : ‖t‖ * ‖z i‖ ≤ 2 :=
        CtlnLargeRadiusResolvent.norm_mul_norm_le_two (cascadeT k) z t (S + 1) hsolve'
          (CtlnCascadeRowWeightBounds.cascadeT_row_norm_sum_le k hk) hradius htpos i
      have hX₁ : 1 ≤ X :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 32))
          (one_le_pow₀ hL₁)
      calc
        _ ≤ 2 := hlarge
        _ ≤ 9 := by norm_num
        _ ≤ 9 * L ^ 9 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL₁)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hX₁
  calc
    ‖t * ((fun i : CoreIndex k => (weight k i : ℂ)) ⬝ᵥ z)‖ =
        ‖t‖ * ‖∑ i : CoreIndex k, (weight k i : ℂ) * z i‖ := by rw [norm_mul, dotProduct]
    _ ≤ ‖t‖ * ∑ i : CoreIndex k, ‖(weight k i : ℂ) * z i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ S * (9 * L ^ 9 * X) := by
      dsimp only [S]
      rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ = (weight k i : ℝ) * (‖t‖ * ‖z i‖) := by
          rw [norm_mul, Complex.norm_natCast]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left (hscaled i) (Nat.cast_nonneg _)
    _ ≤ L * (9 * L ^ 9 * X) := mul_le_mul_of_nonneg_right hSL (by positivity)
    _ = 9 * (32 : ℝ) ^ k * L ^ 14 := by dsimp only [X]; ring
    _ < 10 * (32 : ℝ) ^ k * L ^ 14 := by
      simpa only [mul_assoc] using
        mul_lt_mul_of_pos_right (by norm_num : (9 : ℝ) < 10)
          (show 0 < (32 : ℝ) ^ k * L ^ 14 by positivity)
    _ ≤ K := hK

end CtlnCascadeUniformResolvent

namespace CtlnCascadeExponentialSize
open scoped BigOperators
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade

def L (k : ℕ) : ℕ := 16 * k ^ 2 * U k (k - 1)

def S (k : ℕ) : ℕ := ∑ i : CoreIndex k, weight k i

private theorem lcmUpto_le_two_pow (m : ℕ) : Nat.lcmUpto m ≤ 2 ^ (8 * m) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hψ := Chebyshev.psi_le_const_mul_self (x := (m : ℝ)) hm
  rw [Chebyshev.psi_eq_log_lcmUpto] at hψ
  have hlog : (Real.log 4 + 4) * (m : ℝ) ≤ (8 * m : ℕ) * Real.log 2 := by
    rw [Real.log_four_eq]
    have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hm' : (0 : ℝ) ≤ m := by positivity
    have hconst : (4 : ℝ) < 6 * Real.log 2 := by linarith
    have hscaled := mul_le_mul_of_nonneg_left (le_of_lt hconst) hm'
    push_cast at hscaled ⊢
    nlinarith
  have hlog' : Real.log (Nat.lcmUpto m : ℝ) ≤ Real.log ((2 : ℝ) ^ (8 * m)) := by
    rw [Real.log_pow]
    exact hψ.trans hlog
  have hpos : (0 : ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos m
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (8 * m) := by positivity
  have hreal : (Nat.lcmUpto m : ℝ) ≤ (2 : ℝ) ^ (8 * m) :=
    (Real.strictMonoOn_log.le_iff_le (show (Nat.lcmUpto m : ℝ) ∈ Set.Ioi 0 from hpos)
      (show (2 : ℝ) ^ (8 * m) ∈ Set.Ioi 0 from hpowpos)).mp hlog'
  exact_mod_cast hreal

private theorem U_top_le_two_pow (k : ℕ) (hk : 2 ≤ k) :
    U k (k - 1) ≤ 2 ^ (40 * k) := by
  let edgeExponent := 10 * (k - 2)
  let lcmExponent := 8 * (k - 1)
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hR : R = (2 : ℕ) ^ 10 := by norm_num [R]
  have hpower : R ^ (k - 2) = (2 : ℕ) ^ edgeExponent := by
    rw [hR]
    exact (pow_mul (2 : ℕ) 10 (k - 2)).symm
  have hlcm : Nat.lcmUpto (k - 1) ≤ 2 ^ lcmExponent := lcmUpto_le_two_pow (k - 1)
  calc
    U k (k - 1) = 2 ^ edgeExponent * (2 ^ 10 * Nat.lcmUpto (k - 1)) * 2 ^ edgeExponent := by
      rw [U, M, W₀, hsub, hpower, hR]
    _ ≤ 2 ^ edgeExponent * (2 ^ 10 * 2 ^ lcmExponent) * 2 ^ edgeExponent :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlcm))
    _ = (2 ^ edgeExponent * 2 ^ 10) * 2 ^ lcmExponent * 2 ^ edgeExponent :=
      congrArg (fun n : ℕ => n * 2 ^ edgeExponent) (Nat.mul_assoc _ _ _).symm
    _ = 2 ^ (edgeExponent + 10 + lcmExponent + edgeExponent) := by
      simp only [pow_add]
    _ ≤ 2 ^ (40 * k) := by
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      dsimp [edgeExponent, lcmExponent]
      omega

end CtlnCascadeExponentialSize

namespace CtlnCascadePaddingSize
open CtlnCascadeExponentialSize (L S)
open D5.S3.Combinatorics.SpectralGraph.CtlnCascade (U)

/-- The minimum clone weight used by the uniform resolvent estimate. -/
def K₀ (k : ℕ) : ℕ := 10 * 32 ^ k * L k ^ 14

private theorem L_le_two_pow (k : ℕ) (hk : 3 ≤ k) : L k ≤ 2 ^ (44 * k) := by
  have hkpow : k ≤ (2 : ℕ) ^ k := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  calc
    L k = 2 ^ 4 * k ^ 2 * U k (k - 1) := rfl
    _ ≤ 2 ^ 4 * (2 ^ k) ^ 2 * 2 ^ (40 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkpow 2))
        (CtlnCascadeExponentialSize.U_top_le_two_pow k (by omega))
    _ = 2 ^ (4 + k * 2 + 40 * k) := by simp only [pow_add, pow_mul]
    _ ≤ 2 ^ (44 * k) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem S_add_K₀_le_two_pow (k : ℕ) (hk : 3 ≤ k) :
    S k + K₀ k ≤ 2 ^ (640 * k) := by
  have hL := L_le_two_pow k hk
  have hS : S k ≤ L k := by
    have hsize : 2 * (S k + 1) ≤ L k := by
      unfold S L
      exact_mod_cast CtlnCascadeUniformResolvent.two_mul_weight_sum_add_one_le k hk
    omega
  have hSBound : S k ≤ 2 ^ (625 * k) :=
    hS.trans (hL.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hKBound : K₀ k ≤ 2 ^ (625 * k) := calc
    K₀ k = 10 * (2 ^ 5) ^ k * L k ^ 14 := rfl
    _ ≤ 2 ^ 4 * (2 ^ 5) ^ k * (2 ^ (44 * k)) ^ 14 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : (10 : ℕ) ≤ 2 ^ 4))
        (Nat.pow_le_pow_left hL 14)
    _ = 2 ^ (4 + 5 * k + (44 * k) * 14) := by simp only [pow_add, pow_mul]
    _ ≤ 2 ^ (625 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    S k + K₀ k ≤ 2 ^ (625 * k) + 2 ^ (625 * k) := Nat.add_le_add hSBound hKBound
    _ = 2 ^ (625 * k + 1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ 2 ^ (640 * k) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every target size at or above the threshold is attained by the clone weight `n - S k`. -/
theorem exact_padding_size (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ^ (640 * k) ≤ n) :
    ∃ K : ℕ, K = n - S k ∧ K₀ k ≤ K ∧ S k + K = n := by
  have hbudget : S k + K₀ k ≤ n := (S_add_K₀_le_two_pow k hk).trans hn
  exact ⟨n - S k, rfl, by omega, Nat.add_sub_of_le (by omega)⟩

end CtlnCascadePaddingSize
