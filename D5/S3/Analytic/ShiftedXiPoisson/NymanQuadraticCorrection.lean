/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanQuadraticCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanQuadraticCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: A shape-dependent quadratic correction leaves a uniform cubic remainder. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.RingTheory.Polynomial.Vieta

/-! The quadratic correction to fixed-block singular Nyman coalescence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Polynomial Filter
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel)
open D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
  (residual coefficient_union_eq_residual residual_smooth residual_odd_bound)
open D5.S3.Analytic.ShiftedXiPoisson.NymanCoalescence (singular_grid_coalescence)

private theorem twice_esymm_two (s : Multiset ℝ) :
    2 * s.esymm 2 = s.sum ^ 2 - (s.map fun x => x ^ 2).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    have he : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one,
        Multiset.map_map]
      simpa using
        (Multiset.sum_map_mul_left (s := s) (a := a) (f := id))
    rw [he, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    nlinarith only [ih]

/-- Reduce the Taylor model modulo the centered monic nodal polynomial. -/
private theorem interpolate_model_coeff (U : Finset ℝ) {k : ℕ} (hk : 0 < k)
    (hU : U.card = k + 1) (z c d : ℝ) :
    let A := ∑ u ∈ U, (u - z)
    let Q := ∑ u ∈ U, (u - z) ^ 2
    (Lagrange.interpolate U id
      (fun x => c * (x - z) ^ (k + 1) + d * (x - z) ^ (k + 2))).coeff k =
      c * A + d * (A ^ 2 + Q) / 2 := by
  dsimp only
  let v (u : ℝ) := u - z
  let A := ∑ u ∈ U, v u
  let Q := ∑ u ∈ U, (v u) ^ 2
  let N := Lagrange.nodal U v
  let P := C c * X ^ (k + 1) + C d * X ^ (k + 2)
  let R := P - ((C (c + d * A) + C d * X) * N)
  have hn : N.natDegree = k + 1 := Lagrange.natDegree_nodal.trans hU
  have htop : N.coeff (k + 1) = 1 := by
    rw [← hn, coeff_natDegree, (Lagrange.nodal_monic (s := U) (v := v)).leadingCoeff]
  have hnext : N.coeff k = -A := by
    simpa [N, Lagrange.nodal_eq, hU, A] using
      (prod_X_sub_C_coeff_card_pred U v (by omega))
  have hsecond : N.coeff (k - 1) = (A ^ 2 - Q) / 2 := by
    let s := U.val.map v
    have hs : s.card = k + 1 := by simpa [s] using hU
    have h := s.prod_X_sub_C_coeff (k := k - 1) (by omega)
    rw [show s.card - (k - 1) = 2 by omega, show (-1 : ℝ) ^ 2 = 1 by norm_num,
      one_mul] at h
    have hN : N.coeff (k - 1) = s.esymm 2 := by
      rw [show N = Lagrange.nodal U v from rfl, Lagrange.nodal_eq, Finset.prod]
      simpa only [s, Multiset.map_map, Function.comp_def] using h
    have he := twice_esymm_two s
    rw [Multiset.map_map] at he
    change 2 * s.esymm 2 = A ^ 2 - Q at he
    linarith only [hN, he]
  have hcoeff (n : ℕ) :
      R.coeff (n + 1) = P.coeff (n + 1) -
        ((c + d * A) * N.coeff (n + 1) + d * N.coeff n) := by
    simp [R, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
  have hR : R.natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn'
    have hNzero (j : ℕ) (hj : k + 1 < j) : N.coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj)
    rcases (show n = k + 1 ∨ n = k + 2 ∨ k + 2 < n by omega) with rfl | rfl | hlt
    · rw [hcoeff, htop, hnext]
      simp [P, coeff_X_pow]
    · rw [show k + 2 = (k + 1) + 1 by omega, hcoeff, htop, hNzero _ (by omega)]
      simp [P, coeff_X_pow]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hcoeff, hNzero _ (by omega), hNzero _ (by omega)]
      have h1 : n ≠ k := by omega
      have h2 : n ≠ k + 1 := by omega
      simp [P, coeff_X_pow, h1, h2]
  have hdeg : R.degree < (U.card : WithBot ℕ) := by
    rw [hU]
    exact (degree_le_of_natDegree_le hR).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  let f (x : ℝ) := c * (x - z) ^ (k + 1) + d * (x - z) ^ (k + 2)
  have hv : Set.InjOn v U := fun _ _ _ _ he => sub_left_injective he
  have heval (u : ℝ) (hu : u ∈ U) : R.eval (v u) = f u := by
    have hzero : N.eval (v u) = 0 := Lagrange.eval_nodal_at_node (v := v) hu
    simp [R, P, f, v, show N.eval (u - z) = 0 from hzero]
  have hLdeg := Lagrange.degree_interpolate_lt f (s := U) Function.injective_id.injOn
  have hshift :
      (Lagrange.interpolate U id f).coeff k = R.coeff k := by
    have h₁ := Lagrange.coeff_eq_sum Function.injective_id.injOn hLdeg
    have h₂ := Lagrange.coeff_eq_sum hv hdeg
    rw [hU, Nat.add_sub_cancel] at h₁ h₂
    rw [h₁, h₂]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hi, heval i hi]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp only [v, id_eq]
    ring
  change (Lagrange.interpolate U id f).coeff k = c * A + d * (A ^ 2 + Q) / 2
  have hkcoeff := hcoeff (k - 1)
  rw [show k - 1 + 1 = k by omega] at hkcoeff
  rw [hshift, hkcoeff, hnext, hsecond]
  simp [P, coeff_X_pow]
  ring

private theorem normalized_derivative (f : ℝ → ℝ) (k j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t => iteratedDeriv k f t / (k.factorial : ℝ)) x =
      iteratedDeriv (k + j) f x / (k.factorial : ℝ) := by
  simp only [div_eq_mul_inv, mul_comm _ ((k.factorial : ℝ)⁻¹),
    iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    Nat.add_comm j k]

private theorem normalized_smooth {f : ℝ → ℝ} {k j : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + j) f x) :
    ContDiffAt ℝ j (fun t => iteratedDeriv k f t / (k.factorial : ℝ)) x := by
  apply ContDiffAt.div_const
  rw [iteratedDeriv_eq_equiv_comp]
  apply ContDiffAt.comp x
  · exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.contDiff.contDiffAt
  · exact hf.iteratedFDeriv_right (by norm_cast; omega)

private theorem model_derivative (k : ℕ) (z c d x : ℝ) :
    iteratedDeriv k (fun t => c * (t - z) ^ (k + 1) + d * (t - z) ^ (k + 2)) x /
        (k.factorial : ℝ) =
      c * ((k : ℝ) + 1) * (x - z) +
        d * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (x - z) ^ 2 / 2 := by
  have h₁ : (k + 1).descFactorial k = (k + 1).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := k + 1) (k := k) (by omega)
  have h₂ : 2 * (k + 2).descFactorial k = (k + 2).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := k + 2) (k := k) (by omega)
  have h₂' : (2 : ℝ) * ((k + 2).descFactorial k : ℝ) = ((k + 2).factorial : ℝ) := by
    exact_mod_cast h₂
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop)]
  have hshift (n : ℕ) : iteratedDeriv k (fun t : ℝ => (t - z) ^ n) x =
      iteratedDeriv k (fun t : ℝ => t ^ n) (x - z) :=
    congrFun (iteratedDeriv_comp_sub_const k (fun t : ℝ => t ^ n) z) x
  simp only [iteratedDeriv_const_mul_field, hshift, iteratedDeriv_pow,
    Nat.add_sub_cancel_left, pow_one, h₁]
  rw [show ((k + 2).descFactorial k : ℝ) = ((k + 2).factorial : ℝ) / 2 by linarith]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem local_coefficient_bound {f : ℝ → ℝ} {k : ℕ} (hk : 0 < k)
    {z r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hsmooth : ∀ x ∈ Icc (z - r) (z + r), ContDiffAt ℝ (k + 3) f x)
    (hthird : ∀ x ∈ Icc (z - r) (z + r),
      |iteratedDeriv (k + 3) f x / (k.factorial : ℝ)| ≤ M)
    (hzero : iteratedDeriv k f z = 0)
    (U : Finset ℝ) (hU : U.card = k + 1) (hnodes : ∀ x ∈ U, x ∈ Icc (z - r) (z + r)) :
    let c := iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℝ)
    let d := iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℝ)
    let A := ∑ u ∈ U, (u - z)
    let Q := ∑ u ∈ U, (u - z) ^ 2
    |(Lagrange.interpolate U id f).coeff k - (c * A + d * (A ^ 2 + Q) / 2)| ≤ M * r ^ 3 := by
  dsimp only
  let c := iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℝ)
  let d := iteratedDeriv (k + 2) f z / ((k + 2).factorial : ℝ)
  let p : ℝ → ℝ := fun x => c * (x - z) ^ (k + 1) + d * (x - z) ^ (k + 2)
  let F : ℝ → ℝ := fun x => iteratedDeriv k f x / (k.factorial : ℝ)
  have hp : ContDiff ℝ k p := by dsimp [p]; fun_prop
  have hf (x : ℝ) (hx : x ∈ Icc (z - r) (z + r)) : ContDiffAt ℝ k f x :=
    (hsmooth x hx).of_le (by norm_cast; omega)
  obtain ⟨x, hx, he⟩ := interpolate_coeff_mean U k hU _ _ (f - p) hnodes
    (fun u hu => (hf u hu).sub hp.contDiffAt)
  rw [map_sub, coeff_sub, iteratedDeriv_sub (hf x hx) hp.contDiffAt] at he
  have heq : (Lagrange.interpolate U id f).coeff k -
      (Lagrange.interpolate U id p).coeff k = F x - iteratedDeriv k p x / (k.factorial : ℝ) := by
    rw [← sub_div, ← he, mul_div_cancel_left₀ _ (by positivity)]
  rw [← interpolate_model_coeff U hk hU z c d, show _ = _ from heq]
  have hz : z ∈ Icc (z - r) (z + r) := ⟨by linarith, by linarith⟩
  have hF (u : ℝ) (hu : u ∈ Icc (z - r) (z + r)) : ContDiffAt ℝ 3 F u :=
    normalized_smooth (hsmooth u hu)
  by_cases hzx : z = x
  · subst x
    rw [model_derivative]
    simp [F, hzero, mul_nonneg hM (pow_nonneg hr 3)]
  have hsub := uIcc_subset_Icc hz hx
  obtain ⟨y, hy, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hzx
    (fun u hu => (hF u (hsub hu)).contDiffWithinAt)
  have hmodel : taylorWithinEval F 2 (uIcc z x) z x = iteratedDeriv k p x / (k.factorial : ℝ) := by
    have hwithin (j : ℕ) (hj : j ≤ 3) :
        iteratedDerivWithin j F (uIcc z x) z =
          iteratedDeriv (k + j) f z / (k.factorial : ℝ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hzx)
        ((hF z hz).of_le (by exact_mod_cast hj)) left_mem_uIcc]
      exact normalized_derivative f k j z
    rw [model_derivative]
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, smul_eq_mul,
      hwithin 1 (by decide), hwithin 2 (by decide)]
    simp only [F, hzero, zero_div, zero_add, c, d, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk₁ : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk₂ : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [← hmodel, hTaylor, abs_div, abs_mul, abs_pow, normalized_derivative]
  have hy' : y ∈ Icc (z - r) (z + r) := hsub (Ioo_subset_Icc_self hy)
  have hxr : |x - z| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply le_trans (div_le_self (by positivity) (by norm_num))
  exact mul_le_mul (hthird y hy') (pow_le_pow_left₀ (abs_nonneg _) hxr _) (by positivity) hM

private theorem residual_neighborhood (B : Finset ℝ) (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 < M ∧
      (∀ x ∈ Icc (z - ρ) (z + ρ), ContDiffAt ℝ (k + 3) (residual B) x) ∧
      (∀ x ∈ Icc (z - ρ) (z + ρ),
        |iteratedDeriv (k + 3) (residual B) x / (k.factorial : ℝ)| ≤ M) := by
  let b := (insert 1 B).min' ⟨1, Finset.mem_insert_self _ _⟩
  have hb : z < b := by
    rcases Finset.mem_insert.mp (Finset.min'_mem (insert 1 B) _) with h | h
    · change b = 1 at h
      rw [h]
      exact hz.2
    · exact (hB b h).1
  have hb1 : b ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hbB (u : ℝ) (hu : u ∈ B) : b ≤ u := Finset.min'_le _ _ (Finset.mem_insert_of_mem hu)
  let F (x : ℝ) := iteratedDeriv (k + 3) (residual B) x / (k.factorial : ℝ)
  have hF : ContinuousAt F z := by
    apply ContinuousAt.div_const
    rw [iteratedDeriv_eq_equiv_comp]
    let e := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin (k + 3)) ℝ).symm
    apply e.continuous.continuousAt.comp
    exact (residual_smooth (fun u hu => (hB u hu).1) hz le_rfl).continuousAt_iteratedFDeriv le_rfl
  obtain ⟨s, hs, hs'⟩ := Metric.continuousAt_iff.mp hF 1 zero_lt_one
  let ρ := min (min z (b - z)) s / 2
  have hρ : 0 < ρ := half_pos (lt_min (lt_min hz.1 (sub_pos.mpr hb)) hs)
  have hρz : ρ < z := by
    have := (min_le_left (min z (b - z)) s).trans (min_le_left z (b - z))
    dsimp [ρ]
    linarith [hz.1]
  have hρb : ρ < b - z := by
    have := (min_le_left (min z (b - z)) s).trans (min_le_right z (b - z))
    dsimp [ρ]
    linarith
  have hρs : ρ < s := by
    have := min_le_right (min z (b - z)) s
    dsimp [ρ]
    linarith
  refine ⟨ρ, |F z| + 1, hρ, by positivity, ?_, ?_⟩
  · intro x hx
    have hxb : x < b := by linarith [hx.2]
    exact residual_smooth (fun u hu => hxb.trans_le (hbB u hu))
      ⟨by linarith [hx.1], hxb.trans_le hb1⟩ le_rfl
  · intro x hx
    have hxs : dist x z < s := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_lt hρs
    have h := hs' hxs
    rw [Real.dist_eq] at h
    change |F x| ≤ _
    linarith [abs_sub_abs_le_abs_sub (F x) (F z)]

private theorem uniform_correction (B : Finset ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) (k : ℕ) (hk : 0 < k) (he : Even (B.card + k))
    (hz0 : iteratedDeriv k (residual B) z = 0) :
    let c := iteratedDeriv (k + 1) (residual B) z / ((k + 1).factorial : ℝ)
    let d := iteratedDeriv (k + 2) (residual B) z / ((k + 2).factorial : ℝ)
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) →
        (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k) = 0 →
        a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z) -
          d / (2 * c) * (1 + ∑ t ∈ T, (1 - (a - t) / (a - z)) ^ 2) * (a - z) ^ 2|
          ≤ K * (a - z) ^ 3 := by
  dsimp only
  let c := iteratedDeriv (k + 1) (residual B) z / ((k + 1).factorial : ℝ)
  let d := iteratedDeriv (k + 2) (residual B) z / ((k + 2).factorial : ℝ)
  have hc : c ≤ -2 := by
    apply (div_le_iff₀ (by positivity)).2
    apply residual_odd_bound hz hB ⟨hz.1, le_rfl⟩
    simpa [← Nat.add_assoc] using Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he)
  obtain ⟨L, δ₀, hL, hδ₀, hrate⟩ := (singular_grid_coalescence B hz hB k hk he hz0).1
  obtain ⟨ρ, M, hρ, hM, hsmooth, hthird⟩ := residual_neighborhood B k hz hB
  let R := (k : ℝ) + 2 + L
  have hR : 0 < R := by positivity
  refine ⟨M * R ^ 3 + |d| * L ^ 2 / 2, min δ₀ (min 1 (ρ / R)),
    by positivity, lt_min hδ₀ (lt_min zero_lt_one (div_pos hρ hR)), ?_⟩
  intro a T ha hab hcard hT hD hδ
  let h := a - z
  let S := ∑ t ∈ T, (a - t)
  let U := insert a T
  let A := ∑ u ∈ U, (u - z)
  let Q := ∑ u ∈ U, (u - z) ^ 2
  have hh : 0 < h := sub_pos.mpr ha.1
  have hh1 : h ≤ 1 := ((lt_min_iff.mp (lt_min_iff.mp hδ).2).1).le
  have hrad : R * h ≤ ρ := by
    have hhρ := (lt_min_iff.mp (lt_min_iff.mp hδ).2).2
    linarith only [(lt_div_iff₀ hR).mp hhρ]
  have hrate' : |S - ((k : ℝ) + 1) * h| ≤ L * h ^ 2 :=
    hrate a T ha hab hcard hT hD (lt_min_iff.mp hδ).1
  have hLh : L * h ^ 2 ≤ L * h := by
    nlinarith only [mul_nonneg hL.le (mul_nonneg hh.le (sub_nonneg.mpr hh1))]
  have hS : S ≤ ((k : ℝ) + 1 + L) * h :=
    by nlinarith only [(abs_le.mp hrate').2, hLh]
  have hnot : a ∉ T := fun ht => (hT a ht).2.false
  have hU : U.card = k + 1 := by rw [Finset.card_insert_of_notMem hnot, hcard]
  have hnodes (u : ℝ) (hu : u ∈ U) : u ∈ Icc (z - R * h) (z + R * h) := by
    have hle : u ≤ a ∧ a - u ≤ S := by
      rcases Finset.mem_insert.mp hu with rfl | ht
      · refine ⟨le_rfl, ?_⟩
        rw [sub_self]
        exact Finset.sum_nonneg (fun t ht => sub_nonneg.mpr (hT t ht).2.le)
      · exact ⟨(hT u ht).2.le,
          Finset.single_le_sum (f := fun t => a - t)
            (fun t ht => sub_nonneg.mpr (hT t ht).2.le) ht⟩
    have heq : a = z + h := by dsimp [h]; ring
    constructor
    · change z - R * h ≤ u
      have hSR : S ≤ R * h := by
        apply hS.trans
        apply mul_le_mul_of_nonneg_right _ hh.le
        dsimp [R]
        linarith
      linarith only [hle.2, hSR, heq, hh]
    · change u ≤ z + R * h
      have hR₁ : (1 : ℝ) ≤ R := by
        dsimp [R]
        have hk₀ : (0 : ℝ) ≤ k := by positivity
        linarith
      have hRh : h ≤ R * h := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hR₁ hh.le
      linarith only [hle.1, hRh, heq]
  have hsub : Icc (z - R * h) (z + R * h) ⊆ Icc (z - ρ) (z + ρ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hdisj : Disjoint B U := Finset.disjoint_left.mpr fun u hb hu => by
    rcases Finset.mem_insert.mp hu with rfl | ht
    · exact (hab _ hb).false
    · exact ((hab u hb).trans (hT u ht).2).false
  have hres : (Lagrange.interpolate U id (residual B)).coeff k = 0 :=
    (coefficient_union_eq_residual B U hdisj k hU kernel).symm.trans hD
  have hlocal := local_coefficient_bound hk (mul_nonneg hR.le hh.le) hM.le
    (fun x hx => hsmooth x (hsub hx)) (fun x hx => hthird x (hsub hx)) hz0 U hU hnodes
  change |(Lagrange.interpolate U id (residual B)).coeff k -
    (c * A + d * (A ^ 2 + Q) / 2)| ≤ M * (R * h) ^ 3 at hlocal
  rw [hres, zero_sub, abs_neg, mul_pow, ← mul_assoc] at hlocal
  have hA : A = ((k : ℝ) + 1) * h - S := by
    change (∑ u ∈ insert a T, (u - z)) = _
    rw [Finset.sum_insert hnot, show h = a - z from rfl]
    have hsum : (∑ t ∈ T, (t - z)) = ∑ t ∈ T, ((a - z) - (a - t)) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    change (a - z) + ((k : ℝ) * (a - z) - S) = _
    ring
  have hQ : Q = (1 + ∑ t ∈ T, (1 - (a - t) / h) ^ 2) * h ^ 2 := by
    change (∑ u ∈ insert a T, (u - z) ^ 2) = _
    rw [Finset.sum_insert hnot, add_mul, one_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have ht : (1 - (a - t) / h) * h = t - z := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hh.ne']
      dsimp [h]
      ring
    rw [← mul_pow, ht]
  have hA' : |A| ≤ L * h ^ 2 := by
    rw [hA, abs_sub_comm]
    exact hrate'
  have hA2 : A ^ 2 ≤ L ^ 2 * h ^ 3 := by
    calc
      A ^ 2 = |A| ^ 2 := (sq_abs _).symm
      _ ≤ (L * h ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA' _
      _ = L ^ 2 * (h ^ 3 * h) := by ring
      _ ≤ L ^ 2 * h ^ 3 := by gcongr; exact mul_le_of_le_one_right (by positivity) hh1
  have hcabs : 1 ≤ |c| := by rw [abs_of_neg (by linarith : c < 0)]; linarith
  have hcn : c ≠ 0 := by linarith
  change |S - ((k : ℝ) + 1) * h - d / (2 * c) *
    (1 + ∑ t ∈ T, (1 - (a - t) / h) ^ 2) * h ^ 2| ≤ _
  have hrewrite : S - ((k : ℝ) + 1) * h - d / (2 * c) *
      (1 + ∑ t ∈ T, (1 - (a - t) / h) ^ 2) * h ^ 2 = -(A + d / (2 * c) * Q) := by
    rw [hA, hQ]
    ring
  rw [hrewrite, abs_neg]
  calc
    |A + d / (2 * c) * Q| ≤ |c| * |A + d / (2 * c) * Q| :=
      le_mul_of_one_le_left (abs_nonneg _) hcabs
    _ = |c * A + d * Q / 2| := by
      rw [← abs_mul]
      congr 1
      field_simp
    _ ≤ |c * A + d * (A ^ 2 + Q) / 2| + |d * A ^ 2 / 2| := by
      rw [show c * A + d * Q / 2 = (c * A + d * (A ^ 2 + Q) / 2) -
        d * A ^ 2 / 2 by ring]
      exact abs_sub _ _
    _ ≤ M * R ^ 3 * h ^ 3 + |d| * (L ^ 2 * h ^ 3) / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg A), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    _ = _ := by ring

/-- Uniform cubic remainder and its limit along a convergent sorted deficit profile. -/
theorem singular_grid_quadratic_correction (B : Finset ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, z < b ∧ b ≤ 1) (k : ℕ) (hk : 0 < k) (he : Even (B.card + k)) :
    let data :=
      ((fun (a : ℝ) (j : ℕ) (T : Finset ℝ) =>
        (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + j)),
        (fun (j : ℕ) (x : ℝ) => iteratedDeriv j (residual B) x))
    let c := data.2 (k + 1) z / ((k + 1).factorial : ℝ)
    let d := data.2 (k + 2) z / ((k + 2).factorial : ℝ)
    data.2 k z = 0 →
    (∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (a : ℝ) (T : Finset ℝ), a ∈ Ioo z 1 → (∀ b ∈ B, a < b) →
        T.card = k → (∀ t ∈ T, t ∈ Ioo (0 : ℝ) a) → data.1 a k T = 0 → a - z < δ →
        |(∑ t ∈ T, (a - t)) - ((k : ℝ) + 1) * (a - z) -
          d / (2 * c) * (1 + ∑ t ∈ T, (1 - (a - t) / (a - z)) ^ 2) * (a - z) ^ 2|
          ≤ K * (a - z) ^ 3) ∧
    (∀ (a : ℕ → ℝ) (t : ℕ → Fin k → ℝ) (y : Fin k → ℝ),
      Tendsto a atTop (𝓝 z) →
      (∀ n, a n ∈ Ioo z 1 ∧ (∀ b ∈ B, a n < b) ∧ StrictMono (t n) ∧
        (∀ i, t n i ∈ Ioo (0 : ℝ) (a n)) ∧ data.1 (a n) k (Finset.univ.image (t n)) = 0) →
      Tendsto (fun n i => (a n - t n i) / (a n - z)) atTop (𝓝 y) →
      Tendsto (fun n => ((∑ i, (a n - t n i)) - ((k : ℝ) + 1) * (a n - z)) /
        (a n - z) ^ 2) atTop (𝓝 (d / (2 * c) * (1 + ∑ i, (1 - y i) ^ 2)))) := by
  dsimp only
  intro hz0
  let c := iteratedDeriv (k + 1) (residual B) z / ((k + 1).factorial : ℝ)
  let d := iteratedDeriv (k + 2) (residual B) z / ((k + 2).factorial : ℝ)
  have hbound := uniform_correction B hz hB k hk he hz0
  refine ⟨hbound, ?_⟩
  intro a t y ha hgrid hy
  obtain ⟨K, δ, hK, hδ, hrate⟩ := hbound
  let h (n : ℕ) := a n - z
  let q (n : ℕ) (i : Fin k) := (a n - t n i) / h n
  let F (n : ℕ) := ((∑ i, (a n - t n i)) - ((k : ℝ) + 1) * h n) / (h n) ^ 2
  let G (n : ℕ) := d / (2 * c) * (1 + ∑ i, (1 - q n i) ^ 2)
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := z))
  have hG : Tendsto G atTop (𝓝 (d / (2 * c) * (1 + ∑ i, (1 - y i) ^ 2))) := by
    apply Tendsto.const_mul
    apply Tendsto.const_add
    exact tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.mp hy i).const_sub 1).pow 2
  have hE : Tendsto (fun n => F n - G n) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (show Tendsto (fun n => K * h n) atTop (𝓝 0) by simpa only [mul_zero] using hlim.const_mul K)
    filter_upwards [(tendsto_order.1 hlim).2 δ hδ] with n hn
    obtain ⟨hna, hnB, hmono, hfree, hzero⟩ := hgrid n
    let T := Finset.univ.image (t n)
    have hcard : T.card = k := by
      simp [T, Finset.card_image_of_injective _ hmono.injective]
    have hT (x : ℝ) (hx : x ∈ T) : x ∈ Ioo (0 : ℝ) (a n) := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfree i
    have hrate' := hrate (a n) T hna hnB hcard hT hzero hn
    have himage (f : ℝ → ℝ) : (∑ u ∈ T, f u) = ∑ i, f (t n i) :=
      Finset.sum_image (fun _ _ _ _ he => hmono.injective he)
    simp only [himage] at hrate'
    have hh : 0 < h n := sub_pos.mpr hna.1
    have hp : 0 < (h n) ^ 2 := pow_pos hh _
    have hrew : F n - G n =
        ((∑ i, (a n - t n i)) - ((k : ℝ) + 1) * h n - G n * (h n) ^ 2) / (h n) ^ 2 := by
      dsimp only [F]
      rw [sub_div _ (G n * h n ^ 2), mul_div_cancel_right₀ _ hp.ne']
    rw [hrew, abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    convert hrate' using 1
    ring
  have h := hE.add hG
  simp only [zero_add, sub_add_cancel] at h
  exact h

end D5.S3.Analytic.ShiftedXiPoisson.NymanQuadraticCorrection
