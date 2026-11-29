/- GID: D5/S3/Quantum/ShorCountingCyclicReturns
   generality: G
   mirror-B: D5/B/S3/Quantum/ShorCountingCyclicReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Int.CardIntervalMod]
   utility: none
   digest: Cyclic return counts and the zero-outcome bias of the Shor counting marginal. -/

import D5.S3.Quantum.ShorCountingMarginal
import Mathlib.Data.Int.CardIntervalMod
import OmegaBuild.Commands

compile_only_with_mathlib

noncomputable section

namespace D5.S3.Quantum.ShorCountingCyclicReturns
open QuantumPhaseEstimationGeneral QuantumShorOrderFindingCore
open scoped BigOperators ComplexConjugate
variable (c : Parameters)

private theorem orbitPow (k : ℕ) :
    (c.modularOperator ^ k) c.input = basis (c.orbit (Fin.ofNat c.period k)) := by
  induction k with
  | zero => simpa [Parameters.input] using (congrArg basis c.orbit_zero).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, c.modularOperator_basis, c.registerPerm_orbit]
    congr 2
    apply Fin.ext
    change (k % c.period + 1 % c.period) % c.period = (k + 1) % c.period
    exact (Nat.add_mod _ _ _).symm

private theorem actualVector (n : ℕ) (y : Fin (2 ^ n)) :
    runQPE c.modularOperator n c.input y =
      ((2 ^ n : ℕ) : ℂ)⁻¹ • c.orbitLift
        (∑ k : Fin (2 ^ n), conj (kernel (2 ^ n) y k) • basis (Fin.ofNat c.period k.val)) := by
  classical
  rw [map_sum]
  simp_rw [map_smul, c.orbitLift_basis]
  funext t
  simp only [runQPE, inverseControl, inverseQFT, runControlled, prepareControl,
    controlled_cascade_eq_power, map_smul, orbitPow, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [← scale_sq (by positivity : 0 < 2 ^ n)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def fiberSize (Q r : ℕ) [NeZero r] (j : Fin r) : ℕ :=
  (Finset.univ.filter (fun k : Fin Q => (Fin.ofNat r k.val) = j)).card

private theorem actualZero (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ)^2 * normSquared (runQPE c.modularOperator n c.input 0) =
      ∑ j : Fin c.period, (fiberSize (2 ^ n) c.period j : ℝ)^2 := by
  classical
  rw [actualVector, target_norm_smul, c.orbitLift_norm]
  simp only [kernel, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, phase_zero, map_one, one_smul]
  have hsum (j : Fin c.period) :
      (∑ k : Fin (2 ^ n), basis (Fin.ofNat c.period k.val) j) = (fiberSize (2 ^ n) c.period j : ℂ) := by
    simp [fiberSize, basis, eq_comm]
  simp only [normSquared, Finset.sum_apply, hsum]
  simp [Complex.normSq_natCast, ← pow_two, ← pow_mul, Nat.mul_comm]
end D5.S3.Quantum.ShorCountingCyclicReturns

namespace D5.S3.Quantum.ShorCountingCyclicReturns
private theorem fiberSize_eq (Q r : ℕ) [NeZero r] (j : Fin r) :
    fiberSize Q r j = Q / r + if j.val < Q % r then 1 else 0 := by
  have h := Nat.count_modEq_card Q (r := r) (NeZero.pos r) j.val
  rw [Nat.mod_eq_of_lt j.isLt] at h
  rw [← h, Nat.count_eq_card_filter_range]
  unfold fiberSize
  apply Finset.card_bij (fun k _ => k.val)
  · intro k hk
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, by
      change k.val % r = j.val % r
      rw [Nat.mod_eq_of_lt j.isLt]
      exact congrArg Fin.val he⟩
  · intro a _ b _ hh
    exact Fin.ext hh
  · intro b hb
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
    refine ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply Fin.ext
    change b % r = j.val
    simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using he

private theorem fiberSquares (Q r : ℕ) [NeZero r] :
    (∑ j : Fin r, (fiberSize Q r j)^2) =
    r*(Q/r)^2 + Q%r*(2*(Q/r)+1) := by
  have h (j : Fin r) :
      (fiberSize Q r j)^2 = (Q/r)^2 + if j.val < Q%r then 2*(Q/r)+1 else 0 := by
    rw [fiberSize_eq]
    by_cases hh : j.val < Q%r
    · simp [hh]
      ring
    · simp [hh]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < Q%r then 2*(Q/r)+1 else 0), ← Finset.sum_filter]
  have hf : (Finset.range r).filter (fun i => i < Q%r) = Finset.range (Q%r) := by
    ext x
    simp
    have := Nat.mod_lt Q (NeZero.pos r)
    omega
  simp [hf]
end D5.S3.Quantum.ShorCountingCyclicReturns

namespace D5.S3.Quantum.ShorCountingCyclicReturns
open QuantumPhaseEstimationGeneral QuantumShorOrderFindingCore
open scoped BigOperators
variable (c : Parameters)
private abbrev Zprob (n : ℕ) := normSquared (runQPE c.modularOperator n c.input 0)

theorem counting_zero_bias (n : ℕ) : let Q := 2 ^ n; let r := c.period; let b := Q % r
    (r : ℝ)*(Q : ℝ)^2 * (normSquared (runQPE c.modularOperator n c.input 0)) = (Q : ℝ)^2 + (b : ℝ)*((r : ℝ)-b) := by
  dsimp only
  let Q : ℕ := 2^n
  let r := c.period
  have hc := actualZero c n
  change (Q : ℝ)^2 * Zprob c n = ∑ j : Fin r, (fiberSize Q r j : ℝ)^2 at hc
  have hf : (∑ j : Fin r, (fiberSize Q r j : ℝ)^2) =
      (r : ℝ) * ((Q/r : ℕ) : ℝ)^2 + (Q%r : ℕ)*(2*((Q/r : ℕ):ℝ)+1) := by
    exact_mod_cast fiberSquares Q r
  have hq : (Q%r : ℕ) + (r : ℝ)*((Q/r : ℕ):ℝ) = Q := by exact_mod_cast Nat.mod_add_div Q r
  change (r : ℝ)*(Q : ℝ)^2 * Zprob c n = (Q : ℝ)^2 + (Q%r : ℕ)*((r:ℝ) - (Q%r : ℕ))
  rw [mul_assoc, hc, hf, ← hq]
  ring

theorem counting_zero_eq_inverse_order_iff_dvd (n : ℕ) :
    normSquared (runQPE c.modularOperator n c.input 0) = (c.period : ℝ)⁻¹ ↔ c.period ∣ 2^n := by
  let Q : ℕ := 2^n
  let r := c.period
  have hr : 0 < r := c.period_pos
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hs : 0 < (Q:ℝ)^2 := by positivity
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hlt : ((Q%r : ℕ):ℝ) < r := by exact_mod_cast Nat.mod_lt Q hr
  have e := counting_zero_bias c n
  change (r:ℝ)*(Q:ℝ)^2 * Zprob c n = (Q:ℝ)^2 + (Q%r : ℕ)*((r:ℝ)-(Q%r : ℕ)) at e
  change Zprob c n = (r:ℝ)⁻¹ ↔ r ∣ Q
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro he
    rw [he, mul_right_comm, mul_inv_cancel₀ hr'.ne', one_mul] at e
    have h0 : ((Q%r : ℕ):ℝ) = 0 := (mul_eq_zero.mp (by linarith : ((Q%r : ℕ):ℝ)*((r:ℝ)-(Q%r : ℕ)) = 0)).resolve_right (sub_pos.mpr hlt).ne'
    exact_mod_cast h0
  · intro hz
    rw [hz] at e
    field_simp [hr'.ne']
    simp only [Nat.cast_zero, zero_mul, add_zero] at e
    apply (mul_left_cancel₀ hs.ne')
    linear_combination e

end D5.S3.Quantum.ShorCountingCyclicReturns

noncomputable section
namespace D5.S3.Quantum.ShorCountingCyclicReturns
open QuantumPhaseEstimationGeneral QuantumShorOrderFindingCore
open scoped ComplexConjugate BigOperators

private theorem conj_kernel_add {Q : ℕ} [NeZero Q] (y k t : Fin Q) :
    conj (kernel Q y (k+t)) = conj (kernel Q y k) * conj (kernel Q y t) := by
  simp only [kernel, phase_conj, ← phase_add, Fin.val_add]
  have e := character_mod (NeZero.pos Q) y.val (k.val+t.val)
  push_cast at e
  convert e using 2 <;> ring

private theorem kernel_times_inverse {Q : ℕ} [NeZero Q] (v : Fin Q → ℂ) (t y : Fin Q) :
    inverseQFT Q (fun x => v (x+t)) y = kernel Q y t * inverseQFT Q v y := by
  have normK : conj (kernel Q y t) * kernel Q y t = 1 := by
    rw [kernel, phase_conj, ← phase_add, neg_add_cancel, phase_zero]
  have e := Equiv.sum_comp (Equiv.addRight t) (fun k => conj (kernel Q y k)*v k)
  change (∑ k, conj (kernel Q y (k+t)) * v (k+t)) = _ at e
  simp_rw [conj_kernel_add] at e
  unfold inverseQFT
  rw [← e, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (scale Q * conj (kernel Q y k) * v (k+t)) * (normK.symm)

private theorem inverse_moment {Q : ℕ} [NeZero Q] (v : Fin Q → ℂ) (t : Fin Q) :
    (∑ y, kernel Q y t * (Complex.normSq (inverseQFT Q v y) : ℂ)) =
    ∑ x, conj (v x) * v (x+t) := by
  change _ = hermitian v (fun x => v (x+t))
  rw [← inverse_qft_unitarity (NeZero.pos Q) v (fun x => v (x+t))]
  unfold hermitian
  apply Finset.sum_congr rfl
  intro y _
  rw [kernel_times_inverse, ← Complex.mul_conj]
  ring
end D5.S3.Quantum.ShorCountingCyclicReturns

namespace D5.S3.Quantum.ShorCountingCyclicReturns
open QuantumPhaseEstimationGeneral QuantumShorOrderFindingCore
open scoped ComplexConjugate BigOperators
variable (c : Parameters)
private theorem actualMoment (n : ℕ) (t : Fin (2 ^ n)) :
    (∑ y, kernel (2^n) y t * (normSquared (runQPE c.modularOperator n c.input y) : ℂ)) =
    ((2^n : ℕ):ℂ)⁻¹ * ∑ k : Fin (2^n),
        if k.val % c.period = (k+t).val % c.period then (1:ℂ) else 0 := by
  let Q := 2^n
  let g (z : Fin c.dimension) (k : Fin Q) : ℂ :=
    scale Q * basis (c.orbit (Fin.ofNat c.period k.val)) z
  have hp (y : Fin Q) (z : Fin c.dimension) :
      runQPE c.modularOperator n c.input y z = inverseQFT Q (g z) y := by
    simp only [runQPE, inverseControl, runControlled, controlled_cascade_eq_power,
      prepareControl, map_smul, orbitPow, Pi.smul_apply, smul_eq_mul, g, Q]
  change (∑ y, kernel Q y t * (normSquared (runQPE c.modularOperator n c.input y) : ℂ)) =
    (Q:ℂ)⁻¹ * ∑ k : Fin Q, if k.val % c.period = (k+t).val % c.period then 1 else 0
  simp only [normSquared, Complex.ofReal_sum, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, inverse_moment]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g, basis, map_mul, scale_conj]
  by_cases h : k.val % c.period = (k+t).val % c.period
  · have e : Fin.ofNat c.period k.val = Fin.ofNat c.period (k+t).val := Fin.ext h
    rw [e]
    simp [h, mul_ite, ite_mul, scale_sq (show 0 < Q by dsimp [Q]; positivity)]
  · have e : c.orbit (Fin.ofNat c.period k.val) ≠ c.orbit (Fin.ofNat c.period (k+t).val) :=
      fun he => h (congrArg Fin.val (c.orbit_injective he))
    simp [h, mul_ite, ite_mul]
    intro bad
    exact (e bad.symm).elim
end D5.S3.Quantum.ShorCountingCyclicReturns

namespace D5.S3.Quantum.ShorCountingCyclicReturns
open scoped BigOperators
private theorem lagCount (Q r : ℕ) [NeZero Q] (t : Fin Q) :
    (∑ k : Fin Q, if k.val % r = (k+t).val % r then (1:ℂ) else 0) =
    ((Q-t.val:ℕ):ℂ)*(if r ∣ t.val then 1 else 0) +
    (t.val:ℂ)*(if r ∣ Q-t.val then 1 else 0) := by
  have splitAt (k : Fin Q) :
      (if k.val % r = (k+t).val % r then (1:ℂ) else 0) =
      (if k.val < Q-t.val then (if r ∣ t.val then 1 else 0)
       else (if r ∣ Q-t.val then 1 else 0)) := by
    by_cases hk : k.val < Q-t.val
    · rw [ite_eq_left hk, Fin.val_add, Nat.mod_eq_of_lt (by omega : k.val+t.val < Q)]
      change (if k.val ≡ k.val+t.val [MOD r] then _ else _) = _
      simp only [Nat.left_modEq_add_iff]
    · rw [ite_eq_right hk, Fin.val_add, Nat.mod_eq_sub_mod (by omega : Q ≤ k.val+t.val),
          Nat.mod_eq_of_lt (by have := k.isLt; have := t.isLt; omega : k.val+t.val-Q < Q)]
      have hv : (k.val+t.val-Q) + (Q-t.val) = k.val := by have := t.isLt; omega
      have he : k.val ≡ k.val+t.val-Q [MOD r] ↔ r ∣ Q-t.val := by
        simpa only [hv] using (Nat.add_modEq_left_iff (a := k.val+t.val-Q) (b := Q-t.val) (n := r))
      change (if k.val ≡ k.val+t.val-Q [MOD r] then _ else _) = _
      simp only [he]
  simp_rw [splitAt]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < Q-t.val then _ else _)]
  let m := Q - t.val
  let a : ℂ := if r ∣ t.val then 1 else 0
  let b : ℂ := if r ∣ Q-t.val then 1 else 0
  change (∑ k ∈ Finset.range Q, if k < m then a else b) = (m:ℂ)*a + (t.val:ℂ)*b
  have hQ : m+t.val = Q := Nat.sub_add_cancel t.isLt.le
  rw [show Finset.range Q = Finset.range (m + t.val) from congrArg Finset.range hQ.symm, Finset.sum_range_add]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi)]
  simp
end D5.S3.Quantum.ShorCountingCyclicReturns

namespace D5.S3.Quantum.ShorCountingCyclicReturns
open QuantumPhaseEstimationGeneral QuantumShorOrderFindingCore
open scoped ComplexConjugate BigOperators
variable (c : Parameters)
theorem counting_marginal_fourier_coefficient (n : ℕ) (t : Fin (2^n)) :
    (∑ y, kernel (2^n) y t * (normSquared (runQPE c.modularOperator n c.input y) : ℂ)) =
      ((2^n : ℕ):ℂ)⁻¹ *
        ((((2^n-t.val):ℕ):ℂ)*(if c.period ∣ t.val then 1 else 0) +
          (t.val:ℂ)*(if c.period ∣ (2^n-t.val) then 1 else 0)) := by
  rw [actualMoment, lagCount]
end D5.S3.Quantum.ShorCountingCyclicReturns
