/- GID: D5/S3/Observer/Hilbert/NymanJumpEnergyGram
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanJumpEnergyGram
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: [mathlib/module/Mathlib.NumberTheory.ZetaValues]
   utility: none
   digest: The complete Nyman divisor-jump energy is a finite arithmetic Gram form. -/

import D5.S3.Observer.Hilbert.BalazardReciprocalCells
import Mathlib.NumberTheory.ZetaValues

/-! The finite Gram expansion of the complete normalized divisor-jump series. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanJumpEnergyGram

open BalazardReciprocalCells
open Finset Function
open scoped BigOperators

private theorem inverse_square_on_multiples (d : ℕ) (hd : 0 < d) :
    HasSum (fun m : ℕ ↦ if d ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
      ((Real.pi ^ 2 / 6) / (d : ℝ) ^ 2) := by
  have hcast : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hinj : Injective (fun k : ℕ ↦ d * k) := by
    intro k l h
    exact Nat.eq_of_mul_eq_mul_left hd h
  apply (hinj.hasSum_iff ?_).mp
  · convert hasSum_zeta_two.div_const ((d : ℝ) ^ 2) using 1
    ext k
    change (if d ∣ d * k then (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2 else 0) =
      (1 / (k : ℝ) ^ 2) / (d : ℝ) ^ 2
    rw [ite_eq_left (dvd_mul_right d k), Nat.cast_mul, mul_pow]
    ring
  · intro m hm
    apply ite_eq_right
    rintro ⟨k, rfl⟩
    exact hm ⟨k, rfl⟩

private theorem square_divisor_sum (N m : ℕ) (c : Fin N → ℂ) :
    ‖(∑ i : Fin N, if i.val + 1 ∣ m then c i else 0) / (m : ℂ)‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re *
          (if Nat.lcm (i.val + 1) (j.val + 1) ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := by
  classical
  let a (i : Fin N) : ℂ := if i.val + 1 ∣ m then c i else 0
  have hs : ‖∑ i, a i‖ ^ 2 = ∑ i, ∑ j, ((starRingEnd ℂ) (a i) * a j).re := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i, a i))
    rw [Complex.ofReal_re] at h
    rw [← h, mul_comm, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    change Complex.reLm _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_sum Complex.reLm _ _
  change ‖(∑ i, a i) / (m : ℂ)‖ ^ 2 = _
  rw [norm_div, Complex.norm_natCast, div_pow, hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [a, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all [div_eq_mul_inv]

private theorem divisor_sum_norm_sq_hasSum (N : ℕ) (c : Fin N → ℂ) :
    HasSum (fun m : ℕ ↦ ‖(∑ i : Fin N, if i.val + 1 ∣ m then c i else 0) / (m : ℂ)‖ ^ 2)
      ((Real.pi ^ 2 / 6) * ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re /
          (Nat.lcm (i.val + 1) (j.val + 1) : ℝ) ^ 2) := by
  classical
  let L (i j : Fin N) := Nat.lcm (i.val + 1) (j.val + 1)
  let a (i j : Fin N) := ((starRingEnd ℂ) (c i) * c j).re
  have hpair (i j : Fin N) :
      HasSum (fun m : ℕ ↦ a i j *
        (if L i j ∣ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0))
        (a i j * ((Real.pi ^ 2 / 6) / (L i j : ℝ) ^ 2)) := by
    exact (inverse_square_on_multiples (L i j) (Nat.lcm_pos (by omega) (by omega))).mul_left _
  have hi (i : Fin N) := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) ↦ hpair i j)
  have h := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦ hi i)
  convert h using 1
  · funext m
    exact square_divisor_sum N m c
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (Real.pi ^ 2 / 6) * (a i j / (L i j : ℝ) ^ 2) = _
    ring

/-- The quadratic form for the actual normalized divisor jumps on positive indices. -/
theorem jump_energy_eq_gram (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) :
    (∑' m : ℕ, ‖jumpReadout N c (m + 1)‖ ^ 2) =
      (Real.pi ^ 2 / 6) * ∑ i : Fin N, ∑ j : Fin N,
        ((starRingEnd ℂ) (c i) * c j).re /
          (Nat.lcm (i.val + 1) (j.val + 1) : ℝ) ^ 2 := by
  have h := (hasSum_nat_add_iff' 1).mpr (divisor_sum_norm_sq_hasSum N (fun i ↦ c i))
  simpa [jumpReadout] using h.tsum_eq

end D5.S3.Observer.Hilbert.NymanJumpEnergyGram
