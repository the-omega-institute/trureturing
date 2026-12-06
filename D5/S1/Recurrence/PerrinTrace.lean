/- GID: D5/S1/Recurrence/PerrinTrace
   generality: I
   mirror-B: D5/B/S1/Recurrence/PerrinTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: The signed Perrin trace realizes the seeded recurrence and vanishes exactly at one. -/

import Mathlib.Algebra.LinearRecurrence
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! The bilateral Perrin recurrence and its zero, via the companion matrix. -/

namespace D5.S1.Recurrence.PerrinTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Mat (A : Type) := Matrix (Fin 3) (Fin 3) A

private def companion : (Mat ℤ)ˣ where
  val := !![0, 1, 0; 0, 0, 1; 1, 1, 0]
  inv := !![-1, 0, 1; 1, 0, 0; 0, 1, 0]
  val_inv := by decide
  inv_val := by decide

/-- The signed extension of the recurrence with seeds `3, 0, 2`. -/
def signedPerrin (n : ℤ) : ℤ := Matrix.trace (↑(companion ^ n) : Mat ℤ)

theorem signedPerrin_seeds :
    signedPerrin 0 = 3 ∧ signedPerrin 1 = 0 ∧ signedPerrin 2 = 2 := by decide

theorem signedPerrin_recurrence (n : ℤ) :
    signedPerrin (n + 3) = signedPerrin (n + 1) + signedPerrin n := by
  have cube : ((companion : Mat ℤ) ^ 3) = (companion : Mat ℤ) + 1 := by decide
  simp only [signedPerrin, zpow_add, zpow_ofNat, Units.val_mul,
    Units.val_pow_eq_pow_val, pow_one, cube, mul_add, mul_one, Matrix.trace_add]

private def recurrence : LinearRecurrence ℤ where
  order := 3
  coeffs := ![1, 1, 0]

/-- The Perrin sequence over the natural indices, with initial values `3, 0, 2`. -/
def perrin : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

/-- The signed trace agrees with the seeded recurrence at every natural index. -/
theorem signedPerrin_nat (n : ℕ) : signedPerrin (n : ℤ) = perrin n := by
  have seeded : ∀ i, perrin i = recurrence.mkSol ![3, 0, 2] i := by
    apply recurrence.eq_mk_of_is_sol_of_eq_init
    · intro i
      change perrin (i + 3) = ∑ j : Fin 3, (![1, 1, 0] : Fin 3 → ℤ) j * perrin (i + j.val)
      rw [Fin.sum_univ_three]
      simpa [add_comm] using (show perrin (i + 3) = perrin (i + 1) + perrin i from rfl)
    · intro i
      fin_cases i <;> rfl
  rw [seeded]
  apply recurrence.eq_mk_of_is_sol_of_eq_init (u := fun i => signedPerrin (i : ℤ)) _ _ n
  · intro i
    change signedPerrin ((i + 3 : ℕ) : ℤ) =
      ∑ j : Fin 3, (![1, 1, 0] : Fin 3 → ℤ) j * signedPerrin ((i + j.val : ℕ) : ℤ)
    rw [Nat.cast_add, Nat.cast_ofNat, signedPerrin_recurrence, Fin.sum_univ_three]
    simp [Nat.cast_add, add_comm]
  · intro i
    fin_cases i
    · exact signedPerrin_seeds.1
    · exact signedPerrin_seeds.2.1
    · exact signedPerrin_seeds.2.2

private def correction : Mat ℤ := !![58, 102, 77; 77, 135, 102; 102, 179, 135]

private theorem companion_pow_28 : (companion : Mat ℤ) ^ 28 = 1 + 8 • correction := by
  have p4 : (companion : Mat ℤ) ^ 4 = !![0, 1, 1; 1, 1, 1; 1, 2, 1] := by decide
  rw [show (28 : ℕ) = 4 * 7 by decide, pow_mul, p4]
  decide

private theorem correction_trace : Matrix.trace ((companion : Mat ℤ) * correction) = 435 := by
  decide

private abbrev reduce (q : ℕ) : Mat ℤ →+* Mat (ZMod q) :=
  (Int.castRingHom (ZMod q)).mapMatrix

private abbrev reducedCompanion (q : ℕ) : (Mat (ZMod q))ˣ :=
  Units.map (reduce q).toMonoidHom companion

private theorem reduced_pow (q a : ℕ) :
    (↑(reducedCompanion q ^ a) : Mat (ZMod q)) =
      reduce q ((companion : Mat ℤ) ^ a) :=
  (map_pow (reduce q) _ _).symm

private theorem reduced_trace (q : ℕ) (n : ℤ) :
    (signedPerrin n : ZMod q) = Matrix.trace (↑(reducedCompanion q ^ n) : Mat (ZMod q)) := by
  change (Int.castRingHom (ZMod q)) (Matrix.trace (↑(companion ^ n) : Mat ℤ)) = _
  rw [AddMonoidHom.map_trace, ← map_zpow]
  rfl

private theorem reduce_nsmul {q a : ℕ} (ha : q ∣ a) (M : Mat ℤ) :
    reduce q (a • M) = 0 := by
  rw [map_nsmul]
  ext i j
  change a • (reduce q M i j) = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff a q).2 ha, zero_mul]

private theorem residue_mod_eight (n : ℤ) :
    (signedPerrin n : ZMod 8) = (signedPerrin (n % 28) : ZMod 8) := by
  have period : reducedCompanion 8 ^ (28 : ℤ) = 1 := by
    rw [show (28 : ℤ) = ((28 : ℕ) : ℤ) from rfl, zpow_natCast]
    apply Units.ext
    rw [reduced_pow, companion_pow_28, map_add, map_one, reduce_nsmul (dvd_refl 8), add_zero]
    rfl
  have hp : reducedCompanion 8 ^ n = reducedCompanion 8 ^ (n % 28) := calc
    _ = reducedCompanion 8 ^ (n % 28 + 28 * (n / 28)) := by congr 1; omega
    _ = _ := by rw [zpow_add, zpow_mul, period, one_zpow, mul_one]
  rw [reduced_trace, reduced_trace, hp]

private theorem zero_residue {n : ℤ} (hn : signedPerrin n = 0) : n % 28 = 1 := by
  have table : ∀ r : Fin 28, perrin r.val % 8 = 0 → r.val = 1 := by decide
  have hr : 0 ≤ n % 28 := Int.emod_nonneg _ (by decide)
  let r : Fin 28 := ⟨(n % 28).toNat, by omega⟩
  have hcast : (r.val : ℤ) = n % 28 := Int.toNat_of_nonneg hr
  have hdiv : (8 : ℤ) ∣ perrin r.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1
    rw [← signedPerrin_nat, hcast, ← residue_mod_eight, hn, Int.cast_zero]
  have hrem : perrin r.val % 8 = 0 := Int.emod_eq_zero_of_dvd hdiv
  rw [← hcast, table r hrem]
  rfl

/-- The square of a principal congruence element, retaining its linear term. -/
private theorem one_add_nsmul_sq {A : Type} [Ring A] (a : ℕ) (B : A) :
    (1 + a • B) ^ 2 = 1 + (a * 2) • B + (a * a) • (B ^ 2) := by
  simp only [pow_two, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_smul, Nat.mul_two, add_nsmul, add_assoc]

private theorem power_lift {A : Type} [Ring A] (U C : A) (h : U = 1 + 8 • C) (s : ℕ) :
    ∃ D : A, U ^ (2 ^ s) = 1 + (2 ^ (s + 3) : ℕ) • (C + 2 • D) := by
  induction s with
  | zero => exact ⟨0, by simpa using h⟩
  | succ s ih =>
    obtain ⟨D, hD⟩ := ih
    let a : ℕ := 2 ^ (s + 3)
    let B := C + 2 • D
    have hscale : a * a = (a * 2) * (2 * 2 ^ (s + 1)) := by
      dsimp [a]
      rw [show 2 * (2 ^ (s + 1) : ℕ) = 2 ^ (s + 2) from (pow_succ' 2 (s + 1)).symm]
      rw [← pow_succ, ← pow_add, ← pow_add]
      congr 1
      omega
    refine ⟨D + (2 ^ (s + 1) : ℕ) • B ^ 2, ?_⟩
    rw [pow_succ (2 : ℕ), pow_mul, hD, one_add_nsmul_sq]
    change 1 + (a * 2) • B + (a * a) • B ^ 2 =
      1 + (a * 2) • (C + 2 • (D + (2 ^ (s + 1) : ℕ) • B ^ 2))
    have hsum : C + 2 • (D + (2 ^ (s + 1) : ℕ) • B ^ 2) =
        B + (2 * 2 ^ (s + 1) : ℕ) • B ^ 2 := by
      simp only [B, smul_add, smul_smul, add_assoc]
    rw [hsum]
    simp only [hscale, smul_add, smul_smul, add_assoc]

/-- A specialization of the valuation congruence of Bravo–Irmak to index `1`. -/
private theorem signed_lift (s : ℕ) (u : ℤ) (hu : Odd u) :
    (signedPerrin (1 + 28 * (2 ^ s * u)) : ZMod (2 ^ (s + 4))) =
      (2 ^ (s + 3) : ℕ) • (435 : ZMod (2 ^ (s + 4))) := by
  let q : ℕ := 2 ^ (s + 4)
  let a : ℕ := 2 ^ (s + 3)
  let V := reducedCompanion q ^ (28 * (2 : ℤ) ^ s)
  obtain ⟨D, hD⟩ := power_lift _ _ companion_pow_28 s
  have hqa : q = a * 2 := rfl
  have hv : (V : Mat (ZMod q)) = 1 + a • reduce q correction := by
    dsimp only [V]
    rw [zpow_mul, show (28 : ℤ) = ((28 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [show (2 : ℤ) ^ s = (((2 : ℕ) ^ s : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [Units.val_pow_eq_pow_val, reduced_pow, ← map_pow, hD,
      smul_add, smul_smul, map_add, map_add, map_one, map_nsmul,
      ← hqa, reduce_nsmul (dvd_refl q), add_zero]
  have hqzero (M : Mat (ZMod q)) : q • M = 0 := by
    ext i j
    change q • M i j = 0
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff q q).2 (dvd_refl q), zero_mul]
  have hv₂ : V ^ (2 : ℤ) = 1 := by
    apply Units.ext
    change (V : Mat (ZMod q)) ^ 2 = 1
    have hqd : q ∣ a * a := by
      rw [hqa, ← pow_succ, ← pow_add]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨k, hk⟩ := hqd
    rw [hv, one_add_nsmul_sq, ← hqa, hk, Nat.mul_comm q k, ← smul_smul,
      hqzero, hqzero, smul_zero, add_zero, add_zero]
  have hvu : V ^ u = V := by
    obtain ⟨k, rfl⟩ := hu
    rw [zpow_add, zpow_mul, hv₂, one_zpow, one_mul, zpow_one]
  rw [reduced_trace]
  change Matrix.trace (↑(reducedCompanion q ^ (1 + 28 * (2 ^ s * u))) : Mat (ZMod q)) = _
  rw [show (1 + 28 * (2 ^ s * u) : ℤ) = 1 + (28 * 2 ^ s) * u by ring,
    zpow_add, zpow_one, zpow_mul]
  change Matrix.trace ((reduce q (companion : Mat ℤ)) * (↑(V ^ u) : Mat (ZMod q))) = _
  rw [hvu, hv, mul_add, mul_one, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    ← map_mul, show Matrix.trace (reduce q (companion : Mat ℤ)) =
      (signedPerrin 1 : ZMod q) by
        have hh := (reduced_trace q 1).symm
        rw [zpow_one] at hh
        exact hh]
  change (signedPerrin 1 : ZMod q) + a •
    Matrix.trace (((companion : Mat ℤ) * correction).map (Int.castRingHom (ZMod q))) = _
  rw [signedPerrin_seeds.2.1, Int.cast_zero, zero_add, ← AddMonoidHom.map_trace, correction_trace]
  change a • ((435 : ℤ) : ZMod q) = a • (435 : ZMod q)
  rw [Int.cast_ofNat]

/-- The bilateral Perrin sequence vanishes at exactly the index `1`. -/
theorem signedPerrin_eq_zero_iff (n : ℤ) : signedPerrin n = 0 ↔ n = 1 := by
  constructor
  · intro hn
    have hr := zero_residue hn
    let t : ℤ := n / 28
    have hnt : n = 1 + 28 * t := by dsimp [t]; omega
    by_contra hne
    have ht : t ≠ 0 := by intro ht; simp [hnt, ht] at hne
    obtain ⟨s, k, hk, habs⟩ :=
      Nat.exists_eq_two_pow_mul_odd (mt Int.natAbs_eq_zero.mp ht)
    have hcast : (t.natAbs : ℤ) = (2 : ℤ) ^ s * (k : ℤ) := by exact_mod_cast habs
    have hOdd : Odd (k : ℤ) := by exact_mod_cast hk
    have hfactor : ∃ u : ℤ, Odd u ∧ t = (2 : ℤ) ^ s * u := by
      rcases Int.natAbs_eq t with hp | hm
      · exact ⟨k, hOdd, hp.trans hcast⟩
      · exact ⟨-(k : ℤ), hOdd.neg, by rw [hm, hcast, mul_neg]⟩
    obtain ⟨u, hu, ht'⟩ := hfactor
    have h := signed_lift s u hu
    rw [← ht', ← hnt, hn, Int.cast_zero, nsmul_eq_mul] at h
    have hdiv : (2 ^ (s + 4) : ℕ) ∣ 2 ^ (s + 3) * 435 := by
      apply (ZMod.natCast_eq_zero_iff _ _).1
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.symm
    rw [pow_succ] at hdiv
    have hbad := (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide))) hdiv
    exact (by decide : ¬ (2 : ℕ) ∣ 435) hbad
  · rintro rfl
    exact signedPerrin_seeds.2.1

end D5.S1.Recurrence.PerrinTrace
