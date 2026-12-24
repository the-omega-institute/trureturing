/- GID: D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility
   generality: G
   mirror-B: D5/B/S3/PrimeForms/SternBrocot/ReznickSternDivisibility
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result; instance=D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.certificate22
   digest: The dyadic Stern divisibility counts modulo 22 and 27 agree. -/

import D5.S3.PrimeForms.SternBrocot.AdamsonSternFareyInverse
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-! Dyadic divisibility counts from a common recurrence on primitive residue pairs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility

open AdamsonSternFareyInverse (stern stern_zero stern_one stern_even stern_odd)
open scoped BigOperators

private abbrev Grid (d : ℕ) := Vector (Vector ℤ d) d

/-- One backward step adds the observations at the even and odd successors. -/
private def advance {d : ℕ} (v : Grid d) : Grid d :=
  Vector.ofFn fun a => Vector.ofFn fun b => v[a][a + b] + v[a + b][b]

private def indicator (d : ℕ) : Grid d :=
  Vector.ofFn fun a => Vector.ofFn fun _ => if a.val = 0 then 1 else 0

private def backward (d r : ℕ) : Grid d := (advance^[r]) (indicator d)

private theorem backward_succ (d r : ℕ) (a b : Fin d) :
    (backward d (r + 1))[a][b] =
      (backward d r)[a][a + b] + (backward d r)[a + b][b] := by
  simp [backward, Function.iterate_succ_apply', advance]

private def primitive {d : ℕ} (a b : Fin d) : Prop :=
  (a.val.gcd b.val).gcd d = 1

private instance {d : ℕ} (a b : Fin d) : Decidable (primitive a b) :=
  inferInstanceAs (Decidable (_ = 1))

private theorem primitive_left {d : ℕ} (a b : Fin d) (h : primitive a b) :
    primitive a (a + b) := by
  let g := (a.val.gcd (a + b).val).gcd d
  have hd : g ∣ d := Nat.gcd_dvd_right _ _
  have ha : g ∣ a.val := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hab : g ∣ (a.val + b.val) := (Nat.dvd_mod_iff hd).mp
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hb : g ∣ b.val := (Nat.dvd_add_iff_right ha).mpr hab
  exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd (Nat.dvd_gcd ha hb) hd)

private theorem primitive_right {d : ℕ} (a b : Fin d) (h : primitive a b) :
    primitive (a + b) b := by
  have hl := primitive_left b a (by simpa only [primitive, Nat.gcd_comm b.val] using h)
  have hadd : b + a = a + b := Fin.ext (by simp only [Fin.val_add, Nat.add_comm])
  rw [hadd] at hl
  simpa only [primitive, Nat.gcd_comm b.val] using hl

private def recurrence (x : ℕ → ℤ) (r : ℕ) : ℤ :=
  64 * x r - 96 * x (r + 1) + 32 * x (r + 2) + 16 * x (r + 3) -
    28 * x (r + 4) + 30 * x (r + 5) - 32 * x (r + 6) + 27 * x (r + 7) -
    22 * x (r + 8) + 15 * x (r + 9) - 10 * x (r + 10) + 7 * x (r + 11) -
    4 * x (r + 12) + x (r + 13)

private def residual (d r : ℕ) (a b : Fin d) : ℤ :=
  recurrence (fun n => (backward d n)[a][b]) r

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
-- Kernel evaluation traverses the bounded residue grids.
private theorem certificate22 : ∀ a b : Fin 22, primitive a b → residual 22 0 a b = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
-- Kernel evaluation traverses the bounded residue grids.
private theorem certificate27 : ∀ a b : Fin 27, primitive a b → residual 27 0 a b = 0 := by
  decide +kernel

private theorem residual_shift (d r : ℕ) (a b : Fin d) :
    residual d (r + 1) a b = residual d r a (a + b) + residual d r (a + b) b := by
  have step (k : ℕ) : (backward d (r + 1 + k))[a][b] =
      (backward d (r + k))[a][a + b] + (backward d (r + k))[a + b][b] := by
    rw [show r + 1 + k = r + k + 1 by omega, backward_succ]
  simp only [residual, recurrence]
  rw [backward_succ d r a b]
  simp only [step]
  ring

private theorem residual_zero (d : ℕ)
    (h : ∀ a b : Fin d, primitive a b → residual d 0 a b = 0)
    (r : ℕ) (a b : Fin d) (hp : primitive a b) : residual d r a b = 0 := by
  induction r generalizing a b with
  | zero => exact h a b hp
  | succ r ih =>
      rw [residual_shift, ih _ _ (primitive_left a b hp), ih _ _ (primitive_right a b hp),
        add_zero]

private def atStart (d : ℕ) [NeZero d] (r : ℕ) : ℤ :=
  (backward d r)[Fin.ofNat d 0][Fin.ofNat d 1]

private def seeds : Vector ℤ 13 := #v[1, 1, 1, 1, 1, 1, 1, 1, 5, 13, 29, 53, 105]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
-- Kernel evaluation traverses the bounded residue grids.
private theorem seed_certificate :
    ∀ r : Fin 13, atStart 22 r = seeds[r] ∧ atStart 27 r = seeds[r] := by
  decide +kernel

private theorem atStart_eq (r : ℕ) : atStart 22 r = atStart 27 r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
      by_cases hr : r < 13
      · exact (seed_certificate ⟨r, hr⟩).1.trans (seed_certificate ⟨r, hr⟩).2.symm
      · obtain ⟨k, rfl⟩ : ∃ k, r = k + 13 := ⟨r - 13, by omega⟩
        have h22 : residual 22 k 0 1 = 0 := residual_zero 22 certificate22 k 0 1 (by decide)
        have h27 : residual 27 k 0 1 = 0 := residual_zero 27 certificate27 k 0 1 (by decide)
        change recurrence (atStart 22) k = 0 at h22
        change recurrence (atStart 27) k = 0 at h27
        unfold recurrence at h22 h27
        simp (disch := omega) only [ih] at h22
        linarith only [h22, h27]

private theorem sum_range_pairs (m : ℕ) (f : ℕ → ℤ) :
    ∑ n ∈ Finset.range (m * 2), f n =
      ∑ n ∈ Finset.range m, (f (2 * n) + f (2 * n + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show (m + 1) * 2 = m * 2 + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ (n := m), ih]
      rw [Nat.mul_comm m 2, ← add_assoc]

private theorem sum_slices (d : ℕ) [NeZero d] (r : ℕ) (v : Grid d) :
    (∑ n ∈ Finset.range (2 ^ r), v[Fin.ofNat d (stern n)][Fin.ofNat d (stern (n + 1))]) =
      ((advance^[r]) v)[Fin.ofNat d 0][Fin.ofNat d 1] := by
  induction r generalizing v with
  | zero => simp [stern_zero, stern_one]
  | succ r ih =>
      rw [pow_succ, sum_range_pairs, Function.iterate_succ_apply, ← ih]
      apply Finset.sum_congr rfl
      intro n _
      simp only [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, stern_even, stern_odd]
      simp [advance, Fin.val_add]

private theorem count_bridge (d : ℕ) [NeZero d] (r : ℕ) :
    ((Finset.range (2 ^ r)).filter (fun n => d ∣ stern n)).card = atStart d r := by
  unfold atStart backward
  rw [← sum_slices, Finset.card_filter]
  simp [indicator, Nat.dvd_iff_mod_eq_zero]

/-- Reznick's conjecture, including the index zero in both counts. -/
theorem result (r : ℕ) :
    ((Finset.range (2 ^ r)).filter (fun n => 22 ∣ stern n)).card =
      ((Finset.range (2 ^ r)).filter (fun n => 27 ∣ stern n)).card := by
  exact_mod_cast (count_bridge 22 r).trans ((atStart_eq r).trans (count_bridge 27 r).symm)

end D5.S3.PrimeForms.SternBrocot.ReznickSternDivisibility
