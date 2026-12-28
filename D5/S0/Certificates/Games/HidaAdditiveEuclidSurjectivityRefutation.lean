/- GID: D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.claim; result=D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.result; claim=D5/S0/Certificates/Games/HidaAdditiveEuclidSurjectivityRefutation.claim
   digest: The constant one sequence is excluded from Hida's infinite additive Euclid coding. -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation

/-- The infinite grouped orbit `x` realizes the digit sequence `a`.
Lean index zero corresponds to Hida's index one. -/
def Realizes (a : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  0 < x 1 ∧ x 1 ≤ x 0 ∧ x 0 < 1 ∧
    ∀ i : ℕ, 0 < x (i + 2) ∧ x (i + 2) < x (i + 1) ∧
      x (i + 2) = x i + (a i : ℝ) * x (i + 1) - 1 ∧
      ⌈(1 - x i) / x (i + 1)⌉ = (a i : ℤ)

/-- The affirmative answer to Hida's surjectivity question in §4, p. 19.
Lean index zero corresponds to the paper's index one. -/
def claim : Prop :=
  ∀ a : ℕ → ℕ, (∀ i : ℕ, 0 < a i) → Monotone a →
    ∃ x : ℕ → ℝ, Realizes a x

/-- The constant one code forces a fixed positive drop at each grouped step. -/
theorem result : ¬ claim := by
  intro realize
  obtain ⟨x, hx⟩ :=
    realize (fun _ => 1) (fun _ => Nat.zero_lt_succ 0) (fun _ _ _ => le_rfl)
  unfold Realizes at hx
  obtain ⟨secondPos, secondLeFirst, firstLtOne, orbit⟩ := hx
  let δ : ℝ := 1 - x 0
  have deltaPos : 0 < δ := sub_pos.mpr firstLtOne
  have tailUpper : ∀ n : ℕ, x (n + 1) ≤ x 0 := by
    intro n
    induction n with
    | zero => exact secondLeFirst
    | succ n ih => exact (orbit n).2.1.le.trans ih
  have upper (i : ℕ) : x i ≤ x 0 := by
    cases i with
    | zero => exact le_rfl
    | succ n => exact tailUpper n
  have drop (i : ℕ) : x (i + 2) ≤ x (i + 1) - δ := by
    have remainder : x (i + 2) = x i + x (i + 1) - 1 := by
      simpa only [Nat.cast_one, one_mul] using (orbit i).2.2.1
    rw [remainder]
    change x i + x (i + 1) - 1 ≤ x (i + 1) - (1 - x 0)
    rw [sub_sub_eq_add_sub, add_comm (x (i + 1)) (x 0)]
    exact sub_le_sub_right (add_le_add_left (upper i) (x (i + 1))) 1
  have bound : ∀ n : ℕ, x (n + 1) ≤ x 1 - (n : ℝ) * δ := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, sub_zero] using (le_rfl : x 1 ≤ x 1)
    | succ n ih =>
      calc
        x (n + 1 + 1) ≤ x (n + 1) - δ := drop n
        _ ≤ x 1 - (n : ℝ) * δ - δ := sub_le_sub_right ih δ
        _ = x 1 - ((n + 1 : ℕ) : ℝ) * δ := by
          rw [Nat.cast_succ, add_mul, one_mul, sub_sub]
  have tailPos (n : ℕ) : 0 < x (n + 1) := by
    cases n with
    | zero => exact secondPos
    | succ n => exact (orbit n).1
  obtain ⟨n, nLarge⟩ := exists_nat_gt (x 1 / δ)
  have productLarge : x 1 < (n : ℝ) * δ := (div_lt_iff₀ deltaPos).mp nLarge
  have nonpos : x (n + 1) ≤ 0 := (bound n).trans (sub_nonpos.mpr productLarge.le)
  exact (not_lt_of_ge nonpos) (tailPos n)

end D5.S0.Certificates.Games.HidaAdditiveEuclidSurjectivityRefutation
