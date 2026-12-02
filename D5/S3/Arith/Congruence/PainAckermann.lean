/- GID: D5/S3/Arith/Congruence/PainAckermann
   generality: I
   mirror-B: D5/B/S3/Arith/Congruence/PainAckermann
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least uniform absorption threshold for the modular Ackermann map modulo 2^k. -/

import Lean.Elab.Tactic.Omega

/-! Universal threshold absorption for the recursion in Definition 2.1 of
Jean-Christophe Pain, *Modular Ackermann maps and hierarchical structures*
(arXiv:2603.25677v2, Conjecture 2.5). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Congruence.PainAckermann

/-- The modular Ackermann map on arbitrary natural inputs. -/
def row (modulus : Nat) : Nat → Nat → Nat
  | 0 => fun n => (n + 1) % modulus
  | depth + 1 => fun n =>
      Nat.rec (row modulus depth 1) (fun _ value => row modulus depth value) n

private theorem row_one (N n : Nat) : row N 1 n = (n + 2) % N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (row N 1 n + 1) % N = (n + 1 + 2) % N
    rw [ih, Nat.mod_add_mod]

private theorem row_two (N n : Nat) : row N 2 n = (2 * n + 3) % N := by
  induction n with
  | zero => exact row_one N 1
  | succ n ih =>
    change row N 1 (row N 2 n) = (2 * (n + 1) + 3) % N
    rw [row_one, ih, Nat.mod_add_mod]
    congr 1

private theorem exponent_lt_power (j : Nat) : j < 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

theorem row_three (N n : Nat) : row N 3 n = (2 ^ (n + 3) - 3) % N := by
  induction n with
  | zero => exact row_two N 1
  | succ n ih =>
    change row N 2 (row N 3 n) = (2 ^ (n + 1 + 3) - 3) % N
    rw [row_two, ih]
    let power : Nat := 2 ^ (n + 3)
    have hp : 3 ≤ power := by
      have := exponent_lt_power (n + 3)
      omega
    have shifted : ((power - 3) % N + 3) % N = power % N := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hp]
    have step (r : Nat) : 2 * r + 3 = (r + 3) + r := by omega
    have hexp : 2 ^ (n + 1 + 3) = power * 2 := Nat.pow_succ 2 (n + 3)
    change (2 * ((power - 3) % N) + 3) % N = _
    rw [step, Nat.add_mod ((power - 3) % N + 3), shifted, Nat.mod_mod, hexp]
    rw [← Nat.add_mod]
    congr 1
    omega

private theorem row_three_threshold (k : Nat) (hk : 3 ≤ k) :
    (∀ n < k - 3, n < row (2 ^ k) 3 n) ∧
    (∀ n ≥ k - 3, row (2 ^ k) 3 n = 2 ^ k - 3) := by
  constructor
  · intro n hn
    have hpow : 2 ^ (n + 3) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hp := exponent_lt_power (n + 3)
    rw [row_three, Nat.mod_eq_of_lt (show 2 ^ (n + 3) - 3 < 2 ^ k by omega)]
    omega
  · intro n hn
    have hexp : n + 3 = k + (n + 3 - k) := by omega
    rw [row_three, hexp, Nat.pow_add]
    have hN := exponent_lt_power k
    have hq : 0 < 2 ^ (n + 3 - k) := by
      have := exponent_lt_power (n + 3 - k)
      omega
    have hsplit :
        2 ^ k * 2 ^ (n + 3 - k) - 3 =
          2 ^ k * (2 ^ (n + 3 - k) - 1) + (2 ^ k - 3) := by
      have hq' : 2 ^ (n + 3 - k) = (2 ^ (n + 3 - k) - 1) + 1 := by omega
      have hmul : 2 ^ k * 2 ^ (n + 3 - k) =
          2 ^ k * (2 ^ (n + 3 - k) - 1) + 2 ^ k := by
        calc
          _ = 2 ^ k * ((2 ^ (n + 3 - k) - 1) + 1) := congrArg (2 ^ k * ·) hq'
          _ = _ := by rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsplit, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (show 2 ^ k - 3 < 2 ^ k by omega)]

private theorem next_row_threshold {N m h c : Nat} (hc : h ≤ c)
    (grow : ∀ n < h, n < row N m n) (absorb : ∀ n ≥ h, row N m n = c) :
    (∀ n < h, n < row N (m + 1) n) ∧ (∀ n ≥ h, row N (m + 1) n = c) := by
  have lower (x : Nat) : min (x + 1) c ≤ row N m x := by
    by_cases hx : x < h
    · have := grow x hx
      omega
    · rw [absorb x (by omega)]
      exact Nat.min_le_right _ _
  let orbit (t : Nat) : Nat := Nat.rec 1 (fun _ value => row N m value) t
  have orbit_bound (t : Nat) : min (t + 1) c ≤ orbit t := by
    induction t with
    | zero => exact Nat.min_le_left _ _
    | succ t ih =>
      change min (t + 1 + 1) c ≤ row N m (orbit t)
      have step := lower (orbit t)
      omega
  have row_eq (n : Nat) : row N (m + 1) n = orbit (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change row N m (row N (m + 1) n) = row N m (orbit (n + 1))
      rw [ih]
  constructor
  · intro n hn
    have bound := orbit_bound (n + 1)
    rw [row_eq]
    omega
  · intro n hn
    have bound := orbit_bound n
    rw [row_eq]
    exact absorb (orbit n) (by omega)

theorem row_threshold (k m : Nat) (hk : 3 ≤ k) (hm : 3 ≤ m) :
    (∀ n < k - 3, n < row (2 ^ k) m n) ∧
    (∀ n ≥ k - 3, row (2 ^ k) m n = 2 ^ k - 3) := by
  have hc : k - 3 ≤ 2 ^ k - 3 := by
    have := exponent_lt_power k
    omega
  obtain ⟨d, rfl⟩ : ∃ d, m = 3 + d := ⟨m - 3, by omega⟩
  clear hm
  induction d with
  | zero => exact row_three_threshold k hk
  | succ d ih =>
    exact next_row_threshold hc ih.1 ih.2

/-- The uniform threshold (k-3) works at every depth at least 3 and is least. -/
theorem least_threshold (k τ : Nat) (hk : 3 ≤ k) :
    (∀ m ≥ 3, ∀ n ≥ τ, row (2 ^ k) m n = 2 ^ k - 3) ↔ k - 3 ≤ τ := by
  constructor
  · intro absorb
    by_cases hτ : k - 3 ≤ τ
    · exact hτ
    exfalso
    specialize absorb 3 (by decide) τ (Nat.le_refl _)
    have hpow : 2 ^ (τ + 3) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [row_three, Nat.mod_eq_of_lt (show 2 ^ (τ + 3) - 3 < 2 ^ k by omega)] at absorb
    have hp := exponent_lt_power (τ + 3)
    omega
  · intro hτ m hm n hn
    exact (row_threshold k m hk hm).2 n (Nat.le_trans hτ hn)

theorem pain_conjecture_2_5 (k : Nat) (hk : 3 ≤ k) :
    ∀ m ≥ 3, ∃ τ ≤ k, ∀ n ≥ τ, row (2 ^ k) m n = 2 ^ k - 3 := by
  intro m hm
  exact ⟨k - 3, by omega, (row_threshold k m hk hm).2⟩

end D5.S3.Arith.Congruence.PainAckermann
