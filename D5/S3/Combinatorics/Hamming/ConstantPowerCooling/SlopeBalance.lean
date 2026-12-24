/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: An affine double cover has uniform intercepts at each slope. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness

/-! Exterior incidence from Research 23, comment 7900993014. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

abbrev Labels := Fin 14 → Fin 7

def doubleCover (s b : Labels) : Prop :=
  ∀ x y : Fin 7, (∑ i, if s i * x + b i = y then 1 else (0 : ℕ)) = 2

def mass (s : Labels) (t : Fin 7) : ℕ :=
  ∑ i, if s i = t then 1 else 0

def copies (s b : Labels) (t c : Fin 7) : ℕ :=
  ∑ i, if s i = t ∧ b i = c then 1 else 0

set_option maxHeartbeats 4000000 in
private theorem crossing :
    ∀ a b t c : Fin 7,
      (∑ x : Fin 7, if a * x + b = t * x + c then 1 else (0 : ℕ)) +
        (if a = t then 1 else 0) =
        1 + 7 * (if a = t ∧ b = c then 1 else 0) := by
  decide +kernel

theorem slope_balance (s b : Labels) (t : Fin 7) (m : ℕ)
    (h : doubleCover s b) (hm : mass s t = m) :
    (∀ c, m = 7 * copies s b t c) ∧ (m = 0 ∨ m = 7 ∨ m = 14) := by
  have balance (c : Fin 7) : m = 7 * copies s b t c := by
    have eq := sum_congr (s₁ := (univ : Finset (Fin 14))) rfl
      (fun i _ => crossing (s i) (b i) t c)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm] at eq
    have e : (∑ x : Fin 7, ∑ i, if s i * x + b i = t * x + c then 1 else (0 : ℕ)) = 14 := by
      rw [sum_congr rfl (g := fun _ => 2) (fun x _ => h x (t * x + c))]
      decide
    rw [e,show (∑ _i : Fin 14, (1 : ℕ)) = 14 by decide] at eq
    unfold mass at hm
    unfold copies
    omega
  have le : mass s t ≤ 14 := by
    unfold mass
    calc
      _ ≤ ∑ _i : Fin 14, (1 : ℕ) := by
        apply sum_le_sum
        intro i _
        split <;> decide
      _ = 14 := by decide
  have := balance 0
  exact ⟨balance,by omega⟩

end AffineCover
end CPECCBridge.Biplane
