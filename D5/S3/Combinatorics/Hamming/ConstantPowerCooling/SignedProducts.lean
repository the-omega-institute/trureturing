/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SignedProducts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SignedProducts
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Affine double covers force signed cross products of block slopes. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ProjectedBalance

/-! Exterior incidence from Research 23, comment 7911336515. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

abbrev Slopes := Fin 7 → Fin 7 → Fin 7

def shade (u : Fin 7) : Fin 3 :=
  if u = 1 ∨ u = 6 then 0 else if u = 2 ∨ u = 5 then 1 else 2

def shades (S : Slopes) : Rows := fun x a => shade (S x a)

-- For nonzero v its fifth power is the inverse modulo seven.
def ratio (u v : Fin 7) := u * v ^ 5

def covers (S : Slopes) : Prop :=
  (∀ x a, S x a ≠ 0) ∧
  ∀ x y, x ≠ y → ∃ s b : Labels, doubleCover s b ∧
    ∀ r, mass s r = ∑ a : Fin 7,
      if ratio (S x a) (S y a) = r then weight x a * weight y a else 0

def signedProducts (S : Slopes) : Prop :=
  ∀ x y a b, S x a * S y b = S x b * S y a ∨ S x a * S y b = -(S x b * S y a)

private theorem push (S : Slopes) (h : covers S) : projected (shades S) := by
  intro x y ne t
  obtain ⟨s,b,hb,m⟩ := h.2 x y ne
  let T := univ.filter fun r => shade r = t
  have div : 7 ∣ ∑ r ∈ T, mass s r := by
    apply dvd_sum
    intro r _
    exact ⟨copies s b r 0,(slope_balance s b r _ hb rfl).1 0⟩
  simp_rw [m] at div
  rw [sum_comm] at div
  rw [sum_filter]
  convert div using 1
  apply sum_congr rfl
  intro a _
  have e : ratio (S x a) (S y a) ∈ T ↔ shades S x a - shades S y a = t := by
    simp only [T,mem_filter,mem_univ,true_and,shades]
    rw [(by decide : ∀ u v : Fin 7, u ≠ 0 → v ≠ 0 →
      shade (ratio u v) = shade u - shade v) _ _ (h.1 x a) (h.1 y a)]
  rw [sum_ite_eq]
  by_cases p : ratio (S x a) (S y a) ∈ T
  · rw [ite_eq_left (e.mp p),ite_eq_left p]
  · rw [ite_eq_right (mt e.mpr p),ite_eq_right p]

set_option maxHeartbeats 3000000 in
-- Verify the signed product test for four nonzero field elements in the kernel.
private theorem sign_test : ∀ i j k l : Fin 7, i ≠ 0 → j ≠ 0 → k ≠ 0 → l ≠ 0 →
    shade i + shade j = shade k + shade l → i * j = k * l ∨ i * j = -(k * l) := by
  decide +kernel

theorem signed_products (S : Slopes) (x : Fin 7) (v : Word)
    (h : covers S) (hv : centered (shades S) x = v) :
    (∀ y a, shades S y a = v a + ∑ j, shades S y j) ∧ signedProducts S := by
  have e := projected_balance (shades S) x v (push S h) hv
  refine ⟨e,?_⟩
  intro i j a b
  apply sign_test _ _ _ _ (h.1 i a) (h.1 j b) (h.1 i b) (h.1 j a)
  change shades S i a + shades S j b = shades S i b + shades S j a
  rw [e i a,e j b,e i b,e j a]
  ac_rfl

end AffineCover
end CPECCBridge.Biplane
