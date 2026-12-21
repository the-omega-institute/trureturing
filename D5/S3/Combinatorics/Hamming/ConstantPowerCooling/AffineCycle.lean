/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/AffineCycle
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Disjoint affine matchings form one alternating fourteen-cycle. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.BlockLines

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

def affine (a b x : Fin 7) : Fin 7 := a * x + b

def alternating (a u v d : Fin 7) : Prop :=
  d ≠ 0 ∧
  (∀ r t, affine a u r = affine a v t ↔ t = r + d) ∧
  ∀ r : Fin 7, Function.Bijective (fun k : Fin 7 => r + k * d) ∧
    (r + 6 * d) + d = r

set_option maxHeartbeats 4000000 in
-- The kernel checks the intersection test and translation identities over F7.
theorem affine_cycle (u v : Fin 7) (ne : u ≠ v) :
    ∀ a b : Fin 7, a ≠ 0 → b ≠ 0 →
      ((∀ r, affine a u r ≠ affine b v r) ↔ a = b) ∧ alternating a u v (ratio (u - v) a) := by
  intro a b ha _
  have parallel : ∀ i j p q : Fin 7, (∀ r, affine i p r ≠ affine j q r) → i = j := by
    decide +kernel
  refine ⟨⟨parallel a b u v,?_⟩,?_,?_,?_⟩
  · rintro rfl r e
    exact ne (add_left_cancel e)
  · exact (by decide +kernel : ∀ i p q : Fin 7, i ≠ 0 → p ≠ q →
      ratio (p - q) i ≠ 0) a u v ha ne
  · have shift : ∀ i p q r : Fin 7, i ≠ 0 →
        affine i p r = affine i q (r + ratio (p - q) i) := by decide +kernel
    have inj : ∀ i q r t : Fin 7, i ≠ 0 → affine i q r = affine i q t → r = t := by
      decide +kernel
    intro r t
    rw [shift a u v r ha]
    exact ⟨fun h => inj a v _ _ ha h.symm,fun h => by rw [h]⟩
  · intro r
    have d : ratio (u - v) a ≠ 0 :=
      (by decide +kernel : ∀ i p q : Fin 7, i ≠ 0 → p ≠ q →
        ratio (p - q) i ≠ 0) a u v ha ne
    constructor
    · apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_,rfl⟩
      intro i j eq
      exact (by decide +kernel : ∀ k x y : Fin 7, k ≠ 0 → x * k = y * k → x = y)
        _ i j d (add_left_cancel eq)
    · exact (by decide : ∀ x k : Fin 7, (x + 6 * k) + k = x) _ _

end AffineCover
end CPECCBridge.Biplane
