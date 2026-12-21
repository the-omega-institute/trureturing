/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TranslationFactors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TranslationFactors
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Three Hamilton factors need not share translation coordinates. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.AffineCycle

/-! Translation factors and a noncyclic decomposition from Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

def stepEdge (d x y : Fin 7) : Bool :=
  decide (x + d = y ∨ y + d = x)

def once (a b c : Bool) : Bool :=
  (a.toNat + b.toNat + c.toNat == 1)

def tiles (a b c : Fin 7) : Prop :=
  ∀ x y : Fin 7, x ≠ y → once (stepEdge a x y) (stepEdge b x y) (stepEdge c x y) = true

def classes (a b c : Fin 7) : Prop :=
  ∀ i : Fin 7, i ≠ 0 → (i = a ∨ i = -a) ∨ (i = b ∨ i = -b) ∨ (i = c ∨ i = -c)

-- Values are positions in the cycles 0413625 and 0246153.
def posB (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 3 | 4 => 1 | 5 => 6 | _ => 4

def posC (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 6 | 4 => 2 | 5 => 5 | _ => 3

def obstruction : Prop :=
  Function.Bijective posB ∧ Function.Bijective posC ∧
  (∀ x y : Fin 7, x ≠ y →
    once (stepEdge 1 x y) (stepEdge 1 (posB x) (posB y))
      (stepEdge 1 (posC x) (posC y)) = true) ∧
  ¬ ∃ (f : Fin 7 → Fin 7) (d e : Fin 7), Function.Injective f ∧
    (∀ x y, stepEdge 1 x y = stepEdge d (f x) (f y)) ∧
    (∀ x y, stepEdge 1 (posB x) (posB y) = stepEdge e (f x) (f y))

set_option maxHeartbeats 5000000 in
-- Check the two-step and sign identities for all four input coordinates.
private theorem witness : obstruction := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨by unfold Function.Injective; decide +kernel,rfl⟩
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨by unfold Function.Injective; decide +kernel,rfl⟩
  · decide +kernel
  · rintro ⟨f,d,e,inj,h,k⟩
    have two : ∀ i j l t : Fin 7, i ≠ l → stepEdge t i j = true →
        stepEdge t j l = true → stepEdge (t+t) i l = true := by decide +kernel
    have a := two (f 0) (f 1) (f 2) d (inj.ne (by decide))
      (by rw [← h]; decide) (by rw [← h]; decide)
    have b := two (f 1) (f 2) (f 3) d (inj.ne (by decide))
      (by rw [← h]; decide) (by rw [← h]; decide)
    have z : stepEdge e (f 1) (f 3) = true := by rw [← k]; decide
    have same : ∀ i j p q : Fin 7, stepEdge p i j = true → stepEdge q i j = true →
        p = q ∨ p = -q := by decide +kernel
    have hit : stepEdge e (f 0) (f 2) = true := by
      rcases same _ _ _ _ b z with eq | eq
      · rw [← eq]; exact a
      · rw [eq] at a
        exact (by decide : ∀ i j t : Fin 7, stepEdge (-t) i j = true →
          stepEdge t i j = true) _ _ _ a
    rw [← k] at hit
    exact (by decide : stepEdge 1 (posB 0) (posB 2) ≠ true) hit

set_option maxHeartbeats 6000000 in
-- Check the difference classes for all ordered triples and all vertex pairs.
theorem tiles_classification (a b c : Fin 7) (h : tiles a b c) :
    classes a b c ∧ (∀ i j k, classes i j k → tiles i j k) ∧ obstruction := by
  have all : ∀ i j k, tiles i j k ↔ classes i j k := by
    unfold tiles classes
    decide +kernel
  exact ⟨(all a b c).mp h,fun i j k => (all i j k).mpr,witness⟩

end AffineCover
end CPECCBridge.Biplane
