/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cyclic exterior blocks obey both local laws but fail global intersections. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorFactors

/-! Exterior incidence from Research 23, comment 7898991423. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace CyclicExterior

def shift (d : Fin 7) : Fin 7 :=
  if d = 0 then 1 else if d = 1 then 2 else if d = 3 then 3 else 0

def flags (x : Fin 7) : Finset (Fin 7) := univ.filter fun a => shift (a - x) ≠ 0

def row (d r : Fin 7) : Finset (Fin 7) := {r, r + shift d}
def col (d c : Fin 7) : Finset (Fin 7) := {c, c - shift d}

-- Index blocks in a group by the difference between column and row labels.
def localLaws : Prop :=
  (∀ x, (flags x).card = 3) ∧
  (∀ x y, x ≠ y → (flags x ∩ flags y).card = 1) ∧
  (∀ a : Fin 7, (univ.filter fun x => a ∈ flags x).card = 3) ∧
  (∀ d r c, c ∈ row d r ↔ r ∈ col d c) ∧
  (∀ d r, (row d r).card = if shift d = 0 then 1 else 2) ∧
  (∀ d c, (col d c).card = if shift d = 0 then 1 else 2) ∧
  (∀ d, shift d ≠ 0 → ∀ r : Fin 7,
    (univ.image fun k : Fin 7 => r + k * shift d) = univ) ∧
  (∀ r s, r ≠ s → (∑ d, (row d r ∩ row d s).card) = 1) ∧
  (∀ r s, r ≠ s → (∑ d, (col d r ∩ col d s).card) = 1)

def crossCount (x y : Fin 7) : ℕ :=
  ∑ a : Fin 7, (row (a - x) 0 ∩ row (a - y) 0).card

set_option maxHeartbeats 4000000 in
private theorem local_laws : localLaws := by
  unfold localLaws
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

set_option maxHeartbeats 2000000 in
theorem exterior_witness (x y : Fin 7) (hne : x ≠ y) :
    localLaws ∧ crossCount x y = 7 := by
  have allPairs : ∀ i j : Fin 7, i ≠ j → crossCount i j = 7 := by decide +kernel
  exact ⟨local_laws,allPairs x y hne⟩

end CyclicExterior
end CPECCBridge.Biplane
