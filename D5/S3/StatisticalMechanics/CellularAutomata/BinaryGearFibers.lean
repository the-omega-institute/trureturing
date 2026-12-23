/- GID: D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: XOR coarse readout has 512 preimages per target and 512 to the power of depth for independent layers. -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers

private abbrev Word := Fin 3 → Bool
private abbrev Gear := (Word × Word) × (Word × Word)

/-- A gear consists of outer and inner cells, each with an earlier and a current frame.
The coarse readout takes the coordinatewise parity of the two current frames. -/
def coarse (gear : Gear) : Word := fun i => xor (gear.1.2 i) (gear.2.2 i)

private def fiberEquiv (target : Word) : {gear : Gear // coarse gear = target} ≃
    ((Word × Word) × Word) where
  toFun w := (w.1.1, w.1.2.1)
  invFun w := ⟨(w.1, w.2, fun i => xor (w.1.2 i) (target i)), by
    funext i
    change xor (w.1.2 i) (xor (w.1.2 i) (target i)) = target i
    cases w.1.2 i <;> cases target i <;> rfl⟩
  left_inv := by
    rintro ⟨⟨outer, past, present⟩, hw⟩
    have hp : (fun i => xor (outer.2 i) (target i)) = present := by
      funext i
      have hi := congrFun hw i
      change xor (outer.2 i) (present i) = target i at hi
      rw [← hi]
      cases outer.2 i <;> cases present i <;> rfl
    apply Subtype.ext
    change (outer, past, fun i => xor (outer.2 i) (target i)) = (outer, past, present)
    rw [hp]
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- All eight parity targets have exactly 512 microstates. -/
theorem coarse_fiber_card (target : Word) : Fintype.card {gear : Gear // coarse gear = target} = 512 := by
  rw [Fintype.card_congr (fiberEquiv target), Fintype.card_prod, Fintype.card_prod]
  simp

/-- Independent gears at depth `K` have one `512` factor per target, even when the
chosen target differs from layer to layer. The empty product has one state. -/
theorem coarse_depth_fiber_card (K : Nat) (target : Fin K → Word) :
    Fintype.card {gear : Fin K → Gear // (fun k => coarse (gear k)) = target} = 512^K := by
  let e : {gear : Fin K → Gear // (fun k => coarse (gear k)) = target} ≃
      (∀ k : Fin K, {gear : Gear // coarse gear = target k}) :=
    { toFun := fun w k => ⟨w.1 k, congrFun w.2 k⟩
      invFun := fun w => ⟨fun k => (w k).1, funext fun k => (w k).2⟩
      left_inv := fun w => Subtype.ext (by rfl)
      right_inv := fun w => funext fun k => Subtype.ext (by rfl) }
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [coarse_fiber_card]


end D5.S3.StatisticalMechanics.CellularAutomata.BinaryGearFibers
