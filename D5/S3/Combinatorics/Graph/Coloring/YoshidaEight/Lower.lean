/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight.elo_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Lower.zLower
   digest: Check that the seven-vertex partition colorings avoid the three threshold-eight targets. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.Targets
import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds

/-! Check that the seven-vertex partition colorings avoid the three threshold-eight targets. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEight

open SimpleGraph YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaRamseyBounds YoshidaTargetRamsey YoshidaSeven.ChainWitness

private def fiberCount {n k : Nat} (p : Fin n → Fin k) (c : Fin k) : Nat :=
  (Finset.univ.filter fun v => p v = c).card

/-- An injection into the host induces an injection into each appropriate color class. -/
private theorem capacity {n m k : Nat} (f : Fin n ↪ Fin m) (side : Fin m → Fin k) (c : Fin k) :
    fiberCount (side ∘ f) c ≤ fiberCount side c := by
  unfold fiberCount
  rw [← Finset.card_map (s := Finset.univ.filter fun v => (side ∘ f) v = c) f]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩

private def NoMonoPattern {k : Nat} (E : Edges 6) (side : Fin 7 → Fin k)
    (red : Fin k → Fin k → Bool) : Prop :=
  ∀ p : Fin 6 → Fin k, (∀ c, fiberCount p c ≤ fiberCount side c) →
    ∀ b : Bool, ¬ ∀ i, red (p (E i).1) (p (E i).2) = b

private theorem lower_of_partition {k : Nat} {E : Edges 6}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (mask : Nat) (side : Fin 7 → Fin k)
    (red : Fin k → Fin k → Bool)
    (hmask : ∀ a b : Fin 7, a ≠ b → packedColoring 7 mask s(a,b) = red (side a) (side b))
    (hpattern : NoMonoPattern E side red) {n : Nat} (hn : n ≤ 7) :
    ¬ OrdinaryForces (graph E hne) n := by
  apply lower_of_avoider hne (packedColoring 7 mask) _ hn
  intro f b h
  apply hpattern (side ∘ f) (capacity f side) b
  intro i
  exact (hmask _ _ (f.injective.ne (hne i))).symm.trans (h i)

/-- The red edges of FIOxo form K₃,₃ and leave vertex zero isolated. -/
private def zSide : Fin 7 → Fin 3 := ![0,1,2,2,2,1,1]
private def zRed (a b : Fin 3) : Bool := (a != 0) && (b != 0) && (a != b)

private theorem zAvoider_partition : ∀ a b : Fin 7, a ≠ b →
    packedColoring 7 (graph6Mask 7 "FIOxo") s(a,b) = zRed (zSide a) (zSide b) := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem zAvoider_pattern : NoMonoPattern zEdges zSide zRed := by
  unfold NoMonoPattern
  decide

theorem zLower {n : Nat} (hn : n ≤ 7) : ¬ OrdinaryForces zTarget n :=
  lower_of_partition z_ne _ zSide zRed zAvoider_partition zAvoider_pattern hn

/-- The red edges of F?B~o form K₅,₂. -/
private def rcSide : Fin 7 → Fin 2 := ![0,0,0,0,0,1,1]
private def rcRed (a b : Fin 2) : Bool := a != b

private theorem rcAvoider_partition : ∀ a b : Fin 7, a ≠ b →
    packedColoring 7 (graph6Mask 7 "F?B~o") s(a,b) = rcRed (rcSide a) (rcSide b) := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rAvoider_pattern : NoMonoPattern rEdges rcSide rcRed := by
  unfold NoMonoPattern
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cAvoider_pattern : NoMonoPattern cEdges rcSide rcRed := by
  unfold NoMonoPattern
  decide

theorem rLower {n : Nat} (hn : n ≤ 7) : ¬ OrdinaryForces rTarget n :=
  lower_of_partition r_ne _ rcSide rcRed rcAvoider_partition rAvoider_pattern hn

theorem cLower {n : Nat} (hn : n ≤ 7) : ¬ OrdinaryForces cTarget n :=
  lower_of_partition c_ne _ rcSide rcRed rcAvoider_partition cAvoider_pattern hn

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 169

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
