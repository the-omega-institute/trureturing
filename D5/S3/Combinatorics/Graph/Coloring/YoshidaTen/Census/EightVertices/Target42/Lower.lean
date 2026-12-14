/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Lower
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42.exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/EightVertices/Target42/Lower.lower_bound
   digest: The nine-vertex coloring H???F~} avoids G?o__K in both colors. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42.Data
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.TwinAvoider
namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaRamseyBounds

private def avoidMask : Nat := graph6Mask 9 "H???F~}"

private def classes : Fin 9 → Fin 2 := ![0, 0, 0, 0, 0, 0, 0, 1, 1]
private def capacity : Fin 2 → Nat := ![7, 2]
private def color : Fin 2 → Fin 2 → Bool := ![![false, true], ![true, false]]

private theorem sizes : ∀ c, classCount classes c = capacity c := by decide

private theorem colors : ∀ a b : Fin 9, a ≠ b →
    packedColoring 9 avoidMask s(a,b) = color (classes a) (classes b) := by decide

set_option maxRecDepth 8192 in
private theorem blue_0_32 : ∀ i, 0 ≤ i → i < 32 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 0) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_32_64 : ∀ i, 32 ≤ i → i < 64 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 32) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_64_96 : ∀ i, 64 ≤ i → i < 96 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 64) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_96_128 : ∀ i, 96 ≤ i → i < 128 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 96) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_128_160 : ∀ i, 128 ≤ i → i < 160 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 128) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_160_192 : ∀ i, 160 ≤ i → i < 192 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 160) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_192_224 : ∀ i, 192 ≤ i → i < 224 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 192) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem blue_224_256 : ∀ i, 224 ≤ i → i < 256 → rejectsClass edges capacity color false i = true :=
  checkBlock_sound (start := 224) (count := 32) rfl

private theorem blue_checked : ∀ f : Fin 8 → Fin 2,
    ¬ ClassPlacement edges capacity color false f :=
  rejectsClass_sound (fun i hi => (replay_split (replay_split (replay_split blue_0_32 blue_32_64)
    (replay_split blue_64_96 blue_96_128)) (replay_split (replay_split blue_128_160 blue_160_192)
    (replay_split blue_192_224 blue_224_256))) i (Nat.zero_le _) hi)

set_option maxRecDepth 8192 in
private theorem red_0_32 : ∀ i, 0 ≤ i → i < 32 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 0) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_32_64 : ∀ i, 32 ≤ i → i < 64 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 32) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_64_96 : ∀ i, 64 ≤ i → i < 96 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 64) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_96_128 : ∀ i, 96 ≤ i → i < 128 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 96) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_128_160 : ∀ i, 128 ≤ i → i < 160 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 128) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_160_192 : ∀ i, 160 ≤ i → i < 192 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 160) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_192_224 : ∀ i, 192 ≤ i → i < 224 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 192) (count := 32) rfl

set_option maxRecDepth 8192 in
private theorem red_224_256 : ∀ i, 224 ≤ i → i < 256 → rejectsClass edges capacity color true i = true :=
  checkBlock_sound (start := 224) (count := 32) rfl

private theorem red_checked : ∀ f : Fin 8 → Fin 2,
    ¬ ClassPlacement edges capacity color true f :=
  rejectsClass_sound (fun i hi => (replay_split (replay_split (replay_split red_0_32 red_32_64)
    (replay_split red_64_96 red_96_128)) (replay_split (replay_split red_128_160 red_160_192)
    (replay_split red_192_224 red_224_256))) i (Nat.zero_le _) hi)

private theorem avoider_noMono (f : Fin 8 ↪ Fin 9) (b : Bool) :
    ¬ ∀ i, packedColoring 9 avoidMask (placed edges f i) = b := by
  cases b
  · exact twin_avoider_sound edges_ne classes capacity color sizes colors blue_checked f
  · exact twin_avoider_sound edges_ne classes capacity color sizes colors red_checked f

theorem lower_bound {m : Nat} (hm : m ≤ 9) : ¬ OrdinaryForces target m :=
  lower_of_avoider edges_ne (packedColoring 9 avoidMask) avoider_noMono hm

set_option linter.style.longLine.maxLineLength 226

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.EightVertices.Target42
