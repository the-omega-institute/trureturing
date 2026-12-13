/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Replay
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Upper.forces_nine; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target26/Upper.roots_checked
   digest: Replay grouped order-nine chains, avoiding colorings, and census relabelings. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Projection
import D5.S3.Combinatorics.Graph.Coloring.YoshidaChainProjection
import D5.S3.Combinatorics.Graph.Coloring.YoshidaRamseyBounds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus

/-! Replay grouped order-nine chains, avoiding colorings, and census relabelings. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaChainProjection YoshidaRamseyBounds YoshidaTargetCensus

private theorem packed_bound (table : PackedTable) (width i : Nat) :
    table.read width i < 2 ^ width := by
  induction table generalizing i with
  | page words => exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  | branch offset left right ihl ihr =>
    unfold PackedTable.read
    split
    · exact ihl _
    · exact ihr _

private theorem catalog_bound (i : Nat) : catalog8 i < 2 ^ 28 :=
  packed_bound _ _ _

/-- Reusable projected chains and the assignments of roots and one-vertex extensions. -/
structure Grouped where
  count8 : Nat
  count9 : Nat
  patterns8 : Nat → Pattern
  patterns9 : Nat → Pattern
  roots : Nat → Nat
  exceptionRoots : List Nat
  incident : Nat → Nat

/-- Unpack the chain word, occupied edges, and red edges from a projected chain. -/
def unpackPattern (wordBits maskBits code : Nat) : Pattern :=
  ⟨code % 2 ^ wordBits, (code >>> wordBits) % 2 ^ maskBits,
    code >>> (wordBits + maskBits)⟩

def checkPattern8 {t : Nat} (E : Edges t) (d : Grouped) (i : Nat) : Bool :=
  (d.patterns8 i).check E 8 4

def checkPattern9 {t : Nat} (E : Edges t) (d : Grouped) (i : Nat) : Bool :=
  (d.patterns9 i).check E 9 4

def checkRoot (d : Grouped) (i : Nat) : Bool :=
  let id := d.roots i
  if id = 0 then d.exceptionRoots.contains i
  else (id ≤ d.count8 : Bool) && (d.patterns8 (id - 1)).fits (catalog8 i)

def checkIncident (d : Grouped) (k : Nat) : Bool :=
  let id := d.incident k
  let i := d.exceptionRoots[k / 256]?.getD 6178
  (0 < id : Bool) && (id ≤ d.count9 : Bool) &&
    (d.patterns9 (id - 1)).fits (extendMask (catalog8 i) (k % 256))

private theorem grouped_coverage {t : Nat} (E : Edges t) (d : Grouped)
    (h8 : ∀ i < d.count8, checkPattern8 E d i = true)
    (h9 : ∀ i < d.count9, checkPattern9 E d i = true)
    (hr : ∀ i < 6178, checkRoot d i = true)
    (hx : ∀ k < d.exceptionRoots.length * 256, checkIncident d k = true)
    (i : Nat) (hi : i < 6178) :
    (∃ r : ChainRow t 8, checkWitness E (catalog8 i) r = true) ∨
      (∀ link < 256, ∃ r : ChainRow t 9,
        checkWitness E (extendMask (catalog8 i) link) r = true) := by
  have h := hr i hi
  by_cases hz : d.roots i = 0
  · right
    simp only [checkRoot, ite_eq_left hz, List.contains_iff_mem] at h
    obtain ⟨slot, hslot, hroot⟩ := List.getElem_of_mem h
    intro link hl
    let k := slot * 256 + link
    have hk : k < d.exceptionRoots.length * 256 := by dsimp [k]; omega
    have hd : k / 256 = slot := by dsimp [k]; omega
    have hm : k % 256 = link := by dsimp [k]; omega
    have hh := hx k hk
    simp only [checkIncident, hd, hm, List.getElem?_eq_getElem hslot, Option.getD_some,
      hroot, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨_, Pattern.sound (h9 _ (by omega)) hh.2⟩
  · left
    simp only [checkRoot, ite_eq_right hz, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, Pattern.sound (h8 _ (by omega)) h.2⟩

/-- Check the universal upper bound from all root assignments and their recorded extensions. -/
theorem forces_of_grouped {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (he : Function.Injective (edge E)) (d : Grouped)
    (h8 : ∀ i < d.count8, checkPattern8 E d i = true)
    (h9 : ∀ i < d.count9, checkPattern9 E d i = true)
    (hr : ∀ i < 6178, checkRoot d i = true)
    (hx : ∀ k < d.exceptionRoots.length * 256, checkIncident d k = true) :
    TargetForces (graph E hne) 9 :=
  forces_of_prefix hne he (fun i _ => catalog_bound i) (grouped_coverage E d h8 h9 hr hx)

-- Only edges with both endpoints already assigned can cause pruning.
private def compatible {t : Nat} (E : Edges t) (mask : Nat) (b : Bool)
    (partialMap : List (Fin 8)) : Bool :=
  (List.finRange 6).all fun i =>
    match partialMap[(E i).1.val]?, partialMap[(E i).2.val]? with
    | some a, some c => mask.testBit (edgeIndex s(a, c)) == b
    | _, _ => true

private def blocked {t : Nat} (E : Edges t) (mask : Nat) (b : Bool) :
    Nat → List (Fin 8) → Bool
  | 0, partialMap => !compatible E mask b partialMap
  | fuel + 1, partialMap => !compatible E mask b partialMap ||
      (List.finRange 8).all fun v =>
        partialMap.contains v || blocked E mask b fuel (partialMap ++ [v])

private theorem compatible_copy {t : Nat} {E : Edges t} {mask : Nat} {b : Bool}
    {f : Fin t ↪ Fin 8} (h : ∀ i, packedColoring 8 mask (placed E f i) = b) (k : Nat) :
    compatible E mask b ((List.ofFn f).take k) = true := by
  apply List.all_eq_true.mpr
  intro i _
  have elem (v : Fin t) :
      ((List.ofFn f).take k)[v.val]? = if v.val < k then some (f v) else none := by
    rw [List.getElem?_take, List.getElem?_ofFn, dite_eq_left v.isLt]
  change (match ((List.ofFn f).take k)[(E i).1.val]?,
      ((List.ofFn f).take k)[(E i).2.val]? with
    | some a, some c => mask.testBit (edgeIndex s(a, c)) == b
    | _, _ => true) = true
  rw [elem, elem]
  by_cases ha : (E i).1.val < k <;> by_cases hc : (E i).2.val < k <;>
    simp only [ha, hc, ite_true, ite_false]
  exact beq_iff_eq.mpr (h i)

private theorem blocked_copy {t : Nat} {E : Edges t} {mask : Nat}
    {b : Bool} {f : Fin t ↪ Fin 8}
    (h : ∀ i, packedColoring 8 mask (placed E f i) = b)
    (fuel k : Nat) (hk : k + fuel = t) :
    blocked E mask b fuel ((List.ofFn f).take k) = false := by
  induction fuel generalizing k with
  | zero => simp [blocked, compatible_copy h]
  | succ fuel ih =>
    have hkt : k < t := by omega
    let v : Fin t := ⟨k, hkt⟩
    have hnot : ¬ f v ∈ (List.ofFn f).take k := by
      rw [List.mem_take_iff_getElem]
      rintro ⟨j, hj, hget⟩
      rw [List.getElem_ofFn] at hget
      have heq := congrArg Fin.val (f.injective hget)
      have hjk : j < k := lt_of_lt_of_le hj (Nat.min_le_left _ _)
      exact (Nat.ne_of_lt hjk) heq
    have htake : (List.ofFn f).take (k+1) = (List.ofFn f).take k ++ [f v] := by
      rw [List.take_succ_eq_append_getElem (by simpa), List.getElem_ofFn]
    simp only [blocked, compatible_copy h, Bool.not_true, Bool.false_or]
    cases hcheck : (List.finRange 8).all (fun a =>
        ((List.ofFn f).take k).contains a ||
          blocked E mask b fuel ((List.ofFn f).take k ++ [a]))
    · rfl
    · have hb := List.all_eq_true.mp hcheck (f v) (List.mem_finRange _)
      have hc : ((List.ofFn f).take k).contains (f v) = false := by simpa
      rw [hc, Bool.false_or, ← htake, ih (k+1) (by omega)] at hb
      cases hb

def checkAvoider {t : Nat} (E : Edges t) (mask : Nat) (b : Bool) : Bool :=
  blocked E mask b t []

/-- Exhaustive backtracking excludes any injective monochromatic placement. -/
private theorem checkAvoider_sound {t : Nat} {E : Edges t} {mask : Nat} {b : Bool}
    (checked : checkAvoider E mask b = true) (f : Fin t ↪ Fin 8) :
    ¬ ∀ i, packedColoring 8 mask (placed E f i) = b := by
  intro h
  have hf : checkAvoider E mask b = false := blocked_copy h t 0 (by simp)
  rw [checked] at hf
  cases hf

/-- An avoiding coloring on eight vertices obstructs ordinary forcing at every smaller
order. The permutation sets only the backtracking search order. -/
theorem lower_of_reordered_avoider {t m mask : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (q : Equiv.Perm (Fin t))
    (checked : ∀ b, checkAvoider (fun i => (q (E i).1, q (E i).2)) mask b = true)
    (hm : m ≤ 8) : ¬ OrdinaryForces (graph E hne) m := by
  apply lower_of_avoider hne (packedColoring 8 mask) _ hm
  intro f b h
  apply checkAvoider_sound (checked b) (q.symm.toEmbedding.trans f)
  intro i
  simpa [placed] using h i

/-- Compare the six-edge witness graph directly with the decoded census representative. -/
noncomputable def censusIso {t : Nat} {E : Edges t} (hne : ∀ i, (E i).1 ≠ (E i).2)
    {label : String} (f : Fin t → Fin (graph6Order label)) (hinj : Function.Injective f)
    (horder : t = graph6Order label)
    (table : ∀ a b, (graph6Graph label).Adj (f a) (f b) ↔
      (List.finRange 6).any (fun i => edge E i == s(a, b)) = true) :
    graph E hne ≃g graph6Graph label where
  toEquiv := Equiv.ofBijective f <|
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simpa using horder⟩
  map_rel_iff' {a b} := by
    change (graph6Graph label).Adj (f a) (f b) ↔
      ∃ i ∈ (Finset.univ : Finset (Fin 6)), edge E i = s(a, b)
    rw [table]
    simp [List.any_eq_true]

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay
