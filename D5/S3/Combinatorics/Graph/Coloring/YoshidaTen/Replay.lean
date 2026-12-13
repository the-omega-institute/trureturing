/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Replay
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.forces_ten; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.roots_checked
   digest: Check packed chains and assignments at the three host orders. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Projection
import D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay
import D5.S3.Combinatorics.Graph.Coloring.YoshidaChainProjection

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaEdgeColoring YoshidaTargetRamsey YoshidaSeven.ChainWitness YoshidaChainProjection

/-- Each root has a K8 witness or every K9 extension is covered by a K9 witness
or witnesses for all its K10 extensions. -/
def PrefixCovered {t : Nat} (E : Edges t) (i : Nat) : Prop :=
  (∃ r : ChainRow t 8, checkWitness E (catalog8 i) r = true) ∨
  (∀ link9 < 256,
    let mask9 := appendMask 28 (catalog8 i) link9
    (∃ r : ChainRow t 9, checkWitness E mask9 r = true) ∨
    (∀ link10 < 512, ∃ r : ChainRow t 10,
      checkWitness E (appendMask 36 mask9 link10) r = true))

theorem forces_of_prefixes {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (he : Function.Injective (edge E))
    (covered : ∀ i < 6178, PrefixCovered E i) :
    TargetForces (graph E hne) 10 := by
  classical
  intro R
  obtain ⟨i, hi, link9, hlink9, link10, hlink10, fit⟩ :=
    normalize_ten (edgeColoring R)
  rcases covered i hi with ⟨row, hrow⟩ | extensions9
  · exact checkWitness_sound E hne he R
      (checkWitness_lift partition9 hne (checkWitness_lift partition8 hne hrow)) fit
  · rcases extensions9 link9 hlink9 with ⟨row, hrow⟩ | extensions10
    · exact checkWitness_sound E hne he R (checkWitness_lift partition9 hne hrow) fit
    · obtain ⟨row, hrow⟩ := extensions10 link10 hlink10
      exact checkWitness_sound E hne he R hrow fit

/-- Pattern IDs are one-based. A zero selects one of the listed branches.
A K10 branch key is the K9 assignment index, namely the K8 branch slot
times 256 plus its incident mask. -/
structure Grouped where
  count8 : Nat
  count9 : Nat
  count10 : Nat
  patterns8 : Nat → Pattern
  patterns9 : Nat → Pattern
  patterns10 : Nat → Pattern
  ids8 : Nat → Nat
  branches8 : List Nat
  ids9 : Nat → Nat
  branches9 : List Nat
  ids10 : Nat → Nat

private def host9 (d : Grouped) (k : Nat) : Nat :=
  appendMask 28 (catalog8 (d.branches8[k / 256]?.getD 6178)) (k % 256)

private def host10 (d : Grouped) (k : Nat) : Nat :=
  appendMask 36 (host9 d (d.branches9[k / 512]?.getD (d.branches8.length * 256))) (k % 512)

/-- In addition to the canonical decoded pattern check, require every literal
vertex field to be in range before conversion to `Fin`. -/
def checkPattern {t : Nat} (E : Edges t) (n : Nat) [NeZero n] (p : Pattern) : Bool :=
  p.check E n 4 &&
  (p.word < 2 ^ (6 * (7 + 4 * t)) : Bool) &&
  (List.range 6).all (fun j => (List.range t).all (fun v =>
    ((p.word >>> ((7 + 4 * t) * j + 6 + 4 * v)) % 16 < n : Bool)))

def checkRoot (d : Grouped) (i : Nat) : Bool :=
  let id := d.ids8 i
  if id = 0 then d.branches8.contains i
  else (id ≤ d.count8 : Bool) && (d.patterns8 (id - 1)).fits (catalog8 i)

def checkIncident (d : Grouped) (k : Nat) : Bool :=
  let id := d.ids9 k
  if id = 0 then d.branches9.contains k
  else (id ≤ d.count9 : Bool) && (d.patterns9 (id - 1)).fits (host9 d k)

def checkLeaf (d : Grouped) (k : Nat) : Bool :=
  let id := d.ids10 k
  (0 < id : Bool) && (id ≤ d.count10 : Bool) && (d.patterns10 (id - 1)).fits (host10 d k)

private theorem pattern_sound {t n host : Nat} {E : Edges t} {p : Pattern}
    [NeZero n] (checked : checkPattern E n p = true) (fit : p.fits host = true) :
    checkWitness E host (p.row n 4) = true :=
  Pattern.sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 fit

set_option maxRecDepth 2048 in
theorem grouped_coverage {t : Nat} (E : Edges t) (d : Grouped)
    (h8 : ∀ i < d.count8, checkPattern E 8 (d.patterns8 i) = true)
    (h9 : ∀ i < d.count9, checkPattern E 9 (d.patterns9 i) = true)
    (h10 : ∀ i < d.count10, checkPattern E 10 (d.patterns10 i) = true)
    (hr : ∀ i < 6178, checkRoot d i = true)
    (hx : ∀ k < d.branches8.length * 256, checkIncident d k = true)
    (hy : ∀ k < d.branches9.length * 512, checkLeaf d k = true)
    (i : Nat) (hi : i < 6178) : PrefixCovered E i := by
  have h := hr i hi
  by_cases hz : d.ids8 i = 0
  · right
    simp only [checkRoot, ite_eq_left hz, List.contains_iff_mem] at h
    obtain ⟨slot8, hslot8, hroot⟩ := List.getElem_of_mem h
    intro link9 hl9
    let k := slot8 * 256 + link9
    have hk : k < d.branches8.length * 256 := by dsimp [k]; omega
    have hd9 : k / 256 = slot8 := by dsimp [k]; omega
    have hm9 : k % 256 = link9 := by dsimp [k]; omega
    have hhost9 : host9 d k = appendMask 28 (catalog8 i) link9 := by
      simp only [host9, hd9, hm9, List.getElem?_eq_getElem hslot8, Option.getD_some, hroot]
    have hh := hx k hk
    by_cases hzero : d.ids9 k = 0
    · right
      simp only [checkIncident, ite_eq_left hzero, List.contains_iff_mem] at hh
      obtain ⟨slot9, hslot9, hprefix⟩ := List.getElem_of_mem hh
      intro link10 hl10
      let q := slot9 * 512 + link10
      have hq : q < d.branches9.length * 512 := by dsimp [q]; omega
      have hd10 : q / 512 = slot9 := by dsimp [q]; omega
      have hm10 : q % 512 = link10 := by dsimp [q]; omega
      have hh := hy q hq
      simp only [checkLeaf, host10, hd10, hm10, List.getElem?_eq_getElem hslot9,
        Option.getD_some, hprefix, hhost9, Bool.and_eq_true, decide_eq_true_eq] at hh
      have hbound : d.ids10 q - 1 < d.count10 := by have := hh.1; omega
      exact ⟨_, pattern_sound (h10 _ hbound) hh.2⟩
    · left
      simp only [checkIncident, ite_eq_right hzero, hhost9,
        Bool.and_eq_true, decide_eq_true_eq] at hh
      have hbound : d.ids9 k - 1 < d.count9 := by have := hh.1; omega
      exact ⟨_, pattern_sound (h9 _ hbound) hh.2⟩
  · left
    simp only [checkRoot, ite_eq_right hz, Bool.and_eq_true, decide_eq_true_eq] at h
    have hbound : d.ids8 i - 1 < d.count8 := by have := h.1; omega
    exact ⟨_, pattern_sound (h8 _ hbound) h.2⟩

set_option linter.style.longLine.maxLineLength 235

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen
