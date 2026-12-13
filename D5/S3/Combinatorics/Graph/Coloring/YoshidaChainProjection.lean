/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaChainProjection
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Checked.forces; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEight/Elo/Checked.catalogWitness_checked
   digest: Check projected colors on the occupied edges of six-link chain witnesses. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogCover

/-! Check projected colors on the occupied edges of six-link chain witnesses. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaChainProjection

open YoshidaCycleProbe
open YoshidaEdgeColoring YoshidaTargetRamsey YoshidaSeven.ChainWitness

private def occupied {t n : Nat} (E : Edges t) (r : ChainRow t n) : List Nat :=
  (List.finRange 6).flatMap (used E r)

private def bitMask : List Nat → Nat
  | [] => 0
  | i :: tail => (1 <<< i) ||| bitMask tail

private theorem testBit_bitMask (xs : List Nat) (j : Nat) :
    (bitMask xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [bitMask]
  | cons i rest ih =>
    simp only [bitMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    have oneBit : ((1 : Nat) <<< i).testBit j = true ↔ j = i := by
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    rw [oneBit]

private def distinctFrom (seen : Nat) : List Nat → Bool
  | [] => true
  | i :: rest => !(seen.testBit i) && distinctFrom (seen ||| (1 <<< i)) rest

private theorem distinctFrom_sound (seen : Nat) (indices : List Nat)
    (h : distinctFrom seen indices = true) :
    indices.Nodup ∧ ∀ i ∈ indices, seen.testBit i = false := by
  induction indices generalizing seen with
  | nil => simp
  | cons i rest ih =>
    change (!(seen.testBit i) && distinctFrom (seen ||| (1 <<< i)) rest) = true at h
    obtain ⟨hnew, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hnodup, hbits⟩ := ih _ hrest
    have hbits' (j : Nat) (hj : j ∈ rest) :=
      Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using hbits j hj)
    refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
    · intro hi
      have hset := (testBit_bitMask [i] i).mpr (by simp)
      have h := (hbits' i hi).2
      change (((1 <<< i) ||| bitMask []).testBit i = true) at hset
      rw [Nat.testBit_or, h, bitMask, Nat.zero_testBit, Bool.or_false] at hset
      exact Bool.noConfusion hset
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa using hnew
      · exact (hbits' j hj).1

private def checkFast {t n : Nat} (E : Edges t) (mask : Nat) (r : ChainRow t n) : Bool :=
  ((List.finRange 6).all fun j =>
    (active r j).length == j.val + 1 &&
    decide (List.ofFn (r.place j)).Nodup &&
    (used E r j).all fun i => mask.testBit i == r.color j) &&
  ((List.finRange 5).all fun j => (active r j.castSucc).all fun i => i ∈ r.masks j.succ) &&
  distinctFrom 0 (occupied E r)

private theorem checkFast_and_projection_sound {t n : Nat} {E : Edges t}
    {red host : Nat} {r : ChainRow t n} (h : checkFast E red r = true)
    (agreement : host &&& bitMask (occupied E r) = red) :
    checkWitness E host r = true := by
  obtain ⟨hchecks, hfold⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hlink, hsub⟩ := Bool.and_eq_true_iff.mp hchecks
  have link (j : Fin 6) := List.all_eq_true.mp hlink j (List.mem_finRange j)
  have hcard (j : Fin 6) : (r.masks j).card = j.val + 1 := by
    have hl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (link j)).1).1
    have hc : (active r j).toFinset = r.masks j := by
      ext i
      simp [mem_active]
    rw [← hc, List.toFinset_card_of_nodup]
    · exact hl
    · exact (List.nodup_finRange _).filter _
  have hinj (j : Fin 6) : Function.Injective (r.place j) := by
    exact List.nodup_ofFn.mp
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (link j)).1).2)
  have hsubset (j : Fin 5) : r.masks j.castSucc ⊆ r.masks j.succ := by
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hsub j (List.mem_finRange j)) i ((mem_active _ _ _).mpr hi))
  change (decide ((∀ j, (r.masks j).card = j.val + 1) ∧
    (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
    (∀ j, Function.Injective (r.place j))) &&
    decide (occupied E r).Nodup &&
    (List.finRange 6).all (fun j => (used E r j).all fun i => host.testBit i == r.color j)) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hcard, hsubset, hinj⟩,
    decide_eq_true (distinctFrom_sound 0 (occupied E r) hfold).1⟩, ?_⟩
  refine List.all_eq_true.mpr fun j hj => List.all_eq_true.mpr fun i hi => ?_
  have hseen : (bitMask (occupied E r)).testBit i = true :=
    (testBit_bitMask _ _).mpr (List.mem_flatMap.mpr ⟨j, hj, hi⟩)
  have hbit := congrArg (fun a : Nat => a.testBit i) agreement
  simp only [Nat.testBit_and, hseen, Bool.and_true] at hbit
  rw [hbit]
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (link j)).2 i hi

/-- A chain and the projection of a host coloring to its occupied edges. -/
structure Pattern where
  word : Nat
  edges : Nat
  red : Nat

def decodePattern (encoded : Nat) : Pattern :=
  ⟨encoded % 2^150, (encoded >>> 150) % 2^28, (encoded >>> 178) % 2^28⟩

/-- Decode a projected pattern at the specified host order and vertex width. -/
def Pattern.row {t : Nat} (n width : Nat) [NeZero n] (p : Pattern) : ChainRow t n :=
  decodeChain width p.word

/-- Check the placements, nested link masks, colors and occupied edge positions. -/
def Pattern.check {t : Nat} (E : Edges t) (n width : Nat) [NeZero n] (p : Pattern) : Bool :=
  let r := p.row n width
  checkFast E p.red r && (p.edges == bitMask (occupied E r))

/-- Test whether the host has the required colors on every occupied edge. -/
def Pattern.fits (p : Pattern) (host : Nat) : Bool :=
  (host &&& p.edges) == p.red

theorem Pattern.sound {t n width host : Nat} [NeZero n] {E : Edges t} {p : Pattern}
    (checked : p.check E n width = true) (fit : p.fits host = true) :
    checkWitness E host (p.row n width) = true := by
  obtain ⟨hfast, hmask⟩ := Bool.and_eq_true_iff.mp checked
  apply checkFast_and_projection_sound hfast
  rw [← beq_iff_eq.mp hmask]
  exact beq_iff_eq.mp fit

def checkCatalogRow (count : Nat) (patterns : Nat → Pattern) (group : Nat → Nat)
    (i : Nat) : Bool :=
  let g := group i
  (g < count : Bool) && (patterns g).fits (catalog8 i)

theorem checkCatalogRow_sound {E : Edges 6} {count : Nat}
    {patterns : Nat → Pattern} {group : Nat → Nat}
    (patterns_checked : ∀ g < count, (patterns g).check E 8 3 = true) {i : Nat}
    (row_checked : checkCatalogRow count patterns group i = true) :
    checkWitness E (catalog8 i) ((patterns (group i)).row 8 3) = true := by
  obtain ⟨hgroup, hfits⟩ := Bool.and_eq_true_iff.mp row_checked
  exact Pattern.sound (patterns_checked _ (of_decide_eq_true hgroup)) hfits

theorem forces_of_catalog {E : Edges 6} (hne : ∀ i, (E i).1 ≠ (E i).2)
    (he : Function.Injective (YoshidaSeven.ChainWitness.edge E)) (witness : Nat → ChainRow 6 8)
    (checked : ∀ i < 6178, checkWitness E (catalog8 i) (witness i) = true) :
    TargetForces (graph E hne) 8 := by
  intro R
  classical
  obtain ⟨i, hi, hr⟩ := cover8 (edgeColoring R)
  exact checkWitness_sound E hne he R (checked i hi) hr

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 200

end D5.S3.Combinatorics.Graph.Coloring.YoshidaChainProjection
