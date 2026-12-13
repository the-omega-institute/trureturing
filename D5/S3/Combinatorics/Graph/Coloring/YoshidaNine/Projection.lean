/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Projection
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/FiniteCoverage.ordinaryRows
   digest: Lift an eight-vertex chain or use a checked extension at the exceptional catalog root. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogCover
import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

/-! The order-eight catalog covers the first eight vertices of each order-nine host. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaNine

open SimpleGraph YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaEdgeColoring YoshidaTargetRamsey YoshidaSeven.ChainWitness

/-- The edges of graph6 `F?B@w`, in graph6 order. -/
def targetEdges : Edges 7 := ![(0, 5), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

theorem target_ne : ∀ i, (targetEdges i).1 ≠ (targetEdges i).2 := by decide
private theorem target_distinct :
    Function.Injective (YoshidaSeven.ChainWitness.edge targetEdges) := by decide

abbrev target := graph targetEdges target_ne

def exceptionalIndex : Nat := 85

def extendMask (root link : Nat) : Nat := root ||| (link <<< 28)

private theorem oldIndex_lt (a b : Fin 8) (hne : a ≠ b) :
    edgeIndex s(a,b) < 28 := by decide +revert

private theorem lastIndex (a : Fin 8) :
    edgeIndex s(a.castSucc, Fin.last 8) = 28 + a.val := by decide +revert

private theorem extendMask_oldBit (root link i : Nat) (hi : i < 28) :
    (extendMask root link).testBit i = root.testBit i := by
  simp [extendMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt hi]

private theorem extendMask_lastBit (root link : Nat) (hr : root < 2 ^ 28) (a : Fin 8) :
    (extendMask root link).testBit (28 + a.val) = link.testBit a.val := by
  have h : root.testBit (28 + a.val) = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
  simp [extendMask, Nat.testBit_or, Nat.testBit_shiftLeft, h]

private theorem normalize_extension {c : Coloring 9} {root : Nat} (hr : root < 2 ^ 28)
    (h : Relabels (c ∘ Sym2.map Fin.castSucc) (packedColoring 8 root)) :
    ∃ link < 256, Relabels c (packedColoring 9 (extendMask root link)) := by
  obtain ⟨colors, q, swap, hq⟩ := extend_relabels h
  obtain ⟨link, hl, hlink⟩ := link_bits colors
  have fit (a b : Fin 9) (hne : a ≠ b) :
      extendColoring (packedColoring 8 root) colors s(a,b) =
        packedColoring 9 (extendMask root link) s(a,b) := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast j =>
        rw [Sym2.eq_swap (a := Fin.last 8)]
        simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
        change colors j = (extendMask root link).testBit (edgeIndex s(j.castSucc, Fin.last 8))
        rw [lastIndex, extendMask_lastBit _ _ hr, hlink]
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
        change colors i = (extendMask root link).testBit (edgeIndex s(i.castSucc, Fin.last 8))
        rw [lastIndex, extendMask_lastBit _ _ hr, hlink]
      | cast j =>
        simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc]
        change root.testBit (edgeIndex s(i,j)) = (extendMask root link).testBit (edgeIndex s(i,j))
        exact (extendMask_oldBit root link _ (oldIndex_lt i j (hne ∘ congrArg Fin.castSucc))).symm
  refine ⟨link, hl, q, swap, fun a b hab => ?_⟩
  rw [hq a b hab, fit _ _ (q.injective.ne hab)]

private theorem checkWitness_eq {t n : Nat} (E : Edges t) (mask : Nat) (r : ChainRow t n) :
    checkWitness E mask r =
      ((decide ((∀ j, (r.masks j).card = j.val + 1) ∧
        (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
        (∀ j, Function.Injective (r.place j))) &&
        decide (((List.finRange 6).flatMap (used E r)).Nodup)) &&
      (List.finRange 6).all fun j => (used E r j).all fun i => mask.testBit i == r.color j) := rfl

private def liftRow {t : Nat} (r : ChainRow t 8) : ChainRow t 9 :=
  ⟨r.masks, fun j v => (r.place j v).castSucc, r.color⟩

private theorem checkWitness_lift {t root link : Nat} {E : Edges t} {r : ChainRow t 8}
    (hne : ∀ e, (E e).1 ≠ (E e).2) (h : checkWitness E root r = true) :
    checkWitness E (extendMask root link) (liftRow r) = true := by
  rw [checkWitness_eq] at h ⊢
  obtain ⟨hshape, hcolor⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmaps, hdisjoint⟩ := Bool.and_eq_true_iff.mp hshape
  obtain ⟨hcard, hsub, hinj⟩ := of_decide_eq_true hmaps
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨hcard, hsub, fun j => Fin.castSucc_injective _ |>.comp (hinj j)⟩,
      hdisjoint⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i ∈ used E r j := hi
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hi'
  have hb : edgeIndex (placed E (r.place j) e) < 28 :=
    oldIndex_lt _ _ ((hinj j).ne (hne e))
  rw [extendMask_oldBit _ _ _ hb]
  exact List.all_eq_true.mp (List.all_eq_true.mp hcolor j hj) _
    (show edgeIndex (placed E (r.place j) e) ∈ used E r j from hi)

/-- Each order-eight representative either has a chain itself or has a chain
in every extension by one vertex. -/
theorem forces_of_prefix {t : Nat} {E : Edges t}
    (hne : ∀ i, (E i).1 ≠ (E i).2) (he : Function.Injective (YoshidaSeven.ChainWitness.edge E))
    (rootBound : ∀ i < 6178, catalog8 i < 2 ^ 28)
    (covered : ∀ i < 6178,
      (∃ r : ChainRow t 8, checkWitness E (catalog8 i) r = true) ∨
      (∀ link < 256, ∃ r : ChainRow t 9,
        checkWitness E (extendMask (catalog8 i) link) r = true)) :
    TargetForces (graph E hne) 9 := by
  classical
  intro R
  obtain ⟨i, hi, h⟩ := cover8 (edgeColoring R ∘ Sym2.map Fin.castSucc)
  obtain ⟨link, hl, fit⟩ := normalize_extension (rootBound i hi) h
  rcases covered i hi with ⟨row, checked⟩ | extensions
  · exact checkWitness_sound E hne he R (checkWitness_lift hne checked) fit
  · obtain ⟨row, checked⟩ := extensions link hl
    exact checkWitness_sound E hne he R checked fit

theorem forces_of_checks
    (rootBound : ∀ i < 6178, catalog8 i < 2 ^ 28)
    (ordinaryRows : ∀ i < 6178, i ≠ exceptionalIndex →
      ∃ r, checkWitness targetEdges (catalog8 i) (r : ChainRow 7 8) = true)
    (exceptionalRows : ∀ link < 256,
      ∃ r, checkWitness targetEdges (extendMask (catalog8 exceptionalIndex) link)
        (r : ChainRow 7 9) = true) :
    TargetForces target 9 :=
  forces_of_prefix target_ne target_distinct rootBound (fun i hi => by
    by_cases h : i = exceptionalIndex
    · subst i
      exact Or.inr exceptionalRows
    · exact Or.inl (ordinaryRows i hi h))

-- The utility header contains fully qualified declaration addresses.
set_option linter.style.longLine.maxLineLength 182

end D5.S3.Combinatorics.Graph.Coloring.YoshidaNine
