/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Projection
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Replay.forces_of_prefixes; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SixVertices/Target06/Upper.forces_ten
   digest: Normalize two successive incident masks and lift checked chain witnesses. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.CatalogCover
import D5.S3.Combinatorics.Graph.Coloring.YoshidaSeven.ChainWitness

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTen

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaSeven.ChainWitness

def appendMask (width root link : Nat) : Nat := root ||| (link <<< width)

private theorem appendMask_bound {width n root link : Nat}
    (hr : root < 2 ^ width) (hl : link < 2 ^ n) :
    appendMask width root link < 2 ^ (width + n) := by
  rw [appendMask]
  apply Nat.or_lt_two_pow (n := width + n) <;> rw [Nat.pow_add]
  · exact hr.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · rw [Nat.shiftLeft_eq, Nat.mul_comm link]
    exact Nat.mul_lt_mul_of_pos_left hl (Nat.two_pow_pos _)

private theorem oldBit {width root link i : Nat} (hi : i < width) :
    (appendMask width root link).testBit i = root.testBit i := by
  simp [appendMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le_of_lt hi]

private theorem newBit {width root link i : Nat} (hr : root < 2 ^ width) :
    (appendMask width root link).testBit (width + i) = link.testBit i := by
  have h : root.testBit (width + i) = false :=
    Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [appendMask, Nat.testBit_or, Nat.testBit_shiftLeft, h]

private theorem packed_bound (table : PackedTable) (width i : Nat) :
    table.read width i < 2 ^ width := by
  induction table generalizing i with
  | page words => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | branch offset left right ihl ihr =>
    unfold PackedTable.read
    split
    · exact ihl _
    · exact ihr _

private theorem catalog_bound (i : Nat) : catalog8 i < 2 ^ 28 :=
  packed_bound _ _ _

/-- The old and incident edges occupy disjoint intervals in graph6 bit order. -/
structure EdgePartition (n width : Nat) : Prop where
  old : ∀ a b : Fin n, a ≠ b → edgeIndex s(a,b) < width
  last : ∀ a : Fin n, edgeIndex s(a.castSucc, Fin.last n) = width + a.val

theorem partition8 : EdgePartition 8 28 := ⟨by decide, by decide⟩
theorem partition9 : EdgePartition 9 36 := ⟨by decide, by decide⟩

private theorem normalize_extension {n width root : Nat} {c : Coloring (n + 1)}
    (partition : EdgePartition n width) (hr : root < 2 ^ width)
    (h : Relabels (c ∘ Sym2.map Fin.castSucc) (packedColoring n root)) :
    ∃ link < 2 ^ n, Relabels c (packedColoring (n + 1) (appendMask width root link)) := by
  obtain ⟨colors, q, swap, hq⟩ := extend_relabels h
  obtain ⟨link, hl, hlink⟩ := link_bits colors
  have fit (a b : Fin (n + 1)) (hne : a ≠ b) :
      extendColoring (packedColoring n root) colors s(a,b) =
        packedColoring (n + 1) (appendMask width root link) s(a,b) := by
    have incident (i : Fin n) :
        extendColoring (packedColoring n root) colors s(i.castSucc, Fin.last n) =
          packedColoring (n + 1) (appendMask width root link) s(i.castSucc, Fin.last n) := by
      simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
      change colors i = (appendMask width root link).testBit
        (edgeIndex s(i.castSucc, Fin.last n))
      rw [partition.last, newBit hr, hlink]
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast j => simpa only [Sym2.eq_swap (a := Fin.last n)] using incident j
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact incident i
      | cast j =>
        simp only [extendColoring, Sym2.lift_mk, Fin.lastCases_castSucc]
        change root.testBit (edgeIndex s(i,j)) =
          (appendMask width root link).testBit (edgeIndex s(i,j))
        exact (oldBit (partition.old i j (hne ∘ congrArg Fin.castSucc))).symm
  refine ⟨link, hl, q, swap, fun a b hab => ?_⟩
  rw [hq a b hab, fit _ _ (q.injective.ne hab)]

/-- The first eight vertices select a catalog root. The remaining vertices
supply successive incident masks in the normalized labeling. -/
theorem normalize_ten (c : Coloring 10) :
    ∃ i < 6178, ∃ link9 < 256, ∃ link10 < 512, Relabels c
      (packedColoring 10 (appendMask 36 (appendMask 28 (catalog8 i) link9) link10)) := by
  let c9 : Coloring 9 := c ∘ Sym2.map Fin.castSucc
  obtain ⟨i, hi, h8⟩ := cover8 (c9 ∘ Sym2.map Fin.castSucc)
  obtain ⟨link9, hl9, h9⟩ := normalize_extension partition8 (catalog_bound i) h8
  have hmask9 : appendMask 28 (catalog8 i) link9 < 2 ^ 36 :=
    appendMask_bound (catalog_bound i) hl9
  obtain ⟨link10, hl10, h10⟩ := normalize_extension partition9 hmask9 h9
  exact ⟨i, hi, link9, hl9, link10, hl10, h10⟩

private theorem checkWitness_eq {t n : Nat} (E : Edges t) (mask : Nat) (r : ChainRow t n) :
    checkWitness E mask r =
      ((decide ((∀ j, (r.masks j).card = j.val + 1) ∧
        (∀ j : Fin 5, r.masks j.castSucc ⊆ r.masks j.succ) ∧
        (∀ j, Function.Injective (r.place j))) &&
        decide (((List.finRange 6).flatMap (used E r)).Nodup)) &&
      (List.finRange 6).all (fun j => (used E r j).all fun i => mask.testBit i == r.color j)) := rfl

def liftRow {t n : Nat} (r : ChainRow t n) : ChainRow t (n + 1) :=
  ⟨r.masks, fun j v => (r.place j v).castSucc, r.color⟩

/-- Extending a host preserves every checked chain on its old vertices. -/
theorem checkWitness_lift {t n width root link : Nat} {E : Edges t} {r : ChainRow t n}
    (partition : EdgePartition n width)
    (hne : ∀ e, (E e).1 ≠ (E e).2) (h : checkWitness E root r = true) :
    checkWitness E (appendMask width root link) (liftRow r) = true := by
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
  have hb : edgeIndex (placed E (r.place j) e) < width :=
    partition.old _ _ ((hinj j).ne (hne e))
  rw [oldBit hb]
  exact List.all_eq_true.mp (List.all_eq_true.mp hcolor j hj) _
    (show edgeIndex (placed E (r.place j) e) ∈ used E r j from hi)

set_option linter.style.longLine.maxLineLength 194

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTen
