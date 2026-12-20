/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/LabelRanks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/LabelRanks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered label ranks describe the factors of a Callan tree cut. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting

/-! Ordered label ranks describe the factors of a Callan tree cut. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- A zero-based rank selects a label from the increasing list of vertices. -/
def labelAt (labels : List Nat) (i : Nat) : Nat := labels.getD i 0

/-- The zero-based rank of a label that belongs to the list. -/
def labelRank (labels : List Nat) (a : Nat) : Nat := labels.idxOf a

theorem labelAt_eq_getElem {labels : List Nat} {i : Nat} (hi : i < labels.length) :
    labelAt labels i = labels[i] := by
  simp [labelAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem labelAt_mem {labels : List Nat} {i : Nat} (hi : i < labels.length) :
    labelAt labels i ∈ labels := by
  rw [labelAt_eq_getElem hi]
  exact List.getElem_mem _

theorem labelAt_lt {labels : List Nat} (hs : labels.Pairwise (· < ·)) {i j : Nat}
    (hi : i < j) (hj : j < labels.length) : labelAt labels i < labelAt labels j := by
  have hi' : i < labels.length := Nat.lt_trans hi hj
  rw [labelAt_eq_getElem hi', labelAt_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp hs i j hi' hj hi

theorem labelRank_lt_length {labels : List Nat} {a : Nat} (ha : a ∈ labels) :
    labelRank labels a < labels.length := List.idxOf_lt_length_iff.mpr ha

theorem labelAt_labelRank {labels : List Nat} {a : Nat} (ha : a ∈ labels) :
    labelAt labels (labelRank labels a) = a := by
  rw [labelAt_eq_getElem (labelRank_lt_length ha)]
  exact List.getElem_idxOf _

private theorem labelRank_labelAt {labels : List Nat} (hs : labels.Pairwise (· < ·))
    {i : Nat} (hi : i < labels.length) : labelRank labels (labelAt labels i) = i := by
  have hn : labels.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  apply (hn.getElem_inj_iff (hi := labelRank_lt_length (labelAt_mem hi)) (hj := hi)).mp
  rw [← labelAt_eq_getElem (labelRank_lt_length (labelAt_mem hi)),
    labelAt_labelRank (labelAt_mem hi), labelAt_eq_getElem hi]

private theorem labelRank_lt {labels : List Nat} (hs : labels.Pairwise (· < ·))
    {a b : Nat} (ha : a ∈ labels) (hb : b ∈ labels) (hab : a < b) :
    labelRank labels a < labelRank labels b := by
  by_contra hn
  have hle : labelRank labels b ≤ labelRank labels a := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt | he
  · have h := labelAt_lt hs hlt (labelRank_lt_length ha)
    rw [labelAt_labelRank hb, labelAt_labelRank ha] at h
    omega
  · have he := congrArg (labelAt labels) he
    rw [labelAt_labelRank hb, labelAt_labelRank ha] at he
    omega

private theorem map_range_labelAt (labels : List Nat) :
    (List.range labels.length).map (labelAt labels) = labels := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map, List.getElem_range, labelAt_eq_getElem h₂]

private theorem map_labelRank (labels : List Nat) (hs : labels.Pairwise (· < ·)) :
    labels.map (labelRank labels) = List.range labels.length := by
  calc
    labels.map (labelRank labels) =
        ((List.range labels.length).map (labelAt labels)).map (labelRank labels) :=
      congrArg (List.map (labelRank labels)) (map_range_labelAt labels).symm
    _ = List.range labels.length := ?_
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (List.range labels.length)]
  apply List.map_congr_left
  intro i hi
  exact labelRank_labelAt hs (List.mem_range.mp hi)

/-- Assign prescribed increasing labels and standardize back by rank. -/
def relabelEquiv (n : Nat) (labels : List Nat) (hlen : labels.length = n + 1)
    (hs : labels.Pairwise (· < ·)) : Trees n ≃ TreesOn labels where
  toFun t := ⟨t.1.relabel (labelAt labels), by
    have hf : ∀ a ∈ t.1.labels, ∀ b ∈ t.1.labels, a < b → labelAt labels a < labelAt labels b := by
      intro a ha b hb hab
      exact labelAt_lt hs hab (hlen.symm ▸ List.mem_range.mp (t.2.1.mem_iff.mp hb))
    refine ⟨?_, t.1.relabel_heap _ hf t.2.2.1, t.1.relabel_leaves_increasing _ hf t.2.2.2⟩
    rw [Tree.labels_relabel]
    have hp := t.2.1.map (labelAt labels)
    rw [← hlen, map_range_labelAt] at hp
    exact hp⟩
  invFun t := ⟨t.1.relabel (labelRank labels), by
    have hf : ∀ a ∈ t.1.labels, ∀ b ∈ t.1.labels, a < b → labelRank labels a < labelRank labels b := by
      intro a ha b hb hab
      exact labelRank_lt hs (t.2.1.mem_iff.mp ha) (t.2.1.mem_iff.mp hb) hab
    refine ⟨?_, t.1.relabel_heap _ hf t.2.2.1, t.1.relabel_leaves_increasing _ hf t.2.2.2⟩
    rw [Tree.labels_relabel]
    have he := map_labelRank labels hs
    rw [hlen] at he
    have hp := t.2.1.map (labelRank labels)
    rwa [he] at hp⟩
  left_inv t := by
    apply Subtype.ext
    change (t.1.relabel (labelAt labels)).relabel (labelRank labels) = t.1
    rw [Tree.relabel_comp]
    exact t.1.relabel_eq_of_eqOn _ (fun i hi =>
      labelRank_labelAt hs (hlen.symm ▸ List.mem_range.mp (t.2.1.mem_iff.mp hi)))
  right_inv t := by
    apply Subtype.ext
    change (t.1.relabel (labelRank labels)).relabel (labelAt labels) = t.1
    rw [Tree.relabel_comp]
    exact t.1.relabel_eq_of_eqOn _ (fun a ha => labelAt_labelRank (t.2.1.mem_iff.mp ha))

theorem Tree.firstLeaf_mem (t : Tree) : t.firstLeaf ∈ t.leafLabels := by
  obtain ⟨a, rest, h⟩ := List.exists_cons_of_ne_nil t.leafLabels_ne_nil
  simp [Tree.firstLeaf, h]

theorem Tree.firstLeaf_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).firstLeaf = f t.firstLeaf := by
  obtain ⟨a, rest, h⟩ := List.exists_cons_of_ne_nil t.leafLabels_ne_nil
  simp [Tree.firstLeaf, Tree.leafLabels_relabel, h]

private theorem Tree.rightPath_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).rightPath = t.rightPath.map f := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.rightPath_node, forestRightPath, List.getLast?_map]
    cases h : cs.getLast? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.elim_some, List.map_cons]
      rw [c.rightPath_relabel f]
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem (List.mem_of_getLast? h))
    (by simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.lastParent_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).lastParent = t.lastParent.map f := by
  simp only [Tree.lastParent, Tree.rightPath_relabel, ← List.map_dropLast, List.getLast?_map]

theorem Tree.lastDepth_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).lastDepth = t.lastDepth := by
  simp [Tree.lastDepth, Tree.rightPath_relabel]

private theorem Tree.rightPath_last_eq_leafLabels_last (t : Tree) :
    t.rightPath.getLast? = t.leafLabels.getLast? := by
  cases t with
  | node a cs =>
    cases h : cs.getLast? with
    | none =>
      have hz := List.getLast?_eq_none_iff.mp h
      subst cs
      rw [Tree.leafLabels, Tree.rightPath_node]
      rfl
    | some c =>
      have hm := List.mem_of_getLast? h
      have ih := c.rightPath_last_eq_leafLabels_last
      have hc := c.leafLabels_ne_nil
      obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp h
      have hne : cs.isEmpty = false := by simp [hpre]
      simp only [Tree.leafLabels, hne, Bool.false_eq_true, ite_false, Tree.rightPath_node,
        forestRightPath, h, Option.elim_some, List.getLast?_cons]
      rw [hpre, List.flatMap_append, List.flatMap_singleton, List.getLast?_append, ih,
        List.getLast?_eq_some_getLast hc]
      rfl
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hm) (by simp only [Tree.node.sizeOf_spec]; omega)

theorem IsCallanTree.lastLeaf_eq {n : Nat} {t : Tree} (ht : IsCallanTree n t) :
    t.leafLabels.getLast? = some n := by
  let t' : Trees n := ⟨t, ht⟩
  let x := (streamTreeEquiv n).symm t'
  have he : (streamToTree x).1 = t := congrArg Subtype.val ((streamTreeEquiv n).apply_symm_apply t')
  rw [← Tree.rightPath_last_eq_leafLabels_last, ← he]
  exact streamToTree_rightPath_last x

theorem relabelEquiv_lastLeaf {n : Nat} {labels : List Nat} {hlen : labels.length = n + 1}
    {hs : labels.Pairwise (· < ·)} (t : Trees n) :
    (relabelEquiv n labels hlen hs t).1.leafLabels.getLast? = some (labelAt labels n) := by
  change (t.1.relabel (labelAt labels)).leafLabels.getLast? = _
  simp [Tree.leafLabels_relabel, List.getLast?_map, t.2.lastLeaf_eq]

theorem labelAt_cut {low high : List Nat} {h i : Nat}
    (hl : ∀ b ∈ low, b < h) (hh : ∀ b ∈ high, h ≤ b)
    (hi : i < (low ++ high).length) :
    h ≤ labelAt (low ++ high) i ↔ low.length ≤ i := by
  rw [labelAt_eq_getElem hi]
  by_cases hj : i < low.length
  · rw [List.getElem_append_left hj]
    have hab := hl _ (List.getElem_mem hj)
    omega
  · have hge : low.length ≤ i := by omega
    have hs : i - low.length < high.length := by simp only [List.length_append] at hi; omega
    rw [List.getElem_append_right hge]
    exact ⟨fun _ => hge, fun _ => hh _ (List.getElem_mem hs)⟩

theorem relabelEquiv_firstLeaf_cut {n h : Nat} {low high : List Nat}
    {hlen : (low ++ high).length = n + 1} {hs : (low ++ high).Pairwise (· < ·)}
    (hl : ∀ b ∈ low, b < h) (hh : ∀ b ∈ high, h ≤ b) (t : Trees n) :
    h ≤ (relabelEquiv n (low ++ high) hlen hs t).1.firstLeaf ↔
      low.length ≤ t.1.firstLeaf := by
  change h ≤ (t.1.relabel (labelAt (low ++ high))).firstLeaf ↔ _
  rw [Tree.firstLeaf_relabel]
  apply labelAt_cut hl hh
  rw [hlen]
  exact List.mem_range.mp (t.2.1.mem_iff.mp (t.1.mem_labels_of_mem_leafLabels t.1.firstLeaf_mem))

theorem IsCallanTree.firstLeaf_le_size {n : Nat} {t : Tree} (ht : IsCallanTree n t) :
    t.firstLeaf ≤ n := by
  have hm := t.mem_labels_of_mem_leafLabels t.firstLeaf_mem
  have := List.mem_range.mp (ht.1.mem_iff.mp hm)
  omega

end D5.S3.Combinatorics.Permutation.LinFu.Callan
