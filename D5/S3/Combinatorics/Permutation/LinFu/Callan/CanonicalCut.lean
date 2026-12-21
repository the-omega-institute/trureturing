/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/CanonicalCut
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/CanonicalCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The last root branch determines the canonical cut and its first label. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.ProductThreshold

/-! The last root branch determines the canonical cut and its first label. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- The sorted label set of a tree. -/
def Tree.sortedLabels (t : Tree) : List Nat := t.labels.mergeSort (fun a b => a ≤ b)

private theorem Tree.sortedLabels_perm (t : Tree) : t.sortedLabels.Perm t.labels :=
  List.mergeSort_perm _ _

private theorem Tree.sortedLabels_pairwise (t : Tree) (hn : t.labels.Nodup) :
    t.sortedLabels.Pairwise (· < ·) := by
  have hle : t.sortedLabels.Pairwise (· ≤ ·) := by
    unfold Tree.sortedLabels
    simpa using List.pairwise_mergeSort
      (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simp; omega) t.labels
  have hnd : t.sortedLabels.Nodup := t.sortedLabels_perm.nodup_iff.mpr hn
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have h := List.pairwise_iff_getElem.mp hle i j hi hj hij
  have hneq : t.sortedLabels[i] ≠ t.sortedLabels[j] := by
    intro he
    have := hnd.getElem_inj_iff.mp he
    omega
  exact lt_of_le_of_ne h hneq

theorem Tree.sortedLabels_unique (t : Tree) {ls : List Nat}
    (hperm : t.labels.Perm ls) (hs : ls.Pairwise (· < ·)) :
    t.sortedLabels = ls := by
  have hn : ls.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
  have hst := (t.sortedLabels_pairwise (hperm.nodup_iff.mpr hn)).imp (fun h => Nat.le_of_lt h)
  exact List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm)
    hst (hs.imp (fun h => Nat.le_of_lt h)) (t.sortedLabels_perm.trans hperm)

private theorem detachRight_rootLabel {t u v : Tree} (h : detachRight t = some (u, v)) :
    u.label = t.label := by
  rw [← attachRight_detachRight h]
  rfl

private theorem detachRight_lastLeaf {n : Nat} {t u v : Tree} (ht : IsCallanTree n t)
    (h : detachRight t = some (u, v)) : v.leafLabels.getLast? = some n := by
  have hl := ht.lastLeaf_eq
  rw [← attachRight_detachRight h, attachRight_leafLabels, List.getLast?_append,
    List.getLast?_eq_some_getLast v.leafLabels_ne_nil, Option.some_or] at hl
  rw [List.getLast?_eq_some_getLast v.leafLabels_ne_nil]
  exact hl

private theorem sortedLabels_last_of_max {t : Tree} {n : Nat}
    (hn : t.labels.Nodup) (hm : n ∈ t.labels) (hu : ∀ b ∈ t.labels, b ≤ n) :
    t.sortedLabels.getLast? = some n := by
  have hnmem := t.sortedLabels_perm.mem_iff.mpr hm
  have hne : t.sortedLabels ≠ [] := List.ne_nil_of_mem hnmem
  rw [List.getLast?_eq_some_getLast hne]
  let b := t.sortedLabels.getLast hne
  have hb : t.sortedLabels.getLast? = some b := List.getLast?_eq_some_getLast hne
  have hle := hu b (t.sortedLabels_perm.mem_iff.mp (List.mem_of_getLast? hb))
  obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp hb
  have hsort := t.sortedLabels_pairwise hn
  rw [hp, List.pairwise_append] at hsort
  rw [hp, List.mem_append, List.mem_singleton] at hnmem
  rcases hnmem with hnpre | hz
  · have hlt := hsort.2.2 n hnpre b (by simp)
    omega
  · exact congrArg some hz.symm

/-- Every positive-size tree determines the partition needed for the ranked product. -/
theorem IsCallanTree.canonical_cut {n : Nat} {t : Tree} (ht : IsCallanTree n t)
    (hn : 0 < n) :
    ∃ u v r l, detachRight t = some (u, v) ∧
      u.sortedLabels = 0 :: r ∧ v.sortedLabels = l ∧
      (0 :: r).Pairwise (· < ·) ∧ l.Pairwise (· < ·) ∧
      ((0 :: r) ++ l).Perm (List.range (n + 1)) ∧ l.getLast? = some n ∧
      ProductTree n r l t := by
  have hdne : detachRight t ≠ none := by
    intro h
    exact ht.children_ne_nil hn (detachRight_eq_none.mp h)
  cases hd : detachRight t with
  | none => exact (hdne hd).elim
  | some uv =>
    obtain ⟨u, v⟩ := uv
    have hp := ht.1
    rw [← attachRight_detachRight hd, attachRight_labels] at hp
    have nd := (List.nodup_append.mp (hp.nodup_iff.mpr List.nodup_range))
    have hu0 : u.label = 0 := (detachRight_rootLabel hd).trans ht.root_zero
    have h0 : 0 ∈ u.sortedLabels := u.sortedLabels_perm.mem_iff.mpr (hu0 ▸ u.label_mem_labels)
    obtain ⟨a, r, he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h0)
    have hul := u.sortedLabels_pairwise nd.1
    rw [he, List.mem_cons] at h0
    have ha : a = 0 := by
      rcases h0 with h | h
      · exact h.symm
      · rw [he, List.pairwise_cons] at hul
        exact (Nat.not_lt_zero _ (hul.1 0 h)).elim
    subst a
    let l := v.sortedLabels
    have hv : v.leafLabels.getLast? = some n := detachRight_lastLeaf ht hd
    have hml := v.mem_labels_of_mem_leafLabels (List.mem_of_getLast? hv)
    have hupp : ∀ b ∈ v.labels, b ≤ n := by
      intro b hb
      have := List.mem_range.mp (hp.mem_iff.mp (List.mem_append_right _ hb))
      omega
    have hus := u.sortedLabels_perm
    rw [he] at hus hul
    exact ⟨u, v, r, l, rfl, he, rfl, hul, v.sortedLabels_pairwise nd.2.1,
      (hus.append v.sortedLabels_perm).trans hp, sortedLabels_last_of_max nd.2.1 hml hupp,
      ht, u, v, hd, hus.symm, v.sortedLabels_perm.symm⟩


/-- Cut an increasing list at the first label at least h. -/
theorem exists_label_cut {ls : List Nat} (hs : ls.Pairwise (· < ·)) (h : Nat) :
    ∃ low high, ls = low ++ high ∧
      (∀ b ∈ low, b < h) ∧ (∀ b ∈ high, h ≤ b) := by
  induction ls with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨hfirst, hsort⟩ := List.pairwise_cons.mp hs
    by_cases ha : a < h
    · obtain ⟨low, high, he, hlo, hhi⟩ := ih hsort
      refine ⟨a :: low, high, congrArg (List.cons a) he, ?_, hhi⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hlo b hb
    · refine ⟨[], a :: rest, rfl, by simp, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := hfirst b hb
        omega

theorem label_cut_low {low high : List Nat} (h : Nat)
    (hlo : ∀ b ∈ low, b < h) (hhi : ∀ b ∈ high, h ≤ b) :
    (low ++ high).filter (fun b => b < h) = low := by
  rw [List.filter_append]
  have hl : low.filter (fun b => b < h) = low := List.filter_eq_self.mpr (by simpa using hlo)
  have hh : high.filter (fun b => b < h) = [] := by
    apply List.filter_eq_nil_iff.mpr
    simpa using fun b hb => Nat.not_lt_of_le (hhi b hb)
  rw [hl, hh, List.append_nil]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
