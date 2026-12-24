/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/ProductStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weighted statistics decompose across Callan tree products. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.ProductThreshold
import D5.S3.Combinatorics.Permutation.LinFu.Callan.ScheduledStatistics

/-! Weighted statistics decompose across Callan tree products. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

private theorem indexedOps_label_mem {f : Nat → Nat} {i a : Nat} {xs : List Op} :
    a ∈ (indexedOps f i xs).map Prod.fst ↔ ∃ d < xs.length, f (i + d) = a := by
  rw [indexedOps_labels]
  constructor
  · intro ha
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    obtain ⟨d, hd, rfl⟩ := List.mem_range'.mp hb
    exact ⟨d, hd, by simpa using he⟩
  · rintro ⟨d, hd, he⟩
    exact List.mem_map.mpr ⟨i + d, List.mem_range'.mpr ⟨d, hd, by simp⟩, he⟩

private theorem scheduleWeight_indexedOps {f : Nat → Nat} {p : Nat → Bool} {i q : Nat}
    {xs : List Op} (hp : ∀ d < xs.length, p (f (i + d)) = decide (q ≤ d)) :
    scheduleWeight p (indexedOps f i xs) = branches xs + unary (xs.drop q) := by
  induction xs generalizing i q with
  | nil => simp [indexedOps, scheduleWeight, branches, unary]
  | cons a xs ih =>
    have ht (d : Nat) (hd : d < xs.length) :
        p (f (i + 1 + d)) = decide (q - 1 ≤ d) := by
      rw [Nat.add_assoc, Nat.add_comm 1 d, hp (d + 1) (by simp; omega)]
      simp only [decide_eq_decide]
      omega
    have h0 : p (f i) = decide (q ≤ 0) := by simpa using hp 0 (by simp)
    rw [indexedOps, scheduleWeight, ih ht, opWeight, h0]
    have hu : unary (a :: xs) = (if a = B then 1 else 0) + unary xs := by
      by_cases he : a = B
      · subst a
        simp [unary, Nat.add_comm]
      · unfold unary
        rw [List.count_cons_of_ne he, ite_eq_right he, Nat.zero_add]
    rw [branch_cons]
    cases q with
    | zero => simp [hu, Nat.add_assoc, Nat.add_left_comm]
    | succ q => simp [List.drop_succ_cons, Nat.add_assoc]

theorem labelAt_cons_succ (a : Nat) (ls : List Nat) (i : Nat) :
    labelAt (a :: ls) (i + 1) = labelAt ls i := by
  simp [labelAt, List.getD_eq_getElem?_getD]

private theorem treeToStream_schedule_withRoot {k : Nat} (V : Trees k) (f : Nat → Nat) :
    ScheduledRun [V.1.relabel f]
      (indexedOps f 0 (⟨1, (treeToStream V).1.root⟩ :: (treeToStream V).1.ops)) := by
  have hr : ForestRun 0 [V.1] (⟨1, (treeToStream V).1.root⟩ :: (treeToStream V).1.ops) := by
    have h := ForestRun.cons (i := 0) [] V.1.children [] (by simp)
      (by simpa using treeToStream_run V)
    have he : Tree.node 0 V.1.children = V.1 := by
      have hz := V.2.root_zero
      cases hV : V.1 with
      | node a cs =>
        rw [hV] at hz
        simp [Tree.label] at hz
        simp [Tree.children, hz]
    change ForestRun 0 [V.1] (⟨1, V.1.children.length⟩ :: (treeToStream V).1.ops)
    simpa [he] using h
  simpa using hr.schedule_relabel f

private theorem scheduleWeight_withRoot {k : Nat} (V : Trees k) {p : Nat → Bool} {f : Nat → Nat}
    {j : Nat} (hp : ∀ d ≤ k, p (f d) = decide (j ≤ d)) :
    scheduleWeight p
        (indexedOps f 0 (⟨1, (treeToStream V).1.root⟩ :: (treeToStream V).1.ops)) =
      C j (treeToStream V).1 := by
  have ht (d : Nat) (hd : d < (treeToStream V).1.ops.length) :
      p (f (1 + d)) = decide (j - 1 ≤ d) := by
    rw [hp _ (by rw [(treeToStream V).2.2] at hd; omega)]
    simp only [decide_eq_decide]
    omega
  rw [indexedOps, scheduleWeight, scheduleWeight_indexedOps ht, opWeight, hp 0 (by omega), C]
  let root := (treeToStream V).1.root
  change (if 2 ≤ root then 1 else 0) +
      (if decide (j ≤ 0) = true ∧ (⟨1, root⟩ : Op) = B then 1 else 0) +
      (branches (treeToStream V).1.ops + unary ((treeToStream V).1.ops.drop (j - 1))) =
    (if 2 ≤ root ∨ (root = 1 ∧ j = 0) then 1 else 0) +
      branches (treeToStream V).1.ops + unary ((treeToStream V).1.ops.drop (j - 1))
  by_cases hb : 2 ≤ root
  · have hn : root ≠ 1 := by omega
    simp [B, hb, hn, Nat.add_assoc]
  · simp [B, hb, and_comm, Nat.add_assoc]

/-- If the retained factor is positive, its old root becomes a global branch.
The detached factor contributes at the cut after the last retained label. -/
theorem attachRight_C_of_rankCuts {m k n h : Nat} {rlo rhi llo lhi : List Nat}
    (hr : ((0 :: rlo) ++ rhi).length = m + 1)
    (hsr : ((0 :: rlo) ++ rhi).Pairwise (· < ·))
    (hl : (llo ++ lhi).length = k + 1) (hsl : (llo ++ lhi).Pairwise (· < ·))
    (hm : 0 < m) (hrlo : ∀ b ∈ rlo, b < h) (hrhi : ∀ b ∈ rhi, h ≤ b)
    (hllo : ∀ b ∈ llo, b < labelAt ((0 :: rlo) ++ rhi) m + 1)
    (hlhi : ∀ b ∈ lhi, labelAt ((0 :: rlo) ++ rhi) m + 1 ≤ b)
    (U : Trees m) (V : Trees k) (T : Trees n)
    (he : T.1 = attachRight (relabelEquiv m ((0 :: rlo) ++ rhi) hr hsr U).1
      (relabelEquiv k (llo ++ lhi) hl hsl V).1)
    (hfirst : h ≤ T.1.firstLeaf) :
    C h (treeToStream T).1 = D rlo.length (treeToStream U).1 +
      C llo.length (treeToStream V).1 := by
  let fr := labelAt ((0 :: rlo) ++ rhi)
  let fl := labelAt (llo ++ lhi)
  let last := fr m
  let u := (relabelEquiv m ((0 :: rlo) ++ rhi) hr hsr U).1
  let v := (relabelEquiv k (llo ++ lhi) hl hsl V).1
  let wu := (treeToStream U).1
  let wv := (treeToStream V).1
  let wt := (treeToStream T).1
  let p : Nat → Bool := fun i => decide (h ≤ i)
  let xs := indexedOps fr 1 wu.ops
  let ys := indexedOps fl 0 (⟨1, wv.root⟩ :: wv.ops)
  let zs := indexedOps id 1 wt.ops
  have hune : u.children ≠ [] := relabelEquiv_children_ne_nil U hm
  have hlast : h ≤ last := by
    rw [he, attachRight_firstLeaf, ite_eq_right hune] at hfirst
    exact (u.firstLeaf_ge_iff (relabelEquiv m _ hr hsr U).2.2.2 h).mp hfirst _
      (List.mem_of_getLast? (relabelEquiv_lastLeaf U))
  have ru : ScheduledRun u.children xs := by
    change ScheduledRun (U.1.relabel fr).children xs
    rw [Tree.relabel_children]
    exact (treeToStream_run U).schedule_relabel fr
  have rv : ScheduledRun [v] ys := treeToStream_schedule_withRoot V fl
  have rt : ScheduledRun (u.children ++ [v]) zs := by
    have hmap : Tree.relabel id = id :=
      funext (fun t => t.relabel_eq_of_eqOn id (by simp))
    have ht := (treeToStream_run T).schedule_relabel id
    rw [hmap, List.map_id] at ht
    rw [he] at ht
    exact ht
  have hxlen : wu.ops.length = m := (treeToStream U).2.2
  have hylen : wv.ops.length = k := (treeToStream V).2.2
  have hsU : IncreasingSchedule xs := indexedOps_increasing (fun a b _ hab hb =>
    labelAt_lt hsr hab (by rw [hr]; omega))
  have hsV : IncreasingSchedule ys := indexedOps_increasing (fun a b _ hab hb =>
    labelAt_lt hsl hab (by rw [hl]; simpa [hylen] using hb))
  have hsT : IncreasingSchedule zs := indexedOps_increasing (fun _ _ _ hab _ => hab)
  have hsum := ScheduledRun.weight_append p rt ru rv hsT hsU hsV
  have hrightCut (i : Nat) : (p i && xs.all (fun e => decide (e.1 < i))) = decide (last + 1 ≤ i) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [p]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hall⟩
      obtain ⟨e, he, hel⟩ := List.mem_map.mp (show last ∈ xs.map Prod.fst from
        indexedOps_label_mem.mpr ⟨m - 1, by omega, by
          change fr (1 + (m - 1)) = fr m
          rw [show 1 + (m - 1) = m by omega]⟩)
      have := hall e he
      omega
    · intro hi
      refine ⟨by omega, ?_⟩
      intro e he
      obtain ⟨d, hd, heq⟩ := indexedOps_label_mem.mp
        (List.mem_map.mpr ⟨e, he, rfl⟩ : e.1 ∈ xs.map Prod.fst)
      have hle : fr (1 + d) ≤ last := by
        rcases Nat.lt_or_eq_of_le (show 1 + d ≤ m by omega) with hlt | heq
        · exact Nat.le_of_lt (labelAt_lt hsr hlt (by omega))
        · change fr (1 + d) ≤ fr m
          rw [heq]
      omega
  have hvweight := scheduleWeight_congr (xs := ys)
    (p := fun i => p i && xs.all (fun e => decide (e.1 < i)))
    (fun e _ => hrightCut e.1)
  rw [hvweight] at hsum
  have hU := scheduleWeight_indexedOps (f := fr) (p := p) (i := 1)
    (q := rlo.length) (xs := wu.ops) (fun d hd => by
      change decide (h ≤ labelAt (0 :: (rlo ++ rhi)) (1 + d)) = _
      rw [Nat.add_comm 1 d, labelAt_cons_succ]
      exact decide_eq_decide.mpr (labelAt_cut hrlo hrhi (by simp at hr ⊢; omega)))
  have hV := scheduleWeight_withRoot V (p := fun i => decide (last + 1 ≤ i)) (f := fl)
    (j := llo.length) (fun d hd =>
      decide_eq_decide.mpr (labelAt_cut hllo hlhi (by omega)))
  have hT := scheduleWeight_indexedOps (f := id) (p := p) (i := 1)
    (q := h - 1) (xs := wt.ops) (fun d _ => by
      change decide (h ≤ 1 + d) = decide (h - 1 ≤ d)
      simp only [decide_eq_decide]
      omega)
  change scheduleWeight p zs = scheduleWeight p xs +
    scheduleWeight (fun i => decide (last + 1 ≤ i)) ys at hsum
  rw [hT, hU, hV] at hsum
  have hdegree : 2 ≤ wt.root := by
    change 2 ≤ T.1.children.length
    rw [he, attachRight_root_degree]
    change 2 ≤ u.children.length + 1
    have := List.length_pos_of_ne_nil hune
    omega
  change C h wt = D rlo.length wu + C llo.length wv
  calc
    C h wt = 1 + (branches wt.ops + unary (wt.ops.drop (h - 1))) := by
      simp [C, hdegree, Nat.add_assoc]
    _ = D rlo.length wu + C llo.length wv := by
      rw [hsum]
      simp [D, Nat.add_assoc, wv]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
