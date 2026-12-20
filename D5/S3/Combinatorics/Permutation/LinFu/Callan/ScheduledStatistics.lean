/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/ScheduledStatistics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scheduling the two factors gives the threshold statistic of the graft. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeGrafting

/-! Scheduling the two factors gives the threshold statistic of the graft. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- A single encoder step at the given label, with its residual ordered forest. -/
def readSlot (i : Nat) (ts : List Tree) : Option (Op × List Tree) :=
  let j := ts.findIdx (fun t => t.label == i)
  ts[j]?.map fun t => (⟨j + 1, t.children.length⟩, ts.take j ++ t.children ++ ts.drop (j + 1))

theorem readSlot_append_left {i : Nat} (us vs : List Tree)
    (hi : ∃ t ∈ us, t.label = i) :
    readSlot i (us ++ vs) = (readSlot i us).map (fun (a, ts) => (a, ts ++ vs)) := by
  have hj : us.findIdx (fun t => t.label == i) < us.length := by
    apply List.findIdx_lt_length_of_exists
    obtain ⟨t, ht, rfl⟩ := hi
    exact ⟨t, ht, by simp⟩
  unfold readSlot
  simp only [List.findIdx_append, ite_eq_left hj, List.getElem?_append_left hj,
    List.take_append_of_le_length (Nat.le_of_lt hj), List.drop_append_of_le_length hj]
  cases us[us.findIdx (fun t => t.label == i)]? <;> simp [List.append_assoc]

theorem readSlot_append_right {i : Nat} (us vs : List Tree)
    (hi : ∀ t ∈ us, t.label ≠ i) :
    readSlot i (us ++ vs) =
      (readSlot i vs).map (fun (a, ts) => (⟨us.length + a.slot, a.degree⟩, us ++ ts)) := by
  have hj : us.findIdx (fun t => t.label == i) = us.length :=
    List.findIdx_eq_length_of_false (fun t ht => beq_eq_false_iff_ne.mpr (hi t ht))
  unfold readSlot
  simp only [List.findIdx_append, hj, Nat.lt_irrefl, ite_false]
  let j := vs.findIdx (fun t => t.label == i)
  change (us ++ vs)[j + us.length]?.map _ = (vs[j]?.map _).map _
  rw [Nat.add_comm j us.length, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  cases vs[j]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, List.take_length_add_append, Nat.add_assoc,
      List.drop_length_add_append, List.append_assoc]
    rfl

/-- A forest run whose operations carry their vertex labels. Unlike a full
stream, a run on one factor of a product can skip global labels. -/
inductive ScheduledRun : List Tree → List (Nat × Op) → Prop where
  | nil : ScheduledRun [] []
  | cons (i : Nat) (pre cs post : List Tree) {xs : List (Nat × Op)}
      (tail : ScheduledRun (pre ++ cs ++ post) xs) :
      ScheduledRun (pre ++ Tree.node i cs :: post) ((i, ⟨pre.length + 1, cs.length⟩) :: xs)

abbrev IncreasingSchedule (xs : List (Nat × Op)) :=
  xs.Pairwise (fun x y => x.1 < y.1)

def indexedOps (f : Nat → Nat) (i : Nat) : List Op → List (Nat × Op)
  | [] => []
  | a :: xs => (f i, a) :: indexedOps f (i + 1) xs

theorem indexedOps_labels (f : Nat → Nat) (i : Nat) (xs : List Op) :
    (indexedOps f i xs).map Prod.fst = (List.range' i xs.length).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp [indexedOps, List.range'_succ, ih]

theorem indexedOps_increasing {f : Nat → Nat} {i : Nat} {xs : List Op}
    (hf : ∀ a b, i ≤ a → a < b → b < i + xs.length → f a < f b) :
    IncreasingSchedule (indexedOps f i xs) := by
  change (indexedOps f i xs).Pairwise (fun a b => a.1 < b.1)
  rw [← List.pairwise_map (f := Prod.fst) (R := (· < ·)), indexedOps_labels,
    List.pairwise_map]
  exact (List.pairwise_lt_range' (s := i) (n := xs.length)).imp_of_mem (fun ha hb hab => by
    obtain ⟨a, ha, rfl⟩ := List.mem_range'.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_range'.mp hb
    exact hf _ _ (by omega) hab (by omega))

theorem Tree.relabel_children (t : Tree) (f : Nat → Nat) :
    (t.relabel f).children = t.children.map (Tree.relabel f) := by
  cases t; simp [Tree.relabel, Tree.children]

theorem ForestRun.schedule_relabel {i : Nat} {ts : List Tree} {xs : List Op}
    (r : ForestRun i ts xs) (f : Nat → Nat) :
    ScheduledRun (ts.map (Tree.relabel f)) (indexedOps f i xs) := by
  induction r with
  | nil => exact .nil
  | @cons i pre cs post xs hfirst r ih =>
    simpa only [indexedOps, List.map_append, List.map_cons, Tree.relabel, List.length_map] using
      ScheduledRun.cons (f i) (pre.map (Tree.relabel f)) (cs.map (Tree.relabel f))
        (post.map (Tree.relabel f)) (by simpa only [List.map_append] using ih)

private theorem ScheduledRun.labels {ts : List Tree} {xs : List (Nat × Op)}
    (r : ScheduledRun ts xs) : (forestLabels ts).Perm (xs.map Prod.fst) := by
  induction r with
  | nil => exact .refl []
  | cons i pre cs post r ih => exact (pack_labels i pre cs post).trans (ih.cons i)

private theorem ScheduledRun.forest_nil_iff {ts : List Tree} {xs : List (Nat × Op)}
    (r : ScheduledRun ts xs) : ts = [] ↔ xs = [] := by
  cases r <;> simp

private theorem ScheduledRun.slot_pos {ts : List Tree} {i : Nat} {a : Op} {xs : List (Nat × Op)}
    (r : ScheduledRun ts ((i, a) :: xs)) : 0 < a.slot := by
  cases r
  simp

private theorem ScheduledRun.exists_readSlot {ts : List Tree} {i : Nat} {a : Op}
    {xs : List (Nat × Op)} (r : ScheduledRun ts ((i, a) :: xs))
    (hs : IncreasingSchedule ((i, a) :: xs)) :
    ∃ rest, readSlot i ts = some (a, rest) ∧ ScheduledRun rest xs := by
  cases r with
  | cons _ pre cs post r =>
    have hpre : ∀ t ∈ pre, t.label ≠ i := by
      intro t ht he
      have hm : i ∈ forestLabels (pre ++ cs ++ post) :=
        List.mem_flatMap.mpr ⟨t, by simp [ht], he ▸ t.label_mem_labels⟩
      obtain ⟨e, he, hei⟩ := List.mem_map.mp (r.labels.mem_iff.mp hm)
      have hlt := (List.pairwise_cons.mp hs).1 e he
      omega
    refine ⟨pre ++ cs ++ post, ?_, r⟩
    rw [readSlot_append_right pre (.node i cs :: post) hpre]
    simp [readSlot, List.findIdx_cons, Tree.label, Tree.children, List.append_assoc]

private theorem scheduledHead_eq {xs : List (Nat × Op)} {i j : Nat} {a : Op}
    (hs : IncreasingSchedule ((j, a) :: xs)) (hi : i ∈ ((j, a) :: xs).map Prod.fst)
    (hij : i ≤ j) : j = i := by
  obtain ⟨e, he, hei⟩ := List.mem_map.mp hi
  rcases List.mem_cons.mp he with rfl | he
  · exact hei
  · have hlt := (List.pairwise_cons.mp hs).1 e he
    omega

def opWeight (p : Nat → Bool) (i : Nat) (a : Op) : Nat :=
  (if 2 ≤ a.degree then 1 else 0) + (if p i = true ∧ a = B then 1 else 0)

def scheduleWeight (p : Nat → Bool) : List (Nat × Op) → Nat
  | [] => 0
  | (i, a) :: xs => opWeight p i a + scheduleWeight p xs

theorem scheduleWeight_congr {p q : Nat → Bool} {xs : List (Nat × Op)}
    (h : ∀ e ∈ xs, p e.1 = q e.1) : scheduleWeight p xs = scheduleWeight q xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨i, a⟩ := e
    rw [scheduleWeight, scheduleWeight, opWeight, opWeight, h (i, a) (by simp)]
    rw [ih (fun e he => h e (by simp [he]))]

/-- Branch weights add on concatenated forests. A first-slot unary step in
the second forest counts globally when the first forest is exhausted and its label passes `p`. -/
theorem ScheduledRun.weight_append (p : Nat → Bool)
    {zs : List (Nat × Op)} {us vs : List Tree} {xs ys : List (Nat × Op)}
    (rt : ScheduledRun (us ++ vs) zs) (ru : ScheduledRun us xs) (rv : ScheduledRun vs ys)
    (ht : IncreasingSchedule zs) (hu : IncreasingSchedule xs) (hv : IncreasingSchedule ys) :
    scheduleWeight p zs =
      scheduleWeight p xs +
        scheduleWeight (fun i => p i && xs.all (fun e => decide (e.1 < i))) ys := by
  induction zs generalizing us vs xs ys with
  | nil =>
    obtain ⟨hu', hv'⟩ := List.append_eq_nil_iff.mp (rt.forest_nil_iff.mpr rfl)
    rw [ru.forest_nil_iff.mp hu', rv.forest_nil_iff.mp hv']
    rfl
  | cons e zs ih =>
    obtain ⟨i, a⟩ := e
    obtain ⟨rest, hstep, rt'⟩ := rt.exists_readSlot ht
    obtain ⟨hafter, ht'⟩ := List.pairwise_cons.mp ht
    have splitLabels : (forestLabels us ++ forestLabels vs).Perm (((i, a) :: zs).map Prod.fst) := by
      simpa only [List.flatMap_append] using rt.labels
    have minLabel {j : Nat} (hj : j ∈ forestLabels us ++ forestLabels vs) : i ≤ j := by
      obtain ⟨e, he, hei⟩ := List.mem_map.mp (splitLabels.mem_iff.mp hj)
      rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_of_eq hei
      · have hlt := hafter e he
        omega
    have labelMem : i ∈ forestLabels us ++ forestLabels vs :=
      splitLabels.mem_iff.mpr (by simp)
    by_cases hleft : i ∈ forestLabels us
    · cases xs with
      | nil => simp [ru.forest_nil_iff.mpr rfl] at hleft
      | cons x xs =>
        obtain ⟨j, b⟩ := x
        have hju : j ∈ forestLabels us := ru.labels.mem_iff.mpr (by simp)
        have hji := scheduledHead_eq hu (ru.labels.mem_iff.mp hleft)
          (minLabel (List.mem_append_left _ hju))
        subst j
        obtain ⟨us', hlstep, ru'⟩ := ru.exists_readSlot hu
        have hex : ∃ t ∈ us, t.label = i := by
          cases ru with
          | cons _ pre cs post _ => exact ⟨.node i cs, by simp, rfl⟩
        have he := readSlot_append_left us vs hex
        rw [hstep, hlstep, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hrightWeight :
            scheduleWeight (fun j => p j && ((i, a) :: xs).all (fun e => decide (e.1 < j))) ys =
              scheduleWeight (fun j => p j && xs.all (fun e => decide (e.1 < j))) ys := by
          apply scheduleWeight_congr
          intro e he
          have heforest := rv.labels.mem_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
          obtain ⟨z, hz, hez⟩ :=
            List.mem_map.mp (splitLabels.mem_iff.mp (List.mem_append_right _ heforest))
          rcases List.mem_cons.mp hz with rfl | hz
          · have hdup : (forestLabels us ++ forestLabels vs).Nodup := by
              apply splitLabels.nodup_iff.mpr
              rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
              exact ht.imp (fun ha => Nat.ne_of_lt ha)
            have hi : i = e.1 := hez
            have hiv : i ∈ forestLabels vs := hi.symm ▸ heforest
            exact ((List.nodup_append.mp hdup).2.2 i hleft i hiv rfl).elim
          · have hlt := hafter z hz
            have hie : i < e.1 := by omega
            simp [List.all_cons, hie]
        rw [scheduleWeight, scheduleWeight, hrightWeight,
          ih rt' ru' rv ht' (List.pairwise_cons.mp hu).2 hv]
        omega
    · have hright := (List.mem_append.mp labelMem).resolve_left hleft
      cases ys with
      | nil => simp [rv.forest_nil_iff.mpr rfl] at hright
      | cons y ys =>
        obtain ⟨j, b⟩ := y
        have hjv : j ∈ forestLabels vs := rv.labels.mem_iff.mpr (by simp)
        have hji := scheduledHead_eq hv (rv.labels.mem_iff.mp hright)
          (minLabel (List.mem_append_right _ hjv))
        subst j
        obtain ⟨vs', hrstep, rv'⟩ := rv.exists_readSlot hv
        have hnone : ∀ t ∈ us, t.label ≠ i := by
          intro t hmem he
          exact hleft (List.mem_flatMap.mpr ⟨t, hmem, he ▸ t.label_mem_labels⟩)
        have he := readSlot_append_right us vs hnone
        rw [hstep, hrstep, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hall : xs.all (fun e => decide (e.1 < i)) = true ↔ us = [] := by
          constructor
          · intro hh
            apply ru.forest_nil_iff.mpr
            by_contra hne
            obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
            have hlt := of_decide_eq_true (List.all_eq_true.mp hh e he)
            have hemem := ru.labels.mem_iff.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
            have hle := minLabel (List.mem_append_left _ hemem)
            omega
          · intro hnil
            simp [ru.forest_nil_iff.mp hnil]
        have hop : opWeight p i ⟨us.length + b.slot, b.degree⟩ =
            opWeight (fun i => p i && xs.all (fun e => decide (e.1 < i))) i b := by
          by_cases hnil : us = []
          · subst us
            have hxs := ru.forest_nil_iff.mp rfl
            cases b
            simp [opWeight, hxs]
          · have hs := rv.slot_pos
            have hlen := List.length_pos_of_ne_nil hnil
            have hne : (⟨us.length + b.slot, b.degree⟩ : Op) ≠ B := by
              intro hh
              have hb := congrArg Op.slot hh
              change us.length + b.slot = 1 at hb
              omega
            have hf : xs.all (fun e => decide (e.1 < i)) = false :=
              Bool.eq_false_iff.mpr (fun h => hnil (hall.mp h))
            simp [opWeight, hne, hf]
        rw [scheduleWeight, scheduleWeight, hop,
          ih rt' ru rv' ht' hu (List.pairwise_cons.mp hv).2]
        omega

end D5.S3.Combinatorics.Permutation.LinFu.Callan
