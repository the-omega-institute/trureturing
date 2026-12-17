/- GID: D5/S3/Combinatorics/Graph/Comparability/CliqueQuery
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Comparability/CliqueQuery
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Data.Int.Basic, mathlib/module/Mathlib.Data.Nat.Find]
   utility: none
   digest: The indexed layered solver recovers the fixed padded witness for a maximal chain. -/

import D5.S3.Combinatorics.Graph.Comparability.IntervalInterpolation
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find

namespace D5.S3.Combinatorics.Graph.Comparability.RangeLayer

abbrev Source := Nat → Option (Nat × Nat)

private def update {columns : Nat} (delta : Vector Int (columns + 1)) (lo hi : Nat)
    (hl : lo < columns + 1) (hu : hi < columns + 1) : Vector Int (columns + 1) :=
  let delta := delta.set lo (delta[lo] + 1) hl
  delta.set hi (delta[hi] - 1) hu

/-- Form a signed difference array. The second component counts the actual
    writes to that array after initialization. Empty windows take no writes. -/
def events (source : Source) (columns : Nat) : Nat → Vector Int (columns + 1) × Nat
  | 0 => (Vector.replicate (columns + 1) 0, 0)
  | i + 1 =>
    let (delta, writes) := events source columns i
    match source i with
    | none => (delta, writes)
    | some (lo, hi) =>
      if valid : lo < hi ∧ hi ≤ columns then
        (update delta lo hi (by omega) (by omega), writes + 2)
      else (delta, writes)

private def prefixSum {columns : Nat} (delta : Vector Int (columns + 1)) :
    (k : Nat) → k ≤ columns + 1 → Int
  | 0, _ => 0
  | k + 1, hk => prefixSum delta k (by omega) + delta[k]

private theorem prefixSum_zero {columns : Nat} (k : Nat) (hk : k ≤ columns + 1) :
    prefixSum (Vector.replicate (columns + 1) 0) k hk = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixSum, ih (by omega)]

private theorem update_at {columns : Nat} (delta : Vector Int (columns + 1))
    {lo hi : Nat} (hlu : lo < hi) (hu : hi ≤ columns)
    {i : Nat} (hi' : i < columns + 1) :
    (update delta lo hi (by omega) (by omega))[i] =
      delta[i] + (if lo = i then 1 else 0) - (if hi = i then 1 else 0) := by
  simp only [update, Vector.getElem_set]
  by_cases e : hi = i
  · subst i
    simp [show lo ≠ hi by omega]
  · by_cases r : lo = i
    · subst i
      simp [e]
    · simp [r, e]

private theorem indicator_step (a k : Nat) :
    (if a < k + 1 then (1 : Int) else 0) =
      (if a < k then 1 else 0) + (if a = k then 1 else 0) := by
  by_cases ahead : a < k
  · simp [ahead, show a < k + 1 by omega, show a ≠ k by omega]
  · by_cases atK : a = k
    · subst a
      simp
    · simp [ahead, atK, show ¬a < k + 1 by omega]

private theorem prefixSum_update {columns : Nat} (delta : Vector Int (columns + 1))
    {lo hi : Nat} (hlu : lo < hi) (hu : hi ≤ columns)
    (k : Nat) (hk : k ≤ columns + 1) :
    prefixSum (update delta lo hi (by omega) (by omega)) k hk =
      prefixSum delta k hk + (if lo < k then 1 else 0) - (if hi < k then 1 else 0) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [prefixSum, prefixSum, ih (by omega), update_at delta hlu hu (by omega),
      indicator_step, indicator_step]
    omega

/-- A valid row's contribution to the destination. The guard permits
    arbitrary input windows and gives a zero contribution to empty ones. -/
def covers (columns j : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (lo, hi) => decide (hi ≤ columns ∧ lo ≤ j ∧ j < hi)

def multiplicity (source : Source) (columns j : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => multiplicity source columns j i +
      if covers columns j (source i) then 1 else 0

private theorem events_prefix {source : Source} {columns : Nat}
    (j : Nat) (hj : j < columns) (rows : Nat) :
    prefixSum (events source columns rows).1 (j + 1) (by omega) =
      (multiplicity source columns j rows : Int) := by
  induction rows with
  | zero => simp [events, multiplicity, prefixSum_zero]
  | succ i ih =>
    cases src : source i with
    | none => simpa [events, multiplicity, covers, src] using ih
    | some w =>
      obtain ⟨lo, hi⟩ := w
      by_cases valid : lo < hi ∧ hi ≤ columns
      · simp only [events, src, dite_eq_left valid]
        rw [prefixSum_update _ valid.1 valid.2, ih]
        by_cases l : lo ≤ j
        · by_cases u : j < hi
          · simp [multiplicity, covers, src, valid.2, l, u, show lo < j + 1 by omega,
              show ¬hi < j + 1 by omega]
          · simp [multiplicity, covers, src, l, u, show lo < j + 1 by omega,
              show hi < j + 1 by omega]
        · simp [multiplicity, covers, src, l, show ¬lo < j + 1 by omega,
            show ¬hi < j + 1 by omega]
      · have noHit : ¬(hi ≤ columns ∧ lo ≤ j ∧ j < hi) := by omega
        simpa [events, multiplicity, covers, src, valid, noHit] using ih

private theorem events_writes (source : Source) (columns rows : Nat) :
    (events source columns rows).2 ≤ 2 * rows := by
  induction rows with
  | zero => simp [events]
  | succ i ih =>
    cases src : source i with
    | none =>
      simp only [events, src]
      omega
    | some w =>
      obtain ⟨lo, hi⟩ := w
      simp only [events, src]
      split <;> dsimp <;> omega

/-- Scan the zero-based difference entries. The vector has one extra cell
    for a window ending at the sentinel. -/
def scanPrefix {columns : Nat} (delta : Vector Int (columns + 1)) :
    (k : Nat) → k ≤ columns → Array Int × Int
  | 0, _ => (Array.emptyWithCapacity columns, 0)
  | k + 1, hk =>
    let (out, previous) := scanPrefix delta k (by omega)
    let current := previous + delta[k]
    (out.push current, current)

private theorem scanPrefix_exact {columns : Nat} (delta : Vector Int (columns + 1))
    (k : Nat) (hk : k ≤ columns) :
    let result := scanPrefix delta k hk
    result.1.size = k ∧ result.2 = prefixSum delta k (by omega) ∧
      ∀ j, (hj : j < k) → result.1[j]? = some (prefixSum delta (j + 1) (by omega)) := by
  induction k with
  | zero => simp [scanPrefix, prefixSum]
  | succ k ih =>
    obtain ⟨size, running, vals⟩ := ih (by omega)
    simp only [scanPrefix, prefixSum, running]
    refine ⟨by simp [size], trivial, ?_⟩
    intro j hj
    rw [Array.getElem?_push, size]
    by_cases eq : j = k
    · subst j
      simp
    · rw [ite_eq_right eq]
      exact vals j (by omega)

structure Counts where
  coverage : Array Int
  eventWrites : Nat

def count (source : Source) (rows columns : Nat) : Counts :=
  let (delta, writes) := events source columns rows
  ⟨(scanPrefix delta columns (Nat.le_refl _)).1, writes⟩

private theorem count_exact (source : Source) (rows columns : Nat) :
    let result := count source rows columns
    result.coverage.size = columns ∧
      (∀ j < columns, result.coverage[j]? = some (multiplicity source columns j rows : Int)) ∧
      result.eventWrites ≤ 2 * rows := by
  obtain ⟨size, _, vals⟩ :=
    scanPrefix_exact (events source columns rows).1 columns (Nat.le_refl _)
  exact ⟨size, fun j hj => (vals j hj).trans (congrArg some (events_prefix j hj rows)),
    events_writes _ _ _⟩

private theorem multiplicity_pos_iff (source : Source) (rows columns j : Nat) :
    0 < multiplicity source columns j rows ↔
      ∃ i < rows, covers columns j (source i) = true := by
  induction rows with
  | zero => simp [multiplicity]
  | succ rows ih =>
    simp only [multiplicity]
    by_cases hit : covers columns j (source rows) = true
    · exact ⟨fun _ => ⟨rows, by omega, hit⟩, fun _ => by simp [hit]⟩
    · simp only [hit]
      refine ih.trans ⟨fun ⟨i, hi, hh⟩ => ⟨i, by omega, hh⟩, ?_⟩
      rintro ⟨i, hi, hh⟩
      exact ⟨i, by
        have ne : i ≠ rows := fun e => hit (e ▸ hh)
        omega, hh⟩

end D5.S3.Combinatorics.Graph.Comparability.RangeLayer

namespace D5.S3.Combinatorics.Graph.Comparability.RangeLayer

open D5.S3.Combinatorics.Graph.Comparability.ForwardWindows

private def canLead (columns destination : Nat) : Option (Nat × Nat) → Bool
  | none => false
  | some (_, hi) => decide (destination < hi ∧ hi ≤ columns)

private theorem canLead_weaken {columns j k : Nat} (le : j ≤ k)
    {window : Option (Nat × Nat)} (hit : canLead columns k window = true) :
    canLead columns j window = true := by
  cases window with
  | none => simp [canLead] at hit
  | some w =>
    obtain ⟨lo, hi⟩ := w
    simp only [canLead, decide_eq_true_eq] at hit ⊢
    omega

private theorem covers_leads {columns j : Nat} {window : Option (Nat × Nat)}
    (hit : covers columns j window = true) :
    canLead columns j window = true := by
  cases window with
  | none => simp [covers] at hit
  | some w =>
    obtain ⟨lo, hi⟩ := w
    simp only [covers, canLead, decide_eq_true_eq] at hit ⊢
    omega

private noncomputable def first (source : Source) (rows columns j : Nat) : Nat :=
  open Classical in
  if h : ∃ i, i < rows ∧ canLead columns j (source i) = true then Nat.find h else rows

private theorem first_spec (source : Source) (rows columns j : Nat) :
    let i := first source rows columns j
    i ≤ rows ∧
      (∀ k < i, canLead columns j (source k) ≠ true) ∧
      (i < rows → canLead columns j (source i) = true) := by
  classical
  unfold first
  split
  · rename_i h
    have spec := Nat.find_spec h
    exact ⟨Nat.le_of_lt spec.1, fun k hk hit => Nat.find_min h hk
      ⟨Nat.lt_trans hk spec.1, hit⟩, fun _ => spec.2⟩
  · rename_i h
    exact ⟨Nat.le_refl _, fun k hk hit => h ⟨k, hk, hit⟩,
      fun bad => False.elim (Nat.lt_irrefl _ bad)⟩

private theorem first_mono (source : Source) (rows columns j k : Nat) (le : j ≤ k) :
    first source rows columns j ≤ first source rows columns k := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨leftBound, miss, _⟩ := first_spec source rows columns j
  obtain ⟨_, _, hit⟩ := first_spec source rows columns k
  exact miss _ bad (canLead_weaken le (hit (Nat.lt_of_lt_of_le bad leftBound)))

def predecessorScan (source : Source) (rows columns : Nat) : Scan :=
  scan (fun j i => canLead columns j (source i)) columns rows

private theorem predecessorScan_exact (source : Source) (rows columns : Nat) :
    let s := predecessorScan source rows columns
    s.ends.size = columns ∧
      (∀ j < columns, s.ends[j]? = some (first source rows columns j)) ∧
      s.pointer ≤ rows ∧ s.calls = columns + s.pointer := by
  apply scan_first (boundary := first source rows columns)
  · exact fun j _ => (first_spec source rows columns j).1
  · exact fun j _ => first_mono source rows columns j (j + 1) (by omega)
  · exact fun j _ => (first_spec source rows columns j).2.1
  · exact fun j _ => (first_spec source rows columns j).2.2

/-- On the covered destinations, store the first source whose window can
    contain the destination. The prefix counts decide coverage. -/
def predecessors (source : Source) (rows columns : Nat) :
    Vector (Option (Fin rows)) columns :=
  let coverage := (count source rows columns).coverage
  let candidates := (predecessorScan source rows columns).ends
  Vector.ofFn fun j =>
    if 0 < coverage[j.val]?.getD 0 then
      let i := candidates[j.val]?.getD rows
      if hi : i < rows then some ⟨i, hi⟩ else none
    else none

def IsFirst {rows : Nat} (p : Nat → Prop) : Option (Fin rows) → Prop
  | none => ∀ i < rows, ¬p i
  | some i => p i.val ∧ ∀ j < i.val, ¬p j

private theorem predecessors_exact (source : Source) (rows columns : Nat)
    (mono : ∀ i k, i ≤ k → k < rows → ∀ lo hi lo' hi',
      source i = some (lo, hi) → source k = some (lo', hi') → lo ≤ lo')
    (j : Fin columns) :
    IsFirst (fun i => covers columns j.val (source i) = true)
      (predecessors source rows columns)[j.val] := by
  obtain ⟨_, coverage, _⟩ := count_exact source rows columns
  obtain ⟨_, candidate, _, _⟩ := predecessorScan_exact source rows columns
  obtain ⟨_, miss, hit⟩ := first_spec source rows columns j.val
  simp only [predecessors, Vector.getElem_ofFn, coverage j.val j.isLt,
    candidate j.val j.isLt, Option.getD_some]
  by_cases positive : 0 < multiplicity source columns j.val rows
  · obtain ⟨k, hk, cover⟩ := (multiplicity_pos_iff _ _ _ _).mp positive
    have kLeads := covers_leads cover
    have le : first source rows columns j.val ≤ k :=
      Nat.le_of_not_gt (fun h => miss k h kLeads)
    have lt := Nat.lt_of_le_of_lt le hk
    rw [ite_eq_left (show 0 < (multiplicity source columns j.val rows : Int) by omega),
      dite_eq_left lt]
    refine ⟨?_, fun i hi cov => miss i hi (covers_leads cov)⟩
    have candidateHit := hit lt
    cases hs : source (first source rows columns j.val) with
    | none => simp [hs, canLead] at candidateHit
    | some ends =>
      obtain ⟨lo, hi⟩ := ends
      cases hks : source k with
      | none => simp [hks, covers] at cover
      | some ends' =>
        obtain ⟨lo', hi'⟩ := ends'
        have lower := mono _ _ le hk _ _ _ _ hs hks
        simp only [hs, hks, covers, canLead, decide_eq_true_eq] at cover candidateHit ⊢
        omega
  · rw [ite_eq_right (show ¬0 < (multiplicity source columns j.val rows : Int) by omega)]
    exact fun i hi cover => positive ((multiplicity_pos_iff _ _ _ _).mpr ⟨i, hi, cover⟩)

private theorem predecessorScan_calls (source : Source) (rows columns : Nat) :
    (predecessorScan source rows columns).calls ≤ columns + rows := by
  obtain ⟨_, _, bound, works⟩ := predecessorScan_exact source rows columns
  rw [works]
  omega

end D5.S3.Combinatorics.Graph.Comparability.RangeLayer

namespace D5.S3.Combinatorics.Graph.Comparability.Fast

open D5.S3.Combinatorics.Graph.Comparability.ForwardWindows

/-- The first chain element strictly above v, with c + 1 as the sentinel. -/
def firstSuccessor {α : Type} (before : α → α → Bool) (chain : Nat → α)
    (c : Nat) (v : α) : Nat :=
  (seek (fun j => before v (chain j)) (c + 1) 0).1

private theorem firstSuccessor_iff {α : Type} {before : α → α → Bool} {chain : Nat → α}
    {c : Nat} (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (v : α) (j : Nat) (hj : j ≤ c) :
    firstSuccessor before chain c v ≤ j ↔ before v (chain j) = true := by
  classical
  by_cases h : ∃ i, i < c + 1 ∧ before v (chain i) = true
  · have spec := Nat.find_spec h
    have seekEq := seek_exact (test := fun i => before v (chain i)) (pointer := 0)
      (fuel := c + 1) (boundary := Nat.find h) (by omega)
      (fun i hi hit => Nat.find_min h hi ⟨by omega, hit⟩) (fun _ => spec.2)
    rw [firstSuccessor, seekEq]
    exact ⟨fun le => (Nat.lt_or_eq_of_le le).elim
      (fun lt => trans spec.2 (chainOrder lt hj)) (fun eq => eq ▸ spec.2),
      fun hit => Nat.find_min' h ⟨by omega, hit⟩⟩
  · have seekEq := seek_exact (test := fun i => before v (chain i)) (pointer := 0)
      (fuel := c + 1) (boundary := c + 1) (by omega)
      (fun i hi hit => h ⟨i, hi, hit⟩) (by omega)
    rw [firstSuccessor, seekEq]
    exact ⟨by omega, fun hit => False.elim (h ⟨j, by omega, hit⟩)⟩

private def tagged {α : Type} (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (c : Nat) : Vector (α × Nat) ranking.length :=
  let ranks := ranking.toArray
  Vector.ofFn fun i =>
    let v := ranks[i.val]'(show i.val < ranking.toArray.size by simp)
    (v, firstSuccessor before chain c v)

private def indexSource {α : Type} {n : Nat} (tags : Vector (α × Nat) n)
    (before : α → α → Bool) (left : α) (columns : Nat) : RangeLayer.Source :=
  fun k =>
    if hk : k < n then
      let (v, threshold) := tags[k]
      if before left v then some (threshold, columns) else none
    else none

/-- Build all chain interval counts using one successor search per ranked vertex
    and one difference-array pass per chain index. -/
def buildIndex {α : Type} (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (c : Nat) : CountTable c :=
  let tags := tagged ranking before chain c
  Vector.ofFn fun i : Fin (c + 1) =>
    let src := indexSource tags before (chain i.val) (c + 1)
    let row := (RangeLayer.count src ranking.length (c + 1)).coverage
    Vector.ofFn fun j : Fin (c + 1) => (row[j.val]?.getD 0).toNat

private theorem multiplicity_eq_filter {α : Type} (ranking : List α) (pred : α → Bool)
    (src : RangeLayer.Source) (columns j : Nat)
    (matchAt : ∀ k, (hk : k < ranking.length) →
      RangeLayer.covers columns j (src k) = pred ranking[k])
    (k : Nat) (hk : k ≤ ranking.length) :
    RangeLayer.multiplicity src columns j k = ((ranking.take k).filter pred).length := by
  induction k with
  | zero => simp [RangeLayer.multiplicity]
  | succ k ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.filter_append, List.length_append,
      RangeLayer.multiplicity, ih (by omega), matchAt k (by omega)]
    cases h : pred (ranking[k]'(by omega)) <;> simp [h]

private theorem buildIndex_represents {α : Type} (ranking : List α) {before : α → α → Bool}
    {chain : Nat → α} {c : Nat}
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (i j : Nat) (hi : i < c + 1) (hj : j < c + 1) :
    (buildIndex ranking before chain c)[i][j] =
      FixedFamily.intervalCount ranking before chain i j := by
  let tags := tagged ranking before chain c
  let src := indexSource tags before (chain i) (c + 1)
  have hc := (RangeLayer.count_exact src ranking.length (c + 1)).2.1 j hj
  simp only [buildIndex, Vector.getElem_ofFn]
  change (((RangeLayer.count src ranking.length (c + 1)).coverage[j]?.getD 0).toNat) = _
  rw [hc, Option.getD_some, Int.toNat_natCast]
  unfold FixedFamily.intervalCount
  rw [multiplicity_eq_filter ranking _ src (c + 1) j _ ranking.length (Nat.le_refl _),
    List.take_length]
  intro k hk
  have tag : tags[k] = (ranking[k], firstSuccessor before chain c ranking[k]) := by
    simp [tags, tagged, Vector.getElem_ofFn]
  unfold src indexSource
  rw [dite_eq_left hk, tag]
  have hit := firstSuccessor_iff (before := before) (chain := chain) (c := c)
    (fun hab hbc => trans hab hbc) (fun hij hj => chainOrder hij hj) ranking[k] j (by omega)
  cases active : before (chain i) (ranking[k]'hk)
  · simp [active, RangeLayer.covers, FixedFamily.inOpen]
  · simp [active, RangeLayer.covers, FixedFamily.inOpen, hj, hit]

end D5.S3.Combinatorics.Graph.Comparability.Fast

namespace D5.S3.Combinatorics.Graph.Comparability.Fast

open RangeLayer

private def windowSource {m : Nat} (w : Windows) (previous : Layered.Layer m) :
    Source :=
  fun i =>
    if hi : i < m then
      if previous[i].isSome then
        some (w.lowerScan.ends[i]?.getD m, w.upperScan.ends[i]?.getD m)
      else none
    else none

def advance {m : Nat} (w : Windows) (previous : Layered.Layer m) : Layered.Layer m :=
  predecessors (windowSource w previous) m m

private theorem windowSource_eq {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (previous : Layered.Layer (2 * c + 1))
    (x : Cut c) :
    windowSource (windows c μ h) previous x.val =
      if previous[x.val].isSome then some (lower μ h x, upperExclusive μ h x) else none := by
  obtain ⟨lo, hi⟩ := (windows_exact counts h).2.2.1 x
  simp [windowSource, x.isLt, lo, hi]

private theorem windowSource_mono {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (previous : Layered.Layer (2 * c + 1))
    (i k : Nat) (order : i ≤ k) (hk : k < 2 * c + 1) (lo hi lo' hi' : Nat)
    (left : windowSource (windows c μ h) previous i = some (lo, hi))
    (right : windowSource (windows c μ h) previous k = some (lo', hi')) :
    lo ≤ lo' := by
  let x : Cut c := ⟨i, by omega⟩
  let y : Cut c := ⟨k, hk⟩
  rw [windowSource_eq counts h previous x] at left
  rw [windowSource_eq counts h previous y] at right
  split at left
  · split at right
    · simp only [Option.some.injEq, Prod.mk.injEq] at left right
      rw [← left.1, ← right.1]
      exact (endpoints_monotone counts h (x := x) (y := y) order).1
    · simp at right
  · simp at left

private theorem covers_iff_step {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (previous : Layered.Layer (2 * c + 1))
    (x y : Cut c) :
    covers (2 * c + 1) y.val (windowSource (windows c μ h) previous x.val) = true ↔
      (previous[x.val].isSome && step μ h x y) = true := by
  rw [windowSource_eq counts h previous x]
  by_cases reach : previous[x.val].isSome
  · simp [reach, covers, (endpoint_bounds μ h x).2, step_iff, transition_iff_bounds counts]
  · simp [reach, covers]

private theorem finRange_find {m : Nat} {test : Fin m → Bool} {selected : Option (Fin m)}
    (first : IsFirst (fun i => ∃ hi : i < m, test ⟨i, hi⟩ = true) selected) :
    (List.finRange m).find? test = selected := by
  cases selected with
  | none =>
    apply List.find?_eq_none.mpr
    intro x _ hit
    exact first x.val x.isLt ⟨x.isLt, hit⟩
  | some x =>
    obtain ⟨⟨_, hit⟩, earlier⟩ := first
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨hit, x.val, by simp, by simp, ?_⟩
    intro i hi
    simp only [List.getElem_finRange, Bool.not_eq_true']
    exact (Bool.eq_false_iff).2 (fun hi' => earlier i hi ⟨by omega, hi'⟩)

private theorem isFirst_congr {m : Nat} {p q : Nat → Prop} {result : Option (Fin m)}
    (same : ∀ i < m, p i ↔ q i) (first : IsFirst p result) : IsFirst q result := by
  cases result with
  | none => exact fun i hi hits => first i hi ((same i hi).mpr hits)
  | some x =>
    exact ⟨(same x.val x.isLt).mp first.1,
      fun i hi hits => first.2 i hi ((same i (Nat.lt_trans hi x.isLt)).mpr hits)⟩

/-- The fast layer returns the same predecessor at every destination as the
    port, including its least-rank tie breaking. -/
private theorem advance_eq {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (previous : Layered.Layer (2 * c + 1)) :
    advance (windows c μ h) previous = Layered.advance (step μ h) previous := by
  apply Vector.ext
  intro i hi
  let y : Cut c := ⟨i, hi⟩
  have first := predecessors_exact (windowSource (windows c μ h) previous)
    (2 * c + 1) (2 * c + 1) (windowSource_mono counts h previous) y
  simp only [Layered.advance, Vector.getElem_ofFn]
  symm
  apply finRange_find
  have same (j : Nat) (hj : j < 2 * c + 1) :
      (∃ p : j < 2 * c + 1, (previous[j].isSome && step μ h ⟨j, p⟩ y) = true) ↔
        covers (2 * c + 1) y.val (windowSource (windows c μ h) previous j) = true := by
    exact ⟨fun ⟨p, found⟩ => (covers_iff_step counts h previous ⟨j, p⟩ y).mpr found,
      fun found => ⟨hj, (covers_iff_step counts h previous ⟨j, hj⟩ y).mp found⟩⟩
  exact isFirst_congr (fun j hj => (same j hj).symm) first

def build {m : Nat} (w : Windows) (start : Fin m) :
    Nat → Layered.Layer m × List (Layered.Layer m)
  | 0 => (Layered.initial start, [])
  | p + 1 =>
    let (previous, history) := build w start p
    let next := advance w previous
    (next, next :: history)

private theorem build_history_length {m : Nat} (w : Windows) (start : Fin m) (p : Nat) :
    (build w start p).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [build, ih]

private theorem build_eq {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (start : Cut c) (p : Nat) :
    build (windows c μ h) start p = Layered.build (step μ h) start p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [build, Layered.build, ih, advance_eq counts h]

def route (c : Nat) (μ : Nat → Nat → Nat) (h p : Nat) : Option (List (Cut c)) :=
  let w := windows c μ h
  let history := (build w (Cut.first c) p).2
  (Layered.backtrack (Cut.first c) history (Cut.last c)).map List.reverse

private theorem route_eq {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h p : Nat) :
    Fast.route c μ h p = D5.S3.Combinatorics.Graph.Comparability.route c μ h p := by
  simp [Fast.route, D5.S3.Combinatorics.Graph.Comparability.route, Layered.search, build_eq counts h]

def scanHeights (c n p : Nat) (μ : Nat → Nat → Nat) : Option (Nat × List (Cut c)) :=
  (heights p n).findSome? fun h => (Fast.route c μ h p).map (h, ·)

private theorem scanHeights_eq {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (n p : Nat) :
    Fast.scanHeights c n p μ = D5.S3.Combinatorics.Graph.Comparability.scanHeights c n p μ := by
  simp [Fast.scanHeights, D5.S3.Combinatorics.Graph.Comparability.scanHeights, route_eq counts]

end D5.S3.Combinatorics.Graph.Comparability.Fast

namespace D5.S3.Combinatorics.Graph.Comparability.Fast

/-- Run the fast solver against the array index, then assemble the original
    fixed-family witness from its selected height and path. -/
def recoverIndexed {α : Type} (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (c p : Nat) : Option (Nat × List (Cut c) × List α) :=
  let index := buildIndex ranking before chain c
  (Fast.scanHeights c ranking.length p index.lookup).map fun (h, path) =>
    (h, path, FixedFamily.assemble ranking before chain h path)

private theorem recoverIndexed_eq {α : Type} (ranking : List α) {before : α → α → Bool}
    {chain : Nat → α} {c : Nat} (p : Nat)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true) :
    recoverIndexed ranking before chain c p =
      FixedFamily.recoverLongChain ranking before chain c p := by
  let μ := FixedFamily.intervalCount ranking before chain
  let index := buildIndex ranking before chain c
  have reps : ∀ i j, ∀ (hi : i < c + 1) (hj : j < c + 1),
      index[i][j] = μ i j :=
    buildIndex_represents ranking (before := before) (chain := chain)
      (fun h₁ h₂ => trans h₁ h₂) (fun h₁ h₂ => chainOrder h₁ h₂)
  have counts : IntervalCounts c μ :=
    FixedFamily.intervalCount_counts (c := c) ranking
      (fun h₁ h₂ => trans h₁ h₂) (fun h₁ h₂ => chainOrder h₁ h₂)
  have same (h : Nat) : step (c := c) index.lookup h = step μ h := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    exact step_iff.trans ((index.transition_iff reps h x y).trans step_iff.symm)
  have hscan : Fast.scanHeights c ranking.length p index.lookup =
      D5.S3.Combinatorics.Graph.Comparability.scanHeights c ranking.length p μ := by
    rw [Fast.scanHeights_eq (index.lookup_counts reps counts)]
    simp only [D5.S3.Combinatorics.Graph.Comparability.scanHeights, D5.S3.Combinatorics.Graph.Comparability.route, same]
  exact congrArg (Option.map fun (h, path) =>
    (h, path, FixedFamily.assemble ranking before chain h path)) hscan

abbrev ComparisonTable (n : Nat) := Vector (Vector Bool n) n

def ComparisonTable.before {n : Nat} (table : ComparisonTable n) (u v : Fin n) : Bool :=
  table[u.val][v.val]

abbrev RankedChain (n c : Nat) := Vector (Fin n) (c + 1)

def RankedChain.vertex {n c : Nat} (chain : RankedChain n c) (i : Nat) : Fin n :=
  if hi : i < c + 1 then chain[i] else chain[0]

/-- The word-array entry point, with vertex IDs in [0,n) and the original
    ranking and chain order supplied separately. -/
def recoverFromTable {n c : Nat} (table : ComparisonTable n)
    (ranking : List (Fin n)) (chain : RankedChain n c) (p : Nat) :
    Option (Nat × List (Cut c) × List (Fin n)) :=
  recoverIndexed ranking table.before chain.vertex c p

private theorem recoverFromTable_eq {n c : Nat} (table : ComparisonTable n)
    (ranking : List (Fin n)) (chain : RankedChain n c) (p : Nat)
    (trans : ∀ {u v w}, table.before u v = true → table.before v w = true →
      table.before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c →
      table.before (chain.vertex i) (chain.vertex j) = true) :
    recoverFromTable table ranking chain p =
      FixedFamily.recoverLongChain ranking table.before chain.vertex c p :=
  recoverIndexed_eq ranking p (fun h₁ h₂ => trans h₁ h₂)
    (fun h₁ h₂ => chainOrder h₁ h₂)

private theorem recoverFromTable_of_bilinear {n c : Nat} (table : ComparisonTable n)
    (ranking : List (Fin n)) (chain : RankedChain n c) {p : Nat}
    (positive : 0 < p) (long : (2 * p + 3) * p ≤ c)
    (distinct : ranking.Nodup)
    (ranked : ∀ i ≤ c, chain.vertex i ∈ ranking)
    (irrefl : ∀ u, table.before u u = false)
    (trans : ∀ {u v w}, table.before u v = true → table.before v w = true →
      table.before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c →
      table.before (chain.vertex i) (chain.vertex j) = true)
    (maximal : FixedFamily.MaximalChainIn ranking table.before chain.vertex c) :
    ∃ h path members, recoverFromTable table ranking chain p = some (h, path, members) ∧
      2 * p + 2 ≤ h ∧ h < ranking.length ∧
      AcceptedPath (FixedFamily.intervalCount ranking table.before chain.vertex) h p path ∧
      members = FixedFamily.assemble ranking table.before chain.vertex h path ∧
      ∀ j ≤ c, chain.vertex j ∈ members := by
  rw [recoverFromTable_eq table ranking chain p
    (fun h₁ h₂ => trans h₁ h₂) (fun h₁ h₂ => chainOrder h₁ h₂)]
  exact FixedFamily.recoverLongChain_of_bilinear positive long distinct ranked irrefl
    (fun h₁ h₂ => trans h₁ h₂) (fun h₁ h₂ => chainOrder h₁ h₂) maximal

end D5.S3.Combinatorics.Graph.Comparability.Fast
