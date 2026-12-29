/- GID: D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingDisplacementDistribution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact displacement image and every fibre size of Stirling parking words. -/

import D5.S3.Combinatorics.Parking.StirlingLuckyCount

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The displacement distribution of Stirling permutations

This is the recursive characterization and enumeration in arXiv:2403.03280v1,
§6 Problem 5, and the fibre enumeration in Problem 6 of *On the lucky and
displacement statistics of Stirling permutations* by Colmenarejo, Dawkins,
Elder, Harris, Harry, Kara, Smith, and Tenner.

The overflow mask records which cars park above the current order. Together
with the displacements it determines the update at every insertion cut.
The recurrence starts at the empty word and counts each insertion cut once.

Proof source: the checked #47992 OverflowRank, TraceMerge, SpotTransfer,
SparseTransfer, and Assembly proofs. Shared parking and counting machinery
is reused from #47993 and the frozen StirlingLuckyDisplacementSpectrum.
Repository-produced proof source follows the root Apache-2.0 LICENSE.
-/

namespace D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution

open scoped BigOperators
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open StirlingLuckyCount (Word mem_le_order stirlingMaxPairEquiv stirlingMaxPairEquiv_symm_val
  clearFirstOne spots_raise_cutoff parkAux_length zero_words)
open StirlingLuckyCount.ParkingPrefix (firstFree_spec)
open StirlingLuckyCount.VisibleTrace (visible parkAux_insert_max_pair_visible)
open StirlingLuckyCount.CountBridge (overflow overflow_insert_old_cutoff)
open StirlingLuckyCount.CountTransfer (stateCount count_next stirlingWordsFintype)

attribute [local instance] stirlingWordsFintype

/-! ### Overflow positions are consecutive in arrival order -/

/-- In arrival order, assignments above `n` fill the consecutive spots after
the initially occupied block `n + 1, ..., n + t`. -/
private theorem parkAux_filter_above_eq_range {n t : Nat} {w occ : List Nat}
    (hPrefs : ∀ p ∈ w, p ≤ n + 1)
    (hOcc : ∀ s, n < s → (s ∈ occ ↔ s ≤ n + t)) :
    (parkAux w occ).filter (fun s => decide (n < s)) =
      List.range' (n + t + 1) ((parkAux w occ).filter (fun s => decide (n < s))).length := by
  induction w generalizing occ t with
  | nil => rfl
  | cons p ps ih =>
      have hp := hPrefs p List.mem_cons_self
      have hTail : ∀ q ∈ ps, q ≤ n + 1 := fun q hq => hPrefs q (List.mem_cons_of_mem p hq)
      simp only [parkAux]
      by_cases hHigh : n < firstFree occ p
      · obtain ⟨_, hVacant, hSkipped⟩ := firstFree_spec occ p
        have hLower : ¬ firstFree occ p ≤ n + t := fun h => hVacant ((hOcc _ hHigh).2 h)
        have hUpper : ¬ n + t + 1 < firstFree occ p := by
          intro h
          have := (hOcc (n + t + 1) (by omega)).1 (hSkipped _ (by omega) h)
          omega
        have hs : firstFree occ p = n + t + 1 := by omega
        have hNext : ∀ s, n < s → (s ∈ firstFree occ p :: occ ↔ s ≤ n + (t + 1)) := by
          intro s h
          simp only [List.mem_cons, hs, hOcc s h]
          omega
        rw [List.filter_cons_of_pos (p := fun s => decide (n < s)) (decide_eq_true hHigh),
          List.length_cons, List.range'_succ]
        simpa only [hs, Nat.add_assoc] using
          congrArg (List.cons (n + t + 1)) (ih hTail hNext)
      · have hNext : ∀ s, n < s → (s ∈ firstFree occ p :: occ ↔ s ≤ n + t) := by
          intro s h
          have hne : s ≠ firstFree occ p := by omega
          simp only [List.mem_cons, hne, false_or, hOcc s h]
        rw [List.filter_cons_of_neg (by simpa using hHigh)]
        exact ih hTail hNext

/-! ### Recovering assignments from the visible trace and overflow queue -/

universe u

/-- Preserve visible entries and consume one queued entry per hole.
Return `none` if the queue is too short or too long. -/
private def fillFromQueue {α : Type u} : List (Option α) → List α → Option (List α)
  | [], [] => some []
  | [], _ :: _ => none
  | some x :: mask, queue => (fillFromQueue mask queue).map (x :: ·)
  | none :: _, [] => none
  | none :: mask, x :: queue => (fillFromQueue mask queue).map (x :: ·)

/-- The masked prefix consumes exactly its hidden entries, transformed by `f`.
The remaining mask and queue are processed together. -/
private theorem fill_mask_append {α : Type u} (keep : α → Prop) [DecidablePred keep]
    (f : α → α) (xs : List α) (mask : List (Option α)) (queue : List α) :
    fillFromQueue
        (xs.map (fun x => if keep x then some x else none) ++ mask)
        ((xs.filter (fun x => decide (¬ keep x))).map f ++ queue) =
      (fillFromQueue mask queue).map
        (fun ys => xs.map (fun x => if keep x then x else f x) ++ ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [decide_not] at ih
    by_cases hx : keep x <;>
      simp [hx, fillFromQueue, ih, Function.comp_def]

/-- The visible trace and the above-cutoff entries in order reconstruct the trace. -/
private theorem reconstruct (n : Nat) (xs : List Nat) :
    fillFromQueue
        (xs.map (visible n))
        (xs.filter (fun s => decide (n < s))) = some xs := by
  change fillFromQueue (xs.map (fun s => if s ≤ n then some s else none)) _ = _
  simpa [fillFromQueue] using
    fill_mask_append (fun s : Nat => s ≤ n) id xs [] []

/-- Extend a consecutive queue by two entries at a cut. The prefix of the queue
is preserved, and every old entry after the cut increases by two. -/
private theorem range_insert_two {start : Nat} {before after : List Nat}
    (hRange : before ++ after = List.range' start (before.length + after.length)) :
    List.range' start (before.length + after.length + 2) =
      before ++ [start + before.length, start + before.length + 1] ++
        after.map (· + 2) := by
  have hSplit : before ++ after =
      List.range' start before.length ++ List.range' (start + before.length) after.length :=
    hRange.trans List.range'_append_1.symm
  obtain ⟨hBefore, hAfter⟩ := List.append_inj hSplit (by simp)
  have hShift : after.map (· + 2) = List.range' (start + before.length + 2) after.length := by
    calc
      _ = (List.range' (start + before.length) after.length).map (· + 2) :=
        congrArg (List.map (· + 2)) hAfter
      _ = _ := by
        simpa only [Nat.add_comm 2] using
          List.map_add_range' (a := 2) (start + before.length) after.length 1
  calc
    _ = List.range' start (before.length + (after.length + 2)) := by rw [Nat.add_assoc]
    _ = List.range' start before.length ++
        List.range' (start + before.length) (after.length + 2) :=
      List.range'_append_1.symm
    _ = _ := by
      rw [← hBefore, hShift, List.append_assoc]
      simp only [List.range'_succ, List.cons_append, List.nil_append]

/-- Insert two holes between `before` and `after` and fill all holes with the
extended consecutive queue. Only the old above-cutoff entries of `after`
change, and each increases by two. -/
private theorem fill_insert_two_of_range (n start : Nat) (before after : List Nat)
    (hRange : (before ++ after).filter (fun s => decide (n < s)) =
      List.range' start ((before ++ after).filter (fun s => decide (n < s))).length) :
    let r := (before.filter (fun s => decide (n < s))).length
    fillFromQueue
        (before.map (visible n) ++ [none, none] ++ after.map (visible n))
        (List.range' start (((before ++ after).filter (fun s => decide (n < s))).length + 2)) =
      some (before ++ [start + r, start + r + 1] ++
        after.map (fun s => if s ≤ n then s else s + 2)) := by
  let beforeHigh := before.filter (fun s => decide (n < s))
  let afterHigh := after.filter (fun s => decide (n < s))
  have hSplit : beforeHigh ++ afterHigh =
      List.range' start (beforeHigh.length + afterHigh.length) := by
    simpa only [beforeHigh, afterHigh, List.filter_append, List.length_append] using hRange
  dsimp only
  rw [List.filter_append, List.length_append, range_insert_two hSplit]
  have hAfter : fillFromQueue (after.map (visible n))
      (afterHigh.map (· + 2)) = some (after.map (fun s => if s ≤ n then s else s + 2)) := by
    change fillFromQueue (after.map (fun s => if s ≤ n then some s else none)) _ = _
    simpa [afterHigh, fillFromQueue] using
      fill_mask_append (fun s : Nat => s ≤ n) (· + 2) after [] []
  have hBefore := fill_mask_append (fun s : Nat => s ≤ n) id before
    ([none, none] ++ after.map (visible n))
    ([start + beforeHigh.length, start + beforeHigh.length + 1] ++ afterHigh.map (· + 2))
  change fillFromQueue
      (before.map (visible n) ++ ([none, none] ++ after.map (visible n))) _ = _ at hBefore
  simpa [beforeHigh, List.append_assoc, fillFromQueue, hAfter] using hBefore

/-! ### Exact spot and displacement updates at one cut -/

private theorem spots_filter_above_eq_range {n : Nat} {w : List Nat}
    (hPrefs : ∀ p ∈ w, p ≤ n + 1) :
    (spots w).filter (fun s => decide (n < s)) =
      List.range' (n + 1) ((spots w).filter (fun s => decide (n < s))).length := by
  have hOcc : ∀ s, n < s → (s ∈ ([] : List Nat) ↔ s ≤ n + 0) := by
    intro s hs
    simp [Nat.not_le_of_lt hs]
  simpa only [spots, Nat.add_zero] using parkAux_filter_above_eq_range hPrefs hOcc

/-- Inserting two copies of the new maximum preserves the old prefix and all
old suffix spots at or below the cutoff. Each old suffix spot above the
cutoff advances by two. -/
private theorem spots_insert_max_pair (n : Nat) (u v : List Nat)
    (hPrefs : ∀ p ∈ u ++ v, p ≤ n) :
    let P := (spots (u ++ v)).take u.length
    let Q := (spots (u ++ v)).drop u.length
    let r := (P.filter (fun s => decide (n < s))).length
    spots (u ++ [n + 1, n + 1] ++ v) =
      P ++ [n + 1 + r, n + 2 + r] ++ Q.map (fun s => if s ≤ n then s else s + 2) := by
  intro P Q r
  let old := spots (u ++ v)
  let new := spots (u ++ [n + 1, n + 1] ++ v)
  have hSplit : P ++ Q = old := List.take_append_drop _ _
  have hNewPrefs : ∀ p ∈ u ++ [n + 1, n + 1] ++ v, p ≤ n + 1 := by
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    rcases hp with (hu | rfl) | hv
    · exact Nat.le_succ_of_le (hPrefs p (List.mem_append_left v hu))
    · exact le_rfl
    · exact Nat.le_succ_of_le (hPrefs p (List.mem_append_right u hv))
  have hOldRange := spots_filter_above_eq_range (n := n) (w := u ++ v)
    (fun p hp => Nat.le_succ_of_le (hPrefs p hp))
  have hNewRange := spots_filter_above_eq_range hNewPrefs

  have hMask := overflow_insert_old_cutoff n u v
  change new.map (fun s => decide (n < s)) =
    (old.map (fun s => decide (n < s))).take u.length ++ [true, true] ++
      (old.map (fun s => decide (n < s))).drop u.length at hMask
  rw [← List.map_take, ← List.map_drop] at hMask
  change new.map (fun s => decide (n < s)) =
    P.map (fun s => decide (n < s)) ++ [true, true] ++
      Q.map (fun s => decide (n < s)) at hMask
  have hCount := congrArg (List.countP id) hMask
  simp only [List.countP_append, List.countP_map, Function.comp_def, id_eq] at hCount
  rw [show List.countP id [true, true] = 2 from rfl] at hCount
  simp only [List.countP_eq_length_filter] at hCount
  have hNewCount : (new.filter (fun s => decide (n < s))).length =
      ((P ++ Q).filter (fun s => decide (n < s))).length + 2 := by
    rw [List.filter_append, List.length_append]
    omega

  have hVisible := parkAux_insert_max_pair_visible n u v []
  change new.map (visible n) =
    (old.map (visible n)).take u.length ++ [none, none] ++
      (old.map (visible n)).drop u.length at hVisible
  rw [← List.map_take, ← List.map_drop] at hVisible
  change new.map (visible n) = P.map (visible n) ++ [none, none] ++
    Q.map (visible n) at hVisible
  have hRestore := reconstruct n new
  change fillFromQueue (new.map (visible n)) _ = some new at hRestore
  rw [hVisible, hNewRange, hNewCount] at hRestore
  have hFill := fill_insert_two_of_range n (n + 1) P Q
    (by simpa only [hSplit] using hOldRange)
  change _ = some (P ++ [n + 1 + r, n + 1 + r + 1] ++
    Q.map (fun s => if s ≤ n then s else s + 2)) at hFill
  rw [show n + 1 + r + 1 = n + 2 + r by omega] at hFill
  exact Option.some.inj (hRestore.symm.trans hFill)

/-- Taking differences after shifting high spots is the same as shifting the
old differences at the high positions. -/
private theorem zipWith_sub_shift_above (n : Nat) (ss ps : List Nat)
    (hPrefs : ∀ p ∈ ps, p ≤ n) :
    List.zipWith (· - ·) (ss.map (fun s => if s ≤ n then s else s + 2)) ps =
      List.zipWith (fun d high => if high then d + 2 else d)
        (List.zipWith (· - ·) ss ps) (ss.map (fun s => decide (n < s))) := by
  induction ss generalizing ps with
  | nil => rfl
  | cons s ss ih =>
      cases ps with
      | nil => rfl
      | cons p ps =>
          have hp := hPrefs p List.mem_cons_self
          have hTail : ∀ q ∈ ps, q ≤ n :=
            fun q hq => hPrefs q (List.mem_cons_of_mem p hq)
          have hHead :
              (if s ≤ n then s else s + 2) - p =
                if decide (n < s) then (s - p) + 2 else s - p := by
            by_cases hs : s ≤ n
            · simp [hs, Nat.not_lt_of_ge hs]
            · have hHigh := Nat.lt_of_not_ge hs
              simp only [ite_eq_right hs, decide_eq_true hHigh, ite_true]
              omega
          simp only [List.map_cons, List.zipWith_cons_cons, hHead, ih ps hTail]

/-- The displacement update uses only the old displacement vector, its
above-cutoff bits, and the insertion cut. -/
private theorem dis_insert_max_pair (n : Nat) (u v : List Nat)
    (hPrefs : ∀ p ∈ u ++ v, p ≤ n) :
    let mask := overflow n (u ++ v)
    let ds := dis (u ++ v)
    let r := (mask.take u.length).countP id
    dis (u ++ [n + 1, n + 1] ++ v) =
      ds.take u.length ++ [r, r + 1] ++
        List.zipWith (fun d high => if high then d + 2 else d)
          (ds.drop u.length) (mask.drop u.length) := by
  intro mask ds r
  let P := (spots (u ++ v)).take u.length
  let Q := (spots (u ++ v)).drop u.length
  have hRank : r = (P.filter (fun s => decide (n < s))).length := by
    change (((spots (u ++ v)).map (fun s => decide (n < s))).take u.length).countP id = _
    rw [← List.map_take, List.countP_map]
    simp [P, List.countP_eq_length_filter]
  have hSpots : spots (u ++ [n + 1, n + 1] ++ v) =
      P ++ [n + 1 + r, n + 2 + r] ++ Q.map (fun s => if s ≤ n then s else s + 2) := by
    rw [hRank]
    exact spots_insert_max_pair n u v hPrefs
  have hTake : ds.take u.length = P.zipWith (· - ·) u := by
    simp only [ds, dis, List.take_zipWith, List.take_append_length, P]
  have hDrop : ds.drop u.length = Q.zipWith (· - ·) v := by
    simp only [ds, dis, List.drop_zipWith, List.drop_append_length, Q]
  have hMaskDrop : mask.drop u.length = Q.map (fun s => decide (n < s)) :=
    List.map_drop.symm
  have hLen : P.length = u.length := by
    apply List.length_take_of_le
    change u.length ≤ (parkAux (u ++ v) []).length
    rw [parkAux_length, List.length_append]
    omega
  have hTail : ∀ p ∈ v, p ≤ n := fun p hp => hPrefs p (List.mem_append_right u hp)
  have hFirst : n + 1 + r - (n + 1) = r := by omega
  have hSecond : n + 2 + r - (n + 1) = r + 1 := by omega
  rw [dis, hSpots, List.append_assoc, List.append_assoc, List.zipWith_append hLen,
    hTake, hDrop, hMaskDrop, ← zipWith_sub_shift_above n Q v hTail]
  simp [hFirst, hSecond, List.append_assoc]

/-! ### Recurrence on the joint state -/

private abbrev State := List Bool × List Nat

private def wordState (n : Nat) (w : Word n) : State :=
  (overflow n w.val, dis w.val)

/-- Insert the maximum pair at a cut preceded by `r` overflow arrivals.
Old overflow arrivals after the cut acquire two more units of displacement. -/
private def step (s : State) (cut : Nat) : State :=
  let before := s.1.take cut
  let after := s.1.drop cut
  let r := before.countP id
  (clearFirstOne (before ++ [true, true] ++ after),
    s.2.take cut ++ [r, r + 1] ++
      List.zipWith (fun d high => if high then d + 2 else d) (s.2.drop cut) after)

/-- Generate the states reached by at least one predecessor and insertion cut. -/
private def support : Nat → Finset State
  | 0 => {([], [])}
  | n + 1 =>
    ((support n).product (Finset.univ : Finset (Fin (2 * n + 1)))).image
      (fun p => step p.1 p.2.val)

/-- Count every cut reaching the target, including distinct cuts with the same image. -/
private def weight : Nat → State → Nat
  | 0, target => if target = ([], []) then 1 else 0
  | n + 1, target =>
    ∑ s ∈ support n, ∑ j : Fin (2 * n + 1),
      weight n s * (if step s j.val = target then 1 else 0)

/-- Dropping overflow bits identifies states with the same displacement vector. -/
def displacementSupport (n : Nat) : Finset (List Nat) := (support n).image Prod.snd

/-- Sum the multiplicities of all joint states with displacement vector `d`. -/
def displacementWeight (n : Nat) (d : List Nat) : Nat :=
  ∑ s ∈ (support n).filter (fun s => s.2 = d), weight n s

private theorem wordState_zero (w : Word 0) : wordState 0 w = ([], []) := by
  rw [wordState, zero_words w]
  rfl

/-- Inserting the maximum pair at a valid cut gives the sparse state update. -/
private theorem wordState_insert_max_pair (n : Nat) (w : Word n) (j : Fin (2 * n + 1)) :
    wordState (n + 1) ((stirlingMaxPairEquiv n).symm (w, j)) =
      step (wordState n w) j.val := by
  let u := w.val.take j.val
  let v := w.val.drop j.val
  have hOld : u ++ v = w.val := List.take_append_drop _ _
  have hNew : u ++ [n + 1, n + 1] ++ v = ((stirlingMaxPairEquiv n).symm (w, j)).val :=
    (stirlingMaxPairEquiv_symm_val n w j).symm
  have hCut : j.val ≤ w.val.length := by
    rw [w.property.1]
    exact Nat.le_of_lt_succ j.isLt
  have hLen : u.length = j.val := List.length_take_of_le hCut
  have hBound : ∀ p ∈ u ++ v, p ≤ n := by
    rw [hOld]
    exact fun _ hp => mem_le_order w.property hp
  have hNewBound : ∀ p ∈ u ++ [n + 1, n + 1] ++ v, p ≤ n + 1 := by
    rw [hNew]
    exact fun _ hp => mem_le_order ((stirlingMaxPairEquiv n).symm (w, j)).property hp
  apply Prod.ext
  · have raised : overflow (n + 1) (u ++ [n + 1, n + 1] ++ v) =
        clearFirstOne (overflow n (u ++ [n + 1, n + 1] ++ v)) :=
      spots_raise_cutoff hNewBound
    simpa only [hOld, hNew, hLen, wordState, step] using
      raised.trans (congrArg clearFirstOne (overflow_insert_old_cutoff n u v))
  · simpa only [hOld, hNew, hLen, wordState, step] using
      (dis_insert_max_pair n u v hBound)

/-! ### Correctness of the recurrence -/

private theorem mem_support_iff (n : Nat) (target : State) :
    target ∈ support n ↔ ∃ w : Word n, wordState n w = target := by
  induction n generalizing target with
  | zero =>
    rw [support, Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨default, (wordState_zero default).trans h.symm⟩
    · rintro ⟨w, hw⟩
      exact hw.symm.trans (wordState_zero w)
  | succ n ih =>
    rw [support, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, j⟩, hp, hj⟩
      obtain ⟨w, rfl⟩ := (ih s).mp (Finset.mem_product.mp hp).1
      exact ⟨(stirlingMaxPairEquiv n).symm (w, j), (wordState_insert_max_pair n w j).trans hj⟩
    · rintro ⟨w, rfl⟩
      let p := stirlingMaxPairEquiv n w
      refine ⟨(wordState n p.1, p.2), Finset.mem_product.mpr
        ⟨(ih _).mpr ⟨p.1, rfl⟩, Finset.mem_univ _⟩, ?_⟩
      calc
        _ = wordState (n + 1) ((stirlingMaxPairEquiv n).symm p) :=
          (wordState_insert_max_pair n p.1 p.2).symm
        _ = _ := congrArg (wordState (n + 1)) ((stirlingMaxPairEquiv n).symm_apply_apply w)

private theorem weight_eq_stateCount (n : Nat) (target : State) :
    weight n target = stateCount (wordState n) target := by
  induction n generalizing target with
  | zero =>
    classical
    rw [weight, stateCount, Finset.univ_unique, Finset.filter_singleton, wordState_zero]
    by_cases h : target = ([], [])
    · simp [h]
    · simp [h, Ne.symm h]
  | succ n ih =>
    rw [weight, count_next (stirlingMaxPairEquiv n).symm (wordState n) (wordState (n + 1))
      (fun s j => step s j.val) (wordState_insert_max_pair n) (support n)
      (fun w => (mem_support_iff n _).mpr ⟨w, rfl⟩) target]
    simp only [ih]

/-- At every order, the projected support is exactly the image of displacement
on Stirling words, and each projected weight counts the entire fibre of its
vector. The number of distinct vectors is the cardinality of the support. -/
theorem result (n : Nat) :
    displacementSupport n = Finset.univ.image (fun w : Word n => dis w.val) ∧
      ∀ d : List Nat, displacementWeight n d =
        (Finset.univ.filter (fun w : Word n => dis w.val = d)).card := by
  constructor
  · have hSupport : support n = Finset.univ.image (wordState n) := by
      ext target
      simp only [mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    rw [displacementSupport, hSupport, Finset.image_image]
    rfl
  · intro d
    have hCover : Set.MapsTo (wordState n)
        ↑(Finset.univ.filter (fun w : Word n => dis w.val = d))
        ↑((support n).filter (fun s => s.2 = d)) := by
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨(mem_support_iff n _).mpr ⟨w, rfl⟩, (Finset.mem_filter.mp hw).2⟩
    rw [displacementWeight, Finset.card_eq_sum_card_fiberwise hCover]
    apply Finset.sum_congr rfl
    intro s hs
    rw [weight_eq_stateCount, stateCount]
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => ⟨(congrArg Prod.snd hw).trans (Finset.mem_filter.mp hs).2, hw⟩,
      And.right⟩

end D5.S3.Combinatorics.Parking.StirlingDisplacementDistribution
