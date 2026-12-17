/- GID: D5/S3/Combinatorics/Graph/Comparability/RoundedCuts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Comparability/RoundedCuts
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Data.Nat.Basic]
   utility: none
   digest: Rounded cut paths cover the chain and admit monotone transition windows. -/

import Lean
import Mathlib.Data.Nat.Basic

namespace D5.S3.Combinatorics.Graph.Comparability.ForwardWindows

/-- Scan from the current pointer with a bounded number of possible advances.
    The second component counts invocations, including the terminal call. -/
def seek (test : Nat → Bool) : Nat → Nat → Nat × Nat
  | 0, pointer => (pointer, 1)
  | fuel + 1, pointer =>
    if test pointer then (pointer, 1)
    else
      let (next, calls) := seek test fuel (pointer + 1)
      (next, calls + 1)

theorem seek_exact {test : Nat → Bool} {boundary pointer fuel : Nat}
    (within : pointer ≤ boundary ∧ boundary ≤ pointer + fuel)
    (miss : ∀ j < boundary, test j ≠ true)
    (hit : boundary < pointer + fuel → test boundary = true) :
    seek test fuel pointer = (boundary, boundary - pointer + 1) := by
  induction fuel generalizing pointer with
  | zero =>
    have heq : boundary = pointer := by omega
    subst boundary
    simp [seek]
  | succ fuel ih =>
    by_cases h : test pointer = true
    · have heq : boundary = pointer := by
        have hn : ¬pointer < boundary := fun hlt => miss pointer hlt h
        omega
      subst boundary
      simp [seek, h]
    · have hlt : pointer < boundary := by
        have hn : boundary ≠ pointer := fun e => h (e ▸ hit (by omega))
        omega
      rw [seek, ite_eq_right h, ih (pointer := pointer + 1) _ (fun hb => hit (by omega))]
      · change (boundary, boundary - (pointer + 1) + 1 + 1) = _
        exact congrArg (fun calls => (boundary, calls)) (by omega)
      · omega

theorem seek_calls_le (test : Nat → Bool) (fuel pointer : Nat) :
    (seek test fuel pointer).2 ≤ fuel + 1 := by
  induction fuel generalizing pointer with
  | zero => simp [seek]
  | succ fuel ih =>
    simp only [seek]
    split
    · simp
    · have prev := ih (pointer + 1)
      change (seek test fuel (pointer + 1)).2 + 1 ≤ fuel + 1 + 1
      omega

structure Scan where
  ends : Array Nat
  pointer : Nat
  calls : Nat

/-- Build the rows in ascending order. The reserve argument is the output
    capacity, and the public invocation reserves exactly the number of rows. -/
def scanPrefix (test : Nat → Nat → Bool) (columns reserve : Nat) : Nat → Scan
  | 0 => ⟨Array.emptyWithCapacity reserve, 0, 0⟩
  | row + 1 =>
    let previous := scanPrefix test columns reserve row
    let (next, calls) := seek (test row) (columns - previous.pointer) previous.pointer
    ⟨previous.ends.push next, next, previous.calls + calls⟩

def scan (test : Nat → Nat → Bool) (rows columns : Nat) : Scan :=
  scanPrefix test columns rows rows

private theorem scanPrefix_exact {test : Nat → Nat → Bool} {rows columns : Nat}
    {boundary : Nat → Nat}
    (bounded : ∀ i < rows, boundary i ≤ columns)
    (monotone : ∀ i, i + 1 < rows → boundary i ≤ boundary (i + 1))
    (miss : ∀ i < rows, ∀ j < boundary i, test i j ≠ true)
    (hit : ∀ i < rows, boundary i < columns → test i (boundary i) = true)
    (reserve k : Nat) (hk : k ≤ rows) :
    let result := scanPrefix test columns reserve k
    result.ends.size = k ∧
      (∀ i < k, result.ends[i]? = some (boundary i)) ∧
      result.pointer = (if k = 0 then 0 else boundary (k - 1)) ∧
      result.pointer ≤ columns ∧ result.calls = k + result.pointer := by
  induction k with
  | zero => simp [scanPrefix]
  | succ k ih =>
    obtain ⟨size, vals, last, bound, cost⟩ := ih (by omega)
    have kp : k < rows := by omega
    let previous := scanPrefix test columns reserve k
    change previous.ends.size = k at size
    change previous.pointer ≤ columns at bound
    change previous.calls = k + previous.pointer at cost
    have seed : previous.pointer ≤ boundary k := by
      rw [last]
      split
      · omega
      · have next := monotone (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at next
    have next := seek_exact (test := test k) (pointer := previous.pointer)
      (fuel := columns - previous.pointer) (boundary := boundary k)
      (by have := bounded k kp; omega)
      (miss k kp) (fun hj => hit k kp (by omega))
    simp only [scanPrefix, show scanPrefix test columns reserve k = previous from rfl, next]
    refine ⟨by simp [size], ?_, by simp, bounded k kp, ?_⟩
    · intro i hi
      rw [Array.getElem?_push, size]
      by_cases eq : i = k
      · simp [eq]
      · rw [ite_eq_right eq]
        exact vals i (by omega)
    · rw [cost]
      omega

theorem scan_first {test : Nat → Nat → Bool} {rows columns : Nat}
    {boundary : Nat → Nat}
    (bounded : ∀ i < rows, boundary i ≤ columns)
    (monotone : ∀ i, i + 1 < rows → boundary i ≤ boundary (i + 1))
    (miss : ∀ i < rows, ∀ j < boundary i, test i j ≠ true)
    (hit : ∀ i < rows, boundary i < columns → test i (boundary i) = true) :
    let result := scan test rows columns
    result.ends.size = rows ∧
      (∀ i < rows, result.ends[i]? = some (boundary i)) ∧
      result.pointer ≤ columns ∧ result.calls = rows + result.pointer := by
  obtain ⟨size, vals, _, bound, calls⟩ :=
    scanPrefix_exact bounded monotone miss hit rows rows (Nat.le_refl rows)
  exact ⟨size, vals, bound, calls⟩

theorem scan_exact {test : Nat → Nat → Bool} {rows columns : Nat}
    {boundary : Nat → Nat}
    (bounded : ∀ i < rows, boundary i ≤ columns)
    (monotone : ∀ i, i + 1 < rows → boundary i ≤ boundary (i + 1))
    (hit : ∀ i < rows, ∀ j < columns, test i j = true ↔ boundary i ≤ j) :
    let result := scan test rows columns
    result.ends.size = rows ∧
      (∀ i < rows, result.ends[i]? = some (boundary i)) ∧
      result.pointer ≤ columns ∧ result.calls = rows + result.pointer :=
  scan_first bounded monotone
    (fun i hi j hj hitj => Nat.not_le_of_gt hj ((hit i hi j (Nat.lt_of_lt_of_le hj
      (bounded i hi))).mp hitj))
    (fun i hi hb => (hit i hi _ hb).mpr (Nat.le_refl _))

/-- Abstract word costs for setup, a reserved output word, a row step,
    and one seek call, respectively. The caller supplies upper bounds for
    those machine blocks, including its implementation of the test. -/
end D5.S3.Combinatorics.Graph.Comparability.ForwardWindows

namespace D5.S3.Combinatorics.Graph.Comparability

namespace Layered

variable {m : Nat}

abbrev Layer (m : Nat) := Vector (Option (Fin m)) m

def initial (start : Fin m) : Layer m :=
  Vector.ofFn fun v => if v = start then some start else none

def advance (edge : Fin m → Fin m → Bool) (previous : Layer m) : Layer m :=
  Vector.ofFn fun v =>
    (List.finRange m).find? fun u => previous[u.val].isSome && edge u v

/-- The current layer and the positive layers in reverse chronological order. -/
def build (edge : Fin m → Fin m → Bool) (start : Fin m) :
    Nat → Layer m × List (Layer m)
  | 0 => (initial start, [])
  | k + 1 =>
    let (previous, history) := build edge start k
    let next := advance edge previous
    (next, next :: history)

/-- Follow stored predecessors. The result lists vertices from finish to start. -/
def backtrack (start : Fin m) : List (Layer m) → Fin m → Option (List (Fin m))
  | [], v => if v = start then some [v] else none
  | layer :: earlier, v =>
    layer[v.val].bind fun u => (backtrack start earlier u).map (v :: ·)

/-- Independent path specification on a list written from finish to start. -/
def AcceptedReverse (edge : Fin m → Fin m → Bool) (start finish : Fin m)
    (steps : Nat) (path : List (Fin m)) : Prop :=
  path.length = steps + 1 ∧ path.head? = some finish ∧ path.getLast? = some start ∧
    ∀ pair ∈ path.zip path.tail, edge pair.2 pair.1 = true

private theorem initial_isSome (start v : Fin m) :
    (initial start)[v.val].isSome ↔ v = start := by
  simp [initial]

private theorem advance_isSome (edge : Fin m → Fin m → Bool)
    (previous : Layer m) (v : Fin m) :
    (advance edge previous)[v.val].isSome ↔
      ∃ u : Fin m, previous[u.val].isSome ∧ edge u v = true := by
  simp [advance, List.mem_finRange, Bool.and_eq_true]

private theorem advance_sound {edge : Fin m → Fin m → Bool}
    {previous : Layer m} {u v : Fin m}
    (h : (advance edge previous)[v.val] = some u) :
    previous[u.val].isSome ∧ edge u v = true := by
  simp only [advance, Vector.getElem_ofFn] at h
  simpa only [Bool.and_eq_true] using List.find?_some h

private theorem backtrack_exists_iff (edge : Fin m → Fin m → Bool)
    (start : Fin m) (steps : Nat) (finish : Fin m) :
    (backtrack start (build edge start steps).2 finish).isSome ↔
      (build edge start steps).1[finish.val].isSome := by
  induction steps generalizing finish with
  | zero => simp [build, backtrack, initial_isSome]
  | succ steps ih =>
    rw [build]
    generalize hb : build edge start steps = built at *
    rcases built with ⟨previous, history⟩
    change (backtrack start (advance edge previous :: history) finish).isSome ↔
      (advance edge previous)[finish.val].isSome
    cases h : (advance edge previous)[finish.val] with
    | none => simp [backtrack, h]
    | some u =>
      have hu := (advance_sound h).1
      have hreconstruct : (backtrack start history u).isSome := (ih u).2 hu
      obtain ⟨path, hpath⟩ := Option.isSome_iff_exists.1 hreconstruct
      simp [backtrack, h, hpath]

theorem backtrack_sound {edge : Fin m → Fin m → Bool}
    {start finish : Fin m} {steps : Nat} {path : List (Fin m)}
    (h : backtrack start (build edge start steps).2 finish = some path) :
    AcceptedReverse edge start finish steps path := by
  induction steps generalizing finish path with
  | zero =>
    by_cases he : finish = start
    · simp [build, backtrack, he] at h
      subst path
      simp [AcceptedReverse, he]
    · simp [build, backtrack, he] at h
  | succ steps ih =>
    rw [build] at h
    generalize hb : build edge start steps = built at *
    rcases built with ⟨previous, history⟩
    change backtrack start (advance edge previous :: history) finish = some path at h
    simp only [backtrack, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, earlier, hearlier, rfl⟩ := h
    have he := (advance_sound hu).2
    obtain ⟨hlen, hhead, hlast, hlinks⟩ := ih hearlier
    cases earlier with
    | nil => simp at hhead
    | cons w ws =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst w
      refine ⟨?_, rfl, ?_, ?_⟩
      · simpa only [List.length_cons, Nat.succ_eq_add_one] using congrArg (· + 1) hlen
      · simpa using hlast
      · simpa [he] using hlinks

private theorem reachable_of_acceptedReverse {edge : Fin m → Fin m → Bool}
    {start finish : Fin m} {steps : Nat} {path : List (Fin m)}
    (h : AcceptedReverse edge start finish steps path) :
    (build edge start steps).1[finish.val].isSome := by
  induction steps generalizing finish path with
  | zero =>
    obtain ⟨hlen, hhead, hlast, _⟩ := h
    cases path with
    | nil => simp at hlen
    | cons w ws =>
      have hnil : ws = [] := by simpa using hlen
      subst ws
      simp_all [build, initial_isSome]
  | succ steps ih =>
    obtain ⟨hlen, hhead, hlast, hlinks⟩ := h
    cases path with
    | nil => simp at hlen
    | cons w ws =>
      cases ws with
      | nil => simp at hlen
      | cons u us =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst w
        have htail : AcceptedReverse edge start u steps (u :: us) := by
          refine ⟨?_, rfl, ?_, ?_⟩
          · simp only [List.length_cons] at hlen ⊢
            omega
          · simpa using hlast
          · intro pair hp
            exact hlinks pair (List.mem_cons_of_mem _ hp)
        rw [build]
        change (advance edge (build edge start steps).1)[finish.val].isSome
        apply (advance_isSome _ _ _).2
        exact ⟨u, ih htail, hlinks (finish, u) (by simp)⟩

private theorem zip_dropLast_left {α β : Type} (xs : List α) (ys : List β)
    (h : ys.length = xs.length - 1) : xs.dropLast.zip ys = xs.zip ys := by
  conv =>
    rhs
    rw [List.zip_eq_zip_take_min]
  rw [Nat.min_eq_right (show ys.length ≤ xs.length by omega), List.take_length,
    List.dropLast_eq_take, h]

private theorem zip_adjacent_reverse {α : Type} (path : List α) :
    path.reverse.zip path.reverse.tail = (path.zip path.tail).reverse.map Prod.swap := by
  rw [← zip_dropLast_left path path.tail List.length_tail,
    ← zip_dropLast_left path.reverse path.reverse.tail List.length_tail]
  have hlen : path.dropLast.length = path.tail.length := by simp
  simp only [List.zip_eq_zipWith, List.reverse_zipWith hlen, List.map_zipWith,
    List.tail_reverse, List.dropLast_reverse]
  exact List.zipWith_comm

/-- A forward certificate with exactly the requested number of consecutive edges. -/
def Accepted (edge : Fin m → Fin m → Bool) (start finish : Fin m)
    (steps : Nat) (path : List (Fin m)) : Prop :=
  path.length = steps + 1 ∧ path.head? = some start ∧ path.getLast? = some finish ∧
    ∀ pair ∈ path.zip path.tail, edge pair.1 pair.2 = true

private theorem accepted_iff_reverse (edge : Fin m → Fin m → Bool) (start finish : Fin m)
    (steps : Nat) (path : List (Fin m)) :
    Accepted edge start finish steps path ↔ AcceptedReverse edge start finish steps path.reverse := by
  simp only [Accepted, AcceptedReverse, List.length_reverse, List.head?_reverse,
    List.getLast?_reverse, zip_adjacent_reverse, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨hlen, hstart, hfinish, hlinks⟩
    refine ⟨hlen, hfinish, hstart, ?_⟩
    rintro pair ⟨e, he, rfl⟩
    exact hlinks e he
  · rintro ⟨hlen, hfinish, hstart, hlinks⟩
    refine ⟨hlen, hstart, hfinish, ?_⟩
    intro e he
    exact hlinks e.swap ⟨e, he, rfl⟩

def search (edge : Fin m → Fin m → Bool) (start finish : Fin m)
    (steps : Nat) : Option (List (Fin m)) :=
  (backtrack start (build edge start steps).2 finish).map List.reverse

theorem search_sound {edge : Fin m → Fin m → Bool} {start finish : Fin m}
    {steps : Nat} {path : List (Fin m)} (h : search edge start finish steps = some path) :
    Accepted edge start finish steps path := by
  obtain ⟨revPath, hrev, rfl⟩ := Option.map_eq_some_iff.1 h
  apply (accepted_iff_reverse _ _ _ _ _).2
  simpa using backtrack_sound hrev

theorem search_iff (edge : Fin m → Fin m → Bool) (start finish : Fin m) (steps : Nat) :
    (search edge start finish steps).isSome ↔ ∃ path, Accepted edge start finish steps path := by
  constructor
  · intro h
    obtain ⟨path, hp⟩ := Option.isSome_iff_exists.1 h
    exact ⟨path, search_sound hp⟩
  · rintro ⟨path, hp⟩
    have h := (backtrack_exists_iff edge start steps finish).2
      (reachable_of_acceptedReverse ((accepted_iff_reverse _ _ _ _ _).1 hp))
    simpa [search] using h

end Layered

/-- Index order is (0,0), (0,1), (1,1), …, (c,c). -/
abbrev Cut (c : Nat) := Fin (2 * c + 1)

namespace Cut

variable {c : Nat}

def lo (z : Cut c) : Nat := z.val / 2
def hi (z : Cut c) : Nat := (z.val + 1) / 2

def first (c : Nat) : Cut c := ⟨0, by omega⟩
def last (c : Nat) : Cut c := ⟨2 * c, by omega⟩

theorem bounds (z : Cut c) : z.lo ≤ z.hi ∧ z.hi ≤ z.lo + 1 ∧ z.hi ≤ c := by
  have hz := z.isLt
  unfold lo hi
  omega

theorem index_eq (z : Cut c) : z.lo + z.hi = z.val := by
  unfold lo hi
  omega

theorem lo_le {x y : Cut c} (h : x.val ≤ y.val) : x.lo ≤ y.lo := by
  unfold lo
  omega

theorem hi_le {x y : Cut c} (h : x.val ≤ y.val) : x.hi ≤ y.hi := by
  unfold hi
  omega

end Cut

def Transition {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x y : Cut c) : Prop :=
  x.hi ≤ y.lo ∧ μ x.hi y.lo ≤ h ∧ h ≤ μ x.lo y.hi

def step {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x y : Cut c) : Bool :=
  decide (x.hi ≤ y.lo ∧ μ x.hi y.lo ≤ h ∧ h ≤ μ x.lo y.hi)

theorem step_iff {c : Nat} {μ : Nat → Nat → Nat} {h : Nat} {x y : Cut c} :
    step μ h x y = true ↔ Transition μ h x y := by
  simp [step, Transition]

def route (c : Nat) (μ : Nat → Nat → Nat) (h p : Nat) : Option (List (Cut c)) :=
  Layered.search (step μ h) (Cut.first c) (Cut.last c) p

def AcceptedPath {c : Nat} (μ : Nat → Nat → Nat) (h p : Nat) (path : List (Cut c)) : Prop :=
  path.length = p + 1 ∧ path.head? = some (Cut.first c) ∧ path.getLast? = some (Cut.last c) ∧
    ∀ pair ∈ path.zip path.tail, Transition μ h pair.1 pair.2

private theorem acceptedPath_iff {c : Nat} (μ : Nat → Nat → Nat) (h p : Nat)
    (path : List (Cut c)) :
    Layered.Accepted (step μ h) (Cut.first c) (Cut.last c) p path ↔ AcceptedPath μ h p path := by
  simp only [Layered.Accepted, AcceptedPath, step_iff]

theorem route_sound {c : Nat} {μ : Nat → Nat → Nat} {h p : Nat} {path : List (Cut c)}
    (hr : route c μ h p = some path) :
    AcceptedPath μ h p path :=
  (acceptedPath_iff _ _ _ _).1 (Layered.search_sound hr)

theorem route_iff (c : Nat) (μ : Nat → Nat → Nat) (h p : Nat) :
    (route c μ h p).isSome ↔
      ∃ path : List (Cut c), AcceptedPath μ h p path := by
  simp only [route, Layered.search_iff, acceptedPath_iff]

/-- Admissible heights in the long-chain branch of §6. -/
def heights (p n : Nat) : List Nat :=
  let r := 2 * p + 2
  List.range' r (n - r)

theorem mem_heights {p n h : Nat} : h ∈ heights p n ↔ 2 * p + 2 ≤ h ∧ h < n := by
  simp only [heights, List.mem_range'_1]
  omega

def scanHeights (c n p : Nat) (μ : Nat → Nat → Nat) : Option (Nat × List (Cut c)) :=
  (heights p n).findSome? fun h => (route c μ h p).map (h, ·)

theorem scanHeights_sound {c n p h : Nat} {μ : Nat → Nat → Nat} {path : List (Cut c)}
    (returned : scanHeights c n p μ = some (h, path)) :
    2 * p + 2 ≤ h ∧ h < n ∧ AcceptedPath μ h p path := by
  obtain ⟨j, hj, hit⟩ := List.exists_of_findSome?_eq_some returned
  obtain ⟨witness, routeEq, hp⟩ := Option.map_eq_some_iff.1 hit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  obtain ⟨hl, hu⟩ := mem_heights.1 hj
  exact ⟨hl, hu, route_sound routeEq⟩

theorem scanHeights_iff (c n p : Nat) (μ : Nat → Nat → Nat) :
    (scanHeights c n p μ).isSome ↔
      ∃ h, ∃ path : List (Cut c), 2 * p + 2 ≤ h ∧ h < n ∧ AcceptedPath μ h p path := by
  simp only [scanHeights, List.findSome?_isSome_iff, Option.isSome_map, route_iff, mem_heights]
  constructor
  · rintro ⟨h, ⟨hl, hu⟩, path, hp⟩
    exact ⟨h, path, hl, hu, hp⟩
  · rintro ⟨h, path, hl, hu, hp⟩
    exact ⟨h, ⟨hl, hu⟩, path, hp⟩

/-- Weak monotonicity under inclusion of closed endpoint pairs. -/
def IntervalCounts (c : Nat) (μ : Nat → Nat → Nat) : Prop :=
  ∀ ⦃a b d e : Nat⦄, a ≤ b → b ≤ d → d ≤ e → e ≤ c → μ b d ≤ μ a e

private def Upward (n : Nat) (test : Nat → Bool) : Prop :=
  ∀ ⦃i j : Nat⦄, i ≤ j → j < n → test i = true → test j = true

/-- First true index of an upward-closed test on [0,n), with sentinel n. -/
private def firstTrue (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if test n then firstTrue test n else n + 1

private theorem firstTrue_le (test : Nat → Bool) (n : Nat) : firstTrue test n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [firstTrue]
    split <;> omega

private theorem firstTrue_spec {test : Nat → Bool} {n : Nat}
    (mono : Upward n test) {j : Nat} (hj : j < n) :
    firstTrue test n ≤ j ↔ test j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [firstTrue]
    split
    · rename_i hit
      by_cases h : j < n
      · exact ih (fun _ _ h₁ h₂ ht => mono h₁ (by omega) ht) h
      · have hjn : j = n := by omega
        subst j
        exact ⟨fun _ => hit, fun _ => firstTrue_le test n⟩
    · rename_i miss
      exact ⟨fun h => by omega, fun hit => False.elim (miss (mono (by omega) (by omega) hit))⟩

private theorem firstTrue_mono {before after : Nat → Bool} {n : Nat}
    (afterUpward : Upward n after)
    (beforeUpward : Upward n before)
    (weaken : ∀ j < n, after j = true → before j = true) :
    firstTrue before n ≤ firstTrue after n := by
  by_cases h : firstTrue before n ≤ firstTrue after n
  · exact h
  · have hj : firstTrue after n < n := by
      have hb := firstTrue_le before n
      omega
    have hit := (firstTrue_spec afterUpward hj).1 (Nat.le_refl _)
    exact False.elim (h ((firstTrue_spec beforeUpward hj).2 (weaken _ hj hit)))

private def lowerHit {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x : Cut c)
    (j : Nat) : Bool :=
  decide (x.hi ≤ j / 2 ∧ h ≤ μ x.lo ((j + 1) / 2))

private def upperFailure {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x : Cut c)
    (j : Nat) : Bool :=
  decide (x.hi ≤ j / 2 ∧ h < μ x.hi (j / 2))

/-- First legal destination whose outer count reaches the height. -/
def lower {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x : Cut c) : Nat :=
  firstTrue (lowerHit μ h x) (2 * c + 1)

/-- First legal destination whose inner count strictly exceeds the height. -/
def upperExclusive {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x : Cut c) : Nat :=
  firstTrue (upperFailure μ h x) (2 * c + 1)

private theorem lowerHit_upward {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x : Cut c) :
    Upward (2 * c + 1) (lowerHit μ h x) := by
  intro i j hij hj hit
  simp only [lowerHit, decide_eq_true_eq] at hit ⊢
  have hx := x.bounds.1
  exact ⟨by omega, Nat.le_trans hit.2 (counts (Nat.le_refl _) (by omega) (by omega) (by omega))⟩

private theorem upperFailure_upward {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x : Cut c) :
    Upward (2 * c + 1) (upperFailure μ h x) := by
  intro i j hij hj hit
  simp only [upperFailure, decide_eq_true_eq] at hit ⊢
  exact ⟨by omega, Nat.lt_of_lt_of_le hit.2
    (counts (Nat.le_refl _) hit.1 (by omega) (by omega))⟩

theorem endpoint_bounds {c : Nat} (μ : Nat → Nat → Nat) (h : Nat) (x : Cut c) :
    lower μ h x ≤ 2 * c + 1 ∧ upperExclusive μ h x ≤ 2 * c + 1 :=
  ⟨firstTrue_le _ _, firstTrue_le _ _⟩

/-- The outgoing row is exactly the half-open interval of destination ranks. -/
theorem transition_iff_bounds {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x y : Cut c) :
    Transition μ h x y ↔ lower μ h x ≤ y.val ∧ y.val < upperExclusive μ h x := by
  rw [lower, upperExclusive, (Nat.not_le (a := firstTrue _ _) (b := y.val)).symm,
    firstTrue_spec (lowerHit_upward counts h x) y.isLt,
    firstTrue_spec (upperFailure_upward counts h x) y.isLt]
  have lower_iff : lowerHit μ h x y.val = true ↔ x.hi ≤ y.lo ∧ h ≤ μ x.lo y.hi :=
    ⟨of_decide_eq_true, decide_eq_true⟩
  have upper_iff : upperFailure μ h x y.val = true ↔ x.hi ≤ y.lo ∧ h < μ x.hi y.lo :=
    ⟨of_decide_eq_true, decide_eq_true⟩
  rw [lower_iff, upper_iff]
  unfold Transition
  omega

/-- Both bounds advance weakly with the source rank, including empty rows. -/
theorem endpoints_monotone {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) {x y : Cut c} (hxy : x.val ≤ y.val) :
    lower μ h x ≤ lower μ h y ∧ upperExclusive μ h x ≤ upperExclusive μ h y := by
  have hlo := Cut.lo_le hxy
  have hhi := Cut.hi_le hxy
  have hx := x.bounds.1
  have hy := y.bounds.1
  constructor
  · apply firstTrue_mono (lowerHit_upward counts h y) (lowerHit_upward counts h x)
    intro j hj hit
    simp only [lowerHit, decide_eq_true_eq] at hit ⊢
    exact ⟨by omega, Nat.le_trans hit.2 (counts hlo (by omega) (Nat.le_refl _) (by omega))⟩
  · apply firstTrue_mono (upperFailure_upward counts h y) (upperFailure_upward counts h x)
    intro j hj hit
    simp only [upperFailure, decide_eq_true_eq] at hit ⊢
    exact ⟨by omega, Nat.lt_of_lt_of_le hit.2 (counts hhi hit.1 (Nat.le_refl _) (by omega))⟩

namespace FixedFamily

variable {α : Type}

/-- Membership in the strict poset interval with endpoints a and b. -/
def inOpen (before : α → α → Bool) (a b v : α) : Bool :=
  before a v && before v b

/-- The vertex list is the fixed enumeration in rank order, independent of the query. -/
def intervalCount (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (i j : Nat) : Nat :=
  (ranking.filter (inOpen before (chain i) (chain j))).length

theorem nested {before : α → α → Bool} {chain : Nat → α} {c : Nat}
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    {a b d e : Nat} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) (he : e ≤ c)
    {v : α} (inside : inOpen before (chain b) (chain d) v = true) :
    inOpen before (chain a) (chain e) v = true := by
  simp only [inOpen, Bool.and_eq_true] at inside ⊢
  obtain ⟨hleft, hright⟩ := inside
  constructor
  · rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · exact trans (chainOrder hlt (by omega)) hleft
    · exact hleft
  · rcases Nat.lt_or_eq_of_le hde with hlt | rfl
    · exact trans hright (chainOrder hlt he)
    · exact hright

private theorem filter_lengths (ranking : List α) {inside outside : α → Bool}
    (subset : ∀ v ∈ ranking, inside v = true → outside v = true) :
    (ranking.filter inside).length +
      (ranking.filter fun v => outside v && !inside v).length =
      (ranking.filter outside).length := by
  have partition := List.countP_eq_countP_filter_add ranking outside inside
  simp only [List.countP_eq_length_filter, List.filter_filter] at partition
  have inner : (ranking.filter fun v => outside v && inside v) = ranking.filter inside := by
    apply List.filter_congr
    intro v hv
    cases h : inside v with
    | false => simp
    | true => simp [subset v hv h]
  rw [inner] at partition
  exact partition.symm

theorem intervalCount_counts (ranking : List α) {before : α → α → Bool}
    {chain : Nat → α} {c : Nat}
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true) :
    IntervalCounts c (intervalCount ranking before chain) := by
  intro a b d e hab hbd hde he
  unfold intervalCount
  have h := filter_lengths ranking
    (inside := inOpen before (chain b) (chain d))
    (outside := inOpen before (chain a) (chain e))
    (fun v _ hv =>
      nested (before := before) (chain := chain) (c := c) (v := v) trans chainOrder hab hbd hde he hv)
  omega

/-- The mandatory inner interval, followed by the first eligible extras in rank order. -/
def padded (ranking : List α) (inside outside : α → Bool) (h : Nat) : List α :=
  let inner := ranking.filter inside
  let extras := ranking.filter fun v => outside v && !inside v
  inner ++ extras.take (h - inner.length)

/-- For a weakly ordered §6 key, return its fixed list exactly at feasible heights. -/
def fixedPadded? (ranking : List α) (before : α → α → Bool)
    (a b d e : α) (h : Nat) : Option (List α) :=
  let inside := inOpen before b d
  let outside := inOpen before a e
  if h < ranking.length ∧ (ranking.filter inside).length ≤ h ∧
    h ≤ (ranking.filter outside).length then
    some (padded ranking inside outside h)
  else none

theorem padded_spec {ranking : List α} {inside outside : α → Bool} {h : Nat}
    (distinct : ranking.Nodup)
    (subset : ∀ v ∈ ranking, inside v = true → outside v = true)
    (inner_le : (ranking.filter inside).length ≤ h)
    (le_outer : h ≤ (ranking.filter outside).length) :
    (padded ranking inside outside h).Nodup ∧
      (padded ranking inside outside h).length = h ∧
      (∀ v ∈ ranking.filter inside, v ∈ padded ranking inside outside h) ∧
      (∀ v ∈ padded ranking inside outside h, v ∈ ranking.filter outside) := by
  have hl := filter_lengths ranking subset
  unfold padded
  dsimp only
  constructor
  · apply List.nodup_append.2
    refine ⟨List.filter_sublist.nodup distinct,
      ((List.take_sublist _ _).trans List.filter_sublist).nodup distinct, ?_⟩
    intro a ha b hb eq
    subst b
    have hi := (List.mem_filter.1 ha).2
    have hj := (List.mem_filter.1 (List.take_subset _ _ hb)).2
    simp [hi] at hj
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_take_of_le (by omega)]
    omega
  · intro v hv
    exact List.mem_append_left _ hv
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨hr, hi⟩ := List.mem_filter.1 hv
      exact List.mem_filter.2 ⟨hr, subset _ hr hi⟩
    · obtain ⟨hr, he⟩ := List.mem_filter.1 (List.take_subset _ _ hv)
      simp only [Bool.and_eq_true] at he
      exact List.mem_filter.2 ⟨hr, he.1⟩

/-- The chosen padding for the key supplied by two successive cuts. -/
def forTransition {c : Nat} (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (h : Nat) (x y : Cut c) : List α :=
  padded ranking (inOpen before (chain x.hi) (chain y.lo))
    (inOpen before (chain x.lo) (chain y.hi)) h

/-- Recover exactly the preselected §6 set for a transition of a directly counted chain. -/
theorem transition_has_fixed_padded {ranking : List α} {before : α → α → Bool}
    {chain : Nat → α} {c h : Nat} {x y : Cut c}
    (distinct : ranking.Nodup)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (height : h < ranking.length)
    (edge : Transition (intervalCount ranking before chain) h x y) :
    let chosen := forTransition ranking before chain h x y
    fixedPadded? ranking before (chain x.lo) (chain x.hi) (chain y.lo) (chain y.hi) h =
        some chosen ∧
      chosen.Nodup ∧ chosen.length = h ∧
      (∀ v ∈ ranking.filter (inOpen before (chain x.hi) (chain y.lo)), v ∈ chosen) ∧
      (∀ v ∈ chosen, v ∈ ranking.filter (inOpen before (chain x.lo) (chain y.hi))) := by
  obtain ⟨ordered, inner_le, le_outer⟩ := edge
  refine ⟨?_, padded_spec distinct (fun _ _ hv => ?_) inner_le le_outer⟩
  · exact ite_eq_left ⟨height, inner_le, le_outer⟩
  · exact nested (before := before) (chain := chain) (c := c) trans chainOrder
      x.bounds.1 ordered y.bounds.1 y.bounds.2.2 hv

end FixedFamily
end D5.S3.Combinatorics.Graph.Comparability

namespace D5.S3.Combinatorics.Graph.Comparability

/-- The ordered cut list and its strict gaps cover every chain index. -/
private theorem roundedCutCoverage
    (k c : Nat) (lo hi : Nat → Nat)
    (hstart : lo 0 = 0) (hfinish : hi k = c)
    (cuts : ∀ i, i ≤ k → lo i ≤ hi i ∧ hi i ≤ lo i + 1)
    (j : Nat) (hj : j ≤ c) :
    (∃ i, i ≤ k ∧ (j = lo i ∨ j = hi i)) ∨
      ∃ i, i < k ∧ hi i < j ∧ j < lo (i + 1) := by
  have cover : ∀ t, t ≤ k → j ≤ hi t →
      (∃ i, i ≤ t ∧ (j = lo i ∨ j = hi i)) ∨
        ∃ i, i < t ∧ hi i < j ∧ j < lo (i + 1) := by
    intro t
    induction t with
    | zero =>
      intro ht hjt
      have h := cuts 0 ht
      have hlo : lo 0 ≤ j := by omega
      have he : j = lo 0 ∨ j = hi 0 := by omega
      exact Or.inl ⟨0, Nat.le_refl 0, he⟩
    | succ t ih =>
      intro ht hjt
      have h := cuts (t + 1) ht
      by_cases hp : j ≤ hi t
      · rcases ih (by omega) hp with ⟨i, hit, he⟩ | ⟨i, hit, ha, hb⟩
        · exact Or.inl ⟨i, by omega, he⟩
        · exact Or.inr ⟨i, by omega, ha, hb⟩
      · by_cases hs : j < lo (t + 1)
        · exact Or.inr ⟨t, by omega, by omega, hs⟩
        · have he : j = lo (t + 1) ∨ j = hi (t + 1) := by omega
          exact Or.inl ⟨t + 1, Nat.le_refl _, he⟩
  exact cover k (Nat.le_refl k) (by omega)

end D5.S3.Combinatorics.Graph.Comparability

namespace D5.S3.Combinatorics.Graph.Comparability

private theorem consecutive_mem_zip {α : Type} {path : List α} {p : Nat}
    (hlen : path.length = p + 1) {i : Nat} (hi : i < p) :
    (path[i]'(by omega), path[i + 1]'(by omega)) ∈ path.zip path.tail := by
  have hz : i < (path.zip path.tail).length := by simpa [hlen, Nat.min_eq_right] using hi
  simpa only [List.getElem_zip, List.getElem_tail] using List.getElem_mem hz

/-- Turn the endpoint inequalities from a rounded real division into an accepted path. -/
theorem accepted_of_rounded_endpoints {c p h : Nat} (μ : Nat → Nat → Nat)
    (a b : Nat → Nat)
    (startA : a 0 = 0) (startB : b 0 = 0)
    (finishA : a p = c) (finishB : b p = c)
    (valid : ∀ i ≤ p, a i ≤ b i ∧ b i ≤ a i + 1 ∧ b i ≤ c)
    (edges : ∀ i < p, b i ≤ a (i + 1) ∧ μ (b i) (a (i + 1)) ≤ h ∧
      h ≤ μ (a i) (b (i + 1))) :
    ∃ path : List (Cut c), AcceptedPath μ h p path := by
  let cuts (i : Fin (p + 1)) : Cut c :=
    ⟨a i.val + b i.val, by
      have hb := valid i.val (Nat.le_of_lt_succ i.isLt)
      omega⟩
  have endpoints (i : Fin (p + 1)) : (cuts i).lo = a i.val ∧ (cuts i).hi = b i.val := by
    have hv := valid i.val (Nat.le_of_lt_succ i.isLt)
    constructor <;> simp only [cuts, Cut.lo, Cut.hi] <;> omega
  refine ⟨List.ofFn cuts, List.length_ofFn, ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp only [Nat.zero_lt_succ, dite_true, Option.some.injEq]
    apply Fin.ext
    simp [cuts, Cut.first, startA, startB]
  · rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn]
    simp only [Nat.lt_succ_self, dite_true, Option.some.injEq]
    apply Fin.ext
    simp [cuts, Cut.last, finishA, finishB, Nat.two_mul]
  · intro pair hp
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hp
    have hip : i < p := by
      simpa [List.length_ofFn, Nat.min_eq_right] using hi
    simp only [List.getElem_zip, List.getElem_tail, List.getElem_ofFn] at heq
    rw [← heq]
    have ha := endpoints ⟨i, by omega⟩
    have hb := endpoints ⟨i + 1, by omega⟩
    change Transition μ h (cuts ⟨i, by omega⟩) (cuts ⟨i + 1, by omega⟩)
    simpa only [Transition, ha.1, ha.2, hb.1, hb.2] using edges i hip

/-- Transfer the previously checked index-coverage lemma to a reconstructed path. -/
theorem accepted_covers_indices {c p h : Nat} {μ : Nat → Nat → Nat} {path : List (Cut c)}
    (accepted : AcceptedPath μ h p path) {j : Nat} (hj : j ≤ c) :
    (∃ cut ∈ path, j = cut.lo ∨ j = cut.hi) ∨
      ∃ pair ∈ path.zip path.tail, pair.1.hi < j ∧ j < pair.2.lo := by
  obtain ⟨hlen, hstart, hfinish, _⟩ := accepted
  let cutAt (i : Nat) : Cut c := path[i]?.getD (Cut.first c)
  have cutAt_eq {i : Nat} (hi : i ≤ p) : cutAt i = path[i]'(by omega) := by
    simp [cutAt, List.getElem?_eq_getElem (show i < path.length by omega)]
  have firstAt : cutAt 0 = Cut.first c := by
    simp [cutAt, ← List.head?_eq_getElem?, hstart]
  have lastAt : cutAt p = Cut.last c := by
    have hget : path[p]? = some (Cut.last c) := by
      simpa [List.getLast?_eq_getElem?, hlen] using hfinish
    simp [cutAt, hget]
  have coverage := roundedCutCoverage p c (fun i => (cutAt i).lo) (fun i => (cutAt i).hi)
    (by simp [firstAt, Cut.first, Cut.lo])
    (by simp [lastAt, Cut.last, Cut.hi]; omega)
    (fun i _ => ⟨(cutAt i).bounds.1, (cutAt i).bounds.2.1⟩) j hj
  rcases coverage with ⟨i, hi, hcut⟩ | ⟨i, hi, hleft, hright⟩
  · rw [cutAt_eq hi] at hcut
    exact Or.inl ⟨_, List.getElem_mem _, hcut⟩
  · rw [cutAt_eq (show i ≤ p by omega)] at hleft
    rw [cutAt_eq (show i + 1 ≤ p by omega)] at hright
    exact Or.inr ⟨_, consecutive_mem_zip hlen hi, hleft, hright⟩

namespace FixedFamily

variable {α : Type}

/-- A list representing the union by membership. Repeated endpoints are allowed. -/
def assemble {c : Nat} (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (h : Nat) (path : List (Cut c)) : List α :=
  (path.flatMap fun cut => [chain cut.lo, chain cut.hi]) ++
    ((path.zip path.tail).flatMap fun pair => forTransition ranking before chain h pair.1 pair.2)

theorem assemble_contains_chain {ranking : List α} {before : α → α → Bool}
    {chain : Nat → α} {c h p : Nat} {path : List (Cut c)}
    (distinct : ranking.Nodup)
    (ranked : ∀ i ≤ c, chain i ∈ ranking)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (height : h < ranking.length)
    (accepted : AcceptedPath (intervalCount ranking before chain) h p path)
    {j : Nat} (hj : j ≤ c) :
    chain j ∈ assemble ranking before chain h path := by
  rcases accepted_covers_indices accepted hj with ⟨cut, hcut, hindex⟩ |
    ⟨pair, hpair, hleft, hright⟩
  · apply List.mem_append_left
    exact List.mem_flatMap.2 ⟨cut, hcut, by rcases hindex with rfl | rfl <;> simp⟩
  · apply List.mem_append_right
    apply List.mem_flatMap.2
    refine ⟨pair, hpair, ?_⟩
    have fixed := transition_has_fixed_padded (before := before) (chain := chain) distinct trans chainOrder height
      (accepted.2.2.2 pair hpair)
    apply fixed.2.2.2.1
    have hrightBound := Nat.le_trans pair.2.bounds.1 pair.2.bounds.2.2
    exact List.mem_filter.2 ⟨ranked j hj, by
      simp only [inOpen, Bool.and_eq_true]
      exact ⟨chainOrder hleft hj, chainOrder hright hrightBound⟩⟩

/-- The discrete long-chain query given a fixed rank, transitive order and chain. -/
def recoverLongChain (ranking : List α) (before : α → α → Bool)
    (chain : Nat → α) (c p : Nat) : Option (Nat × List (Cut c) × List α) :=
  (scanHeights c ranking.length p (intervalCount ranking before chain)).map fun (h, path) =>
    (h, path, assemble ranking before chain h path)

theorem recoverLongChain_sound {ranking : List α} {before : α → α → Bool}
    {chain : Nat → α} {c p h : Nat} {path : List (Cut c)} {members : List α}
    (distinct : ranking.Nodup)
    (ranked : ∀ i ≤ c, chain i ∈ ranking)
    (trans : ∀ {u v w}, before u v = true → before v w = true → before u w = true)
    (chainOrder : ∀ {i j}, i < j → j ≤ c → before (chain i) (chain j) = true)
    (returned : recoverLongChain ranking before chain c p = some (h, path, members)) :
    2 * p + 2 ≤ h ∧ h < ranking.length ∧
      AcceptedPath (intervalCount ranking before chain) h p path ∧
      members = assemble ranking before chain h path ∧ ∀ j ≤ c, chain j ∈ members := by
  obtain ⟨⟨height, cuts⟩, scan, he⟩ := Option.map_eq_some_iff.1 returned
  obtain ⟨rfl, rest⟩ := Prod.mk.inj he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  obtain ⟨hr, hn, accepted⟩ := scanHeights_sound scan
  exact ⟨hr, hn, accepted, rfl,
    fun _ hj => assemble_contains_chain (before := before) distinct ranked trans chainOrder hn accepted hj⟩

end FixedFamily
end D5.S3.Combinatorics.Graph.Comparability

namespace D5.S3.Combinatorics.Graph.Comparability.Fast

open D5.S3.Combinatorics.Graph.Comparability.ForwardWindows

private def lowerTest (μ : Nat → Nat → Nat) (h i j : Nat) : Bool :=
  decide ((i + 1) / 2 ≤ j / 2 ∧ h ≤ μ (i / 2) ((j + 1) / 2))

private def upperTest (μ : Nat → Nat → Nat) (h i j : Nat) : Bool :=
  decide ((i + 1) / 2 ≤ j / 2 ∧ h < μ ((i + 1) / 2) (j / 2))

private theorem lowerTest_hit {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x y : Cut c) :
    lowerTest μ h x.val y.val = true ↔ lower μ h x ≤ y.val := by
  unfold lower
  exact (firstTrue_spec
    (lowerHit_upward counts h x) y.isLt).symm

private theorem upperTest_hit {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x y : Cut c) :
    upperTest μ h x.val y.val = true ↔ upperExclusive μ h x ≤ y.val := by
  unfold upperExclusive
  exact (firstTrue_spec
    (upperFailure_upward counts h x) y.isLt).symm

structure Windows where
  lowerScan : Scan
  upperScan : Scan

/-- A pair of reserved endpoint arrays with exclusive upper bounds. -/
def windows (c : Nat) (μ : Nat → Nat → Nat) (h : Nat) : Windows :=
  let m := 2 * c + 1
  ⟨scan (lowerTest μ h) m m, scan (upperTest μ h) m m⟩

def Windows.contains (w : Windows) (x y : Nat) : Prop :=
  ∃ lo hi, w.lowerScan.ends[x]? = some lo ∧ w.upperScan.ends[x]? = some hi ∧
    lo ≤ y ∧ y < hi

private theorem scan_cuts {c : Nat} {test : Nat → Nat → Bool} {bound : Cut c → Nat}
    (bounded : ∀ x, bound x ≤ 2 * c + 1)
    (monotone : ∀ x y, x.val ≤ y.val → bound x ≤ bound y)
    (hit : ∀ x y : Cut c, test x.val y.val = true ↔ bound x ≤ y.val) :
    let m := 2 * c + 1
    let result := scan test m m
    result.ends.size = m ∧ (∀ x : Cut c, result.ends[x.val]? = some (bound x)) ∧
      result.pointer ≤ m ∧ result.calls = m + result.pointer := by
  let boundary (i : Nat) := if hi : i < 2 * c + 1 then bound ⟨i, hi⟩ else 2 * c + 1
  refine scan_exact (boundary := boundary) ?_ ?_ ?_ |>.imp_right ?_
  · intro i hi
    simpa [boundary, hi] using bounded ⟨i, hi⟩
  · intro i hi
    have hj : i < 2 * c + 1 := by omega
    simpa [boundary, hi, hj] using monotone ⟨i, hj⟩ ⟨i + 1, hi⟩ (by simp)
  · intro i hi j hj
    simpa [boundary, hi] using hit ⟨i, hi⟩ ⟨j, hj⟩
  · rintro ⟨vals, bound, calls⟩
    exact ⟨fun x => by simpa [boundary, x.isLt] using vals x.val x.isLt, bound, calls⟩

/-- Both scans return the original endpoints and count at most four cut-array
    lengths of seek calls in total. Each output array has one word per cut. -/
theorem windows_exact {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) :
    let m := 2 * c + 1
    let w := windows c μ h
    w.lowerScan.ends.size = m ∧ w.upperScan.ends.size = m ∧
    (∀ x : Cut c, w.lowerScan.ends[x.val]? = some (lower μ h x) ∧
      w.upperScan.ends[x.val]? = some (upperExclusive μ h x)) ∧
    w.lowerScan.calls = m + w.lowerScan.pointer ∧
    w.upperScan.calls = m + w.upperScan.pointer ∧
    w.lowerScan.calls + w.upperScan.calls ≤ 4 * m := by
  obtain ⟨lsize, lvals, lbound, lcalls⟩ := scan_cuts
    (fun x => (endpoint_bounds μ h x).1)
    (fun _ _ hxy => (endpoints_monotone counts h hxy).1)
    (lowerTest_hit counts h)
  obtain ⟨usize, uvals, ubound, ucalls⟩ := scan_cuts
    (fun x => (endpoint_bounds μ h x).2)
    (fun _ _ hxy => (endpoints_monotone counts h hxy).2)
    (upperTest_hit counts h)
  dsimp [windows]
  exact ⟨lsize, usize, fun x => ⟨lvals x, uvals x⟩, lcalls, ucalls, by omega⟩

theorem contains_iff_transition {c : Nat} {μ : Nat → Nat → Nat}
    (counts : IntervalCounts c μ) (h : Nat) (x y : Cut c) :
    (windows c μ h).contains x.val y.val ↔ Transition μ h x y := by
  obtain ⟨l, u⟩ := (windows_exact counts h).2.2.1 x
  rw [transition_iff_bounds counts h x y]
  simp [Windows.contains, l, u]

/-- A supplied table of exact interval counts, indexed by chain indices. -/
abbrev CountTable (c : Nat) := Vector (Vector Nat (c + 1)) (c + 1)

def CountTable.lookup {c : Nat} (table : CountTable c) (i j : Nat) : Nat :=
  if hi : i < c + 1 then
    if hj : j < c + 1 then table[i][j] else 0
  else 0

theorem CountTable.lookup_eq {c : Nat} (table : CountTable c)
    {μ : Nat → Nat → Nat}
    (represents : ∀ i j, ∀ (hi : i < c + 1) (hj : j < c + 1),
      table[i][j] = μ i j) {i j : Nat} (hi : i ≤ c) (hj : j ≤ c) :
    table.lookup i j = μ i j := by
  have hi' : i < c + 1 := by omega
  have hj' : j < c + 1 := by omega
  simpa [CountTable.lookup, hi', hj'] using represents i j hi' hj'

theorem CountTable.lookup_counts {c : Nat} (table : CountTable c)
    {μ : Nat → Nat → Nat}
    (represents : ∀ i j, ∀ (hi : i < c + 1) (hj : j < c + 1),
      table[i][j] = μ i j) (counts : IntervalCounts c μ) :
    IntervalCounts c table.lookup := by
  intro a b d e hab hbd hde he
  rw [table.lookup_eq represents (by omega : b ≤ c) (by omega : d ≤ c),
    table.lookup_eq represents (by omega : a ≤ c) he]
  exact counts hab hbd hde he

theorem CountTable.transition_iff {c : Nat} {μ : Nat → Nat → Nat}
    (table : CountTable c)
    (represents : ∀ i j, ∀ (hi : i < c + 1) (hj : j < c + 1),
      table[i][j] = μ i j) (h : Nat) (x y : Cut c) :
    Transition table.lookup h x y ↔ Transition μ h x y := by
  have hx := x.bounds
  have hy := y.bounds
  unfold Transition
  rw [table.lookup_eq represents hx.2.2 (by omega : y.lo ≤ c),
    table.lookup_eq represents (by omega : x.lo ≤ c) hy.2.2]

end D5.S3.Combinatorics.Graph.Comparability.Fast
