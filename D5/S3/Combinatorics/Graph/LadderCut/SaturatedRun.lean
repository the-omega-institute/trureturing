/- GID: D5/S3/Combinatorics/Graph/LadderCut/SaturatedRun
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/SaturatedRun
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Saturated run splits have a uniform finite extension cutoff for each marker. -/

import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Image
import Lean.Elab.Tactic.Omega

/-! For each marker, a saturated interior run gives finitely many normalized
children over all extension lengths, with a uniform cutoff for all markers.
Unrestricted marker choices can give infinitely many children. With natural numbers
as symbols and markers, constant cap one, empty contexts, offset zero, and
terminal zero, extension zero gives the distinct children `[n, 0]` for markers `n`.
The terminal column is passed separately throughout. The portable branch has two
marker choices and uses the anchor selected by its original offset.
See <https://github.com/the-omega-institute/trureturing/issues/43678#issuecomment-7659361182>.
-/

set_option autoImplicit false

namespace BipartiteLadder.SaturatedRun

/-- The clipped opposite side of a run of length `cap + extra`. -/
def opposite (cap offset extra : Nat) : Nat :=
  min (cap + extra - 1 - offset) cap

theorem opposite_range (cap offset : Nat) (h : offset < cap) :
    Set.range (opposite cap offset) = {n | cap - 1 - offset ≤ n ∧ n ≤ cap} := by
  ext n
  constructor
  · rintro ⟨extra, rfl⟩
    simp only [Set.mem_ofPred_eq, opposite]
    omega
  · intro hn
    change cap - 1 - offset ≤ n ∧ n ≤ cap at hn
    refine ⟨n - (cap - 1 - offset), ?_⟩
    unfold opposite
    omega

private theorem opposite_truncate (cap offset extra : Nat) (h : offset < cap) :
    opposite cap offset extra = opposite cap offset (min extra (offset + 1)) := by
  unfold opposite
  omega

abbrev Run (α : Type*) := α × Nat

variable {α : Type*} [DecidableEq α]

/-- Insert a chunk ahead of the chunks already processed, coalescing equal symbols. -/
private def prependRun (length : α → Nat → Nat) (symbol : α) (n : Nat)
    (tail : List (Run α)) : List (Run α) :=
  if n = 0 then tail
  else
    match tail with
    | [] => [(symbol, length symbol n)]
    | (next, m) :: rest =>
      if symbol = next then (symbol, length symbol (n + m)) :: rest
      else (symbol, length symbol n) :: tail

private def uncapped (chunks : List (Run α)) : List (Run α) :=
  chunks.foldr (fun (s, n) tail => prependRun (fun _ k => k) s n tail) []

/-- Normalize a list of chunks by deleting zero lengths, merging, and capping. -/
def normalize (cap : α → Nat) (chunks : List (Run α)) : List (Run α) :=
  chunks.foldr (fun (s, n) tail => prependRun (fun s k => min k (cap s)) s n tail) []

def clip (cap : α → Nat) (chunks : List (Run α)) : List (Run α) :=
  chunks.map fun (s, n) => (s, min n (cap s))

def expand (chunks : List (Run α)) : List α :=
  chunks.flatMap fun (s, n) => List.replicate n s

private theorem min_add_min_right (cap n m : Nat) :
    min (n + min m cap) cap = min (n + m) cap := by omega

private theorem min_add_min_left (cap n m : Nat) :
    min (min n cap + m) cap = min (n + m) cap := by omega

private theorem clip_prependRun (cap : α → Nat) (s : α) (n : Nat)
    (tail : List (Run α)) :
    clip cap (prependRun (fun _ k => k) s n tail) =
      prependRun (fun s k => min k (cap s)) s n (clip cap tail) := by
  by_cases hn : n = 0
  · simp [prependRun, hn]
  · cases tail with
    | nil => simp [prependRun, hn, clip]
    | cons head rest =>
      rcases head with ⟨t, m⟩
      by_cases hst : s = t
      · subst t
        simp [prependRun, hn, clip, min_add_min_right]
      · simp [prependRun, hn, clip, hst]

/-- Capped addition in the fold agrees with clipping after all actual merges. -/
private theorem normalize_eq_clip_uncapped (cap : α → Nat) (chunks : List (Run α)) :
    normalize cap chunks = clip cap (uncapped chunks) := by
  induction chunks with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨s, n⟩
    change prependRun (fun s k => min k (cap s)) s n (normalize cap rest) =
      clip cap (prependRun (fun _ k => k) s n (uncapped rest))
    rw [ih, clip_prependRun]

private theorem prependRun_clip_length (cap : α → Nat) (s : α)
    (hcap : 0 < cap s) (n : Nat) (tail : List (Run α)) :
    prependRun (fun s k => min k (cap s)) s (min n (cap s)) tail =
      prependRun (fun s k => min k (cap s)) s n tail := by
  by_cases hn : n = 0
  · simp [prependRun, hn]
  · have hc : min n (cap s) ≠ 0 := by omega
    cases tail with
    | nil => simp [prependRun, hn, hc]
    | cons head rest =>
      rcases head with ⟨t, m⟩
      by_cases hst : s = t
      · subst t
        simp [prependRun, hn, hc, min_add_min_left]
      · simp [prependRun, hn, hc, hst]

/-- Replacing one chunk's length by another with the same clipped value preserves
normalization when that symbol's cap is positive. -/
private theorem normalize_eq_of_min_eq (cap : α → Nat) (before after : List (Run α))
    (s : α) (hcap : 0 < cap s) {n m : Nat} (h : min n (cap s) = min m (cap s)) :
    normalize cap (before ++ (s, n) :: after) =
      normalize cap (before ++ (s, m) :: after) := by
  simp only [normalize, List.foldr_append, List.foldr_cons]
  rw [← prependRun_clip_length cap s hcap n, ← prependRun_clip_length cap s hcap m, h]

private theorem prependRun_add (s : α) (n m : Nat) (tail : List (Run α)) :
    prependRun (fun _ k => k) s n (prependRun (fun _ k => k) s m tail) =
      prependRun (fun _ k => k) s (n + m) tail := by
  by_cases hn : n = 0
  · simp [prependRun, hn]
  by_cases hm : m = 0
  · simp [prependRun, hm]
  cases tail with
  | nil => simp [prependRun, hn, hm]
  | cons head rest =>
    rcases head with ⟨t, k⟩
    by_cases hst : s = t
    · subst t
      simp [prependRun, hn, hm, Nat.add_assoc]
    · simp [prependRun, hn, hm, hst]

private def maximalRuns (word : List α) : List (Run α) :=
  uncapped (word.map fun s => (s, 1))

private theorem maximalRuns_replicate_append (s : α) (n : Nat) (word : List α) :
    maximalRuns (List.replicate n s ++ word) =
      prependRun (fun _ k => k) s n (maximalRuns word) := by
  induction n with
  | zero => simp [prependRun]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change prependRun (fun _ k => k) s 1 (maximalRuns (List.replicate n s ++ word)) = _
    rw [ih, prependRun_add, Nat.add_comm 1 n]

private theorem maximalRuns_expand (chunks : List (Run α)) :
    maximalRuns (expand chunks) = uncapped chunks := by
  induction chunks with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨s, n⟩
    change maximalRuns (List.replicate n s ++ expand rest) =
      prependRun (fun _ k => k) s n (uncapped rest)
    rw [maximalRuns_replicate_append, ih]

/-- `terminal` is the untouched last column, outside the interior run scan. -/
def canonical (cap : α → Nat) (interior : List α) (terminal : α) : List α :=
  expand (clip cap (maximalRuns interior)) ++ [terminal]

private theorem canonical_expand (cap : α → Nat) (chunks : List (Run α)) (terminal : α) :
    canonical cap (expand chunks) terminal = expand (normalize cap chunks) ++ [terminal] := by
  rw [canonical, maximalRuns_expand, normalize_eq_clip_uncapped]

/-- Any positive, alternating decomposition gives the same run scan. -/
private theorem maximalRuns_of_decomposition (chunks : List (Run α))
    (positive : ∀ run ∈ chunks, 0 < run.2)
    (alternating : chunks.IsChain fun a b => a.1 ≠ b.1) :
    maximalRuns (expand chunks) = chunks := by
  rw [maximalRuns_expand]
  induction chunks with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨s, n⟩
    have hn : n ≠ 0 := Nat.ne_of_gt (positive (s, n) (by simp))
    have hrest := ih (fun run hm => positive run (List.mem_cons_of_mem _ hm)) alternating.tail
    change prependRun (fun _ k => k) s n (uncapped rest) = (s, n) :: rest
    rw [hrest]
    rcases rest with _ | ⟨⟨t, m⟩, rest⟩
    · simp [prependRun, hn]
    · have hst : s ≠ t := (List.isChain_cons_cons.mp alternating).1
      simp [prependRun, hn, hst]

/-- Clipping any maximal interior decomposition reproduces the canonical word. -/
theorem canonical_of_decomposition (cap : α → Nat) (chunks : List (Run α)) (terminal : α)
    (positive : ∀ run ∈ chunks, 0 < run.2)
    (alternating : chunks.IsChain fun a b => a.1 ≠ b.1) :
    canonical cap (expand chunks) terminal = expand (clip cap chunks) ++ [terminal] := by
  rw [canonical, maximalRuns_of_decomposition chunks positive alternating]

/-- Chunks describing the same interior word normalize identically. -/
private theorem normalize_eq_of_expand_eq (cap : α → Nat) {xs ys : List (Run α)}
    (h : expand xs = expand ys) : normalize cap xs = normalize cap ys := by
  simp only [normalize_eq_clip_uncapped, ← maximalRuns_expand, h]

/-- When a split leaves a zero-length side, equal chunks on either side of it
merge in the full context. Their joined run is then capped. -/
theorem normalize_merge_across_zero (cap : α → Nat) (before after : List (Run α))
    (s gap : α) (n m : Nat) :
    normalize cap (before ++ [(s, n), (gap, 0), (s, m)] ++ after) =
      normalize cap (before ++ [(s, n + m)] ++ after) := by
  apply normalize_eq_of_expand_eq
  calc
    _ = expand before ++ (List.replicate n s ++ List.replicate m s) ++ expand after := by
      simp [expand, List.append_assoc]
      rw [← List.append_assoc, List.replicate_append_replicate]
    _ = _ := by simp [expand]

inductive Anchor
  | left
  | right

def leftLength (anchor : Anchor) (cap offset extra : Nat) : Nat :=
  match anchor with
  | .left => offset
  | .right => cap + extra - 1 - offset

def rightLength (anchor : Anchor) (cap offset extra : Nat) : Nat :=
  match anchor with
  | .left => cap + extra - 1 - offset
  | .right => offset

private theorem split_lengths (anchor : Anchor) (cap offset extra : Nat) (h : offset < cap) :
    leftLength anchor cap offset extra + 1 + rightLength anchor cap offset extra =
      cap + extra := by
  cases anchor <;> simp only [leftLength, rightLength] <;> omega

/-- Insert `extra` copies of `symbol` at the start of the run and overwrite the
anchored interior column. The final column stays outside the run scan. -/
def child (cap : α → Nat) (before after : List α) (terminal symbol marked : α)
    (anchor : Anchor) (offset extra : Nat) : List α :=
  canonical cap
    ((before ++ List.replicate extra symbol ++ List.replicate (cap symbol) symbol ++ after).set
      (before.length + leftLength anchor (cap symbol) offset extra) marked)
    terminal

def childChunks (cap : α → Nat) (before after : List (Run α)) (symbol marked : α)
    (anchor : Anchor) (offset extra : Nat) : List (Run α) :=
  before ++ [(symbol, leftLength anchor (cap symbol) offset extra), (marked, 1),
    (symbol, rightLength anchor (cap symbol) offset extra)] ++ after

omit [DecidableEq α] in
private theorem set_replicate_between (before after : List α) (symbol marked : α)
    (l r : Nat) :
    (before ++ (List.replicate (l + 1 + r) symbol ++ after)).set (before.length + l) marked =
      before ++ List.replicate l symbol ++ (marked :: List.replicate r symbol) ++ after := by
  rw [List.set_append_right _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hrep : List.replicate (l + 1 + r) symbol =
      List.replicate l symbol ++ (symbol :: List.replicate r symbol) := by
    rw [← List.replicate_succ, List.replicate_append_replicate]
    congr 1
    omega
  rw [hrep]
  simp only [List.append_assoc]
  rw [List.set_append_right (s := List.replicate l symbol) _ _ (by simp)]
  simp

/-- The literal anchored overwrite equals normalizing its three chunks together
with both surrounding contexts. -/
theorem child_eq_normalize (cap : α → Nat) (before after : List (Run α))
    (terminal symbol marked : α) (anchor : Anchor) (offset extra : Nat)
    (h : offset < cap symbol) :
    child cap (expand before) (expand after) terminal symbol marked anchor offset extra =
      expand (normalize cap (childChunks cap before after symbol marked anchor offset extra)) ++
        [terminal] := by
  unfold child
  simp only [List.append_assoc]
  have inserted :
      List.replicate extra symbol ++ (List.replicate (cap symbol) symbol ++ expand after) =
        List.replicate (cap symbol + extra) symbol ++ expand after := by
    rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm extra]
  rw [inserted, ← split_lengths anchor (cap symbol) offset extra h, set_replicate_between]
  rw [← canonical_expand]
  congr 1
  simp [childChunks, expand, List.append_assoc]

private theorem normalize_childChunks_truncate (cap : α → Nat)
    (before after : List (Run α)) (symbol marked : α) (anchor : Anchor) (offset extra : Nat)
    (h : offset < cap symbol) :
    normalize cap (childChunks cap before after symbol marked anchor offset extra) =
      normalize cap (childChunks cap before after symbol marked anchor offset
        (min extra (offset + 1))) := by
  have hcap : 0 < cap symbol := Nat.zero_lt_of_lt h
  have hop := opposite_truncate (cap symbol) offset extra h
  unfold opposite at hop
  cases anchor with
  | left =>
    simpa only [childChunks, leftLength, rightLength, List.append_assoc, List.cons_append,
      List.nil_append] using
      normalize_eq_of_min_eq cap (before ++ [(symbol, offset), (marked, 1)]) after
        symbol hcap hop
  | right =>
    simpa only [childChunks, leftLength, rightLength, List.append_assoc, List.cons_append,
      List.nil_append] using
      normalize_eq_of_min_eq cap before ((marked, 1) :: (symbol, offset) :: after) symbol hcap hop

omit [DecidableEq α] in
private theorem expand_singletons (word : List α) :
    expand (word.map fun s => (s, 1)) = word := by
  induction word with
  | nil => rfl
  | cons s rest ih => simp [expand] at ih ⊢; exact ih

private theorem child_truncate (cap : α → Nat)
    (before after : List α) (terminal symbol marked : α) (anchor : Anchor) (offset extra : Nat)
    (h : offset < cap symbol) :
    child cap before after terminal symbol marked anchor offset extra =
      child cap before after terminal symbol marked anchor offset (min extra (offset + 1)) := by
  let beforeChunks := before.map fun s => (s, 1)
  let afterChunks := after.map fun s => (s, 1)
  have hb : expand beforeChunks = before := expand_singletons before
  have ha : expand afterChunks = after := expand_singletons after
  rw [← hb, ← ha, child_eq_normalize _ _ _ _ _ _ _ _ _ h,
    child_eq_normalize _ _ _ _ _ _ _ _ _ h, normalize_childChunks_truncate cap _ _ _ _ _ _ _ h]

section
variable {β γ : Type*}

/-- The marker choice is part of the same witness on both sides of the range equality. -/
private theorem range_fin_of_truncate (childAt : Nat → β → γ) (cutoff bound : Nat)
    (hbound : cutoff ≤ bound)
    (truncate : ∀ extra mark, childAt extra mark = childAt (min extra cutoff) mark) :
    Set.range (fun p : Nat × β => childAt p.1 p.2) =
      Set.range (fun p : Fin (bound + 1) × β => childAt p.1.val p.2) := by
  ext output
  constructor
  · rintro ⟨⟨extra, mark⟩, rfl⟩
    exact ⟨(⟨min extra cutoff, by omega⟩, mark), (truncate extra mark).symm⟩
  · rintro ⟨⟨extra, mark⟩, rfl⟩
    exact ⟨(extra.val, mark), rfl⟩

/-- For either anchor and each marker, extensions from zero through `offset + 1`
give the same children as all extensions. Any larger inclusive extension bound
gives the same range over an arbitrary marker type. Caps may be zero for symbols
other than the split run's symbol. -/
theorem anchored_child_range (cap : α → Nat)
    (before after : List α) (terminal symbol : α) (mark : β → α)
    (anchor : Anchor) (offset bound : Nat) (h : offset < cap symbol)
    (hbound : offset + 1 ≤ bound) :
    Set.range (fun p : Nat × β => child cap before after terminal symbol (mark p.2)
      anchor offset p.1) =
    Set.range (fun p : Fin (bound + 1) × β => child cap before after terminal symbol (mark p.2)
      anchor offset p.1.val) :=
  range_fin_of_truncate _ (offset + 1) bound hbound fun extra marker =>
    child_truncate cap before after terminal symbol (mark marker) anchor offset extra h

end

namespace Portable

inductive Status
  | free
  | require
  | forbid
  deriving DecidableEq

abbrev Column := Status × Status

def side : Nat := 15
def limit : Nat := 2 * side + 1
def excluded : Column := (.forbid, .forbid)
def cap (column : Column) : Nat := if column = excluded then 1 else limit

/-- The two iterations in `branches` assign forbid and require respectively. -/
def mark (column : Column) (row : Fin 2) (require : Bool) : Column :=
  let status := if require then Status.require else Status.forbid
  if row.val = 0 then (status, column.2) else (column.1, status)

def anchor (offset : Nat) : Anchor :=
  if side < offset then .right else .left

def endOffset (offset : Nat) : Nat :=
  if side < offset then limit - 1 - offset else offset

/-- The saturated interior case in `successors`, at a selected run starting
at `before.length`. The original vertex is `2 * (before.length + offset) + row`. -/
def saturatedSuccessor (before after : List Column) (terminal symbol : Column) (row : Fin 2)
    (offset extra : Nat) (require : Bool) : List Column :=
  let vertex := 2 * (before.length + offset) + row.val
  let j := vertex / 2
  let runOffset := j - before.length
  let extended := before ++ List.replicate extra symbol ++ List.replicate limit symbol ++ after
  canonical cap (extended.set (j + (if side < runOffset then extra else 0))
    (mark symbol ⟨vertex % 2, Nat.mod_lt _ (by decide)⟩ require)) terminal

private theorem endOffset_lt (offset : Nat) (h : offset < limit) : endOffset offset < limit := by
  unfold endOffset
  split <;> omega

theorem saturatedSuccessor_eq_child (before after : List Column) (terminal symbol : Column)
    (row : Fin 2) (offset extra : Nat) (require : Bool)
    (h : offset < limit) (hsymbol : symbol ≠ excluded) :
    saturatedSuccessor before after terminal symbol row offset extra require =
      child cap before after terminal symbol (mark symbol row require)
        (anchor offset) (endOffset offset) extra := by
  have hcap : cap symbol = limit := ite_eq_right hsymbol
  have hleft :
      leftLength (anchor offset) limit (endOffset offset) extra =
        offset + (if side < offset then extra else 0) := by
    by_cases hright : side < offset
    · simp only [anchor, endOffset, ite_eq_left hright, leftLength]
      omega
    · simp [anchor, endOffset, hright, leftLength]
  have hrow := row.isLt
  have hj : (2 * (before.length + offset) + row.val) / 2 = before.length + offset := by
    omega
  have hp : (2 * (before.length + offset) + row.val) % 2 = row.val := by
    omega
  simp only [saturatedSuccessor, hj, hp, Nat.add_sub_cancel_left, mark, child, hcap, hleft,
    Nat.add_assoc]

/-- Exact finite range for the two branches in the saturated interior case.
Taking `bound = endOffset offset + 1` gives the offset-dependent cutoff. -/
theorem saturated_successor_range (before after : List Column) (terminal symbol : Column)
    (row : Fin 2) (offset bound : Nat) (h : offset < limit) (hsymbol : symbol ≠ excluded)
    (hbound : endOffset offset + 1 ≤ bound) :
    Set.range (fun p : Nat × Bool =>
      saturatedSuccessor before after terminal symbol row offset p.1 p.2) =
    Set.range (fun p : Fin (bound + 1) × Bool =>
      saturatedSuccessor before after terminal symbol row offset p.1.val p.2) := by
  have hcap : cap symbol = limit := ite_eq_right hsymbol
  simp only [saturatedSuccessor_eq_child _ _ _ _ _ _ _ _ h hsymbol]
  apply anchored_child_range cap
  · rw [hcap]
    exact endOffset_lt offset h
  · exact hbound

end Portable
end BipartiteLadder.SaturatedRun
