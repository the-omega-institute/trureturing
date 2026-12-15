/- GID: D5/S3/Combinatorics/VincularStack/AdjacentPeakMachine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/AdjacentPeakMachine
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.List.TakeWhile]
   utility: none
   digest: The adjacent peak stack sorts exactly the permutations avoiding 1324 and 2314. -/

import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.ByContra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine



/-- Test whether pushing `next` creates 1-32 or 2-31 with the adjacent
    entries `first` and its successor below it. -/
def zhaoTableFourBlocked (next first : Nat) : List Nat → Bool
  | [] => false
  | second :: rest =>
      decide ((next < second ∧ second < first) ∨
        (second < next ∧ next < first)) ||
      zhaoTableFourBlocked next second rest

/-- Return the stack after consuming one input entry and the entries popped
    before that push, in output order. The stack is listed from top to bottom. -/
def zhaoTableFourPush (next : Nat) : List Nat → List Nat × List Nat
  | [] => ([next], [])
  | top :: rest =>
      if zhaoTableFourBlocked next top rest then
        let (stack, popped) := zhaoTableFourPush next rest
        (stack, top :: popped)
      else
        (next :: top :: rest, [])

/-- Process the remaining input and drain the stack when it is exhausted. -/
def zhaoTableFourSort : List Nat → List Nat → List Nat
  | [], stack => stack
  | next :: input, stack =>
      let (newStack, popped) := zhaoTableFourPush next stack
      popped ++ zhaoTableFourSort input newStack

def zhaoTableFourAvoidsClassical231 (word : List Nat) : Bool :=
  let indices := List.range word.length
  !(indices.any fun i => indices.any fun j => indices.any fun k =>
    decide (i < j ∧ j < k ∧ word[k]! < word[i]! ∧ word[i]! < word[j]!))

def zhaoTableFourSortingCount (n : Nat) : Nat :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    zhaoTableFourAvoidsClassical231 (zhaoTableFourSort (List.ofFn fun i => (p i).val) []) =
      true)).card



def below (x y : ℕ) (tail : List ℕ) : Bool :=
  tail.any fun z => decide (x < y ∧ z < y ∧ z ≠ x)

def classicalBlocked (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: tail => below x y tail || classicalBlocked x tail

private theorem adjacent_step (x y z : ℕ) (tail : List ℕ) :
    zhaoTableFourBlocked x y (z :: tail) =
      (decide (x < y ∧ z < y ∧ z ≠ x) || zhaoTableFourBlocked x z tail) := by
  have h : ((x < z ∧ z < y) ∨ (z < x ∧ x < y)) ↔ x < y ∧ z < y ∧ z ≠ x := by
    omega
  simp only [zhaoTableFourBlocked, h]

private theorem descend (x y : ℕ) (tail : List ℕ)
    (hx : x < y) (hmem : x ∉ tail)
    (h : ∃ z ∈ tail, z < y) :
    zhaoTableFourBlocked x y tail = true := by
  induction tail generalizing y with
  | nil => simp at h
  | cons z tail ih =>
    rw [adjacent_step]
    by_cases hzy : z < y
    · have hne : z ≠ x := by
        intro he
        subst z
        exact hmem List.mem_cons_self
      simp [hx, hzy, hne]
    · have hle : y ≤ z := by omega
      obtain ⟨u, hu, huy⟩ := h
      have hut : u ∈ tail := by
        rcases List.mem_cons.mp hu with he | hu
        · subst u
          omega
        · exact hu
      have hz := ih z (hx.trans_le hle)
        (fun a => hmem (List.mem_cons_of_mem _ a)) ⟨u, hut, huy.trans_le hle⟩
      simp [hz]

private theorem adjacent_eq_classical (x y : ℕ) (tail : List ℕ) (hmem : x ∉ tail) :
    zhaoTableFourBlocked x y tail = classicalBlocked x (y :: tail) := by
  induction tail generalizing y with
  | nil => rfl
  | cons z tail ih =>
    have htail : x ∉ tail := fun h => hmem (List.mem_cons_of_mem _ h)
    apply Bool.eq_iff_iff.mpr
    rw [adjacent_step, classicalBlocked, Bool.or_eq_true, Bool.or_eq_true, ih z htail]
    constructor
    · rintro (h | h)
      · exact Or.inl (List.any_eq_true.mpr ⟨z, List.mem_cons_self, h⟩)
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨u, hu, hbelow⟩ := List.any_eq_true.mp h
        obtain ⟨hxy, huy, _⟩ := of_decide_eq_true hbelow
        have ha := descend x y (z :: tail) hxy hmem ⟨u, hu, huy⟩
        rw [adjacent_step, Bool.or_eq_true, ih z htail] at ha
        exact ha
      · exact Or.inr h

def classicalPush (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: tail =>
    if classicalBlocked x (y :: tail) then
      let (newStack, popped) := classicalPush x tail
      (newStack, y :: popped)
    else
      (x :: y :: tail, [])

def classicalSort : List ℕ → List ℕ → List ℕ
  | [], s => s
  | x :: input, s =>
    let (newStack, popped) := classicalPush x s
    popped ++ classicalSort input newStack

private theorem peak_push_perm (x : ℕ) (s : List ℕ) :
    ((zhaoTableFourPush x s).2 ++ (zhaoTableFourPush x s).1).Perm (x :: s) := by
  induction s with
  | nil => rfl
  | cons y tail ih =>
    by_cases h : zhaoTableFourBlocked x y tail = true
    · simpa [zhaoTableFourPush, h] using (ih.cons y).trans (List.Perm.swap x y tail)
    · simp [zhaoTableFourPush, h]

private theorem peak_push_eq (x : ℕ) (s : List ℕ) (hx : x ∉ s) :
    zhaoTableFourPush x s = classicalPush x s := by
  induction s with
  | nil => rfl
  | cons y tail ih =>
    have htail : x ∉ tail := fun hm => hx (List.mem_cons_of_mem _ hm)
    simp [zhaoTableFourPush, classicalPush, adjacent_eq_classical x y tail htail, ih htail]

private theorem peak_sort_eq (w s : List ℕ) (hnd : (s ++ w).Nodup) :
    zhaoTableFourSort w s = classicalSort w s := by
  induction w generalizing s with
  | nil => rfl
  | cons x tail ih =>
    have hmove : (x :: (s ++ tail)).Perm (s ++ x :: tail) := List.perm_middle.symm
    have hx : (x :: s).Nodup :=
      (hmove.nodup_iff.mpr hnd).sublist (by
        simpa only [List.cons_append] using List.sublist_append_left (x :: s) tail)
    have hnext : ((zhaoTableFourPush x s).1 ++ tail).Nodup := by
      have hp := ((peak_push_perm x s).append_right tail).trans
        (by simpa only [List.cons_append] using hmove)
      have hnp := hp.nodup_iff.mpr hnd
      rw [List.append_assoc] at hnp
      exact hnp.sublist (List.sublist_append_right _ _)
    simp only [zhaoTableFourSort, classicalSort,
      ← peak_push_eq x s (List.nodup_cons.mp hx).1, ih _ hnext]

def decreasingPush (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([x], [])
  | y :: tail =>
    if x < y then
      let (newStack, popped) := decreasingPush x tail
      (newStack, y :: popped)
    else
      (x :: y :: tail, [])

def decreasingSort : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
    let (newStack, popped) := decreasingPush x stack
    popped ++ decreasingSort input newStack

private theorem below_false (x y : ℕ) (tail : List ℕ) (h : y ≤ x) :
    below x y tail = false := by
  simp [below, Nat.not_lt_of_ge h]

private theorem classicalBlocked_sorted (x : ℕ) {s : List ℕ}
    (hs : s.Pairwise (· ≤ ·)) : classicalBlocked x s = false := by
  induction s with
  | nil => rfl
  | cons y tail ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hs
    have hb : below x y tail = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨z, hz, hp⟩ := List.any_eq_true.mp h
      exact (of_decide_eq_true hp).2.1.not_ge (hy z hz)
    simp [classicalBlocked, hb, ih ht]

private theorem classicalBlocked_prefix_le (x : ℕ) (s bottom : List ℕ)
    (hs : ∀ y ∈ s, y ≤ x) (hb : bottom.Pairwise (· ≤ ·)) :
    classicalBlocked x (s ++ bottom) = false := by
  induction s with
  | nil => exact classicalBlocked_sorted x hb
  | cons y tail ih =>
    have hy : y ≤ x := hs y List.mem_cons_self
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    simp [classicalBlocked, below_false, hy, ht]

private theorem classicalBlocked_peak (x y m : ℕ) (tail bottom : List ℕ)
    (hxy : x < y) (hmy : m < y) (hmx : m ≠ x) :
    classicalBlocked x (y :: tail ++ m :: bottom) = true := by
  have hb : below x y (tail ++ m :: bottom) = true :=
    List.any_eq_true.mpr ⟨m, List.mem_append_right _ List.mem_cons_self,
      decide_eq_true ⟨hxy, hmy, hmx⟩⟩
  simp [classicalBlocked, hb]

private theorem push_over_minima (x m : ℕ) (s bottom : List ℕ)
    (hmx : m < x) (hs : ∀ y ∈ s, m < y)
    (hdec : s.Pairwise (· ≥ ·)) (hminima : (m :: bottom).Pairwise (· ≤ ·)) :
    classicalPush x (s ++ m :: bottom) =
      ((decreasingPush x s).1 ++ m :: bottom, (decreasingPush x s).2) := by
  induction s with
  | nil =>
    simpa [classicalPush, decreasingPush] using classicalBlocked_sorted x hminima
  | cons y tail ih =>
    obtain ⟨hyt, hdt⟩ := List.pairwise_cons.mp hdec
    have hmy := hs y List.mem_cons_self
    by_cases hxy : x < y
    · have hblocked :=
        classicalBlocked_peak x y m tail bottom hxy hmy hmx.ne
      have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hdt
      rw [List.cons_append] at hblocked
      simp [classicalPush, decreasingPush, hxy, hblocked, ht]
    · have hle : ∀ z ∈ y :: tail, z ≤ x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Nat.le_of_not_lt hxy
        · exact (hyt z hz).trans (Nat.le_of_not_lt hxy)
      have hblocked := classicalBlocked_prefix_le x (y :: tail) (m :: bottom) hle hminima
      rw [List.cons_append] at hblocked
      simp [classicalPush, decreasingPush, hxy, hblocked]

private theorem push_new_minimum (x m : ℕ) (s bottom : List ℕ)
    (hxm : x < m) (hs : ∀ y ∈ s, m < y)
    (hminima : (m :: bottom).Pairwise (· ≤ ·)) :
    classicalPush x (s ++ m :: bottom) = (x :: m :: bottom, s) := by
  induction s with
  | nil =>
    have hblocked := classicalBlocked_sorted x hminima
    simp [classicalPush, hblocked]
  | cons y tail ih =>
    have hmy := hs y List.mem_cons_self
    have hblocked := classicalBlocked_peak x y m tail bottom (hxm.trans hmy) hmy hxm.ne'
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    rw [List.cons_append] at hblocked
    simp [classicalPush, hblocked, ht]

private theorem decreasingPush_state (x : ℕ) (s : List ℕ)
    (hdec : s.Pairwise (· ≥ ·)) (m : ℕ) (hmx : m < x)
    (hbound : ∀ y ∈ s, m < y) :
    (decreasingPush x s).1.Pairwise (· ≥ ·) ∧
      ∀ y ∈ (decreasingPush x s).1, m < y := by
  induction s with
  | nil => simp [decreasingPush, hmx]
  | cons y s ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdec
    by_cases hxy : x < y
    · simpa [decreasingPush, hxy] using ih htail
        (fun t ht => hbound t (List.mem_cons_of_mem _ ht))
    · have hle := Nat.le_of_not_lt hxy
      have hl : ∀ z ∈ y :: s, z ≤ x := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hle
        · exact (hhead z hz).trans hle
      simp only [decreasingPush, ite_eq_right hxy, List.pairwise_cons]
      refine ⟨⟨hl, hhead, htail⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hmx
      · exact hbound z hz

private theorem run_over_minima (m : ℕ) (block upper minima : List ℕ)
    (hblock : ∀ x ∈ block, m < x)
    (hupper : ∀ x ∈ upper, m < x)
    (hdec : upper.Pairwise (· ≥ ·))
    (hminima : (m :: minima).Pairwise (· ≤ ·)) :
    classicalSort block (upper ++ m :: minima) =
      decreasingSort block upper ++ m :: minima := by
  induction block generalizing upper with
  | nil => rfl
  | cons x tail ih =>
    have hx := hblock x List.mem_cons_self
    have ht : ∀ y ∈ tail, m < y := fun y hy => hblock y (List.mem_cons_of_mem _ hy)
    have state := decreasingPush_state x upper hdec m hx hupper
    simp only [classicalSort, push_over_minima x m upper minima hx hupper hdec hminima,
      ih _ ht state.2 state.1, decreasingSort, List.append_assoc]

private theorem flush_over_minima (m next : ℕ) (block rest upper minima : List ℕ)
    (hnext : next < m)
    (hblock : ∀ x ∈ block, m < x)
    (hupper : ∀ x ∈ upper, m < x)
    (hdec : upper.Pairwise (· ≥ ·))
    (hminima : (m :: minima).Pairwise (· ≤ ·)) :
    classicalSort (block ++ next :: rest) (upper ++ m :: minima) =
      decreasingSort block upper ++ classicalSort rest (next :: m :: minima) := by
  induction block generalizing upper with
  | nil => simp [classicalSort, push_new_minimum next m upper minima hnext hupper hminima,
      decreasingSort]
  | cons x block ih =>
    have hx := hblock x List.mem_cons_self
    have ht : ∀ y ∈ block, m < y := fun y hy => hblock y (List.mem_cons_of_mem _ hy)
    have state := decreasingPush_state x upper hdec m hx hupper
    simp only [List.cons_append, classicalSort,
      push_over_minima x m upper minima hx hupper hdec hminima,
      ih _ ht state.2 state.1, decreasingSort, List.append_assoc]

/-- The word after its first minimum, recorded as consecutive minima and their following blocks. -/
inductive MinimumBlocks : ℕ → List ℕ → List (ℕ × List ℕ) → Prop
  | last {m block} (above : ∀ x ∈ block, m < x) :
      MinimumBlocks m block [(m, block)]
  | next {m block next rest blocks} (above : ∀ x ∈ block, m < x)
      (lower : next < m) (later : MinimumBlocks next rest blocks) :
      MinimumBlocks m (block ++ next :: rest) ((m, block) :: blocks)

private theorem minimumBlocks_exists (m : ℕ) (w : List ℕ) (distinct : (m :: w).Nodup) :
    ∃ blocks, MinimumBlocks m w blocks := by
  let pred : ℕ → Bool := fun x => decide (m < x)
  let block := w.takeWhile pred
  let rem := w.dropWhile pred
  have split : block ++ rem = w := List.takeWhile_append_dropWhile (p := pred) (l := w)
  have above : ∀ x ∈ block, m < x :=
    fun x hx => of_decide_eq_true (List.mem_takeWhile_imp (p := pred) hx)
  cases hrem : rem with
  | nil =>
    rw [hrem, List.append_nil] at split
    exact ⟨[(m, block)], split ▸ MinimumBlocks.last above⟩
  | cons next rest =>
    have hdrop : w.dropWhile pred = next :: rest := hrem
    have hnot := List.dropWhile_get_zero_not pred w
      (by rw [hdrop]; simp)
    have hnle : next ≤ m := by simpa [hdrop, pred] using hnot
    rw [hrem] at split
    have hne : m ≠ next :=
      fun h => (List.nodup_cons.mp distinct).1
        (split ▸ List.mem_append_right block (h ▸ List.mem_cons_self))
    have lower : next < m := lt_of_le_of_ne hnle (Ne.symm hne)
    have hsub : (next :: rest).Nodup := by
      have htail := List.nodup_cons.mp distinct |>.2
      rw [← split] at htail
      exact htail.sublist (List.sublist_append_right _ _)
    obtain ⟨blocks, later⟩ := minimumBlocks_exists next rest hsub
    exact ⟨(m, block) :: blocks, split ▸ MinimumBlocks.next above lower later⟩
termination_by w.length
decreasing_by
  have hlen := List.length_dropWhile_le pred w
  rw [hdrop, List.length_cons] at hlen
  omega

private theorem MinimumBlocks.sort_eq {m w blocks} (h : MinimumBlocks m w blocks)
    (minima : List ℕ) (increasing : (m :: minima).Pairwise (· ≤ ·)) :
    classicalSort w (m :: minima) =
      blocks.flatMap (fun b => decreasingSort b.2 []) ++
        (blocks.map Prod.fst).reverse ++ minima := by
  induction h generalizing minima with
  | last above =>
    simpa using run_over_minima _ _ [] minima above (by simp) .nil increasing
  | next above lower later ih =>
    have hnext : (_ :: _ :: minima).Pairwise (· ≤ ·) :=
      List.pairwise_cons.mpr ⟨fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact lower.le
        · exact lower.le.trans ((List.pairwise_cons.mp increasing).1 _ hy), increasing⟩
    simpa only [List.nil_append, List.cons_append, List.flatMap_cons, List.map_cons,
      List.reverse_cons, List.append_assoc] using
      (flush_over_minima _ _ _ _ [] minima lower above (by simp) .nil increasing).trans
        (congrArg (_ ++ ·) (ih _ hnext))

private theorem decreasingPush_perm (x : ℕ) (stack : List ℕ) :
    ((decreasingPush x stack).2 ++ (decreasingPush x stack).1).Perm (x :: stack) := by
  induction stack with
  | nil => rfl
  | cons y stack ih =>
    by_cases h : x < y
    · simpa [decreasingPush, h] using (ih.cons y).trans (List.Perm.swap x y stack)
    · simp [decreasingPush, h]

private theorem decreasingSort_perm (w stack : List ℕ) :
    (decreasingSort w stack).Perm (w ++ stack) := by
  induction w generalizing stack with
  | nil => rfl
  | cons x w ih =>
    unfold decreasingSort
    let moved := decreasingPush x stack
    change (moved.2 ++ decreasingSort w moved.1).Perm (x :: (w ++ stack))
    have reorder : (moved.2 ++ (w ++ moved.1)).Perm (w ++ (moved.2 ++ moved.1)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := moved.2) (l₂ := w)).append_right moved.1
    exact ((ih _).append_left _).trans
      (reorder.trans (((decreasingPush_perm x stack).append_left w).trans List.perm_middle))

private theorem MinimumBlocks.last_minimum {m w blocks} (h : MinimumBlocks m w blocks) :
    ∃ last : ℕ, ∃ older : List ℕ,
      (blocks.map Prod.fst).reverse = last :: older ∧
      (last :: older).Pairwise (· < ·) ∧
      (∀ x ∈ blocks.flatMap (fun b => decreasingSort b.2 []), last < x) ∧
      last ≤ m ∧ ∀ y ∈ older, y ≤ m := by
  induction h with
  | @last m block above =>
    refine ⟨_, [], rfl, by simp, ?_, le_rfl, by simp⟩
    intro x hx
    apply above x
    have hp := decreasingSort_perm block []
    exact List.append_nil block ▸ hp.mem_iff.mp (by simpa using hx)
  | @next m block next rest blocks above lower later ih =>
    obtain ⟨last, older, reverse, increasing, dominates, last_le, older_le⟩ := ih
    have hlast : last < _ := last_le.trans_lt lower
    have hnew : ((last :: older) ++ [m]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨increasing, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlast
      · exact (older_le _ hx).trans_lt lower
    refine ⟨last, older ++ [m], by simp [reverse], hnew, ?_, hlast.le, ?_⟩
    · intro x hx
      simp only [List.flatMap_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · have hp := decreasingSort_perm block []
        exact hlast.trans (above x (by simpa using hp.mem_iff.mp hx))
      · exact dominates x hx
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (older_le _ hy).trans lower.le
      · rw [List.mem_singleton.mp hy]

private theorem avoids231_eq_true_iff (w : List ℕ) :
    zhaoTableFourAvoidsClassical231 w = true ↔
      ¬ ∃ i j k : ℕ, ∃ (hi : i < w.length) (hj : j < w.length) (hk : k < w.length),
        i < j ∧ j < k ∧ w[k] < w[i] ∧ w[i] < w[j] := by
  simp only [zhaoTableFourAvoidsClassical231, Bool.not_eq_true', ← Bool.not_eq_true]
  apply not_congr
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, hij, hjk, hki, hinc⟩
    rw [getElem!_pos w k hk, getElem!_pos w i hi] at hki
    rw [getElem!_pos w i hi, getElem!_pos w j hj] at hinc
    exact ⟨i, j, k, hi, hj, hk, hij, hjk, hki, hinc⟩
  · rintro ⟨i, j, k, hi, hj, hk, hij, hjk, hki, hinc⟩
    refine ⟨i, hi, j, hj, k, hk, hij, hjk, ?_, ?_⟩
    · rwa [getElem!_pos w i hi, getElem!_pos w k hk]
    · rwa [getElem!_pos w i hi, getElem!_pos w j hj]

private theorem avoids231_append_minimum_iff (front : List ℕ) (m : ℕ) (older : List ℕ)
    (increasing : (m :: older).Pairwise (· < ·))
    (smallest : ∀ x ∈ front, m < x) :
    zhaoTableFourAvoidsClassical231 (front ++ m :: older) = true ↔
      front.Pairwise (· ≥ ·) := by
  let out := front ++ m :: older
  change zhaoTableFourAvoidsClassical231 out = true ↔ _
  rw [avoids231_eq_true_iff, List.pairwise_iff_getElem]
  constructor
  · intro hav i j hi hj hij
    by_contra! hinc
    have hio : i < out.length := by simp [out]; omega
    have hjo : j < out.length := by simp [out]; omega
    have hko : front.length < out.length := by simp [out]
    have hhead : out[front.length] = m := by
      dsimp [out]
      rw [List.getElem_append_right (le_refl front.length)]
      simp
    apply hav
    refine ⟨i, j, front.length, hio, hjo, hko, hij, hj, ?_, ?_⟩
    · rw [hhead, List.getElem_append_left hi]
      exact smallest _ (List.getElem_mem hi)
    · rwa [List.getElem_append_left hi, List.getElem_append_left hj]
  · rintro dec ⟨i, j, k, hi, hj, hk, hij, hjk, hki, hinc⟩
    by_cases hjf : j < front.length
    · have hif : i < front.length := hij.trans hjf
      rw [List.getElem_append_left hif, List.getElem_append_left hjf] at hinc
      exact hinc.not_ge (dec i j hif hjf hij)
    · have hjm : front.length ≤ j := Nat.le_of_not_lt hjf
      have hkm : front.length ≤ k := hjm.trans hjk.le
      have hjs : j - front.length < (m :: older).length := by simp [out] at hj; simp at *; omega
      have hks : k - front.length < (m :: older).length := by simp [out] at hk; simp at *; omega
      have htail := List.pairwise_iff_getElem.mp increasing _ _ hjs hks (by omega)
      rw [List.getElem_append_right hjm] at hinc
      rw [List.getElem_append_right hkm] at hki
      exact (hki.trans hinc).not_gt htail

private theorem MinimumBlocks.sortable_iff {m w blocks} (h : MinimumBlocks m w blocks) :
    zhaoTableFourAvoidsClassical231 (classicalSort w [m]) = true ↔
      (blocks.flatMap (fun b => decreasingSort b.2 [])).Pairwise (· ≥ ·) := by
  obtain ⟨last, older, suffix, increasing, smallest, -, -⟩ := h.last_minimum
  simpa only [h.sort_eq [] (by simp), suffix, List.append_nil] using
    avoids231_append_minimum_iff _ last older increasing smallest

/-- State and emitted word after consuming a prefix without draining the stack. -/
def decreasingRun : List ℕ → List ℕ → List ℕ × List ℕ
  | [], stack => (stack, [])
  | x :: tail, stack =>
    let pushed := decreasingPush x stack
    let run := decreasingRun tail pushed.1
    (run.1, pushed.2 ++ run.2)

private theorem decreasingSort_split (u v stack : List ℕ) :
    decreasingSort (u ++ v) stack =
      (decreasingRun u stack).2 ++ decreasingSort v (decreasingRun u stack).1 := by
  induction u generalizing stack with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, decreasingSort, decreasingRun, ih, List.append_assoc]

private theorem decreasingSort_end (u stack : List ℕ) :
    decreasingSort u stack = (decreasingRun u stack).2 ++ (decreasingRun u stack).1 := by
  simpa only [List.append_nil, decreasingSort] using decreasingSort_split u [] stack

private theorem decreasingSort_after_max (maximum : ℕ) (tail stack : List ℕ)
    (below : ∀ x ∈ tail, x < maximum) :
    decreasingSort tail (maximum :: stack) = maximum :: decreasingSort tail stack := by
  cases tail with
  | nil => rfl
  | cons x tail =>
    have hx := below x List.mem_cons_self
    simp [decreasingSort, decreasingPush, hx]

private theorem decreasingSort_insert_max (u v : List ℕ) (maximum : ℕ)
    (below : ∀ x ∈ u ++ v, x < maximum) :
    decreasingSort (u ++ maximum :: v) [] =
      (decreasingRun u []).2 ++ maximum :: decreasingSort v (decreasingRun u []).1 := by
  rw [decreasingSort_split]
  have hperm := decreasingSort_perm u []
  rw [decreasingSort_end, List.append_nil] at hperm
  have hstack : ∀ x ∈ (decreasingRun u []).1, x < maximum := by
    intro x hx
    exact below x (List.mem_append_left v (hperm.mem_iff.mp (List.mem_append_right _ hx)))
  have hpush : decreasingPush maximum (decreasingRun u []).1 =
      (maximum :: (decreasingRun u []).1, []) := by
    generalize h : (decreasingRun u []).1 = stack at hstack ⊢
    cases stack with
    | nil => rfl
    | cons x stack =>
      have hx := hstack x List.mem_cons_self
      simp [decreasingPush, Nat.not_lt_of_ge hx.le]
  simp only [decreasingSort, hpush, List.nil_append]
  rw [decreasingSort_after_max maximum v _ (fun x hx => below x (List.mem_append_right u hx))]

/-- A newly read value emits no entry precisely when it can sit above the old stack. -/
private theorem decreasingPush_no_output (x : ℕ) (stack : List ℕ)
    (hdec : stack.Pairwise (· ≥ ·)) :
    (decreasingPush x stack).2 = [] ↔ ∀ y ∈ stack, y ≤ x := by
  cases stack with
  | nil => simp [decreasingPush]
  | cons y stack =>
    by_cases h : x < y
    · simp only [decreasingPush, ite_eq_left h, List.cons_ne_nil, false_iff]
      exact fun hbound => h.not_ge (hbound y List.mem_cons_self)
    · simp only [decreasingPush, ite_eq_right h, List.mem_cons, true_iff]
      intro a ha
      rcases ha with rfl | ha
      · exact Nat.le_of_not_lt h
      · exact ((List.pairwise_cons.mp hdec).1 a ha).trans (Nat.le_of_not_lt h)

private theorem decreasingPush_state_of_no_output (x : ℕ) (stack : List ℕ)
    (hbound : ∀ y ∈ stack, y ≤ x) :
    decreasingPush x stack = (x :: stack, []) := by
  cases stack with
  | nil => rfl
  | cons y stack =>
    simp [decreasingPush, Nat.not_lt_of_ge (hbound y List.mem_cons_self)]

private theorem decreasingRun_no_output (u stack : List ℕ) (hdec : stack.Pairwise (· ≥ ·)) :
    (decreasingRun u stack).2 = [] ↔
      (stack.reverse ++ u).Pairwise (· ≤ ·) := by
  induction u generalizing stack with
  | nil =>
    simpa [decreasingRun, List.pairwise_reverse] using hdec
  | cons x u ih =>
    constructor
    · intro h
      have hexact : (decreasingPush x stack).2 ++
          (decreasingRun u (decreasingPush x stack).1).2 = [] := h
      obtain ⟨hpush, hrest⟩ := List.append_eq_nil_iff.mp hexact
      have bound := (decreasingPush_no_output x stack hdec).mp hpush
      rw [decreasingPush_state_of_no_output x stack bound] at hrest
      simpa [List.reverse_cons, List.append_assoc] using
        (ih (x :: stack) (List.pairwise_cons.mpr ⟨bound, hdec⟩)).mp hrest
    · intro h
      have bound : ∀ y ∈ stack, y ≤ x := by
        intro y hy
        exact (List.pairwise_append.mp h).2.2 y (List.mem_reverse.mpr hy) x List.mem_cons_self
      have hrest := (ih (x :: stack) (List.pairwise_cons.mpr ⟨bound, hdec⟩)).mpr
        (by simpa [List.reverse_cons, List.append_assoc] using h)
      simpa [decreasingRun, decreasingPush_state_of_no_output x stack bound] using hrest

private theorem decreasingSort_insert_max_order (u v : List ℕ) (maximum : ℕ)
    (below : ∀ x ∈ u ++ v, x < maximum) :
    (decreasingSort (u ++ maximum :: v) []).Pairwise (· ≥ ·) ↔
      u.Pairwise (· ≤ ·) ∧ (decreasingSort (u ++ v) []).Pairwise (· ≥ ·) := by
  let left := (decreasingRun u []).2
  let stack := (decreasingRun u []).1
  have hp : (left ++ stack).Perm u := by
    simpa only [left, stack, decreasingSort_end, List.append_nil]
      using decreasingSort_perm u []
  have lowLeft : ∀ x ∈ left, x < maximum := fun x hx =>
    below x (List.mem_append_left v (hp.mem_iff.mp (List.mem_append_left stack hx)))
  have lowRest : ∀ x ∈ decreasingSort v stack, x < maximum := by
    intro x hx
    rcases List.mem_append.mp ((decreasingSort_perm v stack).mem_iff.mp hx) with hv | hs
    · exact below x (List.mem_append_right u hv)
    · exact below x (List.mem_append_left v (hp.mem_iff.mp (List.mem_append_right left hs)))
  have hnil : left = [] ↔ u.Pairwise (· ≤ ·) := by
    simpa [left] using decreasingRun_no_output u [] (by simp)
  rw [decreasingSort_insert_max u v maximum below, decreasingSort_split u v []]
  change (left ++ maximum :: decreasingSort v stack).Pairwise (· ≥ ·) ↔
    u.Pairwise (· ≤ ·) ∧ (left ++ decreasingSort v stack).Pairwise (· ≥ ·)
  constructor
  · intro h
    have he : left = [] := by
      cases he : left with
      | nil => rfl
      | cons x xs =>
        have hmem : x ∈ left := he ▸ List.mem_cons_self
        have hx : x < maximum := lowLeft x hmem
        have hge := (List.pairwise_append.mp h).2.2 x hmem
          maximum List.mem_cons_self
        exact (hx.not_ge hge).elim
    have hr := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).2
    exact ⟨hnil.mp he, by simpa [he] using hr⟩
  · rintro ⟨inc, h⟩
    have he := hnil.mpr inc
    simpa only [he, List.nil_append, List.pairwise_cons] using
      And.intro (fun x hx => (lowRest x hx).le)
        (show (decreasingSort v stack).Pairwise (· ≥ ·) from by simpa [he] using h)

/-- A 213 pattern, stated using three entries in their original order. -/
def Has213 (w : List ℕ) : Prop :=
  ∃ x y z : ℕ, [x, y, z].Sublist w ∧ y < x ∧ x < z

/-- Either a 1324 or a 2314 pattern. Over distinct words the first and third
    entries may be in either order, and the second exceeds both. -/
def Has1324Or2314 (w : List ℕ) : Prop :=
  ∃ a b c d : ℕ, [a, b, c, d].Sublist w ∧ a < b ∧ c < b ∧ b < d

private theorem has213_mono {u v : List ℕ} (h : u.Sublist v) : Has213 u → Has213 v := by
  rintro ⟨x, y, z, hxyz, hyx, hxz⟩
  exact ⟨x, y, z, hxyz.trans h, hyx, hxz⟩

theorem has1324Or2314_mono {u v : List ℕ} (h : u.Sublist v) :
    Has1324Or2314 u → Has1324Or2314 v := by
  rintro ⟨a, b, c, d, habcd, hab, hcb, hbd⟩
  exact ⟨a, b, c, d, habcd.trans h, hab, hcb, hbd⟩

private theorem pairwise_le_iff_no_descent (u : List ℕ) :
    u.Pairwise (· ≤ ·) ↔ ¬ ∃ x y : ℕ, [x, y].Sublist u ∧ y < x := by
  constructor
  · rintro h ⟨x, y, hxy, hyx⟩
    exact hyx.not_ge ((List.pairwise_cons.mp (h.sublist hxy)).1 y (by simp))
  · induction u with
    | nil => simp
    | cons a tail ih =>
      intro h
      refine List.pairwise_cons.mpr ⟨?_, ih (fun ⟨x, y, hxy, hyx⟩ =>
        h ⟨x, y, hxy.cons a, hyx⟩)⟩
      intro y hy
      by_contra! hyx
      exact h ⟨a, y, (List.singleton_sublist.mpr hy).cons_cons a, hyx⟩

/-- A triple through a fresh maximum in final position has two earlier entries in the prefix. -/
private theorem has213_insert_max_iff (u v : List ℕ) (maximum : ℕ)
    (below : ∀ x ∈ u ++ v, x < maximum) :
    Has213 (u ++ maximum :: v) ↔ Has213 (u ++ v) ∨ ¬ u.Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨x, y, z, hxyz, hyx, hxz⟩
    by_cases hz : z = maximum
    · subst z
      right
      rw [pairwise_le_iff_no_descent]
      intro h
      apply h
      refine ⟨x, y, ?_, hyx⟩
      obtain ⟨l, r, hlr, hl, hr⟩ := List.sublist_append_iff.mp hxyz
      have notmem : maximum ∉ u := fun hm => (below _ (List.mem_append_left _ hm)).false
      have hrmem : maximum ∈ r := by
        have hmem : maximum ∈ l ++ r := by rw [← hlr]; simp
        exact (List.mem_append.mp hmem).resolve_left (fun hm => notmem (hl.mem hm))
      have hnotv : maximum ∉ v := fun hm => (below _ (List.mem_append_right _ hm)).false
      rcases List.sublist_cons_iff.mp hr with hr | ⟨rest, rfl, hr⟩
      · exact (hnotv (hr.mem hrmem)).elim
      cases l with
      | nil => simp at hlr; omega
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at hlr
        cases l with
        | nil => simp at hlr; omega
        | cons b l =>
          simp only [List.cons_append, List.cons.injEq] at hlr
          obtain ⟨rfl, rfl, _⟩ := hlr
          exact (List.sublist_append_left [x, y] l).trans hl
    · left
      have hx : x ≠ maximum := by
        intro he
        have hbound : z < maximum := by
          have hzmem := hxyz.mem (show z ∈ [x, y, z] by simp)
          simp only [List.mem_append, List.mem_cons] at hzmem
          rcases hzmem with hzmem | hzmem | hzmem
          · exact below _ (List.mem_append_left _ hzmem)
          · exact (hz hzmem).elim
          · exact below _ (List.mem_append_right _ hzmem)
        omega
      have hy : y ≠ maximum := by
        intro he
        subst y
        have hbound := hxyz.mem (show x ∈ [x, maximum, z] by simp)
        simp only [List.mem_append, List.mem_cons] at hbound
        rcases hbound with hm | hm | hm
        · exact hyx.not_gt (below x (List.mem_append_left _ hm))
        · exact hx hm
        · exact hyx.not_gt (below x (List.mem_append_right _ hm))
      refine ⟨x, y, z, ?_, hyx, hxz⟩
      obtain ⟨l, r, hlr, hl, hr⟩ := List.sublist_append_iff.mp hxyz
      rcases List.sublist_cons_iff.mp hr with hr | ⟨rest, rfl, _⟩
      · rw [hlr]
        exact hl.append hr
      · have hm : maximum ∈ [x, y, z] := by rw [hlr]; simp
        simp [Ne.symm hx, Ne.symm hy, Ne.symm hz] at hm
  · rintro (h | h)
    · exact has213_mono ((List.sublist_cons_self _ _).append_left _) h
    · rw [pairwise_le_iff_no_descent, not_not] at h
      obtain ⟨x, y, hxy, hyx⟩ := h
      refine ⟨x, y, maximum, hxy.append (List.singleton_sublist.mpr (by simp)), hyx, ?_⟩
      exact below x (List.mem_append_left _ (hxy.mem (by simp)))

private theorem decreasingSort_pairwise_iff {w : List ℕ} (distinct : w.Nodup) :
    (decreasingSort w []).Pairwise (· ≥ ·) ↔ ¬ Has213 w := by
  by_cases he : w = []
  · subst w
    simp [decreasingSort, Has213]
  obtain ⟨maximum, hmax⟩ : ∃ maximum, w.max? = some maximum := by
    cases h : w.max? with
    | none => simp_all
    | some m => exact ⟨m, rfl⟩
  obtain ⟨u, v, hw⟩ := List.mem_iff_append.mp (List.max?_mem hmax)
  have distinctSplit := hw ▸ distinct
  rw [hw] at hmax ⊢
  have hle := (List.max?_eq_some_iff.mp hmax).2
  have hwithout : (u ++ v).Sublist (u ++ maximum :: v) :=
    (List.sublist_cons_self _ _).append_left _
  have hsmall : ∀ z ∈ u ++ v, z < maximum := by
    intro z hz
    have hmem := hwithout.mem hz
    have hne : z ≠ maximum := by
      intro he
      subst z
      simp [List.nodup_append, List.nodup_cons] at distinctSplit
      rcases List.mem_append.mp hz with h | h
      · exact (distinctSplit.2.2 _ h).1 rfl
      · exact distinctSplit.2.1.1 h
    exact lt_of_le_of_ne (hle _ hmem) hne
  rw [decreasingSort_insert_max_order u v maximum hsmall, has213_insert_max_iff u v maximum hsmall,
    decreasingSort_pairwise_iff (distinctSplit.sublist hwithout), not_or, not_not, and_comm]
termination_by w.length
decreasing_by rw [hw]; simp

private theorem sublist_skip_unmatched_head {u v : List ℕ} {a b : ℕ}
    (h : (a :: u).Sublist (b :: v)) (ne : a ≠ b) : (a :: u).Sublist v := by
  rcases List.sublist_cons_iff.mp h with h | ⟨_, h, _⟩
  · exact h
  · exact (ne (List.cons.inj h).1).elim

private theorem sublist_drop_first {u v : List ℕ} {a : ℕ} (h : (a :: u).Sublist v) :
    u.Sublist v := (List.sublist_cons_self a u).trans h

private theorem head_le_block {m : ℕ} {block : List ℕ} (above : ∀ x ∈ block, m < x)
    {x : ℕ} (mem : x ∈ m :: block) : m ≤ x := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact le_rfl
  · exact (above x mem).le

private theorem has1324Or2314_first_block (m : ℕ) (block : List ℕ)
    (above : ∀ x ∈ block, m < x) :
    Has1324Or2314 (m :: block) ↔ Has213 block := by
  constructor
  · rintro ⟨a, b, c, d, habcd, hab, hcb, hbd⟩
    have hma := head_le_block above (habcd.mem (show a ∈ [a, b, c, d] by simp))
    have hmb := hma.trans_lt hab
    exact ⟨b, c, d, sublist_skip_unmatched_head (sublist_drop_first habcd)
      (Ne.symm hmb.ne), hcb, hbd⟩
  · rintro ⟨b, c, d, hbcd, hcb, hbd⟩
    exact ⟨m, b, c, d, hbcd.cons_cons m, above b (hbcd.mem (by simp)), hcb, hbd⟩

private theorem has1324Or2314_split (m next : ℕ) (block rest : List ℕ)
    (above : ∀ x ∈ block, m < x) (lower : next < m) :
    Has1324Or2314 ((m :: block) ++ next :: rest) ↔
      Has213 block ∨ Has1324Or2314 (next :: rest) ∨
        ∃ b ∈ block, ∃ d ∈ next :: rest, b < d := by
  constructor
  · rintro ⟨a, b, c, d, habcd, hab, hcb, hbd⟩
    obtain ⟨l, r, split, hl, hr⟩ := List.sublist_append_iff.mp habcd
    cases l with
    | nil =>
      have hsub : [a, b, c, d].Sublist (next :: rest) := by simpa [split] using hr
      exact Or.inr (Or.inl ⟨a, b, c, d, hsub, hab, hcb, hbd⟩)
    | cons x l =>
      have ha := (List.cons.inj (show [a, b, c, d] = x :: (l ++ r) from split)).1
      subst x
      have hma := head_le_block above (hl.mem List.mem_cons_self)
      have hlower := lower.trans_le hma
      have hbsuffix (hb : b ∈ a :: l) : b ∈ block := by
        rcases List.mem_cons.mp (hl.mem hb) with h | h
        · exact ((hma.trans_lt hab).ne h.symm).elim
        · exact h
      cases l with
      | nil =>
        have he : [b, c, d] = r := (List.cons.inj split).2
        have hsub := sublist_skip_unmatched_head (he ▸ hr)
          (Ne.symm ((hlower.trans hab).ne))
        exact Or.inr (Or.inl ⟨next, b, c, d, hsub.cons_cons next, hlower.trans hab, hcb, hbd⟩)
      | cons y l =>
        have htail : [b, c, d] = y :: (l ++ r) := (List.cons.inj split).2
        have he := (List.cons.inj htail).1
        subst y
        have hbmem := hbsuffix (List.mem_cons_of_mem _ List.mem_cons_self)
        by_cases hd : d ∈ r
        · exact Or.inr (Or.inr ⟨b, hbmem, d, hr.mem hd, hbd⟩)
        · have hspecial : r = [] := by
            cases l with
            | nil =>
              have he : [c, d] = r := (List.cons.inj htail).2
              exact (hd (he ▸ (by simp : d ∈ [c, d]))).elim
            | cons z l =>
              have htail2 : [c, d] = z :: (l ++ r) := (List.cons.inj htail).2
              cases l with
              | nil =>
                have he : [d] = r := (List.cons.inj htail2).2
                exact (hd (he ▸ (by simp : d ∈ [d]))).elim
              | cons w l =>
                have htail3 : [d] = w :: (l ++ r) := (List.cons.inj htail2).2
                have he : l ++ r = [] := (List.cons.inj htail3).2.symm
                exact (List.append_eq_nil_iff.mp he).2
          have hleft : [a, b, c, d].Sublist (m :: block) := by
            rw [hspecial, List.append_nil] at split
            exact split ▸ hl
          exact Or.inl ((has1324Or2314_first_block m block above).mp
            ⟨a, b, c, d, hleft, hab, hcb, hbd⟩)
  · rintro (h | h | ⟨b, hb, d, hd, hbd⟩)
    · exact has1324Or2314_mono (List.sublist_append_left _ _)
        ((has1324Or2314_first_block m block above).mpr h)
    · exact has1324Or2314_mono (List.sublist_append_right _ _) h
    · have hmb := above b hb
      have hdrest : d ∈ rest := by
        rcases List.mem_cons.mp hd with rfl | hdrest
        · omega
        · exact hdrest
      have hp := (List.singleton_sublist.mpr hb).cons_cons m
      have hq := (List.singleton_sublist.mpr hdrest).cons_cons next
      exact ⟨m, b, next, d, hp.append hq, hmb, lower.trans hmb, hbd⟩

private theorem MinimumBlocks.output_members {m w blocks} (h : MinimumBlocks m w blocks) (x : ℕ) :
    x ∈ m :: w ↔
      x ∈ blocks.flatMap (fun b => decreasingSort b.2 []) ∨ x ∈ blocks.map Prod.fst := by
  induction h with
  | @last m block above =>
    have hperm : x ∈ decreasingSort block [] ↔ x ∈ block := by
      simpa only [List.append_nil] using (decreasingSort_perm block []).mem_iff
    simpa only [List.mem_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hperm] using
      (or_comm (a := x = m) (b := x ∈ block))
  | @next m block next rest blocks above lower later ih =>
    have hperm : x ∈ decreasingSort block [] ↔ x ∈ block := by
      simpa only [List.append_nil] using (decreasingSort_perm block []).mem_iff
    rw [List.mem_cons, List.mem_append, ih]
    simp only [List.flatMap_cons, List.map_cons, List.mem_append, List.mem_cons, hperm]
    tauto

private theorem MinimumBlocks.minima_le {m w blocks} (h : MinimumBlocks m w blocks) :
    ∀ x ∈ blocks.map Prod.fst, x ≤ m := by
  obtain ⟨last, older, he, _, _, hlast, holder⟩ := h.last_minimum
  intro x hx
  have hmem : x ∈ last :: older := he ▸ List.mem_reverse.mpr hx
  rcases List.mem_cons.mp hmem with rfl | hx
  · exact hlast
  · exact holder _ hx

private theorem MinimumBlocks.avoid_iff {m w blocks} (h : MinimumBlocks m w blocks)
    (distinct : (m :: w).Nodup) :
    ¬ Has1324Or2314 (m :: w) ↔
      (blocks.flatMap (fun b => decreasingSort b.2 [])).Pairwise (· ≥ ·) := by
  induction h with
  | @last m block above =>
    simpa only [has1324Or2314_first_block m block above, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] using (decreasingSort_pairwise_iff (List.nodup_cons.mp distinct).2).symm
  | @next m block next rest blocks above lower later ih =>
    have words := (List.nodup_cons.mp distinct).2
    have hp := words.sublist (List.sublist_append_left block (next :: rest))
    have hq := words.sublist (List.sublist_append_right block (next :: rest))
    have memLeft {x : ℕ} : x ∈ decreasingSort block [] ↔ x ∈ block := by
      simpa only [List.append_nil] using (decreasingSort_perm block []).mem_iff
    have hcross :
        (¬ ∃ b ∈ block, ∃ d ∈ next :: rest, b < d) ↔
        (∀ b ∈ decreasingSort block [], ∀ d ∈ blocks.flatMap
          (fun b => decreasingSort b.2 []), d ≤ b) := by
      constructor
      · intro hneg b hb d hd
        by_contra! hlt
        exact hneg ⟨b, memLeft.mp hb, d, (later.output_members d).mpr (Or.inl hd), hlt⟩
      · rintro all ⟨b, hb, d, hd, hlt⟩
        rcases (later.output_members d).mp hd with hd | hd
        · exact hlt.not_ge (all b (memLeft.mpr hb) d hd)
        · exact hlt.not_ge ((later.minima_le d hd).trans ((lower.trans (above b hb)).le))
    change ¬ Has1324Or2314 ((m :: block) ++ next :: rest) ↔ _
    rw [has1324Or2314_split m next block rest above lower, not_or, not_or,
      ← decreasingSort_pairwise_iff hp, ih hq, hcross, List.flatMap_cons, List.pairwise_append]

theorem peak_sortable_iff_avoid {w : List ℕ} (distinct : w.Nodup) :
    zhaoTableFourAvoidsClassical231 (zhaoTableFourSort w []) = true ↔
      ¬ Has1324Or2314 w := by
  cases w with
  | nil => simp [zhaoTableFourSort, zhaoTableFourAvoidsClassical231, Has1324Or2314]
  | cons m w =>
    rw [peak_sort_eq _ _ (by simpa using distinct)]
    change zhaoTableFourAvoidsClassical231 (classicalSort w [m]) = true ↔ _
    obtain ⟨blocks, h⟩ := minimumBlocks_exists m w distinct
    exact (h.sortable_iff).trans (h.avoid_iff distinct).symm

end D5.S3.Combinatorics.VincularStack.AdjacentPeakMachine
