/- GID: D5/S1/Words/Cartesian/SquareFreeCode
   generality: I
   mirror-B: D5/B/S1/Words/Cartesian/SquareFreeCode
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: An infinite binary word avoids Cartesian-tree squares of half-length at least four. -/

/-
admission_basis: escape-witness
shibata_binary_witness | content | avoids_cartesian_squares
-/

import D5.S1.Words.Complexity.ThueMorseReducedAbelianOdd

/-!
# Binary Cartesian-tree square avoidance

Hiroki Shibata, Takuya Mieno, Dominik Köppl and Shunsuke Inenaga,
*Relaxation of Square-Freeness* (arXiv:2607.00674v2), give `?` in Table 1
for the binary case at threshold four. Table 2 gives a waved infinity,
denoting a conjecture based on experiments.
The witness uses the five-bit code `00011`, `00101`, `01100` on the word of
successive differences of the Thue–Morse bits, shifted by one. Equal trees
retain equal shapes on corresponding inorder intervals, which lets short windows
synchronize and decode the code.
-/

set_option autoImplicit false
set_option Elab.async false

namespace CartesianCode

private abbrev Letter := Fin 3

inductive Shape where
  | empty
  | fork (left right : Shape)
deriving DecidableEq

private def path : Nat → Shape
  | 0 => .empty
  | n + 1 => .fork .empty (path n)

/-- The ordered Cartesian-tree shape of a binary list, with `false < true` and ties
broken at the leftmost minimum. The prefix before the first zero consists of ones,
so its tree is a right path. An all-one list is itself a right path. -/
def shape (word : List Bool) : Shape :=
  let root := word.idxOf false
  if root < word.length then
    .fork (path root) (shape (word.drop (root + 1)))
  else
    path word.length
termination_by word.length
decreasing_by simp [List.length_drop]; omega

/-- Count the leading ones until the next zero. That zero is the leftmost minimum.
At the end of an all-one suffix the leftmost minima form a right path. -/
private def scan (ones : Nat) : List Bool → Shape
  | [] => path ones
  | true :: rest => scan (ones + 1) rest
  | false :: rest => .fork (path ones) (scan 0 rest)

private def scanShape (word : List Bool) : Shape := scan 0 word

private theorem scan_at_first_zero (word : List Bool) (pending : Nat) :
    scan pending word =
      if word.idxOf false < word.length then
        .fork (path (pending + word.idxOf false)) (scan 0 (word.drop (word.idxOf false + 1)))
      else
        path (pending + word.length) := by
  induction word generalizing pending with
  | nil => simp [scan]
  | cons bit rest ih =>
    cases bit
    · simp [scan]
    · simpa [List.idxOf_cons, scan, Nat.add_right_comm, Nat.add_assoc] using ih (pending + 1)

private theorem scanShape_eq_shape (word : List Bool) : scanShape word = shape word := by
  rw [scanShape, scan_at_first_zero word 0, shape]
  simp only [Nat.zero_add]
  split
  · rename_i rootBeforeEnd
    rw [← scanShape, scanShape_eq_shape]
  · rfl
termination_by word.length
decreasing_by simp [List.length_drop]; omega

private def code : Letter → List Bool
  | 0 => [false, false, false, true, true]
  | 1 => [false, false, true, false, true]
  | _ => [false, true, true, false, false]

private def encode (source : Nat → Letter) (i : Nat) : Bool :=
  ((code (source (i / 5)))[i % 5]?).getD false

private def bits (word : Nat → Bool) (start length : Nat) : List Bool :=
  List.ofFn (fun j : Fin length => word (start + j.val))

/-- The Cartesian-tree shape of the factor of length `length` starting at `start`. -/
def window (word : Nat → Bool) (start length : Nat) : Shape :=
  shape (bits word start length)

private def scanWindow (word : Nat → Bool) (start length : Nat) : Shape :=
  scanShape (bits word start length)

private def fromBlocks (letters : List Letter) (start length : Nat) : Shape :=
  scanWindow (encode (fun k => letters[k]?.getD 0)) start length

private def observedLetter (phase : Fin 5) (left right : Letter) : Letter :=
  if phase = 4 then right else left

private def QuadSquarefree (a b c d : Letter) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ (a ≠ c ∨ b ≠ d)

private instance (a b c d : Letter) : Decidable (QuadSquarefree a b c d) :=
  inferInstanceAs (Decidable (a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ (a ≠ c ∨ b ≠ d)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
-- Compare length-seven trees of triples with unequal neighbors across the five phases.
private theorem phase_of_shape : ∀ (p q : Fin 5) (a b c d e f : Letter),
    a ≠ b → b ≠ c → d ≠ e → e ≠ f →
    fromBlocks [a, b, c] p.val 7 = fromBlocks [d, e, f] q.val 7 → p = q := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
-- Check both ordered codeword pairs for each phase of a length-five window.
private theorem letter_of_shape : ∀ (p : Fin 5) (a b c d : Letter),
    fromBlocks [a, b] p.val 5 = fromBlocks [c, d] p.val 5 →
    observedLetter p a b = observedLetter p c d := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
-- Check the square-free quadruples at every phase and half-length from four to six.
private theorem short_exclusion : ∀ (p : Fin 5) (h : Fin 3) (a b c d : Letter),
    QuadSquarefree a b c d →
    fromBlocks [a, b, c, d] p.val (h.val + 4) ≠
      fromBlocks [a, b, c, d] (p.val + (h.val + 4)) (h.val + 4) := by
  decide

private def Squarefree (s : Nat → Letter) : Prop :=
  ∀ i h : Nat, 0 < h → ∃ j : Nat, j < h ∧ s (i + j) ≠ s (i + h + j)

private def MatchesOnSubwindows (word : Nat → Bool) (i h : Nat) : Prop :=
  ∀ offset length : Nat, offset + length ≤ h →
    scanWindow word (i + offset) length = scanWindow word (i + h + offset) length

private theorem locally_encode (s : Nat → Letter) (u : List Letter) (i p n : Nat)
    (bound : i % 5 + p + n ≤ 5 * u.length)
    (letters : ∀ k < u.length, u[k]?.getD 0 = s (i / 5 + k)) :
    scanWindow (encode s) (i + p) n = fromBlocks u (i % 5 + p) n := by
  unfold scanWindow fromBlocks bits
  congr 2
  funext (j : Fin n)
  have hj := j.isLt
  have index_bound : (i % 5 + p + j.val) / 5 < u.length := by omega
  have div_eq : (i + p + j.val) / 5 = i / 5 + (i % 5 + p + j.val) / 5 := by omega
  have mod_eq : (i + p + j.val) % 5 = (i % 5 + p + j.val) % 5 := by omega
  simp only [encode, div_eq, mod_eq, letters _ index_bound]

private theorem pair_window (s : Nat → Letter) (i : Nat) :
    scanWindow (encode s) i 5 = fromBlocks [s (i / 5), s (i / 5 + 1)] (i % 5) 5 := by
  simpa using locally_encode s [s (i / 5), s (i / 5 + 1)] i 0 5 (by simp; omega)
    (by
      intro k hk
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> rfl)

private theorem triple_window (s : Nat → Letter) (i : Nat) :
    scanWindow (encode s) i 7 = fromBlocks [s (i / 5), s (i / 5 + 1), s (i / 5 + 2)] (i % 5) 7 := by
  simpa using locally_encode s [s (i / 5), s (i / 5 + 1), s (i / 5 + 2)] i 0 7 (by simp; omega)
    (by
      intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
      rcases this with rfl | rfl | rfl <;> rfl)

private theorem quad_window (s : Nat → Letter) (i p n : Nat) (bound : i % 5 + p + n ≤ 20) :
    scanWindow (encode s) (i + p) n =
      fromBlocks [s (i / 5), s (i / 5 + 1), s (i / 5 + 2), s (i / 5 + 3)] (i % 5 + p) n := by
  apply locally_encode
  · exact bound
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem different_neighbors {s : Nat → Letter} (free : Squarefree s) (i : Nat) :
    s i ≠ s (i + 1) := by
  obtain ⟨j, hj, hd⟩ := free i 1 (by omega)
  have : j = 0 := by omega
  simpa [this] using hd

private theorem avoids_subwindow_equivalent_halves {s : Nat → Letter} (free : Squarefree s)
    (i h : Nat) (large : 4 ≤ h) : ¬ MatchesOnSubwindows (encode s) i h := by
  intro equal
  let phase : Fin 5 := ⟨i % 5, by omega⟩
  by_cases long : 7 ≤ h
  · -- The length-seven prefixes force the two starts onto the same code phase.
    have firstSeven := equal 0 7 (by omega)
    simp only [Nat.add_zero, triple_window] at firstSeven
    let secondPhase : Fin 5 := ⟨(i + h) % 5, by omega⟩
    have phase_eq : phase = secondPhase := phase_of_shape phase secondPhase
      (s (i / 5)) (s (i / 5 + 1)) (s (i / 5 + 2))
      (s ((i + h) / 5)) (s ((i + h) / 5 + 1)) (s ((i + h) / 5 + 2))
      (different_neighbors free (i / 5))
      (different_neighbors free (i / 5 + 1))
      (different_neighbors free ((i + h) / 5))
      (different_neighbors free ((i + h) / 5 + 1))
      firstSeven
    have mods : i % 5 = (i + h) % 5 := congrArg Fin.val phase_eq
    let k := h / 5
    -- At this phase each five-bit tree recovers a source letter at a fixed offset.
    let shift : Nat := if phase = 4 then 1 else 0
    obtain ⟨j, hj, mismatch⟩ := free (i / 5 + shift) k (by dsimp [k]; omega)
    have enough : 5 * j + 5 ≤ h := by dsimp [k] at hj; omega
    have five := equal (5 * j) 5 enough
    rw [pair_window, pair_window] at five
    have p1 : (i + 5 * j) % 5 = phase.val := by dsimp [phase]; omega
    have p2 : (i + h + 5 * j) % 5 = phase.val := by dsimp [phase]; omega
    rw [p1, p2] at five
    have same := letter_of_shape phase _ _ _ _ five
    have idx1 : (i + 5 * j) / 5 = i / 5 + j := by omega
    have idx2 : (i + h + 5 * j) / 5 = i / 5 + k + j := by dsimp [k]; omega
    rw [idx1, idx2] at same
    apply mismatch
    by_cases last : phase = 4
    · simp [observedLetter, last] at same
      simpa [shift, last, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using same
    · simp [observedLetter, last] at same
      simpa [shift, last] using same
  · have whole := equal 0 h (by omega)
    rw [Nat.add_zero (i + h), quad_window s i 0 h (by omega),
      quad_window s i h h (by omega)] at whole
    let a := s (i / 5)
    let b := s (i / 5 + 1)
    let c := s (i / 5 + 2)
    let d := s (i / 5 + 3)
    have distinct : a ≠ c ∨ b ≠ d := by
      obtain ⟨j, hj, diff⟩ := free (i / 5) 2 (by omega)
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl diff
      · exact Or.inr diff
    have squarefree : QuadSquarefree a b c d :=
      ⟨different_neighbors free (i / 5), different_neighbors free (i / 5 + 1),
        different_neighbors free (i / 5 + 2), distinct⟩
    let half : Fin 3 := ⟨h - 4, by omega⟩
    have half_eq : half.val + 4 = h := by dsimp [half]; omega
    have contradiction := short_exclusion phase half a b c d squarefree
    rw [half_eq] at contradiction
    exact contradiction (by simpa [phase, a, b, c, d] using whole)

private def popFront : Shape → Shape
  | .empty => .empty
  | .fork .empty right => right
  | .fork (.fork ll lr) right => .fork (popFront (.fork ll lr)) right

private def popBack : Shape → Shape
  | .empty => .empty
  | .fork left .empty => left
  | .fork left (.fork rl rr) => .fork left (popBack (.fork rl rr))

private theorem popFront_scan_succ (u : List Bool) (ones : Nat) :
    popFront (scan (ones + 1) u) = scan ones u := by
  induction u generalizing ones with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · rfl
    · exact ih (ones + 1)

private theorem popFront_cons (bit : Bool) (rest : List Bool) :
    popFront (scanShape (bit :: rest)) = scanShape rest := by
  cases bit
  · rfl
  · exact popFront_scan_succ rest 0

private theorem popBack_path_succ (n : Nat) : popBack (path (n + 1)) = path n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Shape.fork .empty (popBack (path (n + 1))) = Shape.fork .empty (path n)
    rw [ih]

private theorem scan_nonempty (ones : Nat) (u : List Bool)
    (positive : 0 < ones + u.length) : scan ones u ≠ .empty := by
  induction u generalizing ones with
  | nil =>
    cases ones with
    | zero => simp at positive
    | succ n => simp [scan, path]
  | cons bit rest ih =>
    cases bit
    · simp [scan]
    · apply ih
      simp only [List.length_cons] at positive
      omega

private theorem popBack_scan_append (u : List Bool) (bit : Bool) (ones : Nat) :
    popBack (scan ones (u ++ [bit])) = scan ones u := by
  induction u generalizing ones with
  | nil =>
    cases bit
    · rfl
    · exact popBack_path_succ ones
  | cons head rest ih =>
    cases head
    · have nonempty := scan_nonempty 0 (rest ++ [bit]) (by simp)
      have equal := ih 0
      simp only [List.cons_append, scan]
      cases e : scan 0 (rest ++ [bit]) with
      | empty => exact False.elim (nonempty e)
      | fork l r =>
        change Shape.fork (path ones) (popBack (.fork l r)) =
          Shape.fork (path ones) (scan 0 rest)
        rw [e] at equal
        rw [equal]
    · exact ih (ones + 1)

private def trimFront (n : Nat) (tree : Shape) : Shape :=
  match n with
  | 0 => tree
  | n + 1 => trimFront n (popFront tree)

private def trimBack (n : Nat) (tree : Shape) : Shape :=
  match n with
  | 0 => tree
  | n + 1 => popBack (trimBack n tree)

private theorem shape_drop (n : Nat) (u : List Bool) :
    scanShape (u.drop n) = trimFront n (scanShape u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    cases u with
    | nil => simpa [scanShape, scan, path, trimFront, popFront] using ih []
    | cons bit rest =>
      simp only [List.drop_succ_cons, trimFront, popFront_cons]
      exact ih rest

private theorem trimBack_append (u v : List Bool) :
    trimBack v.length (scanShape (u ++ v)) = scanShape u := by
  induction v generalizing u with
  | nil => simp [trimBack]
  | cons bit rest ih =>
    have split : u ++ bit :: rest = (u ++ [bit]) ++ rest := by
      simp [List.append_assoc]
    rw [split, List.length_cons, trimBack, ih]
    exact popBack_scan_append u bit 0

private theorem shape_take (n : Nat) (u : List Bool) :
    scanShape (u.take n) = trimBack (u.length - n) (scanShape u) := by
  have remove := trimBack_append (u.take n) (u.drop n)
  rw [List.take_append_drop, List.length_drop] at remove
  exact remove.symm

private theorem subwindow_bits (word : Nat → Bool) (i h offset length : Nat)
    (inside : offset + length ≤ h) :
    bits word (i + offset) length = ((bits word i h).drop offset).take length := by
  apply List.ext_getElem?
  intro j
  simp only [bits, List.getElem?_ofFn, List.getElem?_take, List.getElem?_drop]
  by_cases valid : j < length
  · simp [valid, show offset + j < h by omega, Nat.add_assoc]
  · simp [valid]

private theorem subwindow_of_equal_shape {word : Nat → Bool} {i h : Nat}
    (equal : scanWindow word i h = scanWindow word (i + h) h) :
    MatchesOnSubwindows word i h := by
  intro offset length inside
  unfold scanWindow at equal ⊢
  rw [subwindow_bits word i h offset length inside,
    subwindow_bits word (i + h) h offset length inside, shape_take, shape_take]
  have length₁ : (bits word i h).length = h := by simp [bits]
  have length₂ : (bits word (i + h) h).length = h := by simp [bits]
  simp only [List.length_drop, length₁, length₂]
  rw [shape_drop, shape_drop, equal]

/-- The 5-uniform encoding of any square-free ternary sequence solves the binary
Cartesian - tree avoidance problem for every half - length at least four. -/
private theorem avoids_cartesian_squares {source : Nat → Letter} (free : Squarefree source)
    (i h : Nat) (large : 4 ≤ h) :
    scanWindow (encode source) i h ≠ scanWindow (encode source) (i + h) h :=
  fun equal => avoids_subwindow_equivalent_halves free i h large (subwindow_of_equal_shape equal)

open D5.S1.Words.Complexity (thueMorse thueMorse_two_mul thueMorse_two_mul_add_one)

private theorem tm_pair (n : Nat) (even : n % 2 = 0) :
    thueMorse (n + 1) = !(thueMorse n) := by
  have index : n = 2 * (n / 2) := by omega
  have head := (congrArg thueMorse index).trans (thueMorse_two_mul (n / 2))
  rw [congrArg (·+1) index, thueMorse_two_mul_add_one, head]

private def HasOverlap (u : Nat → Bool) (i period : Nat) : Prop :=
  ∀ j ≤ period, u (i + j) = u (i + period + j)

private theorem odd_excludes_overlap {i period : Nat} (odd : period % 2 = 1)
    (overlap : HasOverlap thueMorse i period) : False := by
  have next : ∀ j < period, thueMorse (i + j + 1) = !(thueMorse (i + j)) := by
    intro j before
    by_cases even : (i + j) % 2 = 0
    · exact tm_pair (i + j) even
    · have shift := tm_pair (i + period + j) (by omega)
      have left : thueMorse (i + j + 1) = thueMorse (i + period + j + 1) := by
        simpa only [← Nat.add_assoc] using overlap (j + 1) (by omega)
      rw [left, overlap j (by omega)]
      exact shift
  have alternating : ∀ j ≤ period,
      thueMorse (i + j) = if j % 2 = 0 then thueMorse i else !(thueMorse i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro bound
      rw [← Nat.add_assoc i j 1, next j (by omega), ih (by omega)]
      by_cases e : j % 2 = 0
      · simp [e, show (j + 1) % 2 ≠ 0 by omega]
      · simp [e, show (j + 1) % 2 = 0 by omega]
  have repeated : thueMorse i = thueMorse (i + period) := by
    simpa using overlap 0 (by omega)
  rw [alternating period (by omega)] at repeated
  simp [odd] at repeated

private theorem even_overlap_descends {i period : Nat} (even : period % 2 = 0)
    (overlap : HasOverlap thueMorse i period) :
    HasOverlap thueMorse (i / 2) (period / 2) := by
  intro j bound
  have equal := overlap (2 * j) (by omega)
  by_cases phase : i % 2 = 0
  · rw [show i + 2 * j = 2 * (i / 2 + j) by omega,
      show i + period + 2 * j = 2 * (i / 2 + period / 2 + j) by omega,
      thueMorse_two_mul, thueMorse_two_mul] at equal
    exact equal
  · rw [show i + 2 * j = 2 * (i / 2 + j) + 1 by omega,
      show i + period + 2 * j = 2 * (i / 2 + period / 2 + j) + 1 by omega,
      thueMorse_two_mul_add_one, thueMorse_two_mul_add_one] at equal
    simpa using equal

private theorem thue_morse_overlap_free (period : Nat) :
    ∀ i : Nat, 0 < period → ¬ HasOverlap thueMorse i period := by
  induction period using Nat.strongRecOn with
  | ind period ih =>
    intro i positive overlap
    by_cases even : period % 2 = 0
    · exact ih (period / 2) (by omega) (i / 2) (by omega) (even_overlap_descends even overlap)
    · exact odd_excludes_overlap (by omega) overlap

private def tmVal (i : Nat) : Int := if thueMorse i then 1 else 0

private theorem tmVal_bounds (i : Nat) : 0 ≤ tmVal i ∧ tmVal i ≤ 1 := by
  cases h : thueMorse i <;> simp [tmVal, h]

/-- The differences of adjacent Thue–Morse bits, shifted into {0,1,2}. -/
private def ternarySource (i : Nat) : Letter :=
  ⟨(tmVal (i + 1) - tmVal i + 1).toNat, by
    have := tmVal_bounds i
    have := tmVal_bounds (i + 1)
    omega⟩

private theorem equal_differences {a b : Nat} (same : ternarySource a = ternarySource b) :
    tmVal (a + 1) - tmVal a = tmVal (b + 1) - tmVal b := by
  have values := congrArg Fin.val same
  change (tmVal (a + 1) - tmVal a + 1).toNat = (tmVal (b + 1) - tmVal b + 1).toNat at values
  have := tmVal_bounds a
  have := tmVal_bounds (a + 1)
  have := tmVal_bounds b
  have := tmVal_bounds (b + 1)
  omega

private theorem ternary_source_squarefree : Squarefree ternarySource := by
  intro i h positive
  by_cases found : ∃ j : Fin h, ternarySource (i + j.val) ≠ ternarySource (i + h + j.val)
  · obtain ⟨j, diff⟩ := found
    exact ⟨j.val, j.isLt, diff⟩
  · exfalso
    have matching : ∀ j < h, ternarySource (i + j) = ternarySource (i + h + j) := by
      intro j inside
      by_cases same : ternarySource (i + j) = ternarySource (i + h + j)
      · exact same
      · exact False.elim (found ⟨⟨j, inside⟩, same⟩)
    have constant : ∀ j ≤ h, tmVal (i + h + j) - tmVal (i + j) = tmVal (i + h) - tmVal i := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro bound
        have local_eq := equal_differences (matching j (by omega))
        simp only [← Nat.add_assoc]
        have carried := ih (by omega)
        omega
    have endpoints := constant h (by omega)
    have startBounds := tmVal_bounds i
    have lastBounds := tmVal_bounds (i + h + h)
    have zero_shift : tmVal (i + h) - tmVal i = 0 := by omega
    apply thue_morse_overlap_free h i positive
    intro j bound
    have values : tmVal (i + j) = tmVal (i + h + j) := by
      have at_j := constant j bound
      omega
    cases l : thueMorse (i + j) <;> cases r : thueMorse (i + h + j) <;>
      simp [tmVal, l, r] at values ⊢

/-- There is a one-sided infinite binary word whose adjacent length-`h` factors
have distinct ordered Cartesian trees for every start and every `h ≥ 4`. -/
theorem shibata_binary_witness :
    ∃ word : Nat → Bool, ∀ i h : Nat, 4 ≤ h → window word i h ≠ window word (i + h) h := by
  refine ⟨encode ternarySource, fun i h large => ?_⟩
  simpa only [scanWindow, scanShape_eq_shape, window] using
    avoids_cartesian_squares ternary_source_squarefree i h large

end CartesianCode
