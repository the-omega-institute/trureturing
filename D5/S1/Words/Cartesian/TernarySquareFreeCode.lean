/- GID: D5/S1/Words/Cartesian/TernarySquareFreeCode
   generality: I
   mirror-B: D5/B/S1/Words/Cartesian/TernarySquareFreeCode
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: A six-letter ternary code avoids Cartesian-tree squares of half-length at least three. -/

/-
admission_basis: escape-witness
code_injective | content | code_injective
universal_width_six | content | avoids_matching_records
shibata_ternary_witness | content | ternary_source_squarefree
-/

import D5.S1.Words.Complexity.ThueMorseReducedAbelianOdd

/-!
# Ternary Cartesian-tree square avoidance

The ordered alphabet is `Fin 3`. The code sends the three source letters to
`000101`, `000221`, and `022211`. Equal leftmost-minimum Cartesian trees
give equal last-minimum tests on corresponding intervals. Five-letter tests
recover phase, and six-letter tests recover source letters at that phase.

Taking successive differences of Thue–Morse bits and shifting by one supplies
a square-free source. Its encoding gives an infinite word for the ternary entry
at half-length three in Shibata, Mieno, Köppl and Inenaga,
*Relaxation of Square-Freeness* (arXiv:2607.00674v2).
-/

set_option autoImplicit false
set_option Elab.async false

namespace D5.S1.Words.Cartesian.TernarySquareFreeCode

abbrev Letter := Fin 3
abbrev Word := Nat → Letter

/-- Leftmost minimum at offset `r` in the length-`n` window at `i`. -/
private def LeftmostMin (x : Word) (i n r : Nat) : Prop :=
  r < n ∧ ∀ k < n, (x (i + r)).val ≤ (x (i + k)).val ∧
    (k < r → (x (i + r)).val < (x (i + k)).val)

inductive Shape where
  | empty
  | node (left right : Shape)
deriving DecidableEq

def Shape.size : Shape → Nat
  | .empty => 0
  | .node left right => left.size + 1 + right.size

/-- An ordered tree shape is realized when its inorder root is the leftmost
minimum and both subtrees realize the corresponding subintervals. -/
private def Realizes (x : Word) (i : Nat) : Shape → Prop
  | .empty => True
  | .node left right =>
    LeftmostMin x i (left.size + 1 + right.size) left.size ∧
      Realizes x i left ∧ Realizes x (i + left.size + 1) right

/-- The last position of the closed interval `[u,v]` is its leftmost minimum. -/
private def Record (x : Word) (i u v : Nat) : Prop :=
  ∀ k, u ≤ k → k < v → (x (i + v)).val < (x (i + k)).val

private def RecordsMatch (x : Word) (i j n : Nat) : Prop :=
  ∀ u v, u ≤ v → v < n → (Record x i u v ↔ Record x j u v)

private theorem records_of_shape (x : Word) (t : Shape) (i j : Nat)
    (hi : Realizes x i t) (hj : Realizes x j t) :
    RecordsMatch x i j t.size := by
  induction t generalizing i j with
  | empty => intro u v huv hv; simp [Shape.size] at hv
  | node left right ihLeft ihRight =>
    rcases hi with ⟨rootI, leftI, rightI⟩
    rcases hj with ⟨rootJ, leftJ, rightJ⟩
    intro u v huv hv
    simp only [Shape.size] at hv
    by_cases before : v < left.size
    · exact ihLeft i j leftI leftJ u v huv before
    by_cases after : left.size < u
    · have h := ihRight (i + left.size + 1) (j + left.size + 1) rightI rightJ
        (u - (left.size + 1)) (v - (left.size + 1)) (by omega) (by omega)
      have translate (a : Nat) :
          Record x a u v ↔ Record x (a + left.size + 1)
            (u - (left.size + 1)) (v - (left.size + 1)) := by
        unfold Record
        constructor
        · intro hm k hk hvk
          have h' := hm (k + (left.size + 1)) (by omega) (by omega)
          rwa [show a + v = a + left.size + 1 + (v - (left.size + 1)) by omega,
            show a + (k + (left.size + 1)) = a + left.size + 1 + k by omega] at h'
        · intro hm k hk hvk
          have h' := hm (k - (left.size + 1)) (by omega) (by omega)
          rwa [show a + left.size + 1 + (v - (left.size + 1)) = a + v by omega,
            show a + left.size + 1 + (k - (left.size + 1)) = a + k by omega] at h'
      exact (translate i).trans (h.trans (translate j).symm)
    · by_cases atRoot : v = left.size
      · subst v
        have at_root (a : Nat) (root : LeftmostMin x a
            (left.size + 1 + right.size) left.size) : Record x a u left.size := by
          intro k _ hk
          exact (root.2 k (by omega)).2 hk
        exact iff_of_true (at_root i rootI) (at_root j rootJ)
      · have past_root (a : Nat) (root : LeftmostMin x a
            (left.size + 1 + right.size) left.size) : ¬ Record x a u v := by
          intro rec
          have le := (root.2 v hv).1
          have lt := rec left.size (by omega) (by omega)
          omega
        exact iff_of_false (past_root i rootI) (past_root j rootJ)

private def recordBit (x : Word) (i u v : Nat) : Bool :=
  (List.range (v - u)).all (fun k => (x (i + v)).val < (x (i + u + k)).val)

private theorem recordBit_iff (x : Word) (i u v : Nat) :
    recordBit x i u v = true ↔ Record x i u v := by
  simp only [recordBit, List.all_eq_true, List.mem_range, decide_eq_true_eq, Record]
  constructor
  · intro h k hk hv
    simpa [show i + u + (k - u) = i + k by omega] using h (k - u) (by omega)
  · intro h k hk
    simpa [Nat.add_assoc] using h (u + k) (by omega) (by omega)

private def signature (x : Word) (i n : Nat) : List (List Bool) :=
  (List.range n).map (fun v => (List.range v).map (fun u => recordBit x i u v))

private theorem signature_match {x : Word} {i j h : Nat}
    (eq : RecordsMatch x i j h) (offset n : Nat) (fit : offset + n ≤ h) :
    signature x (i + offset) n = signature x (j + offset) n := by
  unfold signature
  apply List.map_congr_left
  intro v hv
  apply List.map_congr_left
  intro u hu
  simp only [List.mem_range] at hv hu
  have record_shift (a : Nat) :
      Record x (a + offset) u v ↔ Record x a (offset + u) (offset + v) := by
    unfold Record
    constructor
    · intro hr k hk hkv
      have h := hr (k - offset) (by omega) (by omega)
      rwa [show a + offset + v = a + (offset + v) by omega,
        show a + offset + (k - offset) = a + k by omega] at h
    · intro hr k hk hkv
      simpa only [Nat.add_assoc] using hr (offset + k) (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [recordBit_iff, recordBit_iff, record_shift, record_shift]
  exact eq (offset + u) (offset + v) (by omega) (by omega)

/-- A six-letter uniform code on the ordered alphabet `0 < 1 < 2`. -/
def code : Letter → Fin 6 → Letter
  | 0 => fun p => [0, 0, 0, 1, 0, 1][p.val]?.getD 0
  | 1 => fun p => [0, 0, 0, 2, 2, 1][p.val]?.getD 0
  | _ => fun p => [0, 2, 2, 2, 1, 1][p.val]?.getD 0

/-- Concatenate the codewords of an infinite ternary source, starting at phase zero. -/
def encode (source : Word) (i : Nat) : Letter :=
  code (source (i / 6)) ⟨i % 6, by omega⟩

/-- Every pair of adjacent nonempty factors of the same length differs at some offset. -/
def Squarefree (s : Word) : Prop :=
  ∀ i h : Nat, 0 < h → ∃ j : Nat, j < h ∧ s (i + j) ≠ s (i + h + j)

private def fromBlocks (letters : List Letter) (p n : Nat) : List (List Bool) :=
  signature (encode (fun k => letters[k]?.getD 0)) p n

private def observed (p : Fin 6) (a b : Letter) : Letter := if p = 5 then b else a

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
private theorem phase_of_signature : ∀ (p q : Fin 6) (a b c d : Letter),
    fromBlocks [a, b] p.val 5 = fromBlocks [c, d] q.val 5 → p = q := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
private theorem letter_of_signature : ∀ (p : Fin 6) (a b c d : Letter),
    fromBlocks [a, b] p.val 6 = fromBlocks [c, d] p.val 6 →
      observed p a b = observed p c d := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
private theorem short_exclusion : ∀ (p : Fin 6) (h : Fin 2) (a b c : Letter),
    a ≠ b →
    fromBlocks [a, b, c] p.val (h.val + 3) ≠
      fromBlocks [a, b, c] (p.val + (h.val + 3)) (h.val + 3) := by
  decide

private theorem locally_encode (s : Word) (u : List Letter) (i p n : Nat)
    (bound : i % 6 + p + n ≤ 6 * u.length)
    (letters : ∀ k < u.length, u[k]?.getD 0 = s (i / 6 + k)) :
    signature (encode s) (i + p) n = fromBlocks u (i % 6 + p) n := by
  have pointwise (k : Nat) (hk : k < n) :
      encode s (i + p + k) = encode (fun j => u[j]?.getD 0) (i % 6 + p + k) := by
    have index_bound : (i % 6 + p + k) / 6 < u.length := by omega
    have div_eq : (i + p + k) / 6 = i / 6 + (i % 6 + p + k) / 6 := by omega
    have mod_eq : (i + p + k) % 6 = (i % 6 + p + k) % 6 := by omega
    simp only [encode, div_eq, mod_eq, letters _ index_bound]
  unfold signature fromBlocks
  apply List.map_congr_left
  intro v hv
  apply List.map_congr_left
  intro a ha
  unfold recordBit
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hv ha ⊢
  have each (k : Nat) (hk : k < v - a) :
      encode s (i + p + a + k) =
        encode (fun j => u[j]?.getD 0) (i % 6 + p + a + k) := by
    rw [Nat.add_assoc (i + p) a k, pointwise (a+k) (by omega), ← Nat.add_assoc (i % 6+p) a k]
  rw [pointwise v hv]
  exact forall_congr' (fun k => imp_congr_right fun hk => by rw [each k hk])

private theorem pair_window (s : Word) (i n : Nat) (hn : n ≤ 6) :
    signature (encode s) i n = fromBlocks [s (i / 6), s (i / 6 + 1)] (i % 6) n := by
  simpa using locally_encode s [s (i / 6), s (i / 6 + 1)] i 0 n (by simp; omega)
    (by
      intro k hk
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> rfl)

private theorem triple_window (s : Word) (i p n : Nat) (bound : i % 6+p+n ≤ 18) :
    signature (encode s) (i + p) n =
      fromBlocks [s (i / 6), s (i / 6 + 1), s (i / 6 + 2)] (i % 6 + p) n := by
  apply locally_encode
  · exact bound
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
    rcases this with rfl | rfl | rfl <;> rfl

private theorem different_neighbors {s : Word} (free : Squarefree s) (i : Nat) :
    s i ≠ s (i + 1) := by
  obtain ⟨j, hj, hd⟩ := free i 1 (by omega)
  have : j = 0 := by omega
  simpa [this] using hd

private theorem avoids_matching_records {s : Word} (free : Squarefree s)
    (i h : Nat) (large : 3 ≤ h) : ¬ RecordsMatch (encode s) i (i + h) h := by
  intro equal
  let phase : Fin 6 := ⟨i % 6, by omega⟩
  by_cases long : 5 ≤ h
  · have firstFive := signature_match equal 0 5 (by omega)
    simp only [Nat.add_zero, pair_window s _ 5 (by decide)] at firstFive
    let secondPhase : Fin 6 := ⟨(i + h) % 6, by omega⟩
    have phase_eq : phase = secondPhase := phase_of_signature phase secondPhase
      (s (i / 6)) (s (i / 6 + 1)) (s ((i + h) / 6)) (s ((i + h) / 6 + 1)) firstFive
    have mods : i % 6 = (i + h) % 6 := congrArg Fin.val phase_eq
    let k := h / 6
    let shift : Nat := if phase = 5 then 1 else 0
    obtain ⟨j, hj, mismatch⟩ := free (i / 6 + shift) k (by dsimp [k]; omega)
    have enough : 6 * j + 6 ≤ h := by dsimp [k] at hj; omega
    have six := signature_match equal (6 * j) 6 enough
    rw [pair_window s _ 6 (by decide), pair_window s _ 6 (by decide)] at six
    have p1 : (i + 6 * j) % 6 = phase.val := by dsimp [phase]; omega
    have p2 : (i + h + 6 * j) % 6 = phase.val := by dsimp [phase]; omega
    rw [p1, p2] at six
    have same := letter_of_signature phase _ _ _ _ six
    have idx1 : (i + 6 * j) / 6 = i / 6 + j := by omega
    have idx2 : (i + h + 6 * j) / 6 = i / 6 + k + j := by dsimp [k]; omega
    rw [idx1, idx2] at same
    apply mismatch
    by_cases last : phase = 5
    · simp [observed, last] at same
      simpa [shift, last, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using same
    · simp [observed, last] at same
      simpa [shift, last] using same
  · have whole := signature_match equal 0 h (by omega)
    simp only [Nat.add_zero] at whole
    have aligned : signature (encode s) (i + 0) h = signature (encode s) (i + h) h := by
      simpa using whole
    rw [triple_window s i 0 h (by omega), triple_window s i h h (by omega)] at aligned
    let half : Fin 2 := ⟨h - 3, by omega⟩
    have half_eq : half.val + 3 = h := by dsimp [half]; omega
    have exclusion := short_exclusion phase half
      (s (i / 6)) (s (i / 6 + 1)) (s (i / 6 + 2)) (different_neighbors free (i / 6))
    apply exclusion
    simpa only [half_eq, Nat.add_zero] using aligned

/-- The three six-letter codewords are distinct. -/
theorem code_injective : ∀ a b : Letter, code a = code b → a = b := by
  intro a b eq
  have distinguish : ∀ (a b : Letter), code a 1 = code b 1 →
      code a 3 = code b 3 → a = b := by decide
  exact distinguish a b (congrFun eq 1) (congrFun eq 3)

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

/-- The leftmost minimum of the first `last + 1` letters in the window. -/
private def minIndex (x : Word) (i : Nat) : Nat → Nat
  | 0 => 0
  | last + 1 =>
    let r := minIndex x i last
    if (x (i + (last + 1))).val < (x (i + r)).val then last + 1 else r

private theorem minIndex_spec (x : Word) (i last : Nat) :
    LeftmostMin x i (last + 1) (minIndex x i last) := by
  induction last with
  | zero =>
    refine ⟨by simp [minIndex], ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    simp [minIndex]
  | succ last ih =>
    simp only [minIndex]
    split
    next h =>
      refine ⟨by omega, ?_⟩
      intro k hk
      by_cases prev : k < last + 1
      · have le := (ih.2 k prev).1
        exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le h le), fun _ => Nat.lt_of_lt_of_le h le⟩
      · have : k = last + 1 := by omega
        subst k
        simp
    next h =>
      refine ⟨by have := ih.1; omega, ?_⟩
      intro k hk
      by_cases prev : k < last + 1
      · exact ih.2 k prev
      · have : k = last + 1 := by omega
        subst k
        refine ⟨by omega, ?_⟩
        have := ih.1
        omega

/-- Split at the leftmost minimum, recursively retaining the ordered subtrees. -/
def cartesian (x : Word) (i n : Nat) : Shape :=
  match n with
  | 0 => .empty
  | last + 1 =>
    let r := minIndex x i last
    have _hr := (minIndex_spec x i last).1
    .node (cartesian x i r) (cartesian x (i + r + 1) (last - r))
termination_by n
decreasing_by all_goals dsimp [r]; omega

private theorem cartesian_spec (x : Word) (i n : Nat) :
    (cartesian x i n).size = n ∧ Realizes x i (cartesian x i n) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => simp [cartesian, Shape.size, Realizes]
    | succ last =>
      let r := minIndex x i last
      have root : LeftmostMin x i (last + 1) r := minIndex_spec x i last
      have hr : r < last + 1 := root.1
      have ⟨leftSize, left⟩ := ih r hr i
      have ⟨rightSize, right⟩ := ih (last - r) (by omega) (i + r + 1)
      rw [cartesian]
      change (Shape.node (cartesian x i r) (cartesian x (i + r + 1) (last - r))).size =
        last + 1 ∧ Realizes x i (.node (cartesian x i r) (cartesian x (i + r + 1) (last - r)))
      simp only [Shape.size, Realizes, leftSize, rightSize]
      have sizeEq : r + 1 + (last - r) = last + 1 := by omega
      exact ⟨sizeEq, sizeEq.symm ▸ root, left, right⟩

/-- Every square-free ternary source gives different ordered Cartesian trees on
adjacent factors of every half-length at least three. -/
theorem universal_width_six :
    ∀ s : Word, Squarefree s → ∀ i h : Nat, 3 ≤ h →
      cartesian (encode s) i h ≠ cartesian (encode s) (i + h) h := by
  intro s free i h large equal
  obtain ⟨size, left⟩ := cartesian_spec (encode s) i h
  have right := (cartesian_spec (encode s) (i + h) h).2
  rw [← equal] at right
  apply avoids_matching_records free i h large
  simpa only [size] using records_of_shape _ _ _ _ left right

/-- A square-free ternary source from successive Thue–Morse differences. -/
def squarefreeSource : {s : Word // Squarefree s} :=
  ⟨ternarySource, ternary_source_squarefree⟩

/-- The ternary entry at minimum half-length three has an infinite witness. -/
theorem shibata_ternary_witness :
    ∃ x : Nat → Fin 3, ∀ i h : Nat, 3 ≤ h →
      cartesian x i h ≠ cartesian x (i + h) h :=
  ⟨encode squarefreeSource.val, universal_width_six squarefreeSource.val squarefreeSource.property⟩

end D5.S1.Words.Cartesian.TernarySquareFreeCode
