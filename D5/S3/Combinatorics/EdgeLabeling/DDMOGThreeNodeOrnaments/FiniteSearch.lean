/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiniteSearch
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiniteSearch
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiniteSearch.exists_nonzero_signedSum
   digest: Complete rejection of balanced eleven-offset cycles for the two remaining magnitude sets. -/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Int.Basic

/-! Complete finite rejection of the remaining eleven-vertex ornament. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiniteSearch

private def stepWeight (predecessor successor : Nat) : Int :=
  (predecessor : Int) - (successor : Int)

private def pathWeights (a b : Nat) : List Nat → List (Nat × Int)
  | [] => []
  | c :: rest => (b, stepWeight a c) :: pathWeights b c rest

/-- Pairs of an offset and its predecessor-minus-successor weight. The two appended
offsets close the cycle, so the traversal starts at the second offset and ends at the first. -/
def weights : List Nat → List (Nat × Int)
  | a :: b :: rest => pathWeights a b (rest ++ [a, b])
  | [a] => [(a, 0)]
  | [] => []

/-- The exact difference between the attachment-label sums at magnitude `m`. -/
def signedSum (cycle : List Nat) (m : Nat) : Int :=
  ((weights cycle).map fun entry =>
    if entry.2.natAbs = m then entry.2.sign * (4 + (entry.1 : Int)) else 0).sum

private theorem pathWeights_append_triple (a b : Nat) (rest : List Nat) (x y z : Nat) :
    pathWeights a b (rest ++ [x, y, z]) =
      pathWeights a b (rest ++ [x, y]) ++ [(y, stepWeight x z)] := by
  induction rest generalizing a b with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, pathWeights, ih]

private theorem weights_move_head (a : Nat) (tail : List Nat) :
    (weights (a :: tail)).Perm (weights (tail ++ [a])) := by
  cases tail with
  | nil => rfl
  | cons b tail =>
    cases tail with
    | nil => exact List.Perm.swap _ _ []
    | cons c rest =>
      change ((b, stepWeight a c) :: pathWeights b c (rest ++ [a, b])).Perm
        (pathWeights b c ((rest ++ [a]) ++ [b, c]))
      rw [List.append_assoc]
      change ((b, stepWeight a c) :: pathWeights b c (rest ++ [a, b])).Perm
        (pathWeights b c (rest ++ [a, b, c]))
      rw [pathWeights_append_triple]
      exact (List.perm_append_singleton _ _).symm

/-- Changing the starting offset preserves every weighted offset, including its sign. -/
private theorem weights_rotate (left right : List Nat) :
    (weights (left ++ right)).Perm (weights (right ++ left)) := by
  induction left generalizing right with
  | nil => simp
  | cons a left ih =>
    calc
      (weights ((a :: left) ++ right)).Perm (weights ((left ++ right) ++ [a])) :=
        weights_move_head a (left ++ right)
      (weights ((left ++ right) ++ [a])).Perm (weights ((right ++ [a]) ++ left)) := by
        rw [List.append_assoc left]
        exact ih (right ++ [a])
      (weights ((right ++ [a]) ++ left)).Perm (weights (right ++ a :: left)) := by
        rw [List.append_assoc]
        rfl

private def distance (a b : Nat) : Nat := (a - b) + (b - a)

private theorem distance_eq (a b : Nat) : distance a b = (stepWeight a b).natAbs := by
  unfold distance stepWeight
  omega

private def canClose (allowed : List Nat) (first second : Nat) (next : Nat) : Nat → Bool
  | 0 => allowed.contains (distance next second)
  | 1 => allowed.contains (distance next first)
  | _ + 2 => true

private theorem canClose_of_path (allowed : List Nat) (first second a b c : Nat)
    (rest : List Nat)
    (h : ∀ e ∈ pathWeights a b ((c :: rest) ++ [first, second]), e.2.natAbs ∈ allowed) :
    canClose allowed first second c rest.length = true := by
  cases rest with
  | nil =>
    rw [List.length_nil, canClose, distance_eq, List.contains_iff_mem]
    exact h (first, stepWeight c second) (by simp [pathWeights])
  | cons d rest =>
    cases rest with
    | nil =>
      change allowed.contains (distance c first) = true
      rw [distance_eq, List.contains_iff_mem]
      exact h (d, stepWeight c first) (by simp [pathWeights])
    | cons _ _ => rfl

/-- Extend the path by an unused offset at an allowed distance from two places
back. Test each closing distance as soon as its last offset is chosen. -/
private def extend (allowed : List Nat) (first second : Nat) :
    Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, a, b, _ =>
    bif allowed.contains (distance a first) &&
        allowed.contains (distance b second) then [[]] else []
  | fuel + 1, a, b, remaining =>
    remaining.flatMap fun c =>
      bif allowed.contains (distance a c) && canClose allowed first second c fuel then
        (extend allowed first second fuel b c (remaining.erase c)).map (c :: ·)
      else []

-- Induction on the suffix recovers its next offset from the remaining
-- permutation and justifies all tests from its cyclic weights.
private theorem mem_extend (allowed : List Nat) (first second : Nat)
    (rest remaining : List Nat) (a b : Nat) (hperm : rest.Perm remaining)
    (hallowed : ∀ e ∈ pathWeights a b (rest ++ [first, second]), e.2.natAbs ∈ allowed) :
    rest ∈ extend allowed first second rest.length a b remaining := by
  induction rest generalizing remaining a b with
  | nil =>
    have ha : allowed.contains (distance a first) = true := by
      rw [distance_eq, List.contains_iff_mem]
      exact hallowed (b, stepWeight a first) (by simp [pathWeights])
    have hb : allowed.contains (distance b second) = true := by
      rw [distance_eq, List.contains_iff_mem]
      exact hallowed (first, stepWeight b second) (by simp [pathWeights])
    simp only [List.length_nil, extend, ha, hb, Bool.and_self, Bool.cond_true,
      List.mem_cons, true_or]
  | cons c rest ih =>
    obtain ⟨hc, hrest⟩ := List.cons_perm_iff_perm_erase.mp hperm
    have hadmit : allowed.contains (distance a c) = true := by
      rw [distance_eq, List.contains_iff_mem]
      exact hallowed (b, stepWeight a c) (by simp [pathWeights])
    have htail (e) (he : e ∈ pathWeights b c (rest ++ [first, second])) :
        e.2.natAbs ∈ allowed :=
      hallowed e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons, extend, List.mem_flatMap]
    refine ⟨c, hc, ?_⟩
    have hclose := canClose_of_path allowed first second a b c rest hallowed
    simp only [hadmit, hclose, Bool.and_self, Bool.cond_true]
    exact List.mem_map.mpr ⟨rest, ih _ _ _ hrest htail, rfl⟩

private def seconds : List Nat := List.range' 2 10

/-- Candidate cycles starting with offset 1 and a given second offset in 2 through 11,
with all magnitudes in `allowed`. The concrete check uses every second offset. -/
private def cyclesWithSecond (allowed : List Nat) (second : Nat) : List (List Nat) :=
  (extend allowed 1 second 9 1 second (seconds.erase second)).map (1 :: second :: ·)

private theorem mem_cyclesWithSecond (allowed : List Nat) (second : Nat) (rest : List Nat)
    (hperm : (second :: rest).Perm seconds)
    (hallowed : ∀ e ∈ weights (1 :: second :: rest), e.2.natAbs ∈ allowed) :
    (1 :: second :: rest) ∈ cyclesWithSecond allowed second := by
  have hlen := hperm.length_eq
  have hlen' : rest.length = 9 := by simpa [seconds, Nat.succ_inj] using hlen
  have h := mem_extend allowed 1 second rest (seconds.erase second) 1 second
    (List.cons_perm_iff_perm_erase.mp hperm).2 hallowed
  rw [hlen'] at h
  exact List.mem_map.mpr ⟨rest, h, rfl⟩

private def balanced (cycle allowed : List Nat) : Bool :=
  allowed.all fun m => signedSum cycle m == 0

private def hasWitness (allowed : List Nat) : Bool :=
  seconds.any fun second => (cyclesWithSecond allowed second).any fun cycle =>
    balanced cycle allowed

-- These closed checks use kernel reduction of the explicit list search.
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the full generated search tree.
set_option maxRecDepth 4096 in
private theorem check123 : hasWitness [1, 2, 3] = false := by decide +kernel

set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the full generated search tree.
set_option maxRecDepth 4096 in
private theorem check134 : hasWitness [1, 3, 4] = false := by decide +kernel

/-- A cyclic ordering of offsets 1 through 11 using only the listed magnitudes
has a nonzero signed attachment-label sum at one of those magnitudes. -/
theorem exists_nonzero_signedSum (cycle magnitudes : List Nat)
    (hcycle : cycle.Perm (List.range' 1 11))
    (hmagnitudes : magnitudes = [1, 2, 3] ∨ magnitudes = [1, 3, 4])
    (hweights : ∀ e ∈ weights cycle, e.2.natAbs ∈ magnitudes) :
    ∃ m ∈ magnitudes, signedSum cycle m ≠ 0 := by
  have hfirst : 1 ∈ cycle := hcycle.mem_iff.mpr (by decide)
  obtain ⟨left, right, rfl, _⟩ := List.eq_append_cons_of_mem hfirst
  have hrotated : (1 :: (right ++ left)).Perm (1 :: seconds) :=
    List.perm_append_comm.trans hcycle
  have htail := hrotated.cons_inv
  cases hr : right ++ left with
  | nil =>
    rw [hr] at htail
    have := htail.length_eq
    simp [seconds] at this
  | cons second rest =>
    rw [hr] at htail
    have hsecond : second ∈ seconds := htail.mem_iff.mp (by simp)
    have hw := weights_rotate left (1 :: right)
    change (weights (left ++ 1 :: right)).Perm (weights (1 :: (right ++ left))) at hw
    rw [hr] at hw
    have hmem := mem_cyclesWithSecond magnitudes second rest htail
      (fun e he => hweights e (hw.mem_iff.mpr he))
    have hcheck : hasWitness magnitudes = false := by
      rcases hmagnitudes with rfl | rfl
      · exact check123
      · exact check134
    have hreject := List.any_eq_false.mp hcheck second hsecond
    have hbal := Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr hreject) _ hmem)
    obtain ⟨m, hm, hnonzero⟩ := List.all_eq_false.mp hbal
    have heq : signedSum (left ++ 1 :: right) m =
        signedSum (1 :: second :: rest) m := (hw.map _).sum_eq
    exact ⟨m, hm, by simpa [heq] using hnonzero⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiniteSearch
