/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Checker
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle.oneCycle_fourNode_length_ge_fifteen; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Certificate13.check13_5
   digest: Executable search over balanced groups, signed magnitudes and cycle traces. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments
import Mathlib.Data.List.Sublists

/-! Finite search for the remaining odd lengths in the single-cycle case.
The search first partitions the offsets into balanced sign classes. With a signed
magnitude assigned to each class, a predecessor and a current offset determine
the successor. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch

structure Split where
  plus : List ℕ
  minus : List ℕ

def Split.points (s : Split) : List ℕ := s.plus ++ s.minus

def Split.imbalance (s : Split) : ℤ :=
  (s.plus.length : ℤ) - s.minus.length

def shiftedSum (n : ℕ) (xs : List ℕ) : ℕ := xs.sum + n * xs.length

-- The positive side contains the least offset of the group.
private def splitEnumeration (n a : ℕ) (rest : List ℕ) : List Split :=
  rest.sublists.filterMap fun p =>
    let q := rest.filter fun x => !p.contains x
    bif shiftedSum n (a :: p) == shiftedSum n q then some ⟨a :: p, q⟩ else none

private theorem split_complement_perm (xs p : List ℕ) (uniq : xs.Nodup) (sub : p.Sublist xs) :
    (p ++ xs.filter (fun x => !p.contains x)).Perm xs := by
  have nd : (p ++ xs.filter (fun x => !p.contains x)).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨uniq.sublist sub, uniq.filter _, by
      intro x hx y other same
      subst y
      simp [hx] at other⟩
  apply (List.perm_ext_iff_of_nodup nd uniq).mpr
  intro x
  by_cases h : x ∈ p
  · simp [h, sub.subset h]
  · simp [h]

-- A balanced split satisfies two times the positive tail sum plus the anchor
-- weight equals the total tail sum. Filter by this equality before building
-- the complementary list. Duplicate labels retain the general enumeration.
def splitsOfRest (n a : ℕ) (xs : List ℕ) : List Split :=
  if xs.Nodup then
    let total := shiftedSum n xs
    let head := n+a
    if (head+total)%2 != 0 then [] else
      xs.sublists.filterMap fun p =>
        if head+2*shiftedSum n p == total then some ⟨a :: p, xs.filter fun x => !p.contains x⟩ else none
  else splitEnumeration n a xs

/-- The faster enumeration returns exactly the original ordered list of splits. -/
theorem splitsOfRest_eq (n a : ℕ) (xs : List ℕ) :
    splitsOfRest n a xs = xs.sublists.filterMap (fun p =>
      let q := xs.filter fun x => !p.contains x
      bif shiftedSum n (a :: p) == shiftedSum n q then some ⟨a :: p, q⟩ else none) := by
  unfold splitsOfRest
  split
  · rename_i uniq
    have eq (p : List ℕ) (hp : p ∈ xs.sublists) :
        shiftedSum n p + shiftedSum n (xs.filter fun x => !p.contains x) = shiftedSum n xs := by
      have perm := split_complement_perm xs p uniq (List.mem_sublists.mp hp)
      have sm := perm.sum_eq
      have len := perm.length_eq
      simp only [List.sum_append] at sm
      simp only [List.length_append] at len
      simp only [shiftedSum, ← len, Nat.mul_add, ← sm]
      omega
    have head (p : List ℕ) : shiftedSum n (a :: p) = n + a + shiftedSum n p := by
      simp [shiftedSum, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    dsimp only
    split
    · rename_i parity
      symm
      apply List.filterMap_eq_nil_iff.mpr
      intro p hp
      have := eq p hp
      simp only [Bool.cond_eq_ite, beq_iff_eq, head]
      have impossible : n+a+shiftedSum n p ≠ shiftedSum n (List.filter (fun x => !p.contains x) xs) := by
        have odd : (n+a+shiftedSum n xs)%2 ≠ 0 := by simpa using parity
        omega
      simp only [impossible, ite_false]
    · apply List.filterMap_congr
      intro p hp
      have := eq p hp
      simp only [Bool.cond_eq_ite, beq_iff_eq, head]
      by_cases h : n+a+2*shiftedSum n p = shiftedSum n xs
      · have hz : n+a+shiftedSum n p = shiftedSum n (List.filter (fun x => !p.contains x) xs) := by omega
        simp only [h, hz, ite_true]
      · have hz : n+a+shiftedSum n p ≠ shiftedSum n (List.filter (fun x => !p.contains x) xs) := by omega
        simp only [h, hz, ite_false]
  · rfl

-- Choose the complete class before assigning signs.
def splits (n maxSize a : ℕ) (later : List ℕ) : List Split :=
  (List.range' 2 (maxSize - 2)).flatMap fun size =>
    (later.sublistsLen size).flatMap (splitsOfRest n a)

def offsets (L : ℕ) : List ℕ := List.range' 1 L

def splitTable (n L : ℕ) : List (List Split) :=
  (offsets L).map fun a => splits n (L - 9) a ((offsets L).drop a)

def covers (table : List (List Split)) : ℕ → List ℕ → List (List Split)
  | 0, unused => if unused.isEmpty then [[]] else []
  | _ + 1, [] => []
  | fuel + 1, a :: later =>
    (table[a - 1]?.getD []).flatMap fun s =>
      if s.points.all (a :: later).contains then
        (covers table fuel (later.filter fun x => !s.points.contains x)).map (s :: ·)
      else []

-- Search the covers directly, avoiding an intermediate list of full covers.
def coverAny (table : List (List Split)) :
    ℕ → List ℕ → (List Split → Bool) → Bool
  | 0, unused, test => unused.isEmpty && test []
  | _ + 1, [], _ => false
  | fuel + 1, a :: later, test =>
    (table[a - 1]?.getD []).any fun s =>
      s.points.all (a :: later).contains &&
        coverAny table fuel (later.filter fun x => !s.points.contains x) (test ∘ (s :: ·))

def weightAt (assigned : List (Split × ℤ)) (b : ℕ) : ℤ :=
  match assigned with
  | [] => 0
  | (s, w) :: rest =>
    if s.plus.contains b then w
    else if s.minus.contains b then -w
    else weightAt rest b

-- The visited offsets enforce simplicity of the open path. Checking the two
-- closing edges would be an additional necessary condition, which is unnecessary here.
def trace (weight : ℕ → ℤ) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, a, b, unused =>
    let c := (a : ℤ) - weight b
    decide (0 < c) && unused.contains c.toNat &&
      trace weight fuel b c.toNat (unused.erase c.toNat)

def canTrace (L : ℕ) (assigned : List (Split × ℤ)) : Bool :=
  (List.range' 2 (L - 1)).any fun b =>
    trace (weightAt assigned) (L - 2) 1 b ((List.range' 2 (L - 1)).erase b)

def assign (L : ℕ) :
    List Split → List ℕ → List (Split × ℤ) → ℤ → Bool
  | [], _, assigned, total => (total == 0) && canTrace L assigned
  | s :: rest, available, assigned, total =>
    available.any fun k =>
      [((k : ℤ)), -(k : ℤ)].any fun w =>
        let next := total + s.imbalance * w
        (next == 0 || rest.any (fun t => t.imbalance != 0)) &&
          assign L rest (available.erase k) ((s, w) :: assigned) next

def hasWitness (n L : ℕ) : Bool :=
  coverAny (splitTable n L) 4 (offsets L) fun ss =>
    (ss.countP (fun s => s.imbalance != 0) != 1) && assign L ss (offsets n) [] 0

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
