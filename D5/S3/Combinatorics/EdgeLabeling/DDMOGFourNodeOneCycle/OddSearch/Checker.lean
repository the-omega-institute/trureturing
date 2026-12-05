/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/OddSearch/Checker
   generality: G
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
def splitsOfRest (n a : ℕ) (rest : List ℕ) : List Split :=
  rest.sublists.filterMap fun p =>
    let q := rest.filter fun x => !p.contains x
    bif shiftedSum n (a :: p) == shiftedSum n q then some ⟨a :: p, q⟩ else none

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
