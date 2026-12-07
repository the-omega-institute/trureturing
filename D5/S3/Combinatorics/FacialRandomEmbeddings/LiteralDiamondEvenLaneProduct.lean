/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondEvenLaneProduct
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondEvenLaneProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact joint marked-lane inventory multiplies over closed parity paths in the literal diamond chart. -/

import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs

namespace LiteralDiamondEvenLaneProduct

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def corner : Array Nat := #[21,4,17,10,1,20,19,14,23,12,3,16,9,22,7,18,11,2,15,6,5,0,13,8]

def stepIn (code i : Nat) : Nat :=
  corner[(Nat.xor i (2+(code / (2^(i/4))) % 2))]!

def goPort (code : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, len => (i,len)
  | d+1, i, len =>
    if i < 20 then goPort code d (stepIn code i) (len+1) else (i,len)

def path (code port : Nat) : Nat × Nat := goPort code 24 corner[port]! 1

def kind (code : Nat) : Nat :=
  let e := (path code 20).1
  if e < 22 then 2 else Nat.xor (e-22) (code/32)

def stepSeal (code ref id : Nat) : Nat :=
  let i := id % 24
  let j := id / 24
  let c := if j = 0 then code else ref
  let other := if j = 0 then ref else code
  if i < 20 then 24*j + stepIn c i
  else if i < 22 then 24*(1-j)+corner[22+Nat.xor (i-20) (other/32)]!
  else 24*(1-j)+corner[20+Nat.xor (i-22) (c/32)]!

def reach (code ref target : Nat) : Nat → Nat → Bool
  | 0, p => p == target
  | d+1, p => (p == target) || reach code ref target d (stepSeal code ref p)

def marks : List (Nat × Nat) :=
  [(21,1),(1,5),(23,9),(9,13),(11,17),(13,23)]

def owned (code ref : Nat) : Nat :=
  (marks.filter (fun (a,b) => reach code ref b 47 a)).length

def row (code : Nat) : Nat × Nat × Nat :=
  let k := kind code
  let l := (path code 20).2
  let r := (path code 21).2
  (owned code (if k == 0 then 0 else 16), l+r, 24+l-r)

def rawRows (k : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 64).filter (kind · == k)).map row

def reference : List (Nat × Nat × Nat) :=
  [(0,12,24),(0,12,24),(0,6,24),(0,6,24),(0,8,24),(0,9,21),(0,9,21),(0,9,27),(0,9,27),
   (1,12,20),(1,12,20),(1,12,18),(1,12,18),(1,12,18),
   (1,12,28),(1,12,28),(1,12,30),(1,12,30),(1,12,30),
   (2,12,20),(2,12,28),(3,12,18),(3,12,30)]

def rowKey (a : Nat × Nat × Nat) : Nat := a.1 * 10000 + a.2.1 * 100 + a.2.2

def insert (a : Nat × Nat × Nat) : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [a]
  | b :: bs => if rowKey a ≤ rowKey b then a :: b :: bs else b :: insert a bs

def histogram : List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | a :: as => insert a (histogram as)

theorem literalCensus :
    kind 0 = 0 ∧ kind 16 = 1 ∧
    histogram (rawRows 0) = histogram reference ∧
    histogram (rawRows 1) = histogram reference := by decide

theorem referenceReflection :
    histogram (reference.map fun (b,s,d) => (b,s,48-d)) = histogram reference := by decide

abbrev Row := Nat × Nat × Nat
def refl (r : Row) : Row := (r.1,r.2.1,48-r.2.2)

theorem permInsert (a : Row) (l : List Row) : (insert a l).Perm (a :: l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : rowKey a ≤ rowKey b
    · simp [insert,h]
    · rw [insert,ite_eq_right h]
      exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

theorem permHistogram (l : List Row) : (histogram l).Perm l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact (permInsert a (histogram l)).trans (List.Perm.cons a ih)

theorem rawPerm (k : Bool) : (rawRows (if k then 1 else 0)).Perm reference := by
  cases k
  · have z := literalCensus.2.2.1
    have h := permHistogram (rawRows 0)
    rw [z] at h
    exact h.symm.trans (permHistogram reference)
  · have z := literalCensus.2.2.2
    have h := permHistogram (rawRows 1)
    rw [z] at h
    exact h.symm.trans (permHistogram reference)

theorem reflectionPerm : (reference.map refl).Perm reference := by
  have z : histogram (reference.map refl) = histogram reference := referenceReflection
  have h := permHistogram (reference.map refl)
  rw [z] at h
  exact h.symm.trans (permHistogram reference)

variable {R : Type*} [CommSemiring R]

def rowWeight (f : Row → R) (k incoming : Bool) : R :=
  ((rawRows (if k then 1 else 0)).map (fun r => f (if incoming then refl r else r))).sum

def inventoryWeight (f : Row → R) : R := (reference.map f).sum

theorem rowWeight_eq (f : Row → R) (k incoming : Bool) :
    rowWeight f k incoming = inventoryWeight f := by
  unfold rowWeight inventoryWeight
  rw [((rawPerm k).map _).sum_eq]
  cases incoming
  · rfl
  · simpa [List.map_map, Function.comp_def] using (reflectionPerm.map f).sum_eq

/-- Sum literal local choices along a fixed parity word, retaining running lane. -/
def along (f : Row → R) : List Bool → Bool → R
  | [], _ => 1
  | k::ks, incoming => rowWeight f k incoming * along f ks (xor incoming k)

theorem along_eq (f : Row → R) (bits : List Bool) (incoming : Bool) :
    along f bits incoming = inventoryWeight f ^ bits.length := by
  induction bits generalizing incoming with
  | nil => simp [along]
  | cons k ks ih =>
    rw [along, rowWeight_eq, ih, List.length_cons, pow_succ']

/-- Sum actual local weights over all parity paths returning to the terminal lane. -/
def paths (f : Row → R) : Nat → Bool → Bool → R
  | 0,i,j => if i=j then 1 else 0
  | n+1,i,j => rowWeight f false i * paths f n i j
               + rowWeight f true i * paths f n (!i) j

theorem paths_eq (f : Row → R) (n : Nat) (i j : Bool) :
    paths f (n+1) i j = 2^n * inventoryWeight f ^(n+1) := by
  induction n generalizing i j with
  | zero => cases i <;> cases j <;> simp [paths,rowWeight_eq]
  | succ n ih =>
    change rowWeight f false i * paths f (n+1) i j
         + rowWeight f true i * paths f (n+1) (!i) j = _
    rw [rowWeight_eq, rowWeight_eq, ih, ih]
    rw [← two_mul, pow_succ (2:R) n, pow_succ (inventoryWeight f) (n+1)]
    ac_rfl


end LiteralDiamondEvenLaneProduct
