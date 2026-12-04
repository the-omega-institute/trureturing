/- GID: D5/S3/Combinatorics/Graph/IntegralCirculant/MaskModel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/IntegralCirculant/MaskModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer Ramanujan rows and their multiplicity-weighted moments. -/

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

namespace SoSpectral

abbrev Index := Nat × Nat × Nat

def indices : List Index :=
  [0, 1, 2].flatMap fun i => [0, 1].flatMap fun j => [0, 1].map fun k => (i, j, k)

def localEntry (p i e : Nat) : Int :=
  if e = 0 then 1
  else if e ≤ i then (p - 1 : Int) * (p : Int) ^ (e - 1)
  else if e = i + 1 then -((p : Int) ^ i)
  else 0

def entry (p q r : Nat) (row col : Index) : Int :=
  localEntry p row.1 col.1 * localEntry q row.2.1 col.2.1 * localEntry r row.2.2 col.2.2

def rows (p q r mask : Nat) : List (Int × Nat) :=
  indices.map fun row =>
    let weight := entry p q r (2, 1, 1) (2 - row.1, 1 - row.2.1, 1 - row.2.2)
    let eigenvalue := ((indices.drop 1).zipIdx.map fun (column, bit) =>
      if mask.testBit bit then entry p q r row column else 0).sum
    (eigenvalue, weight.toNat)

def expand (values : List (Int × Nat)) : List Int :=
  values.flatMap fun (z, count) => List.replicate count z

def weightedMoment (values : List (Int × Nat)) (exponent : Nat) : Int :=
  (values.map fun (z, count) => (count : Int) * z ^ exponent).sum

def key (p q r mask : Nat) : List Int :=
  [2, 3, 4, 5].map (weightedMoment (rows p q r mask))

private theorem weightedMoment_eq_sum (values : List (Int × Nat)) (exponent : Nat) :
    weightedMoment values exponent = ((expand values).map (· ^ exponent)).sum := by
  induction values with
  | nil => rfl
  | cons pair values ih =>
    rcases pair with ⟨z, count⟩
    simpa [weightedMoment, expand, List.sum_append_int, List.sum_replicate_int] using
      congrArg ((count : Int) * z ^ exponent + ·) ih

theorem key_of_multiset_eq {p q r a b : Nat}
    (h : (↑(expand (rows p q r a)) : Multiset Int) = ↑(expand (rows p q r b))) :
    key p q r a = key p q r b := by
  unfold key
  apply List.map_congr_left
  intro exponent _
  simp only [weightedMoment_eq_sum]
  exact ((Multiset.coe_eq_coe.mp h).map (· ^ exponent)).sum_eq

end SoSpectral
