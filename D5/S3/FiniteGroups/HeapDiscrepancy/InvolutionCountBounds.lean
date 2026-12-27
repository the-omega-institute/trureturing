/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A bijection between two finite groups with different numbers of elements of order two fails to preserve x y⁻¹ z on at least a quarter of all triples. -/

module
prelude
public import OmegaMath.Algebra.Heap.Discrepancy

/-! How often a bijection between two finite groups fails to preserve `x * y⁻¹ * z`.

A group is given by its operations, its laws and the relation `G.eqv` by which elements are
compared. `HasCard G.eqv n` says that `G` has exactly `n` elements, and `HasCount E P n` that
exactly `n` elements modulo `E` satisfy `P`. `G.IsInvolution` holds for the elements of order two:
those that differ from the unit and whose square is the unit. `IsBijection G.eqv H.eqv p q` says
that `p` and `q` respect the relations and are inverse to each other. `Fails G H p` holds for the
triples `(x, y, z)` with `p (x * y⁻¹ * z)` different from `p x * (p y)⁻¹ * p z`, and `SameTriple G`
compares triples entry by entry.

The theorems apply proofs from `Omega.HeapDiscrepancy` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.InvolutionCountBounds

open Omega Omega.FiniteCount Omega.HeapDiscrepancy

universe u v

variable {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} {G : GroupOps A r}
  {H : GroupOps B s} {p : A → B} {q : B → A}

/-- Let `p` be a bijection between groups with `n` elements, of which `a` in the first group and
`b` in the second have order two, and let `p` fail on `d` triples. Then `|a - b| * n ^ 2 ≤ 2 * d`.
The absolute difference is written as the sum of the two truncated differences `a - b` and `b - a`,
of which at least one is zero. -/
theorem involution_gap_bound (hG : G.Laws) (hH : H.Laws) (bijection : IsBijection G.eqv H.eqv p q)
    {n a b d : Omega.Nat} (order : HasCard G.eqv n) (ha : HasCount G.eqv G.IsInvolution a)
    (hb : HasCount H.eqv H.IsInvolution b) (failures : HasCount (SameTriple G) (Fails G H p) d) :
    Omega.Nat.le
      (Omega.Nat.mul (Omega.Nat.add (Omega.Nat.sub a b) (Omega.Nat.sub b a)) (Omega.Nat.pow n 2))
      (Omega.Nat.mul 2 d) :=
  heap_discrepancy_involution_gap hG hH bijection order ha hb failures

/-- Let `p` be a bijection between groups with `n` elements that have different numbers of elements
of order two, and let `p` fail on `d` triples. Then `n ^ 3 ≤ 4 * d`, so `p` fails on at least a
quarter of all triples. -/
theorem quarter_bound (hG : G.Laws) (hH : H.Laws) (bijection : IsBijection G.eqv H.eqv p q)
    {n a b d : Omega.Nat} (order : HasCard G.eqv n) (ha : HasCount G.eqv G.IsInvolution a)
    (hb : HasCount H.eqv H.IsInvolution b) (failures : HasCount (SameTriple G) (Fails G H p) d)
    (different : Omega.Not (Omega.Eq a b)) :
    Omega.Nat.le (Omega.Nat.pow n 3) (Omega.Nat.mul 4 d) :=
  heap_discrepancy_quarter hG hH bijection order ha hb failures different

/-- The numbers in the two bounds exist. A group with `n` elements has a number of elements of
order two, which is at most `n`. A map that respects the relations, from a group with `n` elements
to a finite group, fails on a number of triples, which is at most `n * (n * n)`. -/
theorem counts_exist (hG : G.Laws) (hH : H.Laws) {n m : Omega.Nat} (orderG : HasCard G.eqv n)
    (orderH : HasCard H.eqv m) :
    Omega.And
      (Omega.Exists fun a => Omega.And (Omega.Nat.le a n) (HasCount G.eqv G.IsInvolution a))
      (∀ p : A → B, (∀ x y, G.eqv x y → H.eqv (p x) (p y)) →
        Omega.Exists fun d => Omega.And (Omega.Nat.le d (Omega.Nat.mul n (Omega.Nat.mul n n)))
          (HasCount (SameTriple G) (Fails G H p) d)) :=
  Omega.And.intro (exists_involution_count hG orderG)
    (fun _ respects => exists_failure_count hG hH respects orderG orderH)

end D5.S3.FiniteGroups.HeapDiscrepancy.InvolutionCountBounds
