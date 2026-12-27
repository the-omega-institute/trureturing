/- GID: D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison
   generality: E
   mirror-B: D5/B/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A finite noncommutative heap has at least six points, and a symmetric translation-invariant rational kernel on it that separates points and has a nonzero row sum has rank at least five. Among kernels with nonnegative values that are one exactly at equal points and zero at some pair, only a third of the number of common values of the permutations of three letters attains both bounds. -/

module
prelude
public import OmegaMath.Combinatorics.FiniteHeap.Minimal

/-! The least rank and the least number of points of finite noncommutative comparisons.

A heap operation satisfies `[x, x, z] = z`, `[x, z, z] = x` and
`[[x, y, z], u, v] = [x, y, [z, u, v]]`. `ComparisonLaws op K` says that `op` is a heap operation
with `[x, y, z] ≠ [z, y, x]` for some points, and that the rational kernel `K` is symmetric,
nonnegative, equal to one exactly for equal points, unchanged by both translations and zero at some
pair. `Comparison` adds that all finite quadratic forms `∑ cᵢ cⱼ K(xᵢ, xⱼ)` with rational weights
are nonnegative. `Enumeration X n` is a numbering of all points of `X` by the numbers below `n`.
`KernelRank.FactorsThrough K m` says that `K x y = ∑ f x k * g y k` over `k` below `m` for some
rational functions `f` and `g`, and the least such `m` is the rank of `K`.

The theorems apply proofs from `Omega.FiniteHeap` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison

open Omega Omega.FiniteHeap

/-- The six permutations of three letters with the operation `g h⁻¹ k` satisfy all comparison laws,
including positive semidefiniteness, with the kernel `Perm.kernel g h` that is a third of the number
of letters at which `g` and `h` have the same value. This is the kernel of the identity and `g⁻¹ h`,
a third of the number of letters fixed by `g⁻¹ h`. The rank of the kernel is five. -/
theorem three_letter_comparison :
    Omega.And (Comparison Perm.op Perm.kernel)
      (Omega.And
        (∀ g h : Perm,
          Omega.Eq (Perm.kernel g h) (Perm.kernel Perm.id (Perm.mul (Perm.inv g) h)))
        (∀ m : Omega.Nat,
          Omega.Iff
            (Omega.KernelRank.FactorsThrough (fun g h => (Perm.kernel g h).toRatio) m)
            (Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ m))) :=
  Omega.And.intro Perm.comparison
    (Omega.And.intro
      (fun g h => Omega.congrArg
        (fun n : Omega.Nat => FiniteRatio.mk (Omega.Int.ofNat n) Omega.Nat.zero.succ.succ)
        (Perm.agreements_eq_fixed g h))
      Perm.factorsThrough_iff)

/-- Let a rational kernel `K` on a heap with finitely many points factor through `m` rational
coordinates. If `[x, y, z] ≠ [z, y, x]` for some points, `K` is symmetric and unchanged by both
translations, `K x y = K x x` only for `x = y`, and the sum of `K x y` over all `x` is not zero for
some `y`, then `m` is at least five. The same holds for every kernel with the comparison laws. -/
theorem comparison_rank_ge_five {X : Type} {op : X → X → X → X} {K : X → X → FiniteRatio}
    {n : Omega.Nat} (points : Enumeration X n) (m : Omega.Nat)
    (factors : Omega.KernelRank.FactorsThrough (fun x y => (K x y).toRatio) m) :
    Omega.And
      ((Heap.mk op : Heap X Omega.Eq).Laws →
        (∀ x y, (K x y).Equivalent (K y x)) →
        (∀ x y, (K x y).Equivalent (K x x) → Omega.Eq x y) →
        (∀ x y u v, (K (op x u v) (op y u v)).Equivalent (K x y)) →
        (∀ x y u v, (K (op u v x) (op u v y)).Equivalent (K x y)) →
        Omega.Exists (fun x => Omega.Exists (fun y => Omega.Exists (fun z =>
          Omega.Not (Omega.Eq (op x y z) (op z y x))))) →
        Omega.Exists (fun y => Omega.Not ((FactorRank.sum rationalRing
          (fun i => K (points.point i) y) n).Equivalent FiniteRatio.zero)) →
        Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ m)
      (ComparisonLaws op K → Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ m) :=
  Omega.And.intro
    (fun laws symm separates right left noncommutative total =>
      noncommutative.elim (fun a t => t.elim (fun o t => t.elim (fun b different =>
        factors.elim (fun f t => t.elim (fun g factor => total.elim (fun y nonzero =>
          have group := laws.groupAt_laws o
          have kernel : InvariantKernel rationalRing
              ((Heap.mk op : Heap X Omega.Eq).groupAt o).mul K :=
            ⟨symm, fun g x y => left x y g o, fun g x y => right x y o g⟩
          five_le_rank rationalRingLaws KernelRank.rational_domain
            (fun e => Omega.Int.ofNat_succ_ne_zero _
              (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp e))
            group kernel separates points
            (fun e => nonzero (rationalRingLaws.trans
              (kernel.row_sum rationalRingLaws group points y) e))
            a b different m f g factor)))))))
    (fun laws => Comparison.five_le laws points m factors)

/-- A heap with `n` points in which `[x, y, z] ≠ [z, y, x]` for some points has at least six
points. No kernel is needed. -/
theorem comparison_points_ge_six {X : Type} {op : X → X → X → X}
    (laws : (Heap.mk op : Heap X Omega.Eq).Laws)
    (noncommutative : Omega.Exists (fun x => Omega.Exists (fun y => Omega.Exists (fun z =>
      Omega.Not (Omega.Eq (op x y z) (op z y x))))))
    {n : Omega.Nat} (points : Enumeration X n) :
    Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ.succ n :=
  noncommutative.elim (fun _ t => t.elim (fun o t => t.elim (fun _ different =>
    GroupLaws.six_le (laws.groupAt_laws o) points different)))

/-- Both bounds determine the comparison. Let a heap with at most six points and a rational kernel
satisfy the comparison laws, and let the kernel factor through five rational coordinates. Then a
bijection from the six permutations of three letters carries the operation `g h⁻¹ k` to the heap
operation and a third of the number of common values to the kernel. -/
theorem minimal_comparison_unique {X : Type} {op : X → X → X → X} {K : X → X → FiniteRatio}
    (laws : ComparisonLaws op K) {n : Omega.Nat} (points : Enumeration X n)
    (six : Omega.Nat.le n Omega.Nat.zero.succ.succ.succ.succ.succ.succ)
    (rank : Omega.KernelRank.FactorsThrough (fun x y => (K x y).toRatio)
      Omega.Nat.zero.succ.succ.succ.succ.succ) :
    Omega.Exists (fun φ : Perm → X =>
      Omega.And (∀ g h, Omega.Eq (φ g) (φ h) → Omega.Eq g h)
        (Omega.And (∀ x, Omega.Exists (fun g => Omega.Eq (φ g) x))
          (Omega.And
            (∀ g h k, Omega.Eq (φ (Perm.op g h k)) (op (φ g) (φ h) (φ k)))
            (∀ g h, (K (φ g) (φ h)).Equivalent (Perm.kernel g h))))) :=
  Comparison.exists_isomorphism laws points six rank

end D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
