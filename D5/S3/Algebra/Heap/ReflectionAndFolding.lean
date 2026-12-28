/- GID: D5/S3/Algebra/Heap/ReflectionAndFolding
   generality: G
   mirror-B: D5/B/S3/Algebra/Heap/ReflectionAndFolding
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Repeated reflection in a heap gives the powers of the second point, and folding along a finite chain depends only on its two ends. -/

module
prelude
public import OmegaMath.Algebra.Heap.Reflection

/-! Reflection sequences and folds along finite chains.

The theorems apply proofs from `Omega.Heap` and `Omega.GroupOps` of OmegaMath. Points are compared
by a relation, up to which the heap laws or the group laws hold. Equality is the special case in
which the laws are equations. No commutativity is assumed.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Algebra.Heap.ReflectionAndFolding

/-- A sequence starts at `a`, continues with `b` and obeys `x(n+2) = [x(n+1), x(n), x(n+1)]`
exactly when its point number `n` is the power `bⁿ` in the group anchored at `a`, for every `n`. -/
theorem reflection_iff_powers {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation)
    (law : H.Laws) (a b : A) (x : Omega.Nat → A) :
    Omega.Iff (Omega.And (H.eqv (x Omega.Nat.zero) a)
        (Omega.And (H.eqv (x Omega.Nat.zero.succ) b)
          (∀ n, H.eqv (x n.succ.succ) (H.tri (x n.succ) (x n) (x n.succ)))))
      (∀ n, H.eqv (x n) ((H.groupAt a).pow b n)) :=
  law.reflection_iff_pow a b x

/-- The fold `I(0) = c`, `I(k+1) = [x(k+1), x(k), I(k)]` along the chain `x(0), …, x(n)` is
`[x(n), x(0), c]`. All interior points cancel. -/
theorem chain_fold_eq_ends {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation)
    (law : H.Laws) (x : Omega.Nat → A) (c : A) (n : Omega.Nat) :
    H.eqv (H.chainFold x c n) (H.tri (x n) (x Omega.Nat.zero) c) :=
  law.chainFold_eq x c n

/-- The fold of a chain that starts from its own first point is its last point. -/
theorem chain_fold_eq_last {A : Type u} {relation : A → A → Prop} (H : Omega.Heap A relation)
    (law : H.Laws) (x : Omega.Nat → A) (n : Omega.Nat) :
    H.eqv (H.chainFold x (x Omega.Nat.zero) n) (x n) :=
  law.chainFold_eq_last x n

/-- In any group the product `(x(n) x(n-1)⁻¹) ⋯ (x(1) x(0)⁻¹)` of the steps of a chain, later
steps on the left, is `x(n) x(0)⁻¹`. -/
theorem chain_steps_telescope {A : Type u} {relation : A → A → Prop}
    (G : Omega.GroupOps A relation) (law : G.Laws) (x : Omega.Nat → A) (n : Omega.Nat) :
    G.eqv (G.increments x n) (G.mul (x n) (G.inv (x Omega.Nat.zero))) :=
  law.increments_telescope x n

end D5.S3.Algebra.Heap.ReflectionAndFolding
