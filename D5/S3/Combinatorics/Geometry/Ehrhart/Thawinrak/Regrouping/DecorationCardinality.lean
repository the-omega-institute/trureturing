/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/DecorationCardinality
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Decoration Cardinality for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.GlobalDecorations

set_option autoImplicit false

open Equiv Equiv.Perm Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {R A : Type} [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]

abbrev FeasibleGrid (N : R ⊕ A → Finset R) (H : Finset R) :=
  {k : Grid (Inside H ⊕ A) (Fintype.card (Outside H)) //
    DemandHall (residual N H) (values k) ∧ Positive (values k)}

noncomputable instance (N : R ⊕ A → Finset R) (H : Finset R) :
    Fintype (FeasibleGrid N H) := by
  classical
  exact Subtype.fintype _

/-- Hall-feasible blocks together with a global permutation and its cycle decorations. -/
abbrev DecoratedPermutation (N : R ⊕ A → Finset R) (v : A → ℕ) :=
  Σ (H : Finset R) (k : FeasibleGrid N H),
    FixedDecorations (fun i => (k.val (.inl i) : ℕ) - 1)
      (fun j => (k.val (.inr j) : ℕ)) v (unusedSize (values k.val)) (Fintype.card R)

noncomputable def statistic {N : R ⊕ A → Finset R} {v : A → ℕ}
    (d : DecoratedPermutation N v) : ℕ :=
  let k := d.2.1.val
  fixedStat (fun i => (k (.inl i) : ℕ) - 1) (fun j => (k (.inr j) : ℕ))
    v (unusedSize (values k)) (Fintype.card R) d.2.2

/-- One monomial for each object of the finite global decoration type. -/
theorem decorationSum_eq_sum_statistic (N : R ⊕ A → Finset R) (v : A → ℕ) :
    decorationSum N v = ∑ d : DecoratedPermutation N v, X ^ statistic d := by
  classical
  rw [decorationSum, Fintype.sum_sigma]
  apply sum_congr rfl
  intro H _
  rw [Fintype.sum_sigma]
  let f (k : Grid (Inside H ⊕ A) (Fintype.card (Outside H))) : ℚ[X] :=
    assembledSum (fun i => (k (.inl i) : ℕ) - 1) (fun j => (k (.inr j) : ℕ))
      v (unusedSize (values k)) (Fintype.card R)
  simp only [statistic, fixedDecorations_poly]
  exact (Finset.sum_filter ..).symm.trans
    (Finset.sum_subtype
      (univ.filter (fun k => DemandHall (residual N H) (values k) ∧ Positive (values k)))
      (by simp) f)

private theorem monomialSum_coeff {D : Type*} [Fintype D] (stat : D → ℕ) (i : ℕ) :
    (∑ d : D, (X : ℚ[X]) ^ stat d).coeff i = (Nat.card {d : D // stat d = i} : ℚ) := by
  classical
  rw [Nat.card_eq_fintype_card (α := {d : D // stat d = i}), Fintype.card_subtype]
  simp only [finsetSum_coeff, coeff_X_pow, show (i = stat _) ↔ (stat _ = i) from eq_comm]
  rw [← sum_filter]
  simp

/-- The coefficient equals the cardinality of a statistic fiber, for every index. -/
theorem decorationSum_coeff_card (N : R ⊕ A → Finset R) (v : A → ℕ) (i : ℕ) :
    (decorationSum N v).coeff i =
      (Nat.card {d : DecoratedPermutation N v // statistic d = i} : ℚ) := by
  rw [decorationSum_eq_sum_statistic, monomialSum_coeff]

/-- The retained polynomial counts exactly the registered decorated permutations. -/
theorem finalMagic_coeff_card (N : R ⊕ A → Finset R) (v : A → ℕ) (i : ℕ) :
    ((Fintype.card R).factorial : ℚ) * (finalMagic N v).coeff i =
      (Nat.card {d : DecoratedPermutation N v // statistic d = i} : ℚ) := by
  rw [← coeff_C_mul, ← decorationSum_eq_final, decorationSum_coeff_card]

end ThawinrakRegroup
