/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/HallCounts
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Hall Counts for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.DiagonalNeighborhoods

set_option autoImplicit false

open Finset ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

abbrev Grid (L : Type*) (B : ℕ) := L → Fin (B + 1)

def values {B : ℕ} (c : Grid L B) : L → ℕ := fun l => c l

abbrev Full (N : L → Finset R) :=
  {q : L → ℕ // DemandHall N q ∧ ∑ l, q l = Fintype.card R}

omit [Fintype L] [DecidableEq L] in
theorem demand_bound (N : L → Finset R) {q : L → ℕ} (hq : DemandHall N q) (l : L) :
    q l ≤ Fintype.card R := by
  have h := (hq {l}).trans (card_le_univ _)
  simpa using h

def demandGrid (N : L → Finset R) {q : L → ℕ} (hq : DemandHall N q) :
    Grid L (Fintype.card R) :=
  fun l => ⟨q l, Nat.lt_succ_of_le (demand_bound N hq l)⟩

noncomputable instance (N : L → Finset R) : Fintype (Full N) :=
  Fintype.ofInjective (fun q => demandGrid N q.2.1) (by
    intro a b h
    exact Subtype.ext (funext fun l => congrArg Fin.val (congrFun h l)))

def SquareOK (N : L → Finset R) (d : R → Fin 2) (q : L → ℕ) : Prop :=
  DemandHall (withFillers N) (Sum.elim (fun i => (d i : ℕ)) q) ∧
    (∑ i, (d i : ℕ)) + ∑ l, q l = Fintype.card R

abbrev Square (N : L → Finset R) :=
  {p : (R → Fin 2) × Grid L (Fintype.card R) // SquareOK N p.1 (values p.2)}

open Classical in
noncomputable def squareFiber (N : L → Finset R) (q : L → ℕ) : ℕ :=
  ∑ d : R → Fin 2, if SquareOK N d q then 1 else 0

def Capacity (N : L → Finset R) (y : L → ℕ) (x : R → ℕ) : Prop :=
  ∀ J : Finset R, (∑ j ∈ J, x j) ≤
    ∑ l ∈ univ.filter (fun l => ∃ j ∈ J, j ∈ N l), y l

open Classical in
noncomputable def multiSum (N : L → Finset R) (y : L → ℕ) : ℕ :=
  ∑ k : Grid L (Fintype.card R), if DemandHall N (values k) then
    ∏ l, (y l).multichoose (k l) else 0

open Classical in
noncomputable def squareSum (N : L → Finset R) (y : L → ℕ) : ℕ :=
  ∑ p : Square N, ∏ l, (y l).choose (p.1.2 l)

/-- The cardinality formula (13), with Hall's inequalities on both sides. -/
def Postnikov13 : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (N : L → Finset R) (y : L → ℕ),
    Nat.card {x : R → ℕ // Capacity N y x} = multiSum N y

/-- The squarefree cardinality formula (14), using one singleton row per coordinate. -/
def Postnikov14 : Prop :=
  ∀ {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (N : L → Finset R) (y : L → ℕ),
    Nat.card {x : R → ℕ // Capacity N y x} = squareSum N y

open Classical in
theorem square_weighted (N : L → Finset R) {S : Type*} [CommSemiring S]
    (f : Grid L (Fintype.card R) → S) :
    (∑ p : Square N, f p.1.2) =
      ∑ c, (squareFiber N (values c) : S) * f c := by
  rw [← Finset.sum_subtype (univ.filter
    (fun p : (R → Fin 2) × Grid L (Fintype.card R) => SquareOK N p.1 (values p.2)))
      (by simp) (fun p => f p.2), sum_filter]
  rw [Fintype.sum_prod_type (fun p : (R → Fin 2) × Grid L (Fintype.card R) =>
    if SquareOK N p.1 (values p.2) then f p.2 else 0)]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp only [squareFiber, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro d _
  split <;> simp_all

omit [DecidableEq L] in
theorem squareOK_bound (N : L → Finset R) (d : R → Fin 2) {q : L → ℕ}
    (h : SquareOK N d q) (l : L) : q l ≤ Fintype.card R :=
  demand_bound (withFillers N) h.1 (.inr l)

open Classical in
/-- Coefficient comparison in (53)–(56), for all demands on the finite grid. -/
theorem squareFiber_eq_convolution {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (N : L → Finset R)
    (postnikov13 : Postnikov13) (postnikov14 : Postnikov14)
    (c : Grid L (Fintype.card R)) :
    squareFiber N (values c) =
      ∑ k : Grid L (Fintype.card R), if DemandHall N (values k) then
        ∏ l, kappa (k l) (c l) else 0 := by
  apply congrFun (choose_grid_injective _ _ ?_) c
  intro y
  have h := (postnikov14 N (values y)).symm.trans (postnikov13 N (values y))
  rw [squareSum, square_weighted N (fun c => ∏ l, (values y l).choose (c l))] at h
  change (∑ c, squareFiber N (values c) * ∏ l, (values y l).choose (c l)) = _ at h
  change (∑ c, squareFiber N (values c) * ∏ l, (values y l).choose (c l)) = _
  rw [h, multiSum]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  split_ifs with hN
  · simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun l (x : Fin (Fintype.card R + 1)) => kappa (k l) x * (y l : ℕ).choose x)]
    apply prod_congr rfl
    intro l hl
    exact multichoose_eq_kappa (y l) (k l) _ (Nat.le_of_lt_succ (k l).isLt)
  · simp

open Classical in
/-- Multivariate convolution with every coefficient test performed on a finite grid. -/
theorem regroup_square {L R : Type} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (N : L → Finset R)
    (postnikov13 : Postnikov13) (postnikov14 : Postnikov14)
    {S : Type*} [CommSemiring S] (f : L → ℕ → S) :
    (∑ p : Square N, ∏ l, f l (p.1.2 l)) =
      ∑ k : Grid L (Fintype.card R), if DemandHall N (values k) then
        ∏ l, ∑ c : Fin (Fintype.card R + 1), (kappa (k l) c : S) * f l c else 0 := by
  rw [square_weighted N (fun c => ∏ l, f l (c l))]
  simp_rw [squareFiber_eq_convolution N postnikov13 postnikov14, Nat.cast_sum,
    sum_mul, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Nat.cast_prod]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  split_ifs with hN
  · rw [Fintype.prod_sum]
    exact sum_congr rfl (fun c _ => (prod_mul_distrib ..).symm)
  · simp

end ThawinrakRegroup
