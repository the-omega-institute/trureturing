/- GID: D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.claim; result=D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result; claim=D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.claim
   digest: The Cartesian product of cycles of lengths 3 and 24 refutes the group distance magic criterion. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.Abel

/-!
# Cichacz–Dyrlaga–Froncek Conjecture 4.1

The universal biconditional in §4, p. 16 of arXiv:1905.04946v1 fails for
`C₃ □ C₂₄` with labels in `ZMod 6 × ZMod 6 × ZMod 2`. The numerical
criterion holds, while equal open-neighborhood sums force a repeated label.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CartesianProduct.CichaczTorusRefutation

open scoped BigOperators

/-- The function `f` from §3 of arXiv:1905.04946v1. -/
def cycleFactor (s : ℕ) : ℕ :=
  if s % 4 = 0 then s / 4 else if s % 4 = 2 then s / 2 else s

/-- A bijection to the label group with a common sum on the actual open neighborhoods. -/
def hasMagicLabeling (m n : ℕ) (Γ : Type) [AddCommGroup Γ] : Prop :=
  ∃ label : (Fin m × Fin n) ≃ Γ, ∃ μ : Γ,
    ∀ v : Fin m × Fin n,
      ∑ u ∈ ((SimpleGraph.cycleGraph m).boxProd (SimpleGraph.cycleGraph n)).neighborFinset v,
        label u = μ

/-- The biconditional in Conjecture 4.1, over its full domain. -/
def claim : Prop :=
  ∀ (m n : ℕ), 3 ≤ m → 3 ≤ n → ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ],
    Fintype.card Γ = m * n → Even (m * n) →
    ∀ r : ℕ, AddMonoid.exponent Γ = r →
      (hasMagicLabeling m n Γ ↔
        Nat.lcm m n ≤ 2 * r * min (cycleFactor m) (min (cycleFactor n) (Nat.gcd m n)))

private abbrev Labels := ZMod 6 × ZMod 6 × ZMod 2

private theorem labels_exponent : AddMonoid.exponent Labels = 6 := by
  have zmod_exponent (n : ℕ) : AddMonoid.exponent (ZMod n) = n := by
    rw [← ringChar_eq_addMonoidExponent (ZMod n), ZMod.ringChar_zmod_n]
  simp only [Labels, AddMonoid.exponent_prod, zmod_exponent] <;> decide

private theorem neighborSum_eq {A : Type} [AddCommGroup A]
    (label : Fin 3 × Fin 24 → A) (i : Fin 3) (j : Fin 24) :
    (∑ u ∈ ((SimpleGraph.cycleGraph 3).boxProd (SimpleGraph.cycleGraph 24)).neighborFinset
        (i, j), label u) =
      label (i - 1, j) + label (i + 1, j) + label (i, j - 1) + label (i, j + 1) := by
  have hi : ∀ x : Fin 3, x - 1 ≠ x + 1 := by decide
  have hj : ∀ x : Fin 24, x - 1 ≠ x + 1 := by decide
  rw [SimpleGraph.neighborFinset_boxProd, Finset.sum_disjUnion]
  simp only [SimpleGraph.cycleGraph_neighborFinset, Finset.sum_product, Finset.sum_singleton,
    Finset.sum_pair (hi i), Finset.sum_pair (hj j)]
  abel

open scoped Fin.NatCast in
private theorem diagonal_collision {A : Type} [AddCommGroup A]
    (label : Fin 3 × Fin 24 → A) (hann : ∀ x : A, 6 • x = 0) (μ : A)
    (hw : ∀ (i : Fin 3) (j : Fin 24),
      label (i - 1, j) + label (i + 1, j) + label (i, j - 1) + label (i, j + 1) = μ) :
    label (0, 12) = label (0, 0) := by
  let pair (i : Fin 3) (j : Fin 24) := label (i, j) + label (i + 1, j + 1)
  have hshift (i : Fin 3) (j : Fin 24) :
      pair i j = pair (i - 1 - 1) (j + 1 + 1) := by
    have hweights := (hw i (j + 1)).trans (hw (i - 1) (j + 1 + 1)).symm
    simp only [add_sub_cancel_right, sub_add_cancel] at hweights
    -- The two common neighbors contribute the same summands to both weights.
    dsimp only [pair]
    rw [sub_add_cancel]
    apply add_right_cancel (b := label (i - 1, j + 1) + label (i, j + 1 + 1))
    calc
      _ = label (i - 1, j + 1) + label (i + 1, j + 1) + label (i, j) +
          label (i, j + 1 + 1) := by abel
      _ = _ := hweights
      _ = _ := by abel
  have hperiod (i : Fin 3) (j : Fin 24) : pair i j = pair i (j + 6) := by
    have hs := (hshift i j).trans ((hshift (i - 1 - 1) (j + 1 + 1)).trans
      (hshift (i - 1 - 1 - 1 - 1) (j + 1 + 1 + 1 + 1)))
    have h3 : (1 : Fin 3) + (1 + (1 + (1 + (1 + 1)))) = 0 := by decide
    have h24 : (1 : Fin 24) + (1 + (1 + (1 + (1 + 1)))) = 6 := by decide
    simpa only [sub_sub, add_assoc, h3, h24, sub_zero] using hs
  let a (t : ℕ) := label ((t : Fin 3), (t : Fin 24))
  let b (t : ℕ) := a t + a (t + 1)
  have hb (t : ℕ) : b t = b (t + 6) := by
    have h6 : (6 : Fin 3) = 0 := by decide
    simpa only [b, a, pair, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, h6, add_zero]
      using hperiod (t : Fin 3) (t : Fin 24)
  let B := -b 0 + b 1 - b 2 + b 3 - b 4 + b 5
  have hdiff (t : ℕ) : a (t + 6) - a t =
      -b t + b (t + 1) - b (t + 2) + b (t + 3) - b (t + 4) + b (t + 5) := by
    change a (t + 6) - a t = -(a t + a (t + 1)) + (a (t + 1) + a (t + 2)) -
      (a (t + 2) + a (t + 3)) + (a (t + 3) + a (t + 4)) -
      (a (t + 4) + a (t + 5)) + (a (t + 5) + a (t + 6))
    abel
  have hrepeat (q t : ℕ) : b (t + q * 6) = b t := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, ← hb, ih]
  have hblock (q : ℕ) : a ((q + 1) * 6) - a (q * 6) = B := by
    have hzero : b (q * 6) = b 0 := by simpa only [Nat.zero_add] using hrepeat q 0
    rw [Nat.succ_mul, hdiff, Nat.add_comm (q * 6) 1, Nat.add_comm (q * 6) 2,
      Nat.add_comm (q * 6) 3, Nat.add_comm (q * 6) 4, Nat.add_comm (q * 6) 5]
    simp only [hrepeat, hzero, B]
  have htel (q : ℕ) : a (q * 6) - a 0 = q • B := by
    induction q with
    | zero => simp
    | succ q ih =>
      calc
        _ = (a ((q + 1) * 6) - a (q * 6)) + (a (q * 6) - a 0) := by abel
        _ = _ := by rw [hblock, ih, succ_nsmul, add_comm B]
  have hreturn : a 36 = a 0 := sub_eq_zero.mp ((htel 6).trans (hann B))
  exact hreturn

/-- The full biconditional is false. The numerical bound holds for the stated group,
but the weights force the labels at `(0, 12)` and `(0, 0)` to agree. -/
theorem result : ¬ claim := by
  intro hclaim
  have hcard : Fintype.card Labels = 3 * 24 := by
    simp only [Labels, Fintype.card_prod, ZMod.card] <;> decide
  have hEven : Even (3 * 24 : ℕ) := ⟨36, rfl⟩
  have hiff := @hclaim 3 24 (by decide) (by decide) Labels inferInstance inferInstance
    hcard hEven 6 labels_exponent
  obtain ⟨label, μ, hsum⟩ := hiff.mpr (by decide)
  have hann (x : Labels) : 6 • x = 0 := by
    exact (congrArg (fun k : ℕ => k • x) labels_exponent.symm).trans
      (AddMonoid.exponent_nsmul_eq_zero x)
  have hEq : label (0, 12) = label (0, 0) := by
    refine diagonal_collision label hann μ (fun i j => ?_)
    rw [← neighborSum_eq label i j]
    exact hsum (i, j)
  exact (by decide : (0, 12) ≠ ((0, 0) : Fin 3 × Fin 24)) (label.injective hEq)

end D5.S3.Combinatorics.Graph.CartesianProduct.CichaczTorusRefutation
