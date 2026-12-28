/- GID: D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SharedStarColoring/Refutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.claim; result=D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.result; claim=D5/S3/Combinatorics/Graph/SharedStarColoring/Refutation.claim
   digest: Shared external neighbors force a large monochromatic induced subgraph in every two-edge-coloring. -/

/-
Problem: domotorp, MathOverflow question 330734 (2019).
Statement encoding: Lean4Human B7C7, proposition, commit 072959b615d95b3b44f48a896c81bd726c151987.
The proof uses shared stars as in the public hand proof (issue 2, comment 7964553638).
Here exponential moments replace the finite binomial computation.
proof_shape: result: content.
admission_basis: escape-witness (#46499).
escape_witness: the single-sample gain from independent signs with bounded
  total squared bias contradicts the joint budget for one and two samples.
Direct frozen dependencies: none (pinned Mathlib only).
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SharedStarColoring.Refutation

/-- Edges whose two endpoints belong to the selected vertex set. -/
def edgesInside {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) :=
  E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)

/-- The universal two-color assertion for induced subgraphs with at least half the order in edges. -/
def claim : Prop :=
  ∀ m : ℕ, 0 < m →
    ∀ E : Finset (Fin (2 * m - 1) × Fin (2 * m - 1)),
      (∀ e ∈ E, e.1 < e.2) →
      ∃ c : Fin (2 * m - 1) × Fin (2 * m - 1) → Bool,
        ∀ S : Finset (Fin (2 * m - 1)), m ≤ (edgesInside E S).card →
          ∃ e ∈ edgesInside E S, ∃ f ∈ edgesInside E S, c e ≠ c f

open Finset
namespace StarOK

private noncomputable def av {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

private def sg (x y : Bool) : ℝ := if x = y then 1 else -1

variable {N k t : ℕ}

private def one (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool)
    (f : Fin k → Fin t) (b : Bool) (i : Fin N) : ℕ :=
  max (∑ j, if C i j (f j) = b then 1 else 0)
    (2 * ∑ j, if C i j (f j) = b ∧ D i j = b then 1 else 0)

private def two (C : Fin N → Fin k → Fin t → Bool) (a d : Fin t) (b : Bool) (i : Fin N) : ℕ :=
  2 * ∑ j, if a ≠ d ∧ C i j a = b ∧ C i j d = b then 1 else 0

private noncomputable def bias (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool)
    (i : Fin N) : ℝ := ∑ j, (av fun a => sg (C i j a) (D i j)) ^ 2

end StarOK

open Finset
namespace StarOK

private theorem bipartite_test {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {m : ℕ} (hm : 0 < m) (hn : Fintype.card A + Fintype.card B = 2*m-1)
    (l : I → A) (r : I → B) (hi : Function.Injective (fun i => (l i, r i)))
    (yes : claim) :
    ∃ c : I → Bool, ∀ (P : A → Bool) (Q : B → Bool) (b : Bool),
      (∀ i, P (l i) = true → Q (r i) = true → c i = b) →
      2 * (∑ i, if P (l i) = true ∧ Q (r i) = true then 1 else 0) ≤ 2*m-1 := by
  classical
  let e : A ⊕ B ≃ Fin (2*m-1) :=
    ((Equiv.sumCongr (Fintype.equivFin A) (Fintype.equivFin B)).trans
      finSumFinEquiv).trans (finCongr hn)
  let edge : I → Fin (2*m-1) × Fin (2*m-1) :=
    fun i => (e (.inl (l i)), e (.inr (r i)))
  have hinj : Function.Injective edge := by
    intro i j h
    apply hi
    exact Prod.ext (Sum.inl.inj (e.injective (congrArg Prod.fst h)))
      (Sum.inr.inj (e.injective (congrArg Prod.snd h)))
  let E := univ.image edge
  have ho : ∀ z ∈ E, z.1 < z.2 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    change ((Fintype.equivFin A (l i)).val) <
      Fintype.card A + (Fintype.equivFin B (r i)).val
    exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)
  obtain ⟨p, hp⟩ := yes m hm E ho
  refine ⟨fun i => p (edge i), ?_⟩
  intro P Q b h
  let S := univ.filter (fun x => Sum.elim P Q (e.symm x) = true)
  have hs (i : I) : (edge i).1 ∈ S ∧ (edge i).2 ∈ S ↔
      P (l i) = true ∧ Q (r i) = true := by
    have hmem (x : A ⊕ B) : e x ∈ S ↔ Sum.elim P Q x = true := by
      simp only [S, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    exact and_congr (hmem (.inl (l i))) (hmem (.inr (r i)))
  have mono (z) (hz : z ∈ edgesInside E S) : p z = b := by
    obtain ⟨hzE, hzS⟩ := mem_filter.mp hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hzE
    exact (hs i |>.mp hzS).elim (h i)
  have hlt : (edgesInside E S).card < m := by
    apply lt_of_not_ge
    intro hge
    obtain ⟨x, hx, y, hy, hxy⟩ := hp S hge
    exact hxy ((mono x hx).trans (mono y hy).symm)
  have heq : (edgesInside E S).card =
      ∑ i, if P (l i) = true ∧ Q (r i) = true then 1 else 0 := by
    unfold edgesInside E
    rw [card_eq_sum_ones, sum_filter, sum_image hinj.injOn]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [hs]
  rw [← heq]
  omega

variable {N k t m : ℕ}

private def rightEnd (x : Fin N × Fin k × Option (Fin t)) : Fin N ⊕ (Fin k × Fin t) :=
  match x.2.2 with
  | none => .inl x.1
  | some a => .inr (x.2.1, a)

private def weight (P : Fin N → Fin k → Bool) (Q : Fin N → Bool)
    (R : Fin k → Fin t → Bool) (i : Fin N) (j : Fin k) : ℕ :=
  (if P i j = true ∧ Q i = true then 1 else 0) +
  ∑ a, if P i j = true ∧ R j a = true then 1 else 0

private def StarBound (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool)
    (M : ℕ) : Prop :=
  ∀ (P : Fin N → Fin k → Bool) (Q : Fin N → Bool) (R : Fin k → Fin t → Bool) (b : Bool),
    (∀ i j, P i j = true → Q i = true → D i j = b) →
    (∀ i j a, P i j = true → R j a = true → C i j a = b) →
    2 * (∑ i, ∑ j, weight P Q R i j) ≤ M

private theorem star_bound (hm : 0 < m) (hn : N*(k+1)+k*t = 2*m-1)
    (yes : claim) :
    ∃ (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool),
      StarBound C D (N*(k+1)+k*t) := by
  let l := fun x : Fin N × Fin k × Option (Fin t) => (x.1, x.2.1)
  have hi : Function.Injective (fun i => (l i, rightEnd i)) := by
    rintro ⟨i, j, a⟩ ⟨i', j', a'⟩ h
    obtain ⟨hij, h'⟩ := Prod.mk.inj h
    change (i, j) = (i', j') at hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
    cases a <;> cases a' <;> simp [rightEnd] at h' ⊢
    assumption
  have hn' : Fintype.card (Fin N × Fin k) +
      Fintype.card (Fin N ⊕ (Fin k × Fin t)) = 2*m-1 := by
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_add,
      Nat.mul_one, Nat.add_assoc] using hn
  obtain ⟨c, hc⟩ := bipartite_test hm hn' l rightEnd hi yes
  refine ⟨fun i j a => c (i, j, some a), fun i j => c (i, j, none), ?_⟩
  intro P Q R b hD hC
  specialize hc (fun x => P x.1 x.2) (Sum.elim Q (fun x => R x.1 x.2)) b
  have hm' : ∀ x, P (l x).1 (l x).2 = true →
      Sum.elim Q (fun x => R x.1 x.2) (rightEnd x) = true → c x = b := by
    rintro ⟨i, j, o⟩
    cases o with
    | none => exact hD i j
    | some a => exact hC i j a
  rw [hn]
  have hcnt := hc hm'
  simp only [Fintype.sum_prod_type, Fintype.sum_option] at hcnt
  exact hcnt

private theorem at_one (P : Fin N → Fin k → Bool) (Q : Fin N → Bool)
    (R : Fin k → Fin t → Bool) (i : Fin N) (j : Fin k) (a : Fin t)
    (hp : P i j = true) (hr : R j a = true) :
    (if Q i = true then 2 else 1) ≤ weight P Q R i j := by
  have h : 1 ≤ ∑ x, if P i j = true ∧ R j x = true then (1 : ℕ) else 0 := by
    calc
      _ = (if P i j = true ∧ R j a = true then (1 : ℕ) else 0) :=
        (ite_eq_left ⟨hp, hr⟩).symm
      _ ≤ _ := single_le_sum
        (f := fun x => if P i j = true ∧ R j x = true then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
  unfold weight
  simp only [hp, true_and] at h ⊢
  split <;> omega

private theorem at_two (P : Fin N → Fin k → Bool) (Q : Fin N → Bool)
    (R : Fin k → Fin t → Bool) (i : Fin N) (j : Fin k) (a d : Fin t)
    (hne : a ≠ d) (hp : P i j = true) (ha : R j a = true) (hd : R j d = true) :
    2 ≤ weight P Q R i j := by
  unfold weight
  apply le_trans _ (Nat.le_add_left _ _)
  calc
    2 = ∑ x ∈ ({a,d} : Finset (Fin t)), if P i j = true ∧ R j x = true then 1 else 0 := by
      rw [sum_pair hne]
      simp [hp, ha, hd]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

private theorem one_bound {C : Fin N → Fin k → Fin t → Bool} {D : Fin N → Fin k → Bool}
    {M : ℕ} (h : StarBound C D M) (f : Fin k → Fin t) (b : Bool) :
    2 * (∑ i, one C D f b i) ≤ M := by
  let U : Fin N → ℕ := fun i => ∑ j, if C i j (f j) = b then 1 else 0
  let V : Fin N → ℕ := fun i => 2 * ∑ j, if C i j (f j) = b ∧ D i j = b then 1 else 0
  let Q := fun i => decide (U i ≤ V i)
  let P := fun i j => decide (C i j (f j) = b ∧ (Q i = true → D i j = b))
  let R := fun j a => decide (a = f j)
  have hD : ∀ i j, P i j = true → Q i = true → D i j = b := by
    intro i j hp
    exact (of_decide_eq_true hp).2
  have hC : ∀ i j a, P i j = true → R j a = true → C i j a = b := by
    intro i j a hp hr
    have ha : a = f j := of_decide_eq_true hr
    rw [ha]
    exact (of_decide_eq_true hp).1
  apply le_trans _ (h P Q R b hD hC)
  refine Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => ?_))
  change max (U i) (V i) ≤ _
  have hr (j) : R j (f j) = true := decide_eq_true rfl
  by_cases huv : U i ≤ V i
  · have hq : Q i = true := decide_eq_true huv
    rw [max_eq_right huv]
    unfold V
    rw [mul_sum]
    refine sum_le_sum (fun j _ => ?_)
    split
    · next hj =>
      have hp : P i j = true := decide_eq_true ⟨hj.1, fun _ => hj.2⟩
      simpa only [ite_eq_left hq, Nat.mul_one] using at_one P Q R i j (f j) hp (hr j)
    · simp
  · have hq : Q i ≠ true := fun hq => huv (of_decide_eq_true hq)
    rw [max_eq_left (lt_of_not_ge huv).le]
    unfold U
    refine sum_le_sum (fun j _ => ?_)
    split
    · next hj =>
      have hp : P i j = true := decide_eq_true ⟨hj, fun e => (hq e).elim⟩
      simpa only [ite_eq_right hq] using at_one P Q R i j (f j) hp (hr j)
    · exact Nat.zero_le _

private theorem two_bound {C : Fin N → Fin k → Fin t → Bool} {D : Fin N → Fin k → Bool}
    {M : ℕ} (h : StarBound C D M) (a d : Fin t) (b : Bool) :
    2 * (∑ i, two C a d b i) ≤ M := by
  let P := fun i j => decide (a ≠ d ∧ C i j a = b ∧ C i j d = b)
  let Q : Fin N → Bool := fun _ => false
  let R := fun (_ : Fin k) (x : Fin t) => decide (x = a ∨ x = d)
  have hD : ∀ i j, P i j = true → Q i = true → D i j = b := by simp [Q]
  have hC : ∀ i j x, P i j = true → R j x = true → C i j x = b := by
    intro i j x hp hr
    rcases of_decide_eq_true hr with rfl | rfl
    · exact (of_decide_eq_true hp).2.1
    · exact (of_decide_eq_true hp).2.2
  apply le_trans _ (h P Q R b hD hC)
  refine Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => ?_))
  rw [two, mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  split
  · next hj =>
    rw [Nat.mul_one]
    exact at_two P Q R i j a d hj.1 (decide_eq_true hj)
      (decide_eq_true (.inl rfl)) (decide_eq_true (.inr rfl))
  · simp

private theorem graph_test (N k t m : ℕ) (hm : 0 < m) (hn : N*(k+1)+k*t = 2*m-1)
    (yes : claim) :
    ∃ (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool),
      (∀ (f : Fin k → Fin t) (b : Bool), 2*(∑ i, one C D f b i) ≤ N*(k+1)+k*t) ∧
      (∀ (a d : Fin t) (b : Bool), 2*(∑ i, two C a d b i) ≤ N*(k+1)+k*t) := by
  obtain ⟨C, D, h⟩ := star_bound hm hn yes
  exact ⟨C, D, one_bound h, two_bound h⟩

end StarOK

open Finset
namespace StarOK
variable {N k t : ℕ}

/-- Two edges from one leaf when its two distinct test vertices both give b. -/
private noncomputable def doubleTerm (f : Fin t → Bool) (a d : Fin t) (b : Bool) : ℝ :=
  2 * ((if a ≠ d ∧ f a = b ∧ f d = b then 1 else 0 : ℕ) : ℝ)

private theorem double_identity (f : Fin t → Bool) (e : Bool) (a d : Fin t) :
    doubleTerm f a d true + doubleTerm f a d false =
      1 + sg (f a) e * sg (f d) e - (if a = d then 2 else 0) := by
  by_cases h : a = d
  · subst d
    cases ha : f a <;> cases e <;> norm_num [doubleTerm, sg, ha]
  · cases ha : f a <;> cases hd : f d <;> cases e <;>
      norm_num [doubleTerm, sg, h, ha, hd]

/-- Summing over the ordered pair of indices, including the zero diagonal. -/
private theorem double_row (f : Fin t → Bool) (e : Bool) (ht : 0 < t) :
    (∑ a, ∑ d, (doubleTerm f a d true + doubleTerm f a d false)) =
      (t : ℝ)^2 - 2*t + (t : ℝ)^2 * (av fun a => sg (f a) e)^2 := by
  have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have ha : (t : ℝ)^2 * (av fun a => sg (f a) e)^2 = (∑ a, sg (f a) e)^2 := by
    rw [← mul_pow, av, Fintype.card_fin, mul_div_cancel₀ _ hne]
  have hs : (∑ a, ∑ d, sg (f a) e * sg (f d) e) = (∑ a, sg (f a) e)^2 := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [ha]
  simp_rw [double_identity f e]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hs]
  simp [Finset.sum_ite_eq]
  ring

private theorem double_comm {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    (f : A → B → I → ℝ) :
    (∑ a, ∑ d, ∑ i, f a d i) = ∑ i, ∑ a, ∑ d, f a d i := by
  calc
    _ = ∑ a, ∑ i, ∑ d, f a d i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem double_star (C : Fin N → Fin k → Fin t → Bool)
    (D : Fin N → Fin k → Bool) (ht : 0 < t) (i : Fin N) :
    (∑ a, ∑ d, ((two C a d true i : ℝ) + (two C a d false i : ℝ))) =
      k * ((t : ℝ)^2 - 2*t) + (t : ℝ)^2 * bias C D i := by
  have expand (a d : Fin t) :
      (two C a d true i : ℝ) + (two C a d false i : ℝ) =
        ∑ j, (doubleTerm (C i j) a d true + doubleTerm (C i j) a d false) := by
    simp only [two, doubleTerm, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [expand]
  rw [double_comm]
  calc
    _ = ∑ j, ((t : ℝ)^2 - 2*t + (t : ℝ)^2 * (av fun a => sg (C i j a) (D i j))^2) :=
      Finset.sum_congr rfl fun j _ => double_row (C i j) (D i j) ht
    _ = _ := by
      simp [Finset.sum_add_distrib, bias, Finset.mul_sum]
      exact (mul_sub _ _ _).symm

private theorem double_bound {N k t : ℕ} (C : Fin N → Fin k → Fin t → Bool)
    (D : Fin N → Fin k → Bool) (ht : 0 < t) (hkt : 100*k ≤ t) (hn : 100*k*t ≤ N)
    (h : ∀ (a d : Fin t) (b : Bool),
      2*(∑ i, two C a d b i) ≤ N*(k+1)+k*t) :
    ∑ i, bias C D i ≤ 11/10 * (N : ℝ) := by
  have hpair (a d : Fin t) :
      (∑ i, ((two C a d true i : ℝ) + (two C a d false i : ℝ))) ≤
        (N : ℝ)*(k+1)+k*t := by
    have hb (b : Bool) :
        2*(∑ i, (two C a d b i : ℝ)) ≤ (N : ℝ)*(k+1)+k*t := by
      exact_mod_cast h a d b
    rw [Finset.sum_add_distrib]
    linarith only [hb true, hb false]
  have hall : (∑ a, ∑ d, ∑ i, ((two C a d true i : ℝ) + (two C a d false i : ℝ))) ≤
      ∑ _a : Fin t, ∑ _d : Fin t, ((N : ℝ)*(k+1)+k*t) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d _ => hpair a d
  rw [double_comm] at hall
  simp_rw [double_star C D ht] at hall
  rw [Finset.sum_add_distrib, ← Finset.mul_sum univ (bias C D) ((t : ℝ)^2)] at hall
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hkt' : 100*(k : ℝ) ≤ t := by exact_mod_cast hkt
  have hn' : 100*(k : ℝ)*t ≤ N := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (pow_pos ht' 2)
  linarith only [hall,
    mul_le_mul_of_nonneg_left hkt' (mul_nonneg hN ht'.le),
    mul_le_mul_of_nonneg_left hn' (sq_nonneg (t : ℝ)),
    mul_nonneg hN (sq_nonneg (t : ℝ))]

end StarOK

open Finset

namespace StarOK

private theorem exp_lower (x : ℝ) (h : |x| ≤ 1/2) :
    1 + x + x^2/4 ≤ Real.exp x := by
  have hx : 0 ≤ x/2 + 1 := by linarith only [(abs_le.mp h).1]
  calc
    _ = (x/2 + 1) * (x/2 + 1) := by ring
    _ ≤ Real.exp (x/2) * Real.exp (x/2) :=
      mul_self_le_mul_self hx (Real.add_one_le_exp _)
    _ = Real.exp x := by rw [← Real.exp_add, add_halves]

private theorem exp_from_recip (x y : ℝ) (hy : 0 ≤ y) (h : 1 ≤ y * (1-x)) :
    Real.exp x ≤ y := by
  have hr := h.trans (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg x) hy)
  rw [Real.exp_neg, ← div_eq_mul_inv] at hr
  simpa only [one_mul] using (le_div_iff₀ (Real.exp_pos x)).mp hr

private theorem exp_upper (x : ℝ) (h : |x| ≤ 1/2) :
    Real.exp x ≤ 1 + x + 2*x^2 := by
  apply exp_from_recip
  · linarith only [(abs_le.mp h).1, sq_nonneg x]
  · have hx : 0 ≤ 1 - 2*x := by linarith only [(abs_le.mp h).2]
    nlinarith only [mul_nonneg (sq_nonneg x) hx]

private theorem exp_split (x : ℝ) :
    Real.exp x ≤ Real.exp 1 + Real.exp (2*x)/Real.exp 5000 +
      Real.exp 5000 * max x 0 := by
  have hq := (div_pos (Real.exp_pos (2*x)) (Real.exp_pos 5000)).le
  have hm := mul_nonneg (Real.exp_pos 5000).le (le_max_right x 0)
  have he := Real.exp_pos 1
  by_cases hx : x ≤ 1
  · linarith only [hq, hm, Real.exp_le_exp.mpr hx]
  by_cases hy : 5000 ≤ x
  · have h : Real.exp x ≤ Real.exp (2*x) / Real.exp 5000 := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hy])
    linarith only [he, h, hm]
  · have h : Real.exp x ≤ Real.exp 5000 * max x 0 := by
      apply (Real.exp_le_exp.mpr (le_of_not_ge hy)).trans
      exact le_mul_of_one_le_right (Real.exp_pos 5000).le
        ((le_of_not_ge hx).trans (le_max_left x 0))
    linarith only [he, hq, h]

private theorem moment_local (t m : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/4)
    (hm : |m| ≤ 1) :
    Real.exp (t*m + 3*t^2/16 - 4*t^2*m^2) ≤ 1 + t*m + t^2/4 := by
  let z := t*m + t^2/4
  have hz : -(1/2 : ℝ) ≤ z := by
    dsimp [z]
    linarith only [hu, mul_le_mul_of_nonneg_left (abs_le.mp hm).1 ht, sq_nonneg t]
  have hsq : t^2 ≤ 1/4 := by nlinarith only [ht, hu]
  calc
    _ ≤ Real.exp (z - 2*z^2) := by
      apply Real.exp_le_exp.mpr
      dsimp [z]
      nlinarith only [sq_nonneg (t*m - t^2/4),
        mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]
    _ ≤ 1 + z := by
      apply exp_from_recip _ _ (by linarith only [hz])
      have h : 0 ≤ 1 + 2*z := by linarith only [hz]
      nlinarith only [mul_nonneg (sq_nonneg z) h]
    _ = _ := by dsimp [z]; ring

private theorem moment_sum {k : ℕ} (r : ℝ) (hr : 0 < r)
    (hk : (k : ℝ) = r^2) (μ : Fin k → ℝ) (hd : ∑ j, (μ j)^2 ≤ 2) :
    -(2*r) ≤ ∑ j, μ j ∧ ∑ j, μ j ≤ 2*r := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := μ)
  rw [card_univ, Fintype.card_fin, hk] at h
  apply abs_le_of_sq_le_sq' _ (by linarith only [hr])
  apply h.trans
  nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg r), sq_nonneg r]

private theorem moment_prod_lower {k : ℕ} (t r : ℝ) (ht : 0 ≤ t)
    (hu : t ≤ 1/4) (htr : t*r = 16) (hkt : (k : ℝ)*t^2 = 256)
    (μ M : Fin k → ℝ) (hb : ∀ j, |μ j| ≤ 1) (hd : ∑ j, (μ j)^2 ≤ 2)
    (hs : -(2*r) ≤ ∑ j, μ j)
    (hm : ∀ j, 1 + t*μ j + t^2/4 ≤ M j) :
    Real.exp 3 ≤ ∏ j, M j := by
  calc
    _ ≤ Real.exp (∑ j, (t*μ j + 3*t^2/16 - 4*t^2*(μ j)^2)) := by
      apply Real.exp_le_exp.mpr
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      have hsq : t^2 ≤ 1/4 := by nlinarith only [ht, hu]
      nlinarith only [hkt, htr, hsq, mul_le_mul_of_nonneg_left hs ht,
        mul_le_mul_of_nonneg_left hd (sq_nonneg t)]
    _ ≤ ∏ j, M j := by
      rw [Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun j _ => (moment_local t (μ j) ht hu (hb j)).trans (hm j))

private theorem moment_prod_upper {k : ℕ} (t r : ℝ) (ht : 0 ≤ t)
    (htr : t*r = 16) (hkt : (k : ℝ)*t^2 = 256) (μ L : Fin k → ℝ)
    (hs : ∑ j, μ j ≤ 2*r) (hl : ∀ j, L j ≤ 1 + (2*t)*μ j + 2*(2*t)^2)
    (hp : ∀ j, 0 ≤ L j) :
    ∏ j, L j ≤ Real.exp 5000 := by
  calc
    _ ≤ Real.exp (∑ j, ((2*t)*μ j + 2*(2*t)^2)) := by
      rw [Real.exp_sum]
      apply prod_le_prod₀ (fun j _ => hp j)
      intro j _
      linarith only [hl j, Real.add_one_le_exp ((2*t)*μ j + 2*(2*t)^2)]
    _ ≤ Real.exp 5000 := by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      nlinarith only [hkt, htr, mul_le_mul_of_nonneg_left hs ht]

private theorem moment_bound {k : ℕ} (r : ℝ) (hr : 1000 + 1000 * Real.exp 5000 ≤ r)
    (hk : (k : ℝ) = r^2) (μ M L : Fin k → ℝ) (hb : ∀ j, |μ j| ≤ 1)
    (hd : ∑ j, (μ j)^2 ≤ 2) (hm : ∀ j, 1 + (16/r)*μ j + (16/r)^2/4 ≤ M j)
    (hl : ∀ j, L j ≤ 1 + (32/r)*μ j + 2*(32/r)^2) (hp : ∀ j, 0 ≤ L j)
    (E : ℝ) (he : ∏ j, M j ≤ Real.exp 1 + (∏ j, L j)/Real.exp 5000 +
      Real.exp 5000 * (16/r)*E) : 10 ≤ E := by
  have hR := Real.exp_pos 5000
  have hr0 : 0 < r := by linarith only [hr, hR]
  have ht : 0 < 16/r := div_pos (by norm_num) hr0
  have hu : 16/r ≤ 1/4 := by
    apply (div_le_iff₀ hr0).mpr
    linarith only [hr, hR]
  have htr : (16/r)*r = 16 := div_mul_cancel₀ 16 hr0.ne'
  have hkt : (k : ℝ)*(16/r)^2 = 256 := by
    rw [hk, ← mul_pow, mul_comm, htr]
    norm_num
  obtain ⟨hs₁, hs₂⟩ := moment_sum r hr0 hk μ hd
  have hlo := moment_prod_lower _ _ ht.le hu htr hkt μ M hb hd hs₁ hm
  rw [show (32:ℝ)/r = 2*(16/r) by ring] at hl
  have hhi := moment_prod_upper _ _ ht.le htr hkt μ L hs₂ hl hp
  have hq : (∏ j, L j)/Real.exp 5000 ≤ 1 := (div_le_one hR).mpr hhi
  have hsmall : Real.exp 5000 * (16/r) * 10 ≤ 1 := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_iff₀ hr0).mpr
    linarith only [hr, hR]
  have hgap : Real.exp 1 + 2 ≤ Real.exp 3 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) (Real.exp_pos 1).le
    rw [← Real.exp_add, show (2:ℝ) + 1 = 3 by norm_num] at h
    linarith only [h, Real.add_one_le_exp 1]
  by_contra! h
  have hE := mul_lt_mul_of_pos_left h (mul_pos hR ht)
  linarith only [he, hlo, hq, hgap, hsmall, hE]

end StarOK

open Finset
namespace StarOK

variable {A : Type} [Fintype A]

private theorem avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private theorem avg_add (f g : A → ℝ) :
    av (fun a => f a + g a) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]

private theorem avg_mul (c : ℝ) (f : A → ℝ) :
    av (fun a => c * f a) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

private theorem avg_div (c : ℝ) (f : A → ℝ) :
    av (fun a => f a / c) = av f / c := by
  unfold av
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_right_comm _ _ _

private theorem avg_const [Nonempty A] (c : ℝ) : av (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [av, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

private theorem avg_sum {B : Type} [Fintype B] (f : B → A → ℝ) :
    av (fun a => ∑ j, f j a) = ∑ j, av (f j) := by
  unfold av
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private theorem avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)

variable {k t N : ℕ}

private theorem mgf (z : Fin k → Fin t → ℝ) (u : ℝ) :
    av (fun f : Fin k → Fin t => Real.exp (u * ∑ j, z j (f j))) =
      ∏ j, av (fun a => Real.exp (u * z j a)) := by
  simp only [av, mul_sum, Real.exp_sum, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin t) (fun j a => Real.exp (u * z j a))]

private theorem mgf_low [Nonempty (Fin t)] (z : Fin t → ℝ)
    (hz : ∀ a, |z a| = 1) (u : ℝ) (hu : |u| ≤ 1/2) :
    1 + u * av z + u^2/4 ≤ av (fun a => Real.exp (u * z a)) := by
  have h : ∀ a, 1 + u * z a + u^2/4 ≤ Real.exp (u * z a) := by
    intro a
    have e := exp_lower (u * z a) (by simpa [abs_mul,hz] using hu)
    rwa [mul_pow, ← sq_abs (z a), hz, one_pow, mul_one] at e
  have q := avg_mono h
  simpa only [avg_add,avg_const,avg_mul] using q

private theorem mgf_high [Nonempty (Fin t)] (z : Fin t → ℝ)
    (hz : ∀ a, |z a| = 1) (u : ℝ) (hu : |u| ≤ 1/2) :
    av (fun a => Real.exp (u * z a)) ≤ 1 + u * av z + 2*u^2 := by
  have h : ∀ a, Real.exp (u * z a) ≤ 1 + u * z a + 2*u^2 := by
    intro a
    have e := exp_upper (u * z a) (by simpa [abs_mul,hz] using hu)
    rwa [mul_pow, ← sq_abs (z a), hz, one_pow, mul_one] at e
  have q := avg_mono h
  simpa only [avg_add,avg_const,avg_mul] using q

private theorem split_avg [Nonempty A] (S : A → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    av (fun f => Real.exp (u * S f)) ≤ Real.exp 1 +
      av (fun f => Real.exp ((2*u) * S f)) / Real.exp 5000 +
        Real.exp 5000 * u * av (fun f => max (S f) 0) := by
  have h := avg_mono (fun f => exp_split (u * S f))
  have e (f : A) : Real.exp 5000 * max (u * S f) 0 =
      Real.exp 5000 * u * max (S f) 0 := by
    rw [mul_assoc, mul_max_of_nonneg _ _ hu, mul_zero]
  simp only [e, ← mul_assoc,avg_add,avg_const,avg_div,avg_mul] at h
  exact h

private theorem one_star [Nonempty (Fin t)] (r : ℝ) (hr : 1000 + 1000 * Real.exp 5000 ≤ r)
    (hk : (k : ℝ) = r^2) (z : Fin k → Fin t → ℝ) (hz : ∀ j a, |z j a| = 1)
    (hd : ∑ j, (av (z j))^2 ≤ 2) :
    10 ≤ av (fun f : Fin k → Fin t => max (∑ j, z j (f j)) 0) := by
  have hr0 : 0 < r := by linarith [Real.exp_pos 5000]
  have hb (j : Fin k) : |av (z j)| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · simpa only [avg_const] using
        avg_mono (fun a => (abs_le.mp (hz j a).le).1)
    · simpa only [avg_const] using
        avg_mono (fun a => (abs_le.mp (hz j a).le).2)
  have hu : |16/r| ≤ 1/2 := by
    rw [abs_of_pos (by positivity : 0 < (16:ℝ)/r)]
    apply (div_le_iff₀ hr0).mpr
    linarith [Real.exp_pos 5000]
  have hv : |32/r| ≤ 1/2 := by
    rw [abs_of_pos (by positivity : 0 < (32:ℝ)/r)]
    apply (div_le_iff₀ hr0).mpr
    linarith [Real.exp_pos 5000]
  refine moment_bound r hr hk (fun j => av (z j))
    (fun j => av (fun a => Real.exp ((16/r) * z j a)))
    (fun j => av (fun a => Real.exp ((32/r) * z j a)))
    hb hd (fun j => mgf_low _ (hz j) _ hu) (fun j => mgf_high _ (hz j) _ hv)
    (fun j => avg_nonneg fun _ => (Real.exp_pos _).le) _ ?_
  rw [← mgf z (16/r), ← mgf z (32/r), show (32:ℝ)/r = 2*(16/r) by ring]
  exact split_avg (fun f : Fin k → Fin t => ∑ j, z j (f j)) _ (by positivity)

variable (C : Fin N → Fin k → Fin t → Bool) (D : Fin N → Fin k → Bool)

private noncomputable def gain (i : Fin N) (f : Fin k → Fin t) : ℝ :=
  max (∑ j, sg (C i j (f j)) (D i j)) 0

private theorem choices (i : Fin N) (f : Fin k → Fin t) :
    (k : ℝ) + gain C D i f ≤ (one C D f true i : ℝ) + (one C D f false i : ℝ) := by
  let x (b : Bool) (j : Fin k) : ℕ := if C i j (f j) = b then 1 else 0
  let y (b : Bool) (j : Fin k) : ℕ := if C i j (f j) = b ∧ D i j = b then 1 else 0
  have h₁ (b : Bool) : (∑ j, (x b j : ℝ)) ≤ (one C D f b i : ℝ) := by
    rw [← Nat.cast_sum, Nat.cast_le]
    exact le_max_left _ _
  have h₂ (b : Bool) : (∑ j, 2 * (y b j : ℝ)) ≤ (one C D f b i : ℝ) := by
    rw [← mul_sum, ← Nat.cast_sum]
    exact_mod_cast (show 2 * ∑ j, y b j ≤ one C D f b i from le_max_right _ _)
  have units : (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
  unfold gain
  rw [add_max,add_zero]
  apply max_le
  · refine le_trans ?_ (add_le_add (h₂ true) (h₂ false))
    rw [units, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    dsimp [y,sg]
    cases C i j (f j) <;> cases D i j <;> norm_num
  · refine le_trans ?_ (add_le_add (h₁ true) (h₁ false))
    rw [units, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    dsimp [x]
    cases C i j (f j) <;> norm_num

private theorem gain_budget (f : Fin k → Fin t)
    (h : ∀ (f : Fin k → Fin t) (b : Bool),
      2*(∑ i, one C D f b i) ≤ N*(k+1)+k*t) :
    ∑ i, gain C D i f ≤ (N : ℝ) + k*t := by
  have c : (∑ i, ((k : ℝ) + gain C D i f)) ≤
      ∑ i, ((one C D f true i : ℝ) + (one C D f false i : ℝ)) :=
    sum_le_sum fun i _ => choices C D i f
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at c
  have a (b : Bool) :
      2*(∑ i, (one C D f b i : ℝ)) ≤ (N : ℝ)*(k+1)+k*t := by
    exact_mod_cast h f b
  linarith only [c, a true, a false]

private theorem incompatible (r : ℝ) (hr : 1000 + 1000 * Real.exp 5000 ≤ r)
    (hk : (k : ℝ) = r^2) (ht : 0 < t) (hn : 100*k*t ≤ N) (hN : 0 < N)
    (h : ∀ (f : Fin k → Fin t) (b : Bool), 2*(∑ i, one C D f b i) ≤ N*(k+1)+k*t)
    (d : ∑ i, bias C D i ≤ 11/10 * (N : ℝ)) : False := by
  let _ : NeZero t := ⟨ht.ne'⟩
  have per (i : Fin N) : 10 ≤ av (gain C D i) + 5 * bias C D i := by
    by_cases hd : bias C D i ≤ 2
    · have z : 10 ≤ av (gain C D i) :=
        one_star r hr hk (fun j a => sg (C i j a) (D i j))
          (fun j a => by unfold sg; split <;> norm_num) hd
      have nn : 0 ≤ bias C D i := sum_nonneg fun j _ => sq_nonneg _
      linarith only [z,nn]
    · have nn : 0 ≤ av (gain C D i) := avg_nonneg fun _ => le_max_right _ _
      linarith only [nn,hd]
  have hi : ∑ i, av (gain C D i) ≤ (N : ℝ) + k*t := by
    rw [← avg_sum (gain C D)]
    simpa only [avg_const] using avg_mono (fun f => gain_budget C D f h)
  have low := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at low
  have a : 100*(k : ℝ)*t ≤ (N : ℝ) := by exact_mod_cast hn
  have b : 0 < (N : ℝ) := by exact_mod_cast hN
  linarith only [a,b,d,hi,low]

end StarOK

open StarOK

/-- Star centers and external neighbors give a counterexample at odd order. -/
theorem result : ¬ claim := by
  intro yes
  obtain ⟨w,hw⟩ := exists_nat_gt (1000 + 1000 * Real.exp 5000)
  let r := 2*w
  let k := r^2
  let t := 100*k+2
  let N := 100*k*t+1
  let l := 2*w*w
  let m := N*l + 50*k*t + l*t + 1
  have hk : k = 2*l := by dsimp [k,r,l]; ring
  have hp : 0 < m := Nat.zero_lt_succ _
  have he : N*(k+1)+k*t+1 = 2*m := by
    calc
      _ = N*k + (100*k*t+1) + k*t+1 := by rw [mul_add,mul_one]
      _ = 2*m := by
        unfold m
        rw [hk]
        ring
  have ht : 0 < t := by unfold t; omega
  have hn : 100*k*t ≤ N := Nat.le_succ _
  have hN : 0 < N := Nat.zero_lt_succ _
  have hr : 1000 + 1000 * Real.exp 5000 ≤ (r : ℝ) := by
    apply hw.le.trans
    exact_mod_cast (show w ≤ r by unfold r; omega)
  have hkr : (k : ℝ) = (r : ℝ)^2 := by simp [k]
  obtain ⟨C,D,h₁,h₂⟩ := graph_test N k t m hp (by omega) yes
  exact incompatible C D _ hr hkr ht hn hN h₁
    (double_bound C D ht (by unfold t; omega) hn h₂)

end D5.S3.Combinatorics.Graph.SharedStarColoring.Refutation
