/- GID: D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots
   mirror-E: none(waiver:source-graph-domination-identities)
   anchors: []
   utility: none
   digest: Square-flower domination counts, odd-petal positivity, and complex root bounds. -/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination roots of square friendship graphs

Jahari–Alikhani, arXiv:1501.05856v1, §2, Conjecture 1 and Question 2.
There is one hub and three other vertices per square, in path order.
-/

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

abbrev Vertex (n : ℕ) := Option (Fin n × Fin 3)
private abbrev Petal := Finset (Fin 3)

private abbrev pathAdj (a b : Fin 3) : Prop :=
  (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)

/-- The four edges in petal `i` form the cycle hub–(i,0)–(i,1)–(i,2)–hub. -/
def squareFriendship (n : ℕ) : SimpleGraph (Vertex n) where
  Adj
    | none, none => False
    | none, some (_, b) => b ≠ 1
    | some (_, a), none => a ≠ 1
    | some (i, a), some (j, b) => i = j ∧ pathAdj a b
  symm := by
    constructor
    rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (_ | ⟨i, a⟩)
    · exact id
    · rintro ⟨_, (⟨ha, hn⟩ | ⟨ha, hn⟩)⟩ <;> exact hn ha

/-- Domination uses closed neighborhoods. -/
def Dominates {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, w = v ∨ G.Adj v w

private def selected {n : ℕ} (hub : Bool) (petals : Fin n → Petal) :
    Vertex n → Prop
  | none => hub = true
  | some (i, k) => k ∈ petals i

private instance {n : ℕ} (hub : Bool) (petals : Fin n → Petal) :
    DecidablePred (selected hub petals) :=
  fun v => match v with
    | none => inferInstanceAs (Decidable (hub = true))
    | some (i, k) => inferInstanceAs (Decidable (k ∈ petals i))

private def assemble {n : ℕ} (hub : Bool) (petals : Fin n → Petal) :
    Finset (Vertex n) :=
  Finset.univ.filter (selected hub petals)

private theorem mem_assemble {n : ℕ} (hub : Bool) (petals : Fin n → Petal)
    (v : Vertex n) : v ∈ assemble hub petals ↔ selected hub petals v := by
  simp [assemble]

/-- The hub bit and the independent restrictions to the `n` petals recover the set. -/
private def petalEquiv (n : ℕ) : Finset (Vertex n) ≃ Bool × (Fin n → Petal) where
  toFun S := (decide (none ∈ S), fun i => Finset.univ.filter (fun k => some (i, k) ∈ S))
  invFun p := assemble p.1 p.2
  left_inv S := by
    ext v
    cases v with
    | none => simp [mem_assemble, selected]
    | some ik =>
      obtain ⟨i, k⟩ := ik
      simp [mem_assemble, selected]
  right_inv p := by
    obtain ⟨hub, petals⟩ := p
    apply Prod.ext
    · cases hub <;> simp [mem_assemble, selected]
    · funext i
      ext k
      simp [mem_assemble, selected]

private theorem card_assemble {n : ℕ} (hub : Bool) (petals : Fin n → Petal) :
    (assemble hub petals).card = (if hub then 1 else 0) + ∑ i, (petals i).card := by
  rw [assemble, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_option,
    Fintype.sum_prod_type]
  simp only [selected]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∑ y : Fin 3, if y ∈ petals i then (1 : ℕ) else 0) = (petals i).card
  rw [Finset.sum_boole]
  congr
  ext y
  simp

private def hubOK (S : Petal) : Prop := S.Nonempty
private def pathOK (S : Petal) : Prop := (1 : Fin 3) ∈ S ∨ (0 ∈ S ∧ 2 ∈ S)

private instance (S : Petal) : Decidable (hubOK S) :=
  inferInstanceAs (Decidable S.Nonempty)
private instance (S : Petal) : Decidable (pathOK S) :=
  inferInstanceAs (Decidable ((1 : Fin 3) ∈ S ∨ (0 ∈ S ∧ 2 ∈ S)))

private theorem dominates_assemble {n : ℕ} (hub : Bool) (petals : Fin n → Petal) :
    Dominates (squareFriendship n) (assemble hub petals) ↔
      if hub then ∀ i, hubOK (petals i)
      else (∀ i, pathOK (petals i)) ∧ ¬ ∀ i, petals i = {1} := by
  have atHub :
      (∃ w ∈ assemble hub petals, w = none ∨ (squareFriendship n).Adj none w) ↔
        hub = true ∨ ∃ i k, k ∈ petals i ∧ k ≠ 1 := by
    simp [Option.exists, Prod.exists, mem_assemble, selected, squareFriendship]
  have atPetal (i : Fin n) (k : Fin 3) :
      (∃ w ∈ assemble hub petals,
        w = some (i, k) ∨ (squareFriendship n).Adj (some (i, k)) w) ↔
        (hub = true ∧ k ≠ 1) ∨ ∃ j ∈ petals i, j = k ∨ pathAdj k j := by
    simp only [Option.exists, Prod.exists, mem_assemble, selected, squareFriendship,
      reduceCtorEq, false_or]
    constructor
    · rintro (h | ⟨j, l, hl, (⟨rfl, rfl⟩ | ⟨rfl, ha⟩)⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hl, Or.inl rfl⟩
      · exact Or.inr ⟨l, hl, Or.inr ha⟩
    · rintro (h | ⟨l, hl, (rfl | ha)⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, l, hl, Or.inl rfl⟩
      · exact Or.inr ⟨i, l, hl, Or.inr ⟨rfl, ha⟩⟩
  have localTrue (S : Petal) :
      (∀ k : Fin 3, k ≠ 1 ∨ ∃ j ∈ S, j = k ∨ pathAdj k j) ↔ hubOK S := by
    decide +revert
  have localFalse (S : Petal) :
      (∀ k : Fin 3, ∃ j ∈ S, j = k ∨ pathAdj k j) ↔ pathOK S := by
    decide +revert
  have localHub (S : Petal) (h : pathOK S) :
      (∃ k ∈ S, k ≠ (1 : Fin 3)) ↔ S ≠ {1} := by
    decide +revert
  simp only [Dominates, Option.forall, Prod.forall, atHub, atPetal]
  cases hub
  · simp only [Bool.false_eq_true, false_or, false_and,
      ↓reduceIte, localFalse]
    constructor
    · rintro ⟨⟨i, k, hk, hne⟩, hp⟩
      exact ⟨hp, fun h => (localHub _ (hp i)).mp ⟨k, hk, hne⟩ (h i)⟩
    · rintro ⟨hp, h⟩
      obtain ⟨i, hi⟩ := not_forall.mp h
      obtain ⟨k, hk, hne⟩ := (localHub _ (hp i)).mpr hi
      exact ⟨⟨i, k, hk, hne⟩, hp⟩
  · simp [localTrue]

open scoped Classical


/-- All finite vertex subsets that dominate the graph. -/
noncomputable def dominatingSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Dominates G)

/-- The ordinary domination polynomial sums one monomial per dominating subset. -/
noncomputable def dominationPolynomial {V R : Type*} [Fintype V] [CommRing R]
    (G : SimpleGraph V) : Polynomial R :=
  ∑ S ∈ dominatingSets G, Polynomial.X ^ S.card

private theorem sum_dominatingSets {V R : Type*} [Fintype V] [AddCommMonoid R]
    (G : SimpleGraph V) (weight : Finset V → R) :
    (∑ S ∈ dominatingSets G, weight S) =
      ∑ S : Finset V, if Dominates G S then weight S else 0 := by
  classical
  rw [dominatingSets, Finset.sum_filter]

/-- The quadratic obtained after extracting the local linear factor. -/
def A {R : Type*} [CommRing R] (x : R) : R := x ^ 2 + 3 * x + 3

private theorem hubChoices :
    Finset.univ.filter hubOK =
      ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset Petal) := by
  decide

private theorem pathChoices :
    Finset.univ.filter pathOK =
      ({{1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset Petal) := by
  decide

private theorem petalSizes :
    ({0, 1} : Petal).card = 2 ∧ ({0, 2} : Petal).card = 2 ∧
      ({1, 2} : Petal).card = 2 ∧ ({0, 1, 2} : Petal).card = 3 := by decide

private theorem hubFactor {R : Type*} [CommRing R] (x : R) :
    (∑ S : Petal, if hubOK S then x ^ S.card else 0) = x * A x := by
  rw [← Finset.sum_filter, hubChoices]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_singleton, pow_one, petalSizes.1, petalSizes.2.1, petalSizes.2.2.1, petalSizes.2.2.2, A]
  ring

private theorem pathFactor {R : Type*} [CommRing R] (x : R) :
    (∑ S : Petal, if pathOK S then x ^ S.card else 0) = x * (A x - 2) := by
  rw [← Finset.sum_filter, pathChoices]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.card_singleton, pow_one, petalSizes.1, petalSizes.2.1, petalSizes.2.2.1, petalSizes.2.2.2, A]
  ring

private theorem petalProduct {R : Type*} [CommRing R] (n : ℕ) (x : R)
    (ok : Petal → Prop) [DecidablePred ok] :
    (∑ f : Fin n → Petal, if ∀ i, ok (f i) then ∏ i, x ^ (f i).card else 0) =
      (∑ S : Petal, if ok S then x ^ S.card else 0) ^ n := by
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro f _
  have hp := Fintype.prod_ite_zero (p := fun i => ok (f i))
    (f := fun i => x ^ (f i).card)
  by_cases h : ∀ i, ok (f i) <;>
    simp only [h, ite_true, ite_false] at hp ⊢ <;> exact hp.symm

private theorem countWithHub {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (∑ f : Fin n → Petal,
      if Dominates (squareFriendship n) (assemble true f)
      then x ^ (assemble true f).card else 0) = x * (x * A x) ^ n := by
  classical
  rw [← hubFactor, ← petalProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [dominates_assemble, card_assemble]
  simp [pow_add, mul_ite, Finset.prod_pow_eq_pow_sum]

private theorem countWithoutHub {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (∑ f : Fin n → Petal,
      if Dominates (squareFriendship n) (assemble false f)
      then x ^ (assemble false f).card else 0) = (x * (A x - 2)) ^ n - x ^ n := by
  classical
  let singletonFamily : Fin n → Petal := fun _ => {1}
  have hExcluded :
      (∑ f : Fin n → Petal, if f = singletonFamily then ∏ i, x ^ (f i).card else 0) =
        x ^ n := by
    simp [singletonFamily]
  rw [← pathFactor, ← petalProduct, ← hExcluded, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [dominates_assemble, card_assemble]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Finset.prod_pow_eq_pow_sum]
  have he : (∀ i, f i = ({1} : Petal)) ↔ f = singletonFamily := by
    simp [funext_iff, singletonFamily]
  simp only [he]
  by_cases hf : f = singletonFamily
  · subst f
    simp [singletonFamily, pathOK]
  · simp [hf]

private theorem weightedCount {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (∑ S : Finset (Vertex n), if Dominates (squareFriendship n) S then x ^ S.card else 0) =
      x ^ n * (x * (A x) ^ n + (A x - 2) ^ n - 1) := by
  classical
  calc
    _ = ∑ p : Bool × (Fin n → Petal),
        if Dominates (squareFriendship n) (assemble p.1 p.2)
        then x ^ (assemble p.1 p.2).card else 0 := by
      symm
      exact Fintype.sum_equiv (petalEquiv n).symm _ _ (fun _ => rfl)
    _ = x ^ n * (x * (A x) ^ n + (A x - 2) ^ n - 1) := by
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_bool, countWithHub, countWithoutHub, mul_pow, mul_pow]
      ring

/-- Direct enumeration over the graph. The subtracted family chooses only the middle
vertex of every petal and leaves the hub undominated. -/
theorem squareFriendship_polynomial {R : Type*} [CommRing R] (n : ℕ) :
    dominationPolynomial (R := R) (squareFriendship n) =
      Polynomial.X ^ n * (Polynomial.X * (A Polynomial.X) ^ n
        + (A Polynomial.X - 2) ^ n - 1) := by
  classical
  rw [dominationPolynomial, sum_dominatingSets]
  exact weightedCount n Polynomial.X

private theorem squareFriendship_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (dominationPolynomial (squareFriendship n)).eval x =
      x ^ n * (x * (A x) ^ n + (A x - 2) ^ n - 1) := by
  rw [squareFriendship_polynomial]
  simp [A]

/-- The number of dominating sets, obtained by evaluating the polynomial at one. -/
theorem squareFriendship_dominationCount (n : ℕ) :
    (dominatingSets (squareFriendship n)).card = 7 ^ n + 5 ^ n - 1 := by
  have h := weightedCount n (1 : ℤ)
  simp only [one_pow, one_mul] at h
  rw [← sum_dominatingSets (squareFriendship n) (fun _ => (1 : ℤ))] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  norm_num [A] at h
  have hNat : 1 ≤ (7 : ℕ) ^ n + 5 ^ n := by
    have h7 : 0 < (7 : ℕ) ^ n := by positivity
    exact (Nat.succ_le_of_lt h7).trans (Nat.le_add_right _ _)
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hNat]
  exact h

private theorem A_pos (x : ℝ) : 0 < A x := by
  unfold A
  nlinarith [sq_nonneg (x + 3 / 2)]

private theorem bracket_negative_of_negative {n : ℕ} (hn : Odd n) {x : ℝ} (hx : x < 0) :
    x * (A x) ^ n + (A x - 2) ^ n - 1 < 0 := by
  have hA : 0 < (A x) ^ n := pow_pos (A_pos x) _
  by_cases h : x ≤ -1
  · have hp : (A x - 2) ^ n < (A x) ^ n :=
      hn.pow_lt_pow.mpr (by linarith)
    have hm := mul_le_mul_of_nonneg_right h hA.le
    linarith
  · have hAx : A x - 2 < 1 := by
      unfold A
      nlinarith [mul_neg_of_neg_of_pos hx (show 0 < x + 3 by linarith)]
    have hp : (A x - 2) ^ n < (1 : ℝ) ^ n := hn.pow_lt_pow.mpr hAx
    rw [one_pow] at hp
    linarith [mul_neg_of_neg_of_pos hx hA]

private theorem bracket_positive_of_positive {n : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < x * (A x) ^ n + (A x - 2) ^ n - 1 := by
  have hAx : 1 ≤ A x - 2 := by
    unfold A
    nlinarith [sq_nonneg x]
  have hp : (1 : ℝ) ^ n ≤ (A x - 2) ^ n := pow_le_pow_left₀ zero_le_one hAx _
  rw [one_pow] at hp
  linarith [mul_pos hx (pow_pos (A_pos x) n)]

/-- For odd petal counts the evaluation vanishes exactly at zero and is positive away from zero.
This proves Jahari–Alikhani's Conjecture 1. -/
theorem odd_real_root_iff_zero (n : ℕ) (hn : Odd n) (x : ℝ) :
    ((dominationPolynomial (squareFriendship n)).eval x = 0 ↔ x = 0) ∧
      (x ≠ 0 → 0 < (dominationPolynomial (squareFriendship n)).eval x) := by
  rw [squareFriendship_eval]
  have hpos (hx : x ≠ 0) : 0 < x ^ n * (x * (A x) ^ n + (A x - 2) ^ n - 1) := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact mul_pos_of_neg_of_neg (hn.pow_neg_iff.mpr h) (bracket_negative_of_negative hn h)
    · exact mul_pos (pow_pos h n) (bracket_positive_of_positive h)
  refine ⟨⟨?_, ?_⟩, hpos⟩
  · intro h
    by_contra hx
    exact (hpos hx).ne' h
  · rintro rfl
    have hn0 : n ≠ 0 := by
      rintro rfl
      norm_num at hn
    rw [zero_pow hn0, zero_mul]

private theorem norm_A_lower (z : ℂ) : ‖z‖ ^ 2 - 3 * ‖z‖ - 3 ≤ ‖A z‖ := by
  have h : z ^ 2 = (A z + -(3 * z)) + -3 := by unfold A; ring
  have hb : ‖z ^ 2‖ ≤ ‖A z‖ + ‖(3 : ℂ) * z‖ + ‖(3 : ℂ)‖ := by
    rw [h]
    calc
      _ ≤ ‖A z + -(3 * z)‖ + ‖-(3 : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖A z‖ + ‖-(3 * z)‖) + ‖-(3 : ℂ)‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ = _ := by simp
  rw [norm_pow, norm_mul] at hb
  have h3 : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
  rw [h3] at hb
  linarith

/-- The direct norm estimate after dividing the root equation by `A(z)^n`. -/
private theorem complex_root_exp_bound (n : ℕ) (z : ℂ)
    (hz : z ≠ 0) (hA : A z ≠ 0)
    (h : (dominationPolynomial (squareFriendship n)).eval z = 0) :
    ‖z‖ ≤ Real.exp (2 * (n : ℝ) / ‖A z‖) + (1 / ‖A z‖) ^ n := by
  rw [squareFriendship_eval] at h
  have hb := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  have he : z * (A z) ^ n = 1 - (A z - 2) ^ n := by
    apply eq_sub_of_add_eq
    exact sub_eq_zero.mp hb
  have hd : z = (1 / A z) ^ n - (1 - 2 / A z) ^ n := by
    calc
      z = (1 - (A z - 2) ^ n) / (A z) ^ n :=
        (eq_div_iff (pow_ne_zero _ hA)).mpr he
      _ = (1 / A z) ^ n - (1 - 2 / A z) ^ n := by
        have hone : (1 : ℂ) / (A z) ^ n = (1 / A z) ^ n := by
          rw [div_pow, one_pow]
        have htwo : (A z - 2) ^ n / (A z) ^ n = (1 - 2 / A z) ^ n := by
          rw [← div_pow, sub_div, div_self hA]
        rw [sub_div, hone, htwo]
  have hp : ‖1 - 2 / A z‖ ^ n ≤ Real.exp (2 * (n : ℝ) / ‖A z‖) := by
    have hm : ‖1 - 2 / A z‖ ≤ 1 + 2 / ‖A z‖ := by
      simpa [norm_div] using norm_sub_le (1 : ℂ) (2 / A z)
    calc
      _ ≤ (1 + 2 / ‖A z‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) hm _
      _ ≤ Real.exp (2 / ‖A z‖) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp (2 / ‖A z‖)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    ‖z‖ = ‖(1 / A z) ^ n - (1 - 2 / A z) ^ n‖ := congrArg norm hd
    _ ≤ ‖(1 / A z) ^ n‖ + ‖(1 - 2 / A z) ^ n‖ := norm_sub_le _ _
    _ ≤ _ := by simpa [norm_pow, norm_div, add_comm] using
      add_le_add_left hp ((1 / ‖A z‖) ^ n)

/-- For roots of modulus at least four, an implicit bound with the leading
quadratic coefficient one. -/
private theorem complex_root_log_bound (n : ℕ) (z : ℂ)
    (h : (dominationPolynomial (squareFriendship n)).eval z = 0) (hr : 4 ≤ ‖z‖) :
    (‖z‖ ^ 2 - 3 * ‖z‖ - 3) * Real.log (‖z‖ - 1) ≤ 2 * (n : ℝ) := by
  have hd : 1 ≤ ‖z‖ ^ 2 - 3 * ‖z‖ - 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ‖z‖ + 1 by positivity)]
  have hA : 1 ≤ ‖A z‖ := hd.trans (norm_A_lower z)
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at hr
  have hAz : A z ≠ 0 := by
    intro he
    rw [he, norm_zero] at hA
    norm_num at hA
  have hh := complex_root_exp_bound n z hz hAz h
  have hi : (1 / ‖A z‖) ^ n ≤ 1 := by
    simpa using (pow_le_pow_left₀ (a := 1 / ‖A z‖) (b := 1)
      (by positivity) ((div_le_iff₀ (by positivity : 0 < ‖A z‖)).mpr (by simpa using hA)) n)
  have hlog : Real.log (‖z‖ - 1) ≤ 2 * (n : ℝ) / ‖A z‖ :=
    (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith)
  have hloga : 0 ≤ Real.log (‖z‖ - 1) := Real.log_nonneg (by linarith)
  calc
    _ ≤ ‖A z‖ * Real.log (‖z‖ - 1) :=
      mul_le_mul_of_nonneg_right (norm_A_lower z) hloga
    _ ≤ _ := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < ‖A z‖)).mp hlog

/-- A uniform, explicit upper bound for every complex root, with a free positive
parameter `t`. -/
theorem complex_root_modulus_bound (n : ℕ) (z : ℂ)
    (h : (dominationPolynomial (squareFriendship n)).eval z = 0)
    (t : ℝ) (ht : 0 < t) :
    ‖z‖ ≤ max 4 (max (1 + Real.exp t) ((3 + Real.sqrt (21 + 8 * (n : ℝ) / t)) / 2)) := by
  by_contra! hr
  have h4 : 4 < ‖z‖ := (le_max_left _ _).trans_lt hr
  have hexp : 1 + Real.exp t < ‖z‖ :=
    ((le_max_left (1 + Real.exp t) _).trans (le_max_right 4 _)).trans_lt hr
  have hsqrt : (3 + Real.sqrt (21 + 8 * (n : ℝ) / t)) / 2 < ‖z‖ :=
    ((le_max_right (1 + Real.exp t) _).trans (le_max_right 4 _)).trans_lt hr
  have hlog : t ≤ Real.log (‖z‖ - 1) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hd : 0 ≤ ‖z‖ ^ 2 - 3 * ‖z‖ - 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h4.le) (show 0 ≤ ‖z‖ + 1 by positivity)]
  have hq := (mul_le_mul_of_nonneg_left hlog hd).trans
    (complex_root_log_bound n z h h4.le)
  have hq' := (le_div_iff₀ ht).mpr hq
  have hs : (Real.sqrt (21 + 8 * (n : ℝ) / t)) ^ 2 = 21 + 8 * (n : ℝ) / t :=
    Real.sq_sqrt (by positivity)
  have hw := pow_lt_pow_left₀ (show Real.sqrt (21 + 8 * (n : ℝ) / t) < 2 * ‖z‖ - 3
    by linarith) (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have hm : 8 * (n : ℝ) / t = 4 * (2 * (n : ℝ) / t) := by ring
  nlinarith [hq', hs, hw, hm]

end D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
