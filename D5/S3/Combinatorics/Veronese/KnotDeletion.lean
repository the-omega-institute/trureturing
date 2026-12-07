/- GID: D5/S3/Combinatorics/Veronese/KnotDeletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/KnotDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting knots acts on consecutive divided differences by a matrix with nonnegative minors. -/

import D5.S3.Combinatorics.Veronese.CoefficientMatrix
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Knot deletion and coefficient decimation

A single deletion acts on consecutive barycentric divided differences by nonnegative
combinations of at most two adjacent old rows. Expanding a minor in its rows shows
that only increasing choices of old rows can contribute.
-/

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Veronese.KnotDeletion

/-- Barycentric divided difference over a finite set of distinct knot indices. -/
noncomputable def dividedDifference {α : Type*} [DecidableEq α]
    (s : Finset α) (x y : α → ℝ) : ℝ :=
  ∑ i ∈ s, y i / ∏ j ∈ s.erase i, (x i - x j)

private theorem dividedDifference_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (x y : β → ℝ) :
    dividedDifference (s.map e) x y = dividedDifference s (x ∘ e) (y ∘ e) := by
  unfold dividedDifference
  rw [Finset.sum_map]
  simp only [← Finset.map_erase, Finset.prod_map, Function.comp_apply]

private noncomputable def commonDenominator {α : Type*} [DecidableEq α]
    (nodes : Finset α) (x : α → ℝ) (i : α) : ℝ :=
  ∏ j ∈ nodes.erase i, (x i - x j)

private theorem omittedDifference_common {α : Type*} [DecidableEq α]
    (nodes : Finset α) (x y : α → ℝ) (hx : Function.Injective x)
    (k : α) (hk : k ∈ nodes) :
    dividedDifference (nodes.erase k) x y =
      ∑ i ∈ nodes, y i * (x i - x k) / commonDenominator nodes x i := by
  unfold dividedDifference
  rw [← Finset.sum_erase_add nodes
    (fun i => y i * (x i - x k) / commonDenominator nodes x i) hk]
  simp only [sub_self, mul_zero, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  have hki : k ∈ nodes.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
  have hdiff : x i - x k ≠ 0 := sub_ne_zero.mpr (fun h => hik (hx h))
  have heq := Finset.mul_prod_erase (nodes.erase i) (fun j => x i - x j) hki
  have herase : (nodes.erase i).erase k = (nodes.erase k).erase i := by
    ext j
    simp only [Finset.mem_erase]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
  unfold commonDenominator
  rw [← heq, herase, mul_comm (x i - x k)]
  exact (mul_div_mul_right _ _ hdiff).symm

private theorem omittedDifference_blend {α : Type*} [DecidableEq α]
    (nodes : Finset α) (x y : α → ℝ) (hx : Function.Injective x)
    (a u b : α) (ha : a ∈ nodes) (hu : u ∈ nodes) (hb : b ∈ nodes)
    (hab : x a < x b) :
    dividedDifference (nodes.erase u) x y =
      ((x u - x a) / (x b - x a)) * dividedDifference (nodes.erase b) x y +
      ((x b - x u) / (x b - x a)) * dividedDifference (nodes.erase a) x y := by
  rw [omittedDifference_common nodes x y hx u hu,
    omittedDifference_common nodes x y hx b hb,
    omittedDifference_common nodes x y hx a ha,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hab' : x b - x a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  by_cases hden : commonDenominator nodes x i = 0
  · simp [hden]
  · field_simp [hab', hden]
    ring



/-- The ordered-minor condition for a rectangular matrix. On square matrices it
is definitionally Mathlib's total nonnegativity. -/
def HasNonnegativeMinors {ι κ : Type*} [PartialOrder ι] [PartialOrder κ]
    (M : Matrix ι κ ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃rows : Fin n → ι⦄ ⦃cols : Fin n → κ⦄, StrictMono rows → StrictMono cols →
    0 ≤ (M.submatrix rows cols).det

private theorem mul_hasNonnegativeMinors {ι κ γ : Type*} [LinearOrder ι] [LinearOrder κ]
    [PartialOrder γ] [Fintype κ] {A : Matrix ι κ ℝ} {B : Matrix κ γ ℝ}
    (hA : ∀ i j, 0 ≤ A i j)
    (horder : ∀ ⦃i i' j j'⦄, i < i' → A i j ≠ 0 → A i' j' ≠ 0 → j ≤ j')
    (hB : HasNonnegativeMinors B) : HasNonnegativeMinors (A * B) := by
  classical
  intro n rows cols hrows hcols
  let F : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  let v (i : Fin n) (k : κ) : Fin n → ℝ := A (rows i) k • fun j => B k (cols j)
  have hmat : (A * B).submatrix rows cols = fun i => ∑ k, v i k := by
    ext i j
    simp [v, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
  change 0 ≤ F ((A * B).submatrix rows cols)
  rw [hmat, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  apply Finset.sum_nonneg
  intro g _
  change 0 ≤ F (fun i => A (rows i) (g i) • fun j => B (g i) (cols j))
  rw [F.map_smul_univ]
  have hprod : 0 ≤ ∏ i, A (rows i) (g i) := Finset.prod_nonneg fun i _ => hA _ _
  by_cases hz : ∃ i, A (rows i) (g i) = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
  by_cases hg : Function.Injective g
  · have hgmono : StrictMono g := by
      intro i j hij
      have hle := horder (hrows hij) (fun h => hz ⟨i, h⟩) (fun h => hz ⟨j, h⟩)
      exact lt_of_le_of_ne hle (fun h => hij.ne (hg h))
    exact mul_nonneg hprod (hB hgmono hcols)
  · have hzero : F (fun i j => B (g i) (cols j)) = 0 :=
      F.map_eq_zero_of_not_injective _ (fun h => hg (fun _ _ eq => h (congrArg (fun k j => B k (cols j)) eq)))
    rw [hzero, smul_zero]

private def interval (N a b : ℕ) : Finset (Fin N) :=
  univ.filter fun i => a ≤ i.val ∧ i.val ≤ b

@[simp] private theorem mem_interval {N a b : ℕ} {i : Fin N} :
    i ∈ interval N a b ↔ a ≤ i.val ∧ i.val ≤ b := by simp [interval]

/-- The row of order-m divided differences starting at index i. -/
noncomputable def consecutive (m : ℕ) {n : ℕ} (x y : Fin (m + n) → ℝ) (i : Fin n) : ℝ :=
  dividedDifference (interval (m + n) i.val (i.val + m)) x y

private theorem succAbove_val {N : ℕ} (p : Fin (N + 1)) (i : Fin N) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by assumption)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_lt ‹_›)]
    rfl

private def leftKnot (m : ℕ) {n : ℕ} (i : Fin n) : Fin (m + (n + 1)) :=
  ⟨i.val, by have := i.isLt; omega⟩

private def rightKnot (m : ℕ) {n : ℕ} (i : Fin n) : Fin (m + (n + 1)) :=
  ⟨i.val + m + 1, by have := i.isLt; omega⟩

private def clippedKnot (m : ℕ) {n : ℕ} (p : Fin (m + (n + 1))) (i : Fin n) :
    Fin (m + (n + 1)) :=
  ⟨max i.val (min p.val (i.val + m + 1)), by have := i.isLt; omega⟩

private theorem interval_map_succAbove (m : ℕ) {n : ℕ} (p : Fin (m + (n + 1))) (i : Fin n) :
    (interval (m + n) i.val (i.val + m)).map
        ⟨p.succAbove, Fin.succAbove_right_injective⟩ =
      (interval (m + (n + 1)) i.val (i.val + m + 1)).erase (clippedKnot m p i) := by
  ext j
  simp only [Finset.mem_map, mem_interval, Finset.mem_erase, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp only [ne_eq, Fin.ext_iff, clippedKnot, succAbove_val]
    split <;> omega
  · rintro ⟨hne, hj⟩
    have hne' : j ≠ p := by
      intro h
      subst j
      apply hne
      apply Fin.ext
      simp only [clippedKnot]
      omega
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne'
    refine ⟨k, ?_, rfl⟩
    simp only [ne_eq, Fin.ext_iff, clippedKnot, succAbove_val] at hne hj
    split at hne <;> split at hj <;> omega

private theorem interval_erase_right (m : ℕ) {n : ℕ} (i : Fin n) :
    (interval (m + (n + 1)) i.val (i.val + m + 1)).erase (rightKnot m i) =
      interval (m + (n + 1)) i.val (i.val + m) := by
  ext j
  simp only [Finset.mem_erase, mem_interval, ne_eq, Fin.ext_iff, rightKnot]
  omega

private theorem interval_erase_left (m : ℕ) {n : ℕ} (i : Fin n) :
    (interval (m + (n + 1)) i.val (i.val + m + 1)).erase (leftKnot m i) =
      interval (m + (n + 1)) i.succ.val (i.succ.val + m) := by
  ext j
  simp only [Finset.mem_erase, mem_interval, ne_eq, Fin.ext_iff, leftKnot, Fin.val_succ]
  omega

private noncomputable def leftWeight (m : ℕ) {n : ℕ} (x : Fin (m + (n + 1)) → ℝ)
    (p : Fin (m + (n + 1))) (i : Fin n) : ℝ :=
  (x (clippedKnot m p i) - x (leftKnot m i)) / (x (rightKnot m i) - x (leftKnot m i))

private noncomputable def rightWeight (m : ℕ) {n : ℕ} (x : Fin (m + (n + 1)) → ℝ)
    (p : Fin (m + (n + 1))) (i : Fin n) : ℝ :=
  (x (rightKnot m i) - x (clippedKnot m p i)) / (x (rightKnot m i) - x (leftKnot m i))

/-- The rectangular change of rows for a single deleted knot. -/
noncomputable def deletionMatrix (m : ℕ) {n : ℕ} (x : Fin (m + (n + 1)) → ℝ)
    (p : Fin (m + (n + 1))) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun i j => (if j = i.castSucc then leftWeight m x p i else 0) +
    (if j = i.succ then rightWeight m x p i else 0)

private theorem deletionMatrix_nonneg (m : ℕ) {n : ℕ} (x : Fin (m + (n + 1)) → ℝ)
    (hx : StrictMono x) (p : Fin (m + (n + 1))) (i : Fin n) (j : Fin (n + 1)) :
    0 ≤ deletionMatrix m x p i j := by
  have h₁ : leftKnot m i ≤ clippedKnot m p i := by simp [leftKnot, clippedKnot, Fin.le_iff_val_le_val]
  have h₂ : clippedKnot m p i ≤ rightKnot m i := by
    simp only [clippedKnot, rightKnot, Fin.le_iff_val_le_val]
    omega
  have h₃ := sub_nonneg.mpr (hx.monotone (h₁.trans h₂))
  have hL := div_nonneg (sub_nonneg.mpr (hx.monotone h₁)) h₃
  have hR := div_nonneg (sub_nonneg.mpr (hx.monotone h₂)) h₃
  unfold deletionMatrix
  exact add_nonneg (by split <;> first | exact hL | exact le_rfl)
    (by split <;> first | exact hR | exact le_rfl)

private theorem deletionMatrix_support (m : ℕ) {n : ℕ} (x : Fin (m + (n + 1)) → ℝ)
    (p : Fin (m + (n + 1))) {i : Fin n} {j : Fin (n + 1)}
    (h : deletionMatrix m x p i j ≠ 0) : j = i.castSucc ∨ j = i.succ := by
  by_contra! hn
  exact h (by simp [deletionMatrix, hn.1, hn.2])

/-- A single knot deletion preserves nonnegativity of all ordered minors. -/
theorem deletionMatrix_mul_hasNonnegativeMinors (m : ℕ) {n : ℕ}
    (x : Fin (m + (n + 1)) → ℝ) (hx : StrictMono x) (p : Fin (m + (n + 1)))
    {κ : Type*} [PartialOrder κ] {B : Matrix (Fin (n + 1)) κ ℝ}
    (hB : HasNonnegativeMinors B) : HasNonnegativeMinors (deletionMatrix m x p * B) := by
  apply mul_hasNonnegativeMinors (deletionMatrix_nonneg m x hx p) _ hB
  intro i i' j j' hii' hj hj'
  rcases deletionMatrix_support m x p hj with rfl | rfl <;>
    rcases deletionMatrix_support m x p hj' with rfl | rfl <;>
    simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] <;> omega

private theorem consecutive_delete_apply (m : ℕ) {n : ℕ}
    (x y : Fin (m + (n + 1)) → ℝ) (hx : StrictMono x) (p : Fin (m + (n + 1))) (i : Fin n) :
    consecutive m (x ∘ p.succAbove) (y ∘ p.succAbove) i =
      leftWeight m x p i * consecutive m x y i.castSucc +
      rightWeight m x p i * consecutive m x y i.succ := by
  unfold consecutive leftWeight rightWeight
  simp only [Fin.val_castSucc]
  rw [← show _ = dividedDifference (interval (m + n) i.val (i.val + m))
      (x ∘ p.succAbove) (y ∘ p.succAbove) from
    dividedDifference_map _ ⟨p.succAbove, Fin.succAbove_right_injective⟩ x y,
    interval_map_succAbove, ← interval_erase_right m i, ← interval_erase_left m i]
  apply omittedDifference_blend _ _ _ hx.injective
  · simp [leftKnot]; omega
  · simp only [mem_interval, clippedKnot]
    omega
  · simp [rightKnot]; omega
  · apply hx
    simp only [Fin.lt_def, leftKnot, rightKnot]
    omega

/-- Barycentric divided differences of each column of sample data. -/
noncomputable def consecutiveMatrix (m : ℕ) {n : ℕ} {κ : Type*}
    (x : Fin (m + n) → ℝ) (y : κ → Fin (m + n) → ℝ) : Matrix (Fin n) κ ℝ :=
  fun i j => consecutive m x (y j) i

/-- The barycentric data after deletion is the product with the deletion matrix. -/
theorem consecutive_delete (m : ℕ) {n : ℕ} {κ : Type*}
    (x : Fin (m + (n + 1)) → ℝ) (y : κ → Fin (m + (n + 1)) → ℝ)
    (hx : StrictMono x) (p : Fin (m + (n + 1))) :
    consecutiveMatrix m (x ∘ p.succAbove) (fun j => y j ∘ p.succAbove) =
      deletionMatrix m x p * consecutiveMatrix m x y := by
  ext i j
  change consecutive m (x ∘ p.succAbove) (y j ∘ p.succAbove) i = _
  rw [consecutive_delete_apply m x (y j) hx p i]
  simp [Matrix.mul_apply, deletionMatrix, consecutiveMatrix, add_mul, Finset.sum_add_distrib,
    ite_mul]

private theorem exists_subsequenceMatrix_preserving (m n l : ℕ) (x : Fin (m + n) → ℝ)
    (hx : StrictMono x) (e : Fin (m + l) → Fin (m + n)) (he : StrictMono e) :
    ∃ A : Matrix (Fin l) (Fin n) ℝ,
      (∀ {κ : Type} [PartialOrder κ] {B : Matrix (Fin n) κ ℝ},
        HasNonnegativeMinors B → HasNonnegativeMinors (A * B)) ∧
      (∀ {κ : Type} (y : κ → Fin (m + n) → ℝ),
        consecutiveMatrix m (x ∘ e) (fun j => y j ∘ e) = A * consecutiveMatrix m x y) := by
  classical
  induction n with
  | zero =>
    have h := Fin.le_of_injective e he.injective
    obtain rfl : l = 0 := by omega
    have he' : e = id := he.eq_of_range_eq strictMono_id
      (by rw [Set.range_id]; exact Set.range_eq_univ.mpr (Finite.injective_iff_surjective.mp he.injective))
    subst e
    exact ⟨1, fun hB => by simpa using hB, fun _ => by simp⟩
  | succ n ih =>
    by_cases hs : Function.Surjective e
    · have h₁ := Fin.le_of_injective e he.injective
      have h₂ := Fin.le_of_injective _ (Function.injective_surjInv hs)
      obtain rfl : l = n + 1 := by omega
      have he' : e = id := he.eq_of_range_eq strictMono_id
        (by rw [Set.range_id]; exact Set.range_eq_univ.mpr hs)
      subst e
      exact ⟨1, fun hB => by simpa using hB, fun _ => by simp⟩
    · obtain ⟨p, hp⟩ : ∃ p, ∀ i, e i ≠ p := by
        simpa only [Function.Surjective, not_forall, not_exists] using hs
      let e' (i : Fin (m + l)) : Fin (m + n) := Classical.choose (Fin.exists_succAbove_eq (hp i))
      have hp' (i) : p.succAbove (e' i) = e i := Classical.choose_spec (Fin.exists_succAbove_eq (hp i))
      have he' : StrictMono e' := by
        intro i j hij
        apply (Fin.strictMono_succAbove p).lt_iff_lt.mp
        simpa only [hp'] using he hij
      obtain ⟨A, hA, hchange⟩ := ih (x ∘ p.succAbove)
        (hx.comp (Fin.strictMono_succAbove p)) e' he'
      let D := deletionMatrix m x p
      refine ⟨A * D, ?_, ?_⟩
      · intro κ _ B hB
        rw [Matrix.mul_assoc]
        exact hA (deletionMatrix_mul_hasNonnegativeMinors m x hx p hB)
      · intro κ y
        have heq : p.succAbove ∘ e' = e := funext hp'
        calc
          _ = consecutiveMatrix m ((x ∘ p.succAbove) ∘ e')
              (fun j => (y j ∘ p.succAbove) ∘ e') := by
                simp only [Function.comp_assoc, heq]
          _ = A * consecutiveMatrix m (x ∘ p.succAbove) (fun j => y j ∘ p.succAbove) :=
            hchange _
          _ = (A * D) * consecutiveMatrix m x y := by
            rw [consecutive_delete m x y hx p, Matrix.mul_assoc]


/-- Any increasing subsequence acts by a totally nonnegative change-of-rows
matrix, simultaneously for every family of sample functions. -/
theorem exists_subsequenceMatrix (m n l : ℕ) (x : Fin (m + n) → ℝ)
    (hx : StrictMono x) (e : Fin (m + l) → Fin (m + n)) (he : StrictMono e) :
    ∃ A : Matrix (Fin l) (Fin n) ℝ, HasNonnegativeMinors A ∧
      ∀ {κ : Type} (y : κ → Fin (m + n) → ℝ),
        consecutiveMatrix m (x ∘ e) (fun j => y j ∘ e) = A * consecutiveMatrix m x y := by
  obtain ⟨A, hA, heq⟩ := exists_subsequenceMatrix_preserving m n l x hx e he
  exact ⟨A, by simpa using hA (B := 1) Matrix.IsTotallyNonneg.one, heq⟩

open scoped PowerSeries

private theorem dividedDifference_interval_succ (m a h : ℕ) (hh : 0 < h) (y : ℕ → ℝ) :
    dividedDifference (Icc a (a + (m + 1))) (fun k => (h * k : ℕ)) y =
      (dividedDifference (Icc (a + 1) (a + 1 + m)) (fun k => (h * k : ℕ)) y -
        dividedDifference (Icc a (a + m)) (fun k => (h * k : ℕ)) y) /
        ((h : ℝ) * (m + 1)) := by
  let s := Icc a (a + (m + 1))
  let x : ℕ → ℝ := fun k => (h * k : ℕ)
  have hx : StrictMono x := by
    intro i j hij
    change ((h * i : ℕ) : ℝ) < ((h * j : ℕ) : ℝ)
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hij hh
  let b := a + (m + 1)
  have ha : a ∈ s := by simp [s]
  have hb : b ∈ s := by simp [b, s]
  have hfirst : s.erase a = Icc (a + 1) (a + 1 + m) := by
    ext k
    simp only [s, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hlast : s.erase b = Icc a (a + m) := by
    ext k
    simp only [s, b, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hgap : x b - x a = (h : ℝ) * (m + 1) := by
    dsimp [x, b]
    push_cast
    ring
  have heq : dividedDifference (s.erase a) x y - dividedDifference (s.erase b) x y =
      dividedDifference s x y * (x b - x a) := by
    rw [omittedDifference_common s x y hx.injective a ha,
      omittedDifference_common s x y hx.injective b hb,
      ← Finset.sum_sub_distrib, dividedDifference, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    change _ = y k / commonDenominator s x k * _
    ring
  change dividedDifference s x y = _
  rw [← hfirst, ← hlast, heq, ← hgap]
  exact (mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hx (by dsimp [b]; omega)).ne')).symm

private theorem coeff_backwardDifference (h a : ℕ) (p : ℝ⟦X⟧) :
    PowerSeries.coeff (h * (a + 1)) ((1 - PowerSeries.X ^ h) * p) =
      PowerSeries.coeff (h * (a + 1)) p - PowerSeries.coeff (h * a) p := by
  rw [sub_mul, one_mul, map_sub, Nat.mul_succ, PowerSeries.coeff_X_pow_mul]

private theorem dividedDifference_interval_coeff (m a h : ℕ) (hh : 0 < h) (p : ℝ⟦X⟧) :
    dividedDifference (Icc a (a + m)) (fun k => (h * k : ℕ))
      (fun k => PowerSeries.coeff (h * k) p) =
      PowerSeries.coeff (h * (a + m)) ((1 - PowerSeries.X ^ h) ^ m * p) /
        ((h : ℝ) ^ m * (m.factorial : ℝ)) := by
  induction m generalizing a with
  | zero => simp [dividedDifference]
  | succ m ih =>
    rw [dividedDifference_interval_succ m a h hh, ih (a + 1), ih a, ← sub_div]
    rw [show a + 1 + m = a + m + 1 by omega, ← coeff_backwardDifference,
      ← mul_assoc, ← pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ, div_div]
    congr 1
    ring

private theorem consecutive_regularGrid (m : ℕ) {n : ℕ} (i : Fin n) (h : ℕ) (hh : 0 < h)
    (p : ℝ⟦X⟧) :
    consecutive m (fun k => (h * k.val : ℕ)) (fun k => PowerSeries.coeff (h * k.val) p) i =
      PowerSeries.coeff (h * (i.val + m)) ((1 - PowerSeries.X ^ h) ^ m * p) /
        ((h : ℝ) ^ m * (m.factorial : ℝ)) := by
  have hs : (interval (m + n) i.val (i.val + m)).map Fin.valEmbedding = Icc i.val (i.val + m) := by
    ext k
    simp only [Finset.mem_map, mem_interval, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hk
      exact ⟨⟨k, by have := i.isLt; omega⟩, hk, rfl⟩
  unfold consecutive
  rw [← show _ = dividedDifference (interval (m + n) i.val (i.val + m))
      (fun k => (h * k.val : ℕ)) (fun k => PowerSeries.coeff (h * k.val) p) from
    dividedDifference_map _ Fin.valEmbedding (fun k => (h * k : ℕ))
      (fun k => PowerSeries.coeff (h * k) p), hs]
  exact dividedDifference_interval_coeff m i.val h hh p

private noncomputable def inverseOneSubX : ℝ⟦X⟧ :=
  PowerSeries.invOfUnit (1 - PowerSeries.X) 1

private theorem oneSubX_mul_inverseOneSubX :
    (1 - PowerSeries.X) * inverseOneSubX = 1 := by
  exact PowerSeries.mul_invOfUnit _ 1 (by simp)

private noncomputable def columnSeries (m j : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.X ^ (m + j) * inverseOneSubX ^ m

private noncomputable def realDigitPolynomial (b : ℕ) : Polynomial ℝ :=
  ∑ k ∈ range b, Polynomial.X ^ k

private theorem columnSeries_difference (b m j : ℕ) :
    (1 - PowerSeries.X ^ b) ^ m * columnSeries m j =
      PowerSeries.X ^ (m + j) * ((realDigitPolynomial b ^ m : Polynomial ℝ) : ℝ⟦X⟧) := by
  have hgeom : ((realDigitPolynomial b : Polynomial ℝ) : ℝ⟦X⟧) * (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ b := by
    change Polynomial.coeToPowerSeries.ringHom (realDigitPolynomial b) * (1 - PowerSeries.X) = _
    rw [realDigitPolynomial, map_sum]
    simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact geom_sum_mul_neg (PowerSeries.X : ℝ⟦X⟧) b
  rw [← hgeom, Polynomial.coe_pow, columnSeries, mul_pow]
  calc
    _ = PowerSeries.X ^ (m + j) * (realDigitPolynomial b : ℝ⟦X⟧) ^ m *
        (((1 - PowerSeries.X) * inverseOneSubX) ^ m) := by rw [mul_pow]; ring
    _ = _ := by rw [oneSubX_mul_inverseOneSubX, one_pow, mul_one]



private theorem unitGrid_matrix (m n : ℕ) :
    consecutiveMatrix m (fun k : Fin (m + n) => (k.val : ℝ))
        (fun j : Fin n => fun k : Fin (m + n) => PowerSeries.coeff k.val (columnSeries m j.val)) =
      (1 / (m.factorial : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  change consecutive m _ _ i = _
  have h := consecutive_regularGrid m i 1 Nat.zero_lt_one (columnSeries m j.val)
  rw [columnSeries_difference] at h
  have hgeom : realDigitPolynomial 1 = 1 := by simp [realDigitPolynomial]
  simp only [hgeom, one_pow, Polynomial.coe_one, mul_one, Nat.cast_one,
    one_mul, PowerSeries.coeff_X_pow] at h
  rw [h]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have heq : i.val + m = m + j.val ↔ i = j := by
    rw [Fin.ext_iff]
    omega
  rw [if_congr heq rfl rfl]
  split <;> simp

private theorem coeff_digitPolynomial_cast (b m k : ℕ) :
    (realDigitPolynomial b ^ m).coeff k =
      (((((∑ t ∈ range b, Polynomial.X ^ t) : Polynomial ℕ) ^ m).coeff k : ℕ) : ℝ) := by
  have h : Polynomial.map (Nat.castRingHom ℝ)
      ((∑ t ∈ range b, Polynomial.X ^ t) : Polynomial ℕ) = realDigitPolynomial b := by
    change Polynomial.mapRingHom (Nat.castRingHom ℝ) _ = _
    simp [realDigitPolynomial, map_sum]
  rw [← h, ← Polynomial.map_pow, Polynomial.coeff_map]
  rfl

private theorem shifted_digit_coefficient (b m q t : ℕ) :
    PowerSeries.coeff t ((PowerSeries.X : ℝ⟦X⟧) ^ q *
      ((realDigitPolynomial b ^ m : Polynomial ℝ) : ℝ⟦X⟧)) =
      (↑(if 0 ≤ (t : ℤ) - (q : ℤ) then
        (((∑ k ∈ range b, Polynomial.X ^ k) : Polynomial ℕ) ^ m).coeff
          ((t : ℤ) - (q : ℤ)).toNat else 0) : ℝ) := by
  rw [PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe]
  by_cases ht : q ≤ t
  · rw [ite_eq_left ht, ite_eq_left (by omega), show ((t : ℤ) - (q : ℤ)).toNat = t - q by omega]
    exact coeff_digitPolynomial_cast b m _
  · rw [ite_eq_right ht, ite_eq_right (by omega), Nat.cast_zero]

/-- Indices of the coarse grid inside the unit grid. -/
def regularGridEmbedding (m n l b : ℕ)
    (hgrid : ∀ k : Fin (m + l), b * k.val < m + n) : Fin (m + l) → Fin (m + n) :=
  fun k => ⟨b * k.val, hgrid k⟩

/-- For a unit grid and its every-b-th-knot subsequence, the change of
consecutive divided differences has entries given by the digit polynomial
raised to the order of the divided difference, scaled by b to the negative
of that order. The exponent uses the difference of the two window endpoints. -/
theorem exists_regularGridMatrix (m n l b : ℕ) (hb : 0 < b)
    (hgrid : ∀ k : Fin (m + l), b * k.val < m + n) :
    ∃ A : Matrix (Fin l) (Fin n) ℝ, HasNonnegativeMinors A ∧
      (∀ {κ : Type} (y : κ → Fin (m + n) → ℝ),
        consecutiveMatrix m
            ((fun k : Fin (m + n) => (k.val : ℝ)) ∘ regularGridEmbedding m n l b hgrid)
            (fun j => y j ∘ regularGridEmbedding m n l b hgrid) =
          A * consecutiveMatrix m (fun k : Fin (m + n) => (k.val : ℝ)) y) ∧
      ∀ i j, (b : ℝ) ^ m * A i j =
        ↑(if 0 ≤ ((b * (i.val + m) : ℕ) : ℤ) - ((m + j.val : ℕ) : ℤ) then
          (((∑ k ∈ range b, Polynomial.X ^ k) : Polynomial ℕ) ^ m).coeff
            (((b * (i.val + m) : ℕ) : ℤ) - ((m + j.val : ℕ) : ℤ)).toNat else 0) := by
  let x (k : Fin (m + n)) : ℝ := (k.val : ℝ)
  let e := regularGridEmbedding m n l b hgrid
  have hx : StrictMono x := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast (show i.val < j.val from hij)
  have he : StrictMono e := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left hij hb
  obtain ⟨A, hA, hchange⟩ := exists_subsequenceMatrix m n l x hx e he
  refine ⟨A, hA, hchange, fun i j => ?_⟩
  have hd := hchange (fun j : Fin n => fun k : Fin (m + n) =>
    PowerSeries.coeff k.val (columnSeries m j.val))
  change _ = A * consecutiveMatrix m (fun k : Fin (m + n) => (k.val : ℝ)) _ at hd
  rw [unitGrid_matrix, Matrix.mul_smul, Matrix.mul_one] at hd
  have hdij := congrArg (fun B : Matrix (Fin l) (Fin n) ℝ => B i j) hd
  change consecutive m (fun k => (b * k.val : ℕ))
      (fun k => PowerSeries.coeff (b * k.val) (columnSeries m j.val)) i =
    (1 / (m.factorial : ℝ)) * A i j at hdij
  rw [consecutive_regularGrid _ _ _ hb, columnSeries_difference, shifted_digit_coefficient] at hdij
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hmR : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have heq := (div_eq_iff (mul_ne_zero (pow_ne_zero _ hbR) hmR)).mp hdij
  calc
    _ = (1 / (m.factorial : ℝ)) * A i j * ((b : ℝ) ^ m * (m.factorial : ℝ)) := by
      field_simp
    _ = _ := heq.symm

/-- Total nonnegativity of the Frobenius determining matrix of
Álvarez Montaner, with zero extension at negative coefficient indices. -/
theorem determiningMatrix_isTotallyNonneg (b m r : ℕ) (hb : 0 < b) :
    (determiningMatrix b m r).IsTotallyNonneg := by
  let n := b * (m + m) + 1 - m
  have hbm : m ≤ b * m := by
    simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ b by omega)
  have hn : m + n = b * (m + m) + 1 := by
    dsimp [n]
    rw [Nat.mul_add]
    omega
  have hgrid (k : Fin (m + m)) : b * k.val < m + n := by
    rw [hn]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ k.isLt.le)
  obtain ⟨A, hA, _, hentries⟩ := exists_regularGridMatrix m n m b hb hgrid
  let rows (i : Fin (m - r - 1)) : Fin m :=
    ⟨r + i.val + 1, by have := i.isLt; omega⟩
  let cols (j : Fin (m - r - 1)) : Fin n :=
    ⟨b * m - m + (r + j.val + 1), by
      have := j.isLt
      dsimp [n]
      rw [Nat.mul_add]
      omega⟩
  have hrows : StrictMono rows := by
    intro i j hij
    change r + i.val + 1 < r + j.val + 1
    omega
  have hcols : StrictMono cols := by
    intro i j hij
    change b * m - m + (r + i.val + 1) < b * m - m + (r + j.val + 1)
    omega
  have hsub : (A.submatrix rows cols).IsTotallyNonneg := by
    intro k is js his hjs
    exact hA (hrows.comp his) (hcols.comp hjs)
  have hbR : 0 ≤ (b : ℝ) ^ m := pow_nonneg (by positivity) _
  convert hsub.smul hbR using 1
  ext i j
  change _ = (b : ℝ) ^ m * A (rows i) (cols j)
  rw [hentries]
  have hindex :
      ((b * ((rows i).val + m) : ℕ) : ℤ) - ((m + (cols j).val : ℕ) : ℤ) =
        (b : ℤ) * (r + i.val + 1) - (r + j.val + 1) := by
    simp only [rows, cols]
    rw [show m + (b * m - m + (r + j.val + 1)) = b * m + (r + j.val + 1) by omega]
    push_cast
    ring
  rw [hindex]
  rfl

end D5.S3.Combinatorics.Veronese.KnotDeletion
