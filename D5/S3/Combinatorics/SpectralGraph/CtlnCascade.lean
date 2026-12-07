/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascade
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascade
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Characteristic polynomial and forced coordinate of the weighted CTLN cascade. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The cascade of Liu, arXiv:2612.00072v2, §3 and Proposition 3.1,
at the parameters used in #41210.
-/

open scoped BigOperators Matrix Polynomial
open Finset Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascade

noncomputable section

abbrev Nonhub (k : ℕ) := Fin 5 ⊕ (Fin (k - 2) × Fin 3)
abbrev CoreIndex (k : ℕ) := Unit ⊕ Nonhub k

def hub (k : ℕ) : CoreIndex k := .inl ()
private def base (k : ℕ) (i : Fin 5) : CoreIndex k := .inr (.inl i)
private def tower (k : ℕ) (i : Fin (k - 2)) (j : Fin 3) : CoreIndex k :=
  .inr (.inr (i, j))

-- The order within the base is 2, 1, 5, 3, 4.
def nodeTwo (k : ℕ) : CoreIndex k := base k 0
def nodeOne (k : ℕ) : CoreIndex k := base k 1
def nodeFive (k : ℕ) : CoreIndex k := base k 2
def nodeThree (k : ℕ) : CoreIndex k := base k 3
def nodeFour (k : ℕ) : CoreIndex k := base k 4

-- The order within a tower level is P, B, A.
-- Level 1 uses the base vertices. Every use of a level in the recurrence is in 1 ≤ ℓ < k.
def nodeP (k ℓ : ℕ) : CoreIndex k :=
  if h : 2 ≤ ℓ ∧ ℓ < k then tower k ⟨ℓ - 2, by omega⟩ 0 else nodeThree k

def nodeA (k ℓ : ℕ) : CoreIndex k :=
  if h : 2 ≤ ℓ ∧ ℓ < k then tower k ⟨ℓ - 2, by omega⟩ 2 else nodeFour k

def R : ℕ := 1024
def M (k : ℕ) : ℕ := R ^ (k - 2)
def W₀ (k : ℕ) : ℕ := R * Nat.lcmUpto (k - 1)
def U (k ℓ : ℕ) : ℕ := M k * W₀ k * R ^ (ℓ - 1)

/-- Integral paper weights. At a tower level ℓ, ℓ divides Uℓ. -/
def weight (k : ℕ) : CoreIndex k → ℕ
  | .inl _ => 1
  | .inr (.inl i) =>
    if i = 1 then M k else
    if i = 3 then (k * M k - 1) * W₀ k else
    if i = 4 then W₀ k else 1
  | .inr (.inr (i, j)) =>
    let ℓ := i.val + 2
    if j = 0 then (k - ℓ) * (U k ℓ / ℓ) else
    if j = 1 then 1 else U k ℓ

private def hit {k : ℕ} (i j : CoreIndex k) : ℂ := if j = i then 1 else 0

/-- Paper non-edge entries. The summands in each row have distinct columns. -/
def nonedge (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℂ := Matrix.of fun i j =>
  match i with
  | .inl _ => hit (nodeA k (k - 1)) j + hit (nodeP k (k - 1)) j
  | .inr (.inl i) =>
    if i = 0 then hit (hub k) j else
    if i = 1 then hit (nodeTwo k) j else
    if i = 2 then hit (hub k) j + hit (nodeOne k) j else
    if i = 3 then hit (nodeFive k) j else
      hit (nodeOne k) j + hit (nodeFive k) j
  | .inr (.inr (i, q)) =>
    if q = 0 then hit (nodeTwo k) j else
    if q = 1 then hit (nodeA k (i.val + 1)) j + hit (nodeP k (i.val + 1)) j else
      hit (tower k i 1) j

/-- The effective matrix ND_w - 1e₀ᵀ, expressed entrywise. -/
def cascadeT (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℂ :=
  fun i j => nonedge k i j * (weight k j : ℂ) - hit (hub k) j

def cascadeShift (k : ℕ) (t : ℂ) : Matrix (CoreIndex k) (CoreIndex k) ℂ :=
  Matrix.scalar (CoreIndex k) t - cascadeT k

private theorem level_dvd_U (k ℓ : ℕ) (h₁ : 1 ≤ ℓ) (h₂ : ℓ < k) : ℓ ∣ U k ℓ := by
  have hd : ℓ ∣ Nat.lcmUpto (k - 1) := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h₁, by omega⟩)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd R) (M k)) _

private theorem weightP_cast (k : ℕ) (i : Fin (k - 2)) :
    (weight k (tower k i 0) : ℂ) =
      ((k : ℂ) - (i.val + 2 : ℕ)) / (i.val + 2 : ℕ) * (U k (i.val + 2) : ℂ) := by
  have hle : i.val + 2 ≤ k := by have := i.isLt; omega
  have hd := level_dvd_U k (i.val + 2) (by omega) (by have := i.isLt; omega)
  change (((k - (i.val + 2)) * (U k (i.val + 2) / (i.val + 2)) : ℕ) : ℂ) = _
  rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_div_charZero hd]
  ring

private def levelSum (k : ℕ) (x : CoreIndex k → ℂ) (ℓ : ℕ) : ℂ :=
  (weight k (nodeA k ℓ) : ℂ) * x (nodeA k ℓ) +
    (weight k (nodeP k ℓ) : ℂ) * x (nodeP k ℓ)

private theorem shift_apply (k : ℕ) (t : ℂ) (x : CoreIndex k → ℂ) (i : CoreIndex k) :
    (cascadeShift k t).mulVec x i =
      t * x i + x (hub k) - (nonedge k).mulVec (fun j => (weight k j : ℂ) * x j) i := by
  rw [cascadeShift, Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  have h : (∑ j : CoreIndex k, hit (hub k) j * x j) = x (hub k) := by
    simp [hit, ite_mul]
  simp only [Matrix.mulVec, dotProduct, cascadeT, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, h]
  ring

private theorem mulVec_hit {k : ℕ} (a : CoreIndex k) (v : CoreIndex k → ℂ) :
    (∑ j : CoreIndex k, hit a j * v j) = v a := by
  simp [hit, ite_mul]

private theorem mulVec_hit_add {k : ℕ} (a b : CoreIndex k) (v : CoreIndex k → ℂ) :
    (∑ j : CoreIndex k, (hit a j + hit b j) * v j) = v a + v b := by
  simp only [add_mul, Finset.sum_add_distrib, mulVec_hit]

private theorem hub_row (k : ℕ) (t : ℂ) (x : CoreIndex k → ℂ) :
    (cascadeShift k t).mulVec x (hub k) = (t + 1) * x (hub k) - levelSum k x (k - 1) := by
  rw [shift_apply]
  simp only [Matrix.mulVec, dotProduct, hub, nonedge, Matrix.of_apply, mulVec_hit_add, levelSum]
  ring

private theorem nonhub_base_rows (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    t * x (nodeTwo k) = r ∧
    t * x (nodeOne k) + x (hub k) - x (nodeTwo k) = r ∧
    t * x (nodeFive k) - (M k : ℂ) * x (nodeOne k) = r ∧
    t * x (nodeThree k) + x (hub k) - x (nodeFive k) = r ∧
    t * x (nodeFour k) + x (hub k) -
      ((M k : ℂ) * x (nodeOne k) + x (nodeFive k)) = r := by
  have h₂ := hx (.inl 0)
  have h₁ := hx (.inl 1)
  have h₅ := hx (.inl 2)
  have h₃ := hx (.inl 3)
  have h₄ := hx (.inl 4)
  rw [shift_apply] at h₂ h₁ h₅ h₃ h₄
  simp (config := { decide := true }) only [Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply,
    mulVec_hit_add, mulVec_hit, ite_true, ite_false, weight, Nat.cast_one, one_mul,
    hub, base, nodeTwo, nodeOne, nodeFive, nodeThree, nodeFour]
    at h₂ h₁ h₅ h₃ h₄ ⊢
  exact ⟨by linear_combination h₂, h₁, by linear_combination h₅, h₃, h₄⟩

private theorem nonhub_tower_rows (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r)
    (i : Fin (k - 2)) :
    t * x (tower k i 0) + x (hub k) - x (nodeTwo k) = r ∧
    t * x (tower k i 1) + x (hub k) - levelSum k x (i.val + 1) = r ∧
    t * x (tower k i 2) + x (hub k) - x (tower k i 1) = r := by
  have hP := hx (.inr (i, 0))
  have hB := hx (.inr (i, 1))
  have hA := hx (.inr (i, 2))
  rw [shift_apply] at hP hB hA
  simp (config := { decide := true }) only [Matrix.mulVec, dotProduct, nonedge, Matrix.of_apply,
    mulVec_hit_add, mulVec_hit, ite_true, ite_false, weight, Nat.cast_one, one_mul,
    nodeTwo, base, tower, levelSum]
    at hP hB hA ⊢
  exact ⟨hP, hB, hA⟩

private def H (t : ℂ) : ℂ := 1 + t⁻¹

private theorem mul_H (t : ℂ) (ht : t ≠ 0) : t * H t = t + 1 := by
  rw [H, mul_add, mul_one, mul_inv_cancel₀ ht]

private def shiftedSum (k : ℕ) (t r : ℂ) (x : CoreIndex k → ℂ) (ℓ : ℕ) : ℂ :=
  levelSum k x ℓ - r * H t

private theorem hub_from_nonhub (k : ℕ) (t r : ℂ) (ht : t ≠ 0) (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    x (hub k) = r * H t - t * x (nodeOne k) := by
  obtain ⟨h₂, h₁, _⟩ := nonhub_base_rows k t r x hx
  apply mul_left_cancel₀ ht
  linear_combination t * h₁ + h₂ - r * (mul_H t ht)

private theorem recurrence_base (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    shiftedSum k t r x 1 =
      (U k 1 : ℂ) * ((k : ℂ) + t⁻¹ + (k : ℂ) * M k / t ^ 2) * x (nodeOne k) -
        r * H t := by
  obtain ⟨_, _, h₅, h₃, h₄⟩ := nonhub_base_rows k t r x hx
  have h₀ := hub_from_nonhub k t r ht x hx
  have hkM : 1 ≤ k * M k := by
    have hM : 0 < M k := pow_pos (by decide : 0 < R) _
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) hM)
  have hthree : x (nodeThree k) = (1 + (M k : ℂ) / t ^ 2) * x (nodeOne k) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * x (nodeThree k) = (t ^ 2 + (M k : ℂ)) * x (nodeOne k) := by
        linear_combination t * h₃ + h₅ - t * h₀ - r * (mul_H t ht)
      _ = _ := by field_simp [ht]
  have hfour : x (nodeFour k) = x (nodeThree k) + (M k : ℂ) / t * x (nodeOne k) := by
    apply mul_left_cancel₀ ht
    calc
      t * x (nodeFour k) = t * x (nodeThree k) + (M k : ℂ) * x (nodeOne k) := by
        linear_combination h₄ - h₃
      _ = _ := by field_simp [ht]
  unfold shiftedSum levelSum
  rw [show nodeA k 1 = nodeFour k by simp [nodeA],
      show nodeP k 1 = nodeThree k by simp [nodeP], hfour, hthree]
  norm_num [nodeThree, nodeFour, base, weight, U, Nat.cast_sub hkM, Nat.cast_mul]
  field_simp [ht]
  ring

private theorem recurrence_step (k : ℕ) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ ∧ ℓ < k) :
    shiftedSum k t r x ℓ =
      (U k ℓ : ℂ) / t ^ 2 * shiftedSum k t r x (ℓ - 1) +
        (U k ℓ : ℂ) * ((k : ℂ) / ℓ + t⁻¹) * x (nodeOne k) - r * H t := by
  let i : Fin (k - 2) := ⟨ℓ - 2, by omega⟩
  have hi : i.val + 2 = ℓ := by dsimp [i]; omega
  have hprev : i.val + 1 = ℓ - 1 := by omega
  obtain ⟨hP, hB, hA⟩ := nonhub_tower_rows k t r x hx i
  obtain ⟨_, h₁, _⟩ := nonhub_base_rows k t r x hx
  have h₀ := hub_from_nonhub k t r ht x hx
  have hp : x (tower k i 0) = x (nodeOne k) := by
    apply mul_left_cancel₀ ht
    linear_combination hP - h₁
  have ha : x (tower k i 2) = (1 + t⁻¹) * x (nodeOne k) +
      shiftedSum k t r x (ℓ - 1) / t ^ 2 := by
    rw [hprev] at hB
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    calc
      t ^ 2 * x (tower k i 2) = (t ^ 2 + t) * x (nodeOne k) +
          shiftedSum k t r x (ℓ - 1) := by
        unfold shiftedSum
        linear_combination t * hA + hB - (t + 1) * h₀ - r * (mul_H t ht)
      _ = _ := by field_simp [ht]
  change levelSum k x ℓ - r * H t = _
  unfold levelSum
  rw [show nodeA k ℓ = tower k i 2 by simp [nodeA, hℓ, i],
      show nodeP k ℓ = tower k i 0 by simp [nodeP, hℓ, i]]
  have hwA : weight k (tower k i 2) = U k ℓ := by
    norm_num [weight, tower, hi]
  rw [hwA, weightP_cast, hi, hp, ha]
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  field_simp [ht, hℓ0]
  ring

private def suffix (k : ℕ) (t : ℂ) (ℓ n : ℕ) : ℂ :=
  ∏ j ∈ Ioc ℓ n, (U k j : ℂ) / t ^ 2

private def sourceCoeff (k : ℕ) (t : ℂ) (ℓ : ℕ) : ℂ :=
  (U k ℓ : ℂ) * ((k : ℂ) / ℓ + t⁻¹)

private def baseExtra (k : ℕ) (t : ℂ) : ℂ :=
  (U k 1 : ℂ) * ((k : ℂ) * M k / t ^ 2)

private def cascadeCoeff (k : ℕ) (t : ℂ) : ℂ :=
  t ^ 2 + t + (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1) * sourceCoeff k t ℓ) +
    suffix k t 1 (k - 1) * baseExtra k t

private theorem unroll (k : ℕ) (t : ℂ) (g s : ℕ → ℂ) (d : ℂ)
    (hbase : s 1 = g 1 + d)
    (hstep : ∀ n, 1 ≤ n → n + 1 < k →
      s (n + 1) = (U k (n + 1) : ℂ) / t ^ 2 * s n + g (n + 1))
    (n : ℕ) (hn : 1 ≤ n) (hnk : n < k) :
    s n = (∑ ℓ ∈ Icc 1 n, suffix k t ℓ n * g ℓ) + suffix k t 1 n * d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simpa [suffix] using hbase
    · have hn₁ : 1 ≤ n := by omega
      have hsuffix (ℓ : ℕ) (hℓ : ℓ ≤ n) :
          suffix k t ℓ (n + 1) = suffix k t ℓ n * ((U k (n + 1) : ℂ) / t ^ 2) :=
        Finset.prod_Ioc_succ_top hℓ _
      have hsum : (∑ ℓ ∈ Icc 1 n, suffix k t ℓ (n + 1) * g ℓ) =
          ((U k (n + 1) : ℂ) / t ^ 2) * (∑ ℓ ∈ Icc 1 n, suffix k t ℓ n * g ℓ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [hsuffix ℓ (mem_Icc.mp hℓ).2]
        ring
      rw [hstep n hn₁ hnk, ih hn₁ (by omega),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), hsum, hsuffix 1 hn₁]
      simp [suffix]
      ring

private theorem top_sum (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    shiftedSum k t r x (k - 1) =
      ((∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1) * sourceCoeff k t ℓ) +
        suffix k t 1 (k - 1) * baseExtra k t) * x (nodeOne k) -
      r * H t * (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1)) := by
  let g (ℓ : ℕ) := sourceCoeff k t ℓ * x (nodeOne k) - r * H t
  have hbase : shiftedSum k t r x 1 = g 1 + baseExtra k t * x (nodeOne k) := by
    rw [recurrence_base k hk t r ht x hx]
    simp [g, sourceCoeff, baseExtra]
    ring
  have hstep (n : ℕ) (hn : 1 ≤ n) (hnk : n + 1 < k) :
      shiftedSum k t r x (n + 1) =
        (U k (n + 1) : ℂ) / t ^ 2 * shiftedSum k t r x n + g (n + 1) := by
    rw [recurrence_step k t r ht x hx (n + 1) ⟨by omega, hnk⟩]
    simp [g, sourceCoeff]
    ring
  rw [unroll k t g (shiftedSum k t r x) _ hbase hstep (k - 1) (by omega) (by omega)]
  simp only [g, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem hub_after_elimination (k : ℕ) (hk : 3 ≤ k) (t r : ℂ) (ht : t ≠ 0)
    (x : CoreIndex k → ℂ)
    (hx : ∀ i : Nonhub k, (cascadeShift k t).mulVec x (.inr i) = r) :
    (cascadeShift k t).mulVec x (hub k) =
      r + r * (t + H t * (∑ ℓ ∈ Icc 1 (k - 1), suffix k t ℓ (k - 1))) -
        cascadeCoeff k t * x (nodeOne k) := by
  have htop : levelSum k x (k - 1) = shiftedSum k t r x (k - 1) + r * H t := by
    unfold shiftedSum
    ring
  rw [hub_row, hub_from_nonhub k t r ht x hx, htop, top_sum k hk t r ht x hx]
  unfold cascadeCoeff
  linear_combination r * (mul_H t ht)

/-- The suffix product Aⱼ in Proposition 3.1, with the level numbering of U. -/
def A (k j : ℕ) : ℂ := ∏ ℓ ∈ Icc (k - j) (k - 1), (U k ℓ : ℂ)

def cascadeE (k : ℕ) : ℂ[X] :=
  X ^ (2 * k) +
    (∑ j ∈ Icc 1 (k - 1), C ((k : ℂ) / (k - j : ℕ) * A k j) * X ^ (2 * k - 2 * j)) +
    C ((k : ℂ) * M k * A k (k - 1))

def cascadeP (k : ℕ) : ℂ[X] :=
  cascadeE k + C ((2 * (k : ℂ))⁻¹) * (cascadeE k).derivative

private theorem cascadeE_by_level (k : ℕ) :
    cascadeE k =
      X ^ (2 * k) +
        (∑ ℓ ∈ Icc 1 (k - 1), C ((k : ℂ) / ℓ * A k (k - ℓ)) * X ^ (2 * ℓ)) +
        C ((k : ℂ) * M k * A k (k - 1)) := by
  unfold cascadeE
  apply congrArg (fun tail : ℂ[X] => X ^ (2 * k) + tail + C ((k : ℂ) * M k * A k (k - 1)))
  refine Finset.sum_bij' (fun j _ => k - j) (fun ℓ _ => k - ℓ) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro ℓ hℓ
    have := mem_Icc.mp hℓ
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have := mem_Icc.mp hj
    omega
  · intro ℓ hℓ
    have := mem_Icc.mp hℓ
    omega
  · intro j hj
    have := mem_Icc.mp hj
    rw [show k - (k - j) = j by omega, show 2 * k - 2 * j = 2 * (k - j) by omega]

private theorem cascadeP_eval (k : ℕ) (hk : 3 ≤ k) (t : ℂ) :
    (cascadeP k).eval t = t ^ (2 * k) + t ^ (2 * k - 1) +
      (∑ ℓ ∈ Icc 1 (k - 1),
        A k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1))) +
      (k : ℂ) * M k * A k (k - 1) := by
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold cascadeP
  rw [cascadeE_by_level]
  simp only [derivative_add, derivative_sum, derivative_X_pow, derivative_C_mul_X_pow,
    derivative_C, add_zero, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_finsetSum,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_add, Finset.mul_sum]
  have hlead : (2 * (k : ℂ))⁻¹ * (2 * (k : ℂ) * t ^ (2 * k - 1)) =
      t ^ (2 * k - 1) := by
    field_simp [hk₀]
  rw [hlead]
  have hsum :
      (∑ ℓ ∈ Icc 1 (k - 1), (k : ℂ) / ℓ * A k (k - ℓ) * t ^ (2 * ℓ)) +
      (∑ ℓ ∈ Icc 1 (k - 1),
        (2 * (k : ℂ))⁻¹ * (((k : ℂ) / ℓ * A k (k - ℓ)) *
          (2 * (ℓ : ℂ)) * t ^ (2 * ℓ - 1))) =
      ∑ ℓ ∈ Icc 1 (k - 1),
        A k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ₁ := (mem_Icc.mp hℓ).1
    have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    field_simp [hk₀, hℓ₀]
  rw [← hsum]
  ring

private theorem suffix_mul_U (k : ℕ) (t : ℂ) (ℓ : ℕ)
    (hℓ : ℓ ∈ Icc 1 (k - 1)) :
    suffix k t ℓ (k - 1) * (U k ℓ : ℂ) =
      A k (k - ℓ) / t ^ (2 * (k - 1 - ℓ)) := by
  have hbound := (mem_Icc.mp hℓ).2
  unfold suffix A
  rw [show k - (k - ℓ) = ℓ by omega, ← Finset.Ioc_insert_left hbound,
    Finset.prod_insert Finset.left_notMem_Ioc, Finset.prod_div_distrib, Finset.prod_const,
    Nat.card_Ioc, pow_mul]
  ring

private theorem scale_suffix (k : ℕ) (t : ℂ) (ht : t ≠ 0) (ℓ : ℕ)
    (hℓ : ℓ ∈ Icc 1 (k - 1)) :
    t ^ (2 * k - 2) * (suffix k t ℓ (k - 1) * (U k ℓ : ℂ)) =
      A k (k - ℓ) * t ^ (2 * ℓ) := by
  have hbound := (mem_Icc.mp hℓ).2
  rw [suffix_mul_U k t ℓ hℓ, show 2 * k - 2 = 2 * ℓ + 2 * (k - 1 - ℓ) by omega, pow_add]
  field_simp [ht]

private theorem cascadeCoeff_eq (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) :
    cascadeCoeff k t = (cascadeP k).eval t / t ^ (2 * k - 2) := by
  apply (eq_div_iff (pow_ne_zero _ ht)).2
  rw [mul_comm (cascadeCoeff k t)]
  unfold cascadeCoeff
  simp only [mul_add, Finset.mul_sum]
  have hsum : (∑ ℓ ∈ Icc 1 (k - 1),
      t ^ (2 * k - 2) * (suffix k t ℓ (k - 1) * sourceCoeff k t ℓ)) =
      ∑ ℓ ∈ Icc 1 (k - 1),
        A k (k - ℓ) * ((k : ℂ) / ℓ * t ^ (2 * ℓ) + t ^ (2 * ℓ - 1)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ₁ := (mem_Icc.mp hℓ).1
    unfold sourceCoeff
    rw [← mul_assoc (suffix k t ℓ (k - 1)), ← mul_assoc (t ^ (2 * k - 2)),
      scale_suffix k t ht ℓ hℓ]
    have htℓ : t ^ (2 * ℓ) = t ^ (2 * ℓ - 1) * t := by
      rw [← pow_succ, show 2 * ℓ - 1 + 1 = 2 * ℓ by omega]
    rw [htℓ]
    have hℓ₀ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
    field_simp [ht, hℓ₀]
  have hextra : t ^ (2 * k - 2) * (suffix k t 1 (k - 1) * baseExtra k t) =
      (k : ℂ) * M k * A k (k - 1) := by
    have h₁ : 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    unfold baseExtra
    rw [← mul_assoc (suffix k t 1 (k - 1)), ← mul_assoc (t ^ (2 * k - 2)),
      scale_suffix k t ht 1 h₁]
    norm_num
    field_simp [ht]
  have hlead₂ : t ^ (2 * k - 2) * t ^ 2 = t ^ (2 * k) := by
    rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  have hlead₁ : t ^ (2 * k - 2) * t = t ^ (2 * k - 1) := by
    rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  rw [hsum, hextra, cascadeP_eval k hk t, hlead₂, hlead₁]

private def rank (k : ℕ) : Nonhub k → ℕ
  | .inl i => i.val
  | .inr (i, j) => 5 + 3 * i.val + j.val

private theorem rank_injective (k : ℕ) : Function.Injective (rank k) := by
  intro a b h
  rcases a with i | ⟨i, q⟩ <;> rcases b with j | ⟨j, p⟩
  · exact congrArg Sum.inl (Fin.ext h)
  · change i.val = 5 + 3 * j.val + p.val at h
    have := i.isLt
    omega
  · change 5 + 3 * i.val + q.val = j.val at h
    have := j.isLt
    omega
  · change 5 + 3 * i.val + q.val = 5 + 3 * j.val + p.val at h
    have hq := q.isLt
    have hp := p.isLt
    have hij : i.val = j.val := by omega
    have hqp : q.val = p.val := by omega
    rw [Fin.ext hij, Fin.ext hqp]

private theorem hit_earlier {k : ℕ} {i j a : Nonhub k}
    (h : rank k i ≤ rank k j) (ha : rank k a < rank k i) :
    hit (.inr a) (.inr j) = 0 := by
  have hj : j ≠ a := by
    rintro rfl
    omega
  simp [hit, hj]

private theorem nonedge_lower (k : ℕ) {i j : Nonhub k}
    (h : rank k i ≤ rank k j) : nonedge k (.inr i) (.inr j) = 0 := by
  rcases i with i | ⟨i, q⟩
  · have h₀ : hit (hub k) (.inr j) = 0 := by simp [hit, hub]
    fin_cases i
    · simpa [nonedge] using h₀
    · simpa [nonedge, nodeTwo, base] using
        (hit_earlier h (a := .inl 0) (by norm_num [rank]))
    · simp [nonedge, h₀, nodeOne, base,
        hit_earlier h (a := .inl 1) (by norm_num [rank])]
    · simpa [nonedge, nodeFive, base] using
        (hit_earlier h (a := .inl 2) (by norm_num [rank]))
    · simp [nonedge, nodeOne, nodeFive, base,
        hit_earlier h (a := .inl 1) (by norm_num [rank]),
        hit_earlier h (a := .inl 2) (by norm_num [rank])]
  · fin_cases q
    · simpa [nonedge, nodeTwo, base] using
        (hit_earlier h (a := .inl 0) (by norm_num [rank]))
    · have hA : hit (nodeA k (i.val + 1)) (.inr j) = 0 := by
        unfold nodeA
        split
        · simp only [tower]
          apply hit_earlier h
          norm_num [rank]
          omega
        · simp only [nodeFour, base]
          apply hit_earlier h
          norm_num [rank]
          omega
      have hP : hit (nodeP k (i.val + 1)) (.inr j) = 0 := by
        unfold nodeP
        split
        · simp only [tower]
          apply hit_earlier h
          norm_num [rank]
          omega
        · simp only [nodeThree, base]
          apply hit_earlier h
          norm_num [rank]
          omega
      simp [nonedge, hA, hP]
    · simpa [nonedge, tower] using
        (hit_earlier h (a := .inr (i, 1)) (by norm_num [rank]))

private theorem lowerBlock_det (k : ℕ) (hk : 3 ≤ k) (t : ℂ) :
    (cascadeShift k t).toBlocks₂₂.det = t ^ (3 * k - 1) := by
  let decEq : DecidableEq (Nonhub k) := inferInstance
  let _ : LinearOrder (Nonhub k) := LinearOrder.lift' (rank k) (rank_injective k)
  let _ : DecidableEq (Nonhub k) := decEq
  let D : Matrix (Nonhub k) (Nonhub k) ℂ := (cascadeShift k t).toBlocks₂₂
  change D.det = _
  have htri : ∀ i j : Nonhub k, rank k i < rank k j → D i j = 0 := by
    intro i j hij
    have hij' : (Sum.inr i : CoreIndex k) ≠ .inr j := by
      intro he
      exact (ne_of_lt hij) (congrArg (rank k) (Sum.inr.inj he))
    change cascadeShift k t (.inr i) (.inr j) = 0
    simp [cascadeShift, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij',
      cascadeT, nonedge_lower k (le_of_lt hij), hit, hub]
  have hdiag (i : Nonhub k) : D i i = t := by
    change cascadeShift k t (.inr i) (.inr i) = t
    simp [cascadeShift, Matrix.sub_apply, Matrix.scalar_apply, cascadeT,
      nonedge_lower k (i := i) (j := i) le_rfl, hit, hub]
  rw [Matrix.det_of_isLowerTriangular D (fun i j hij => htri i j hij)]
  simp_rw [hdiag]
  rw [Finset.prod_const, Finset.card_univ]
  congr 1
  simp [Nonhub]
  omega

private theorem shift_det (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) :
    (cascadeShift k t).det = t ^ (3 * k - 1) * (cascadeCoeff k t / t) := by
  let S := cascadeShift k t
  let A₀ := S.toBlocks₁₁
  let B₀ := S.toBlocks₁₂
  let C₀ := S.toBlocks₂₁
  let D := S.toBlocks₂₂
  have hD : D.det = t ^ (3 * k - 1) := lowerBlock_det k hk t
  let _ : Invertible D := Matrix.invertibleOfIsUnitDet D
    (isUnit_iff_ne_zero.mpr (by
      rw [hD]
      exact pow_ne_zero _ ht))
  have hS : S = Matrix.fromBlocks A₀ B₀ C₀ D := (Matrix.fromBlocks_toBlocks S).symm
  let x : CoreIndex k → ℂ := Sum.elim (fun _ => 1) (- (⅟D * C₀).col ())
  have hx : ∀ i : Nonhub k, S.mulVec x (.inr i) = 0 := by
    intro i
    rw [hS, Matrix.fromBlocks_mulVec]
    change (C₀ *ᵥ (fun _ => 1)) i + (D *ᵥ (- (⅟D * C₀).col ())) i = 0
    have hDC : D * (⅟D * C₀) = C₀ := by
      rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
    rw [Matrix.mulVec_neg, ← Matrix.col_mul_eq_mulVec_col, hDC]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
  have hSchur : S.mulVec x (hub k) = (A₀ - B₀ * ⅟D * C₀) () () := by
    rw [hS, Matrix.fromBlocks_mulVec]
    change (A₀ *ᵥ (fun _ => 1)) () + (B₀ *ᵥ (- (⅟D * C₀).col ())) () = _
    rw [Matrix.mulVec_neg, ← Matrix.col_mul_eq_mulVec_col, ← Matrix.mul_assoc]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.sub_apply, sub_eq_add_neg]
  have hx₁ : x (nodeOne k) = -t⁻¹ := by
    have h₀ := hub_from_nonhub k t 0 ht x hx
    have hx₀ : x (hub k) = 1 := rfl
    rw [hx₀] at h₀
    simp only [zero_mul, zero_sub] at h₀
    apply mul_left_cancel₀ ht
    rw [mul_neg, mul_inv_cancel₀ ht]
    linear_combination h₀
  have hSchurValue : (A₀ - B₀ * ⅟D * C₀) () () = cascadeCoeff k t / t := by
    rw [← hSchur]
    change (cascadeShift k t).mulVec x (hub k) = _
    rw [hub_after_elimination k hk t 0 ht x hx, hx₁]
    simp [div_eq_mul_inv]
  change S.det = _
  rw [hS, Matrix.det_fromBlocks₂₂, hD, Matrix.det_unique]
  change t ^ (3 * k - 1) * (A₀ - B₀ * ⅟D * C₀) () () = _
  rw [hSchurValue]

private theorem determinant_scale (k : ℕ) (hk : 3 ≤ k) (t : ℂ) (ht : t ≠ 0) (a : ℂ) :
    t ^ (3 * k - 1) * (a / t ^ (2 * k - 2) / t) = t ^ k * a := by
  have hp : t ^ (3 * k - 1) = t ^ k * t ^ (2 * k - 2) * t := by
    rw [← pow_add, ← pow_succ, show k + (2 * k - 2) + 1 = 3 * k - 1 by omega]
  rw [hp]
  field_simp [ht]

/-- The characteristic polynomial in Liu, Proposition 3.1, at the parameters of #41210. -/
theorem cascade_charpoly (k : ℕ) (hk : 3 ≤ k) :
    (cascadeT k).charpoly = X ^ k * cascadeP k := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro t ht
  have ht₀ : t ≠ 0 := fun he => ht.2 (by simpa using he)
  change (cascadeT k).charpoly.eval t = (X ^ k * cascadeP k).eval t
  rw [Matrix.eval_charpoly]
  change (cascadeShift k t).det = _
  rw [shift_det k hk t ht₀, cascadeCoeff_eq k hk t ht₀, determinant_scale k hk t ht₀]
  simp

/-- The vertex-1 coordinate of a solution with constant right-hand side one. -/
theorem cascade_resolvent_coordinate (k : ℕ) (hk : 3 ≤ k)
    (t : ℂ) (ht : t ≠ 0) (x : CoreIndex k → ℂ)
    (hx : (cascadeShift k t).mulVec x = fun _ => 1) :
    ((cascadeP k).eval t / t ^ (2 * k - 2)) * x (nodeOne k) =
      t + (1 + t⁻¹) *
        (∑ ℓ ∈ Icc 1 (k - 1), ∏ j ∈ Ioc ℓ (k - 1), (U k j : ℂ) / t ^ 2) := by
  have hdet : (cascadeShift k t).det = t ^ k * (cascadeP k).eval t := by
    rw [cascadeShift, ← Matrix.eval_charpoly, cascade_charpoly k hk]
    simp
  have hcoeff_div : cascadeCoeff k t / t = ((cascadeP k).eval t / t ^ (2 * k - 2)) / t := by
    apply mul_left_cancel₀ (pow_ne_zero (3 * k - 1) ht)
    rw [← shift_det k hk t ht, hdet, determinant_scale k hk t ht]
  have hcoeff : cascadeCoeff k t = (cascadeP k).eval t / t ^ (2 * k - 2) := by
    have h := congrArg (fun y : ℂ => y * t) hcoeff_div
    simpa only [div_mul_cancel₀ _ ht] using h
  have hrow := hub_after_elimination k hk t 1 ht x (fun i => congrFun hx (.inr i))
  rw [congrFun hx (hub k), hcoeff] at hrow
  dsimp [H, suffix] at hrow ⊢
  linear_combination hrow

end
end D5.S3.Combinatorics.SpectralGraph.CtlnCascade
