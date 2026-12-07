/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockObservation
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockObservation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At most 53 adaptive linear observations cannot identify any positive three-clock table even locally. -/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact adaptive linear observations of a three-clock table. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeClockObservation

open scoped BigOperators

noncomputable section

abbrev ClockState := Fin 4 × Fin 4 × Fin 4
abbrev ClockTable := ClockState → ℝ

def mean (coeff : ClockTable) : ClockTable →ₗ[ℝ] ℝ where
  toFun p := ∑ x, p x * coeff x
  map_add' p q := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

private def coordinate (j : Fin 3) (x : ClockState) : Fin 4 :=
  if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2

private def marginalMask (j : Fin 3) (a : Fin 4) : ClockTable := fun x => if coordinate j x = a then 1 else 0

/-- A probability table with all three coordinate marginals uniform. -/
def Legal (p : ClockTable) : Prop :=
  (∀ x, 0 ≤ p x) ∧ mean 1 p = 1 ∧ ∀ j a, mean (marginalMask j a) p = 1 / 4

/-- The next mean uses the coefficients chosen after the previous exact means. -/
def transcript (step : List ℝ → ClockTable) (p : ClockTable) : ℕ → List ℝ
  | 0 => []
  | k + 1 =>
    let history := transcript step p k
    history ++ [mean (step history) p]

private def readRows (step : List ℝ → ClockTable) (p : ClockTable) (n : ℕ)
    (r : Fin n ⊕ (Unit ⊕ (Fin 3 × Fin 3))) :
    ClockTable :=
  match r with
  | .inl k => step (transcript step p k)
  | .inr (.inl _) => 1
  | .inr (.inr (j, a)) => marginalMask j a.succ

private theorem zeroBaseMarginal {d : ClockTable} (ht : mean 1 d = 0)
    (hs : ∀ j (a : Fin 3), mean (marginalMask j a.succ) d = 0) (j : Fin 3) :
    mean (marginalMask j 0) d = 0 := by
  have hmask : (∑ a : Fin 4, marginalMask j a) = (1 : ClockTable) := by
    ext x
    change (∑ a : Fin 4, (if coordinate j x = a then (1 : ℝ) else 0)) = 1
    simp
  have h := congrArg (fun b : ClockTable => mean b d) hmask
  change (∑ x : ClockState, d x * (∑ a : Fin 4, marginalMask j a x)) = mean 1 d at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  change (∑ a : Fin 4, mean (marginalMask j a) d) = mean 1 d at h
  rw [Fin.sum_univ_succ, ht] at h
  simp only [hs, Finset.sum_const_zero, add_zero] at h
  exact h

/-- Every positive legal table has arbitrarily close, distinct positive legal
tables with the same exact transcript for any strategy with at most 53 readings. -/
theorem adaptive_readings_not_injective (step : List ℝ → ClockTable) (n : ℕ) (hn : n ≤ 53)
    (p : ClockTable) (hp : Legal p) (hpositive : ∀ x, 0 < p x) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ClockTable, Legal q ∧ p ≠ q ∧
      (∀ x, 0 < q x ∧ |q x - p x| < ε) ∧ transcript step p n = transcript step q n := by
  classical
  let F : ClockTable →ₗ[ℝ] ((Fin n ⊕ (Unit ⊕ (Fin 3 × Fin 3))) → ℝ) :=
    LinearMap.pi (fun r => mean (readRows step p n r))
  have noninj : ¬Function.Injective F := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at h
    simp [ClockState, Fintype.card_prod, Fintype.card_sum] at h
    omega
  rw [← LinearMap.ker_eq_bot] at noninj
  obtain ⟨d, hd, hdn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot noninj
  have hnull : ∀ r, mean (readRows step p n r) d = 0 := congrFun (LinearMap.mem_ker.mp hd)
  have ht : mean 1 d = 0 := hnull (.inr (.inl ()))
  have hs : ∀ j (a : Fin 3), mean (marginalMask j a.succ) d = 0 :=
    fun j a => hnull (.inr (.inr (j, a)))
  have margins : ∀ j a, mean (marginalMask j a) d = 0 := by
    intro j a
    exact Fin.cases (zeroBaseMarginal ht hs j) (hs j) a
  let masses := Finset.univ.image p
  have massesNonempty : masses.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have minMassPositive : 0 < masses.min' massesNonempty := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.min'_mem masses massesNonempty)
    rw [← hx]
    exact hpositive x
  let radius := min ε (masses.min' massesNonempty)
  have radiusPositive : 0 < radius := lt_min hε minMassPositive
  have radiusLeMass (x : ClockState) : radius ≤ p x :=
    (min_le_right _ _).trans (Finset.min'_le masses _ (Finset.mem_image_of_mem p (Finset.mem_univ x)))
  let δ : ℝ := radius / (1 + ∑ x : ClockState, |d x|)
  have hsum : 0 ≤ ∑ x : ClockState, |d x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hden : 0 < 1 + ∑ x : ClockState, |d x| := by linarith
  have hδ : 0 < δ := div_pos radiusPositive hden
  let q : ClockTable := p + δ • d
  have close (x : ClockState) : |δ * d x| < radius := by
    have hbound : |d x| ≤ ∑ y : ClockState, |d y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (d y)) (Finset.mem_univ x)
    rw [abs_mul, abs_of_pos hδ]
    calc
      δ * |d x| < δ * (1 + ∑ y : ClockState, |d y|) :=
        mul_lt_mul_of_pos_left (by linarith) hδ
      _ = radius := div_mul_cancel₀ _ hden.ne'
  have positive (x : ClockState) : 0 < q x := by
    change 0 < p x + δ * d x
    have h₁ := neg_abs_le (δ * d x)
    have h₂ := (close x).trans_le (radiusLeMass x)
    linarith
  have hq : Legal q := by
    refine ⟨fun x => (positive x).le, ?_, ?_⟩
    · simp [q, ht, hp.2.1]
    · intro j a
      simp [q, margins, hp.2.2]
  have distinct : p ≠ q := by
    intro h
    have hz : δ • d = 0 := by
      have hz' : p + δ • d = p + 0 := by simpa [q] using h.symm
      exact add_left_cancel hz'
    exact hdn ((smul_eq_zero.mp hz).resolve_left hδ.ne')
  refine ⟨q, hq, distinct, ?_, ?_⟩
  · intro x
    refine ⟨positive x, ?_⟩
    have h : q x - p x = δ * d x := by
      change p x + δ * d x - p x = δ * d x
      ring
    rw [h]
    exact (close x).trans_le (min_le_left _ _)
  suffices ∀ k ≤ n, transcript step p k = transcript step q k by exact this n le_rfl
  intro k
  induction k with
  | zero => simp [transcript]
  | succ k ih =>
    intro hk
    have prev := ih (Nat.le_of_succ_le hk)
    have hk' : k < n := Nat.lt_of_succ_le hk
    have sameMean := hnull (.inl ⟨k, hk'⟩)
    change mean (step (transcript step p k)) d = 0 at sameMean
    simp only [transcript]
    rw [← prev]
    simp [q, sameMean]

end

end D5.S3.Geometry.ProbabilityTransport.ThreeClockObservation
