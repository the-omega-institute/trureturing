/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/FiveNoncutScore
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Compares the symbolic scores with five non-cut vertices and identifies the square pattern. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

namespace Pattern

variable {m : ℕ} (p : Pattern m)

theorem activeCount_le : p.activeCount ≤ m + 3 := by
  have h := Finset.card_filter_le (s := (univ : Finset (Fin (m + 2))))
    (p := fun i => p.leaves i ≠ 0)
  simp only [card_univ, Fintype.card_fin] at h
  unfold activeCount
  omega

theorem leafCount_eq :
    p.leafCount = p.rootLeaves + p.endLeaves +
      (p.activeCount - 1) + ∑ i, (p.leaves i - 1) := by
  have hs : ∑ i, p.leaves i = (∑ i : Fin (m + 2), if p.leaves i ≠ 0 then 1 else 0) +
      ∑ i, (p.leaves i - 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  unfold leafCount activeCount
  have hcount : (∑ i : Fin (m + 2), if p.leaves i ≠ 0 then (1 : ℕ) else 0) =
      ((univ : Finset (Fin (m + 2))).filter fun i => p.leaves i ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  rw [hs, hcount, Nat.add_comm 1, Nat.add_sub_cancel]
  ac_rfl

theorem fits_iff {d : ℕ} :
    p.Fits d ↔ 0 < p.endLeaves ∧
      m + 3 + p.rootLeaves + (p.endLeaves - 1) + ∑ i, (p.leaves i - 1) = d := by
  rw [Fits, p.leafCount_eq]
  have ha : 1 ≤ p.activeCount := by unfold activeCount; omega
  omega

private theorem twice_choose_two (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Finset.sum_range_id_mul_two (n + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : 2 * (n + 1).choose 2 = n * (n + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, ← h, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [mul_comm 2, h, mul_comm]
    have hCast : 2 * ((n + 1).choose 2 : ℤ) = (n : ℤ) * ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast h'
    rw [hCast, Int.natCast_add, Int.natCast_one, add_sub_cancel_right, mul_comm]

/-- Once both cut counts are feasible, removing the common quadratic term gives an
affine function with the same slope over the whole range. -/
theorem residual_eq {b c : ℕ} (hb : p.activeCount ≤ b) (hc : p.activeCount ≤ c) :
    (p.score c : ℤ) - (c.choose 2 : ℤ) =
      (p.score b : ℤ) - (b.choose 2 : ℤ) + p.slope * ((c : ℤ) - b) := by
  have h₁ := twice_choose_two (c - p.activeCount)
  have h₂ := twice_choose_two (b - p.activeCount)
  have h₃ := twice_choose_two c
  have h₄ := twice_choose_two b
  push_cast [Nat.cast_sub hb, Nat.cast_sub hc] at h₁ h₂
  unfold score slope
  dsimp
  push_cast [Nat.cast_sub hb, Nat.cast_sub hc]
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄]

end Pattern

/-- The square with a single path ending at a two-leaf vertex. -/
def squarePattern : Pattern 1 := ⟨0, 2, 0⟩

/-- The distinguished pattern's labelled parameters. -/
def Pattern.IsSquare {m : ℕ} (p : Pattern m) : Prop :=
  m = 1 ∧ p.rootLeaves = 0 ∧ p.endLeaves = 2 ∧ ∀ i, p.leaves i = 0

instance {m : ℕ} (p : Pattern m) : Decidable p.IsSquare :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ ∀ _ : Fin (m + 2), _))

private def boundedPattern {m : ℕ} (a : Fin 4 × Fin 4 × (Fin (m + 2) → Fin 4)) : Pattern m :=
  ⟨a.1.val, a.2.1.val, fun i => (a.2.2 i).val⟩

private def comparison {m : ℕ} (p : Pattern m) : Prop :=
  p.Fits 5 → 86 ≤ p.score 5 ∧ 10 ≤ p.slope ∧ (p.score 5 = 86 ↔ p.IsSquare)

private instance {m : ℕ} (p : Pattern m) : Decidable (comparison p) :=
  inferInstanceAs (Decidable (_ → _ ∧ _ ∧ (_ ↔ _)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem compare_three : ∀ a : Fin 4 × Fin 4 × (Fin 2 → Fin 4),
    comparison (m := 0) (boundedPattern a) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem compare_four : ∀ a : Fin 4 × Fin 4 × (Fin 3 → Fin 4),
    comparison (m := 1) (boundedPattern a) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem compare_five : ∀ a : Fin 4 × Fin 4 × (Fin 4 → Fin 4),
    comparison (m := 2) (boundedPattern a) := by decide +kernel

-- Check the number of fitting labelled tuples used by the certificate.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
example :
    (Finset.univ.filter fun a : Fin 4 × Fin 4 × (Fin 2 → Fin 4) =>
      (boundedPattern (m := 0) a).Fits 5).card = 25 ∧
    (Finset.univ.filter fun a : Fin 4 × Fin 4 × (Fin 3 → Fin 4) =>
      (boundedPattern (m := 1) a).Fits 5).card = 28 ∧
    (Finset.univ.filter fun a : Fin 4 × Fin 4 × (Fin 4 → Fin 4) =>
      (boundedPattern (m := 2) a).Fits 5).card = 16 := by decide +kernel

private theorem compare_all {m : ℕ} (p : Pattern m) (h : p.Fits 5) :
    86 ≤ p.score 5 ∧ 10 ≤ p.slope ∧ (p.score 5 = 86 ↔ p.IsSquare) := by
  have hf := p.fits_iff.mp h
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have hl (i : Fin (m + 2)) : p.leaves i < 4 := by
    have hs := single_le_sum (f := fun j => p.leaves j - 1) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
    omega
  have hr : p.rootLeaves < 4 := by omega
  have he : p.endLeaves < 4 := by omega
  let a : Fin 4 × Fin 4 × (Fin (m + 2) → Fin 4) :=
    ⟨⟨p.rootLeaves, hr⟩, ⟨p.endLeaves, he⟩, fun i => ⟨p.leaves i, hl i⟩⟩
  have hp : comparison (boundedPattern a) := by
    rcases hm with hm | hm | hm <;> subst m
    · exact compare_three a
    · exact compare_four a
    · exact compare_five a
  exact hp h

/-- Among all labelled patterns with five non-cut vertices, the square pattern
is the unique least score for every cut count at least five. -/
theorem score_five_noncut {m c : ℕ} (p : Pattern m) (hd : p.Fits 5) (hc : 5 ≤ c) :
    c.choose 2 + 10 * c + 26 ≤ p.score c ∧
      (p.score c = c.choose 2 + 10 * c + 26 ↔ p.IsSquare) := by
  obtain ⟨hb, hs, he⟩ := compare_all p hd
  have hm := (p.fits_iff.mp hd).2
  have hactive := p.activeCount_le
  have hr := p.residual_eq (b := 5) (c := c) (by omega) (by omega)
  have hmul : 0 ≤ (p.slope - 10) * ((c : ℤ) - 5) :=
    mul_nonneg (by omega) (by omega)
  have hgap : (p.score c : ℤ) - (c.choose 2 + 10 * c + 26 : ℕ) =
      ((p.score 5 : ℤ) - 86) + (p.slope - 10) * ((c : ℤ) - 5) := by
    push_cast
    have hbChoose : ((5 : ℕ).choose 2 : ℤ) = 10 := by decide
    rw [hbChoose] at hr
    ring_nf at hr ⊢
    linarith only [hr]
  constructor
  · omega
  · constructor
    · intro h
      apply he.mp
      omega
    · rintro ⟨rfl, hp, hq, ha⟩
      have hpat : p = squarePattern := by
        cases p with
        | mk rootLeaves endLeaves leaves =>
          change rootLeaves = 0 at hp
          change endLeaves = 2 at hq
          subst rootLeaves
          subst endLeaves
          exact congrArg (Pattern.mk 0 2) (funext ha)
      have hsquare : squarePattern.slope = 10 := by decide +kernel
      rw [hpat, hsquare] at hgap
      rw [sub_self, zero_mul, add_zero] at hgap
      have hbase := he.mpr ⟨rfl, hp, hq, ha⟩
      rw [hpat] at hbase ⊢
      omega

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
