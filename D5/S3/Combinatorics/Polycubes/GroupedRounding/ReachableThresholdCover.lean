/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/ReachableThresholdCover
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/ReachableThresholdCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Natural thresholds characterize covers of reachable rectangles. -/
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import D5.S3.Combinatorics.Polycubes.ThresholdCoverSearch

/-! A natural threshold can be realized by increasing the right margin on each axis. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover

open Finset CooperativeFillTime ConvexFillRate IntervalThresholdObstruction
open MembershipParityFill OddBoundaryCapacity OrderedFillProbe ThresholdCoverSearch

/-- Reachable threshold-positive sets are precisely the natural-weight upward closures. -/
theorem natural_threshold_iff_reachable_cover {k : ℕ} (M : Finset (Finset (Fin k)))
    (nonempty : M.Nonempty) :
    (∃ (w : Fin k → ℕ) (q : ℕ), ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S) ↔
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R),
      (feasibleVectors L R D).Nonempty ∧ k ≤ D ∧
      ∀ S, (∃ U ∈ M, U ⊆ S) ↔
        S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet := by
  classical
  constructor
  · rintro ⟨w, q, wins⟩
    let L : Fin k → ℕ := fun _ => 1
    let R : Fin k → ℕ := fun i => 1 + w i
    have axes : bilateralAxes L R = univ := by
      ext i
      simp [bilateralAxes, L, R]
    let e : Fin k ≃ Axis L R :=
      { toFun := fun i => ⟨i, by rw [axes]; exact mem_univ _⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have gaps : marginGap L R ∘ e = fun i => (w i : ℤ) := by
      funext i
      change |(1 : ℤ) - ((1 + w i : ℕ) : ℤ)| = _
      simp
    have base : baseCapacity L R = 2 * (k : ℤ) + ∑ i, (w i : ℤ) := by
      unfold baseCapacity
      simp only [axes, mem_univ, ↓reduceIte, L, R, Nat.cast_add, Nat.cast_one]
      simp_rw [← add_assoc, show (1 : ℤ) + 1 = 2 by decide]
      rw [sum_add_distrib]
      simp [Fintype.card_fin, mul_comm]
    have enough : q ≤ ∑ i, w i := by
      obtain ⟨U, hU⟩ := nonempty
      exact (wins univ).mp ⟨U, hU, subset_univ _⟩
    have reachable : (feasibleVectors L R (k + q)).Nonempty := by
      let signs : Fin k → Bool := fun _ => true
      refine ⟨_, signs, ?_, rfl⟩
      unfold feasible orientedCapacity
      simp only [axes, mem_univ, ↓reduceIte, signs, R]
      rw [sum_add_distrib]
      simpa [Fintype.card_fin] using enough
    refine ⟨k, L, R, k + q, e, reachable, Nat.le_add_right _ _, fun S => ?_⟩
    rw [wins, gaps, positive_set_quota, base]
    unfold winning
    push_cast
    omega
  · rintro ⟨d, L, R, D, e, _, _, cover⟩
    let H : ℤ := 2 * (D : ℤ) - baseCapacity L R
    let w (i : Fin k) := (marginGap L R (e i)).toNat
    let q := ((H + ∑ i, (w i : ℤ) + 1) / 2).toNat
    have gaps : marginGap L R ∘ e = fun i => (w i : ℤ) :=
      funext fun _ => (Int.toNat_of_nonneg (abs_nonneg _)).symm
    refine ⟨w, q, fun S => ?_⟩
    rw [cover, gaps, positive_set_quota]
    rfl

end D5.S3.Combinatorics.Polycubes.GroupedRounding.ReachableThresholdCover
