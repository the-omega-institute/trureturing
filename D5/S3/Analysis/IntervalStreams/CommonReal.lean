/- GID: D5/S3/Analysis/IntervalStreams/CommonReal
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/CommonReal
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational streams that keep their bounds overlap pairwise iff they share a real. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

import OmegaBuild.Commands
public import D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-! Real numbers common to all intervals of rational streams that keep their bounds. -/

compile_only_with_mathlib

public section

namespace D5.S3.Analysis.IntervalStreams.CommonReal

open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-- The real number `r` lies in every interval of the rational stream `I`. -/
def LiesIn (r : ℝ) (I : Stream ℚ) : Prop := ∀ k, (I.lower k : ℝ) ≤ r ∧ r ≤ I.upper k

/-- Rational streams that keep their bounds, indexed by any type, overlap pairwise at every
level exactly when one real number lies in all intervals of all of them. Taking a stream with
itself, pairwise overlap includes the order of the endpoints. -/
theorem overlap_iff_common_real {ι : Type*} {I : ι → Stream ℚ} (hI : ∀ i, Keeps (· ≤ ·) (I i)) :
    (∀ i j, Overlap (· ≤ ·) (I i) (I j)) ↔ ∃ r : ℝ, ∀ i, LiesIn r (I i) := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty ι with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i => e.elim i⟩
    have cross : ∀ p q : ι × ℕ, ((I p.1).lower p.2 : ℝ) ≤ (I q.1).upper q.2 := fun p q => by
      refine Rat.cast_le.mpr (le_of_not_gt fun gap => ?_)
      obtain ⟨x, hq, hp⟩ := exists_between gap
      obtain ⟨N, hN⟩ := (hI p.1 p.2 x).1 hp.not_ge
      obtain ⟨M, hM⟩ := (hI q.1 q.2 x).2 hq.not_ge
      exact hN (N + M) (Nat.le_add_right N M) ((h p.1 q.1 _).1.trans
        (le_of_not_ge (hM (N + M) (Nat.le_add_left M N))))
    have : Nonempty (ι × ℕ) := ⟨(i₀, 0)⟩
    exact ⟨⨆ p : ι × ℕ, ((I p.1).lower p.2 : ℝ), fun i k =>
      ⟨le_ciSup (f := fun p : ι × ℕ => ((I p.1).lower p.2 : ℝ))
        ⟨_, by rintro _ ⟨p, rfl⟩; exact cross p (i, k)⟩ (i, k), ciSup_le fun p => cross p (i, k)⟩⟩
  · rintro ⟨r, hr⟩ i j k
    exact ⟨Rat.cast_le.mp ((hr i k).1.trans (hr j k).2),
      Rat.cast_le.mp ((hr j k).1.trans (hr i k).2)⟩

/-- For a rational stream with ordered endpoints that keeps its bounds, the following are
equivalent: some width is below each positive rational, exactly one real number lies in all
intervals, and overlap is transitive through the stream. -/
theorem shrinking_tfae {J : Stream ℚ} (hJ : Keeps (· ≤ ·) J ∧ Ordered (· ≤ ·) J) :
    List.TFAE [
      ∀ ε : ℚ, 0 < ε → ∃ m, J.upper m - J.lower m < ε,
      ∃! r : ℝ, LiesIn r J,
      ∀ I K : Stream ℚ, Nested (· ≤ ·) I ∧ Ordered (· ≤ ·) I →
        Nested (· ≤ ·) K ∧ Ordered (· ≤ ·) K →
        Overlap (· ≤ ·) I J → Overlap (· ≤ ·) J K → Overlap (· ≤ ·) I K] := by
  obtain ⟨r, hr⟩ := (overlap_iff_common_real (I := fun _ : Unit => J) fun _ => hJ.1).mp
    fun _ _ k => ⟨hJ.2 k, hJ.2 k⟩
  have hr : LiesIn r J := hr ()
  have criterion := (transitive_middle_iff (α := ℚ) (le := (· ≤ ·)) (fun h g => le_trans h g)
    le_total).1 J
  have separate : (∀ x y : ℚ, Traps (· ≤ ·) J x y → y ≤ x) → ∀ s t : ℝ,
      LiesIn s J → LiesIn t J → t ≤ s := by
    intro h s t hs ht
    by_contra! hst
    obtain ⟨x, hsx, hxt⟩ := exists_rat_btwn hst
    obtain ⟨y, hxy, hyt⟩ := exists_rat_btwn hxt
    exact (Rat.cast_lt.mp hxy).not_ge (h x y ⟨0, fun m _ =>
      ⟨Rat.cast_le.mp ((hs m).1.trans hsx.le), Rat.cast_le.mp (hyt.le.trans (ht m).2)⟩⟩)
  tfae_have 1 → 3 := fun h => criterion.mp
    fun x y ⟨k, hk⟩ => by
      by_contra! hxy
      obtain ⟨m, hm⟩ := h (y - x) (sub_pos.mpr hxy)
      have low : J.lower m ≤ x := by
        by_contra g
        obtain ⟨N, hN⟩ := (hJ.1 m x).1 g
        exact hN (N + k) (Nat.le_add_right N k) (hk _ (Nat.le_add_left k N)).1
      have high : y ≤ J.upper m := by
        by_contra g
        obtain ⟨N, hN⟩ := (hJ.1 m y).2 g
        exact hN (N + k) (Nat.le_add_right N k) (hk _ (Nat.le_add_left k N)).2
      linarith
  tfae_have 3 → 2 := fun h =>
    have trapped := criterion.mpr h
    ⟨r, hr, fun s hs => le_antisymm (separate trapped r s hr hs) (separate trapped s r hs hr)⟩
  tfae_have 2 → 1 := by
    rintro ⟨s, hs, unique⟩ ε hε
    by_contra! wide
    let L : ℝ := ⨆ k, (J.lower k : ℝ)
    have cross : ∀ k m, J.lower k + ε ≤ J.upper m := fun k m => by
      by_contra! gap
      obtain ⟨x, hx, hxk⟩ := exists_between (show J.upper m - ε < J.lower k by linarith)
      obtain ⟨N, hN⟩ := (hJ.1 k x).1 hxk.not_ge
      obtain ⟨M, hM⟩ := (hJ.1 m (x + ε)).2 (show J.upper m < x + ε by linarith).not_ge
      have low := lt_of_not_ge (hN (N + M) (Nat.le_add_right N M))
      have high := lt_of_not_ge (hM (N + M) (Nat.le_add_left M N))
      linarith [wide (N + M)]
    have bdd : BddAbove (Set.range fun k => (J.lower k : ℝ)) :=
      ⟨s, by rintro _ ⟨k, rfl⟩; exact (hs k).1⟩
    have hε' : (0 : ℝ) < ε := Rat.cast_pos.mpr hε
    have high : ∀ m, L + ε ≤ J.upper m := fun m => by
      have : L ≤ (J.upper m : ℝ) - ε := ciSup_le fun k => by
        have := (Rat.cast_le (K := ℝ)).mpr (cross k m)
        push_cast at this
        linarith
      linarith
    have low : ∀ m, (J.lower m : ℝ) ≤ L := le_ciSup bdd
    have e₁ := unique L fun m => ⟨low m, by linarith [high m]⟩
    have e₂ := unique (L + ε) fun m => ⟨by linarith [low m], high m⟩
    linarith
  tfae_finish

end D5.S3.Analysis.IntervalStreams.CommonReal
