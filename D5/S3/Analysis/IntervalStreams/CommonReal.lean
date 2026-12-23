/- GID: D5/S3/Analysis/IntervalStreams/CommonReal
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/CommonReal
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Overlap is transitive through a nested rational stream iff it determines one real. -/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

import OmegaBuild.Commands
public import D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-! Real numbers common to all intervals of nested rational streams. -/

compile_only_with_mathlib

public section

namespace D5.S3.Analysis.IntervalStreams.CommonReal

open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap

/-- The real number `r` lies in every interval of the rational stream `I`. -/
def LiesIn (r : ℝ) (I : Stream ℚ) : Prop := ∀ k, (I.lower k : ℝ) ≤ r ∧ r ≤ I.upper k

/-- Nested rational streams with ordered endpoints overlap at every level exactly when some
real number lies in all intervals of both. -/
theorem overlap_iff_common_real {I J : Stream ℚ}
    (hI : Nested (· ≤ ·) I ∧ Ordered (· ≤ ·) I) (hJ : Nested (· ≤ ·) J ∧ Ordered (· ≤ ·) J) :
    Overlap (· ≤ ·) I J ↔ ∃ r : ℝ, LiesIn r I ∧ LiesIn r J := by
  constructor
  · intro h
    have mem := Monotone.ciSup_mem_iInter_Icc_of_antitone
      (f := fun k => ((max (I.lower k) (J.lower k) : ℚ) : ℝ))
      (g := fun k => ((min (I.upper k) (J.upper k) : ℚ) : ℝ))
      (fun k m hkm => Rat.cast_le.mpr (max_le_max (hI.1 k m hkm).1 (hJ.1 k m hkm).1))
      (fun k m hkm => Rat.cast_le.mpr (min_le_min (hI.1 k m hkm).2 (hJ.1 k m hkm).2))
      (fun k => Rat.cast_le.mpr (max_le (le_min (hI.2 k) (h k).1) (le_min (h k).2 (hJ.2 k))))
    rw [Set.mem_iInter] at mem
    simp only [Set.mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff] at mem
    exact ⟨_, fun k => ⟨(mem k).1.1, (mem k).2.1⟩, fun k => ⟨(mem k).1.2, (mem k).2.2⟩⟩
  · rintro ⟨r, hrI, hrJ⟩ k
    exact ⟨Rat.cast_le.mp ((hrI k).1.trans (hrJ k).2), Rat.cast_le.mp ((hrJ k).1.trans (hrI k).2)⟩

/-- For a nested rational stream with ordered endpoints, vanishing width, a unique real number
in all intervals, and transitivity of overlap through the stream are equivalent. -/
theorem shrinking_tfae {J : Stream ℚ} (hJ : Nested (· ≤ ·) J ∧ Ordered (· ≤ ·) J) :
    List.TFAE [
      ∀ ε : ℚ, 0 < ε → ∃ m, J.upper m - J.lower m < ε,
      ∃! r : ℝ, LiesIn r J,
      ∀ I K : Stream ℚ, Nested (· ≤ ·) I ∧ Ordered (· ≤ ·) I →
        Nested (· ≤ ·) K ∧ Ordered (· ≤ ·) K →
        Overlap (· ≤ ·) I J → Overlap (· ≤ ·) J K → Overlap (· ≤ ·) I K] := by
  have self : Overlap (· ≤ ·) J J := fun k => ⟨hJ.2 k, hJ.2 k⟩
  obtain ⟨r, hr, -⟩ := (overlap_iff_common_real hJ hJ).mp self
  have separate : (∀ x y : ℚ, Traps (· ≤ ·) J x y → y ≤ x) → ∀ s t : ℝ,
      LiesIn s J → LiesIn t J → t ≤ s := by
    intro h s t hs ht
    by_contra! hst
    obtain ⟨x, hsx, hxt⟩ := exists_rat_btwn hst
    obtain ⟨y, hxy, hyt⟩ := exists_rat_btwn hxt
    exact (Rat.cast_lt.mp hxy).not_ge (h x y ⟨0, fun m _ =>
      ⟨Rat.cast_le.mp ((hs m).1.trans hsx.le), Rat.cast_le.mp (hyt.le.trans (ht m).2)⟩⟩)
  tfae_have 1 → 3 := fun h => (transitive_middle_iff (le := (· ≤ ·)) (fun h g => le_trans h g) le_total J).2.mp
    fun x y ⟨k, hk⟩ => by
      by_contra! hxy
      obtain ⟨m, hm⟩ := h (y - x) (sub_pos.mpr hxy)
      have inside := hk _ (Nat.le_add_right k m)
      have deep := hJ.1 m _ (Nat.le_add_left m k)
      linarith [inside.1, inside.2, deep.1, deep.2]
  tfae_have 3 → 2 := fun h =>
    have trapped := (transitive_middle_iff (le := (· ≤ ·)) (fun h g => le_trans h g) le_total J).2.mpr h
    ⟨r, hr, fun s hs => le_antisymm (separate trapped r s hr hs) (separate trapped s r hs hr)⟩
  tfae_have 2 → 1 := by
    rintro ⟨s, hs, unique⟩ ε hε
    by_contra! wide
    let L : ℝ := ⨆ k, (J.lower k : ℝ)
    have cross : ∀ k m, J.lower k + ε ≤ J.upper m := fun k m => by
      have hk := hJ.1 k _ (Nat.le_add_right k m)
      have hm := hJ.1 m _ (Nat.le_add_left m k)
      linarith [wide (k + m), hk.1, hm.2]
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
