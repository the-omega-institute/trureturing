/- GID: D5/S3/Analysis/IntervalStreams/RealArithmetic
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/RealArithmetic
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Operations on rational interval streams compute the operations on their reals. -/

module

public import D5.S3.Analysis.IntervalStreams.CommonReal
public import D5.S3.Analysis.IntervalStreams.Inverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

import all D5.S3.Analysis.IntervalStreams.CommonReal

/-! The real numbers in the intervals of sums, products and inverses of rational streams. -/

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.RealArithmetic

open Set Filter Topology
open scoped Pointwise Interval
open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open D5.S3.Analysis.IntervalStreams.CommonReal
open D5.S3.Analysis.IntervalStreams.Arithmetic
open D5.S3.Analysis.IntervalStreams.Inverse

/-- An ordered rational stream that keeps its bounds and has arbitrarily small widths. -/
def Regular (I : Stream ℚ) : Prop :=
  Keeps (· ≤ ·) I ∧ Ordered (· ≤ ·) I ∧ ∀ ε : ℚ, 0 < ε → ∃ m, width I m < ε

/-- The endpoints of an ordered stream that keeps its bounds converge, and the reals in all
intervals form the closed interval between the two limits. -/
private theorem limits {I : Stream ℚ} (hI : Keeps (· ≤ ·) I) (o : Ordered (· ≤ ·) I) :
    ∃ L U : ℝ, L ≤ U ∧ Tendsto (fun k => (I.lower k : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun k => (I.upper k : ℝ)) atTop (𝓝 U) ∧ ∀ r, LiesIn r I ↔ L ≤ r ∧ r ≤ U := by
  obtain ⟨r, hr⟩ := (overlap_iff_common_real (I := fun _ : Unit => I) fun _ => hI).mp
    fun _ _ k => ⟨o k, o k⟩
  have hr : LiesIn r I := hr ()
  have above : BddAbove (range fun k => (I.lower k : ℝ)) :=
    ⟨r, by rintro _ ⟨k, rfl⟩; exact (hr k).1⟩
  have below : BddBelow (range fun k => (I.upper k : ℝ)) :=
    ⟨r, by rintro _ ⟨k, rfl⟩; exact (hr k).2⟩
  refine ⟨⨆ k, (I.lower k : ℝ), ⨅ k, (I.upper k : ℝ),
    (ciSup_le fun k => (hr k).1).trans (le_ciInf fun k => (hr k).2),
    tendsto_order.mpr ⟨fun a ha => ?_,
      fun a ha => .of_forall fun m => (le_ciSup above m).trans_lt ha⟩,
    tendsto_order.mpr ⟨fun a ha => .of_forall fun m => ha.trans_le (ciInf_le below m),
      fun a ha => ?_⟩,
    fun s => ⟨fun h => ⟨ciSup_le fun k => (h k).1, le_ciInf fun k => (h k).2⟩,
      fun h k => ⟨(le_ciSup above k).trans h.1, h.2.trans (ciInf_le below k)⟩⟩⟩
  · obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨q, haq, hqk⟩ := exists_rat_btwn hk
    obtain ⟨N, hN⟩ := (hI k q).1 (Rat.cast_lt.mp hqk).not_ge
    exact eventually_atTop.mpr
      ⟨N, fun m hm => haq.trans (Rat.cast_lt.mpr (lt_of_not_ge (hN m hm)))⟩
  · obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt ha
    obtain ⟨q, hkq, hqa⟩ := exists_rat_btwn hk
    obtain ⟨N, hN⟩ := (hI k q).2 (Rat.cast_lt.mp hkq).not_ge
    exact eventually_atTop.mpr
      ⟨N, fun m hm => (Rat.cast_lt.mpr (lt_of_not_ge (hN m hm))).trans hqa⟩

/-- The reals in all intervals of a product or a sum of two ordered streams that keep their bounds
are exactly the products or sums of reals in all intervals of the factors or summands. The widths
need not shrink. The reals in a negative are the negatives, and those in the inverse of a stream
that avoids zero are the reciprocals; neither needs the order of the endpoints or kept bounds. -/
theorem lies_in_operations :
    (∀ I J : Stream ℚ, Keeps (· ≤ ·) I → Ordered (· ≤ ·) I →
      Keeps (· ≤ ·) J → Ordered (· ≤ ·) J → ∀ z : ℝ,
        (LiesIn z (I * J) ↔ ∃ x y, LiesIn x I ∧ LiesIn y J ∧ x * y = z) ∧
          (LiesIn z (I + J) ↔ ∃ x y, LiesIn x I ∧ LiesIn y J ∧ x + y = z)) ∧
      ∀ (I : Stream ℚ) (z : ℝ), (LiesIn z (-I) ↔ LiesIn (-z) I) ∧
        (AvoidsZero I → (LiesIn z I⁻¹ ↔ LiesIn z⁻¹ I)) := by
  refine ⟨fun I J hI oI hJ oJ z => ?_, fun I z => ⟨?_, fun a => ?_⟩⟩
  · obtain ⟨L, U, hLU, tL, tU, cI⟩ := limits hI oI
    obtain ⟨L', U', hLU', tL', tU', cJ⟩ := limits hJ oJ
    have lo : ∀ k, (((I * J).lower k : ℚ) : ℝ) =
        min (min ((I.lower k : ℝ) * J.lower k) (I.lower k * J.upper k))
          (min (I.upper k * J.lower k) (I.upper k * J.upper k)) := fun k => by
      change ((min (min _ _) (min _ _) : ℚ) : ℝ) = _
      push_cast
      rfl
    have hi : ∀ k, (((I * J).upper k : ℚ) : ℝ) =
        max (max ((I.lower k : ℝ) * J.lower k) (I.lower k * J.upper k))
          (max (I.upper k * J.lower k) (I.upper k * J.upper k)) := fun k => by
      change ((max (max _ _) (max _ _) : ℚ) : ℝ) = _
      push_cast
      rfl
    have box : ∀ {a b c d : ℝ}, a ≤ b → c ≤ d →
        Icc (min (min (a * c) (a * d)) (min (b * c) (b * d)))
          (max (max (a * c) (a * d)) (max (b * c) (b * d))) = Icc a b * Icc c d :=
      fun {a b c d} hab hcd => by
        rw [← uIcc_of_le hab, ← uIcc_of_le hcd]
        exact product_range ⟨fun _ => a, fun _ => b⟩ ⟨fun _ => c, fun _ => d⟩ 0
    refine ⟨⟨fun hz => ?_, ?_⟩, ⟨fun hz => ?_, ?_⟩⟩
    · have mem : z ∈ Icc L U * Icc L' U' := by
        rw [← box hLU hLU']
        exact ⟨le_of_tendsto' (((tL.mul tL').min (tL.mul tU')).min ((tU.mul tL').min (tU.mul tU')))
            fun k => (lo k).symm.le.trans (hz k).1,
          ge_of_tendsto' (((tL.mul tL').max (tL.mul tU')).max ((tU.mul tL').max (tU.mul tU')))
            fun k => (hz k).2.trans (hi k).le⟩
      obtain ⟨x, hx, y, hy, h⟩ := mem
      exact ⟨x, y, (cI x).mpr hx, (cJ y).mpr hy, h⟩
    · rintro ⟨x, y, hx, hy, rfl⟩ k
      rw [lo, hi, ← mem_Icc, box (Rat.cast_le.mpr (oI k)) (Rat.cast_le.mpr (oJ k))]
      exact mul_mem_mul (hx k) (hy k)
    · have low : L + L' ≤ z := le_of_tendsto' (tL.add tL') fun k => by
        have : ((I.lower k + J.lower k : ℚ) : ℝ) ≤ z := (hz k).1
        push_cast at this
        exact this
      have high : z ≤ U + U' := ge_of_tendsto' (tU.add tU') fun k => by
        have : z ≤ ((I.upper k + J.upper k : ℚ) : ℝ) := (hz k).2
        push_cast at this
        exact this
      refine ⟨max L (z - U'), z - max L (z - U'), (cI _).mpr ⟨le_max_left _ _,
        max_le hLU (by linarith)⟩, (cJ _).mpr ⟨?_, ?_⟩, by ring⟩
      · have : max L (z - U') ≤ z - L' := max_le (by linarith) (by linarith)
        linarith
      · linarith [le_max_right L (z - U')]
    · rintro ⟨x, y, hx, hy, rfl⟩ k
      change ((I.lower k + J.lower k : ℚ) : ℝ) ≤ x + y ∧ x + y ≤ ((I.upper k + J.upper k : ℚ) : ℝ)
      push_cast
      exact ⟨add_le_add (hx k).1 (hy k).1, add_le_add (hx k).2 (hy k).2⟩
  · refine forall_congr' fun k => ?_
    change ((-I.upper k : ℚ) : ℝ) ≤ z ∧ z ≤ ((-I.lower k : ℚ) : ℝ) ↔ _
    push_cast
    exact ⟨fun h => ⟨le_neg.mpr h.2, neg_le.mp h.1⟩, fun h => ⟨neg_le.mpr h.2, le_neg.mp h.1⟩⟩
  · refine forall_congr' fun k => ?_
    change (((I.upper k)⁻¹ : ℚ) : ℝ) ≤ z ∧ z ≤ (((I.lower k)⁻¹ : ℚ) : ℝ) ↔ _
    push_cast
    rcases a k with ⟨l, u⟩ | ⟨l, u⟩
    · have l : (0 : ℝ) < I.lower k := Rat.cast_pos.mpr l
      have u : (0 : ℝ) < I.upper k := Rat.cast_pos.mpr u
      constructor
      · rintro ⟨h₁, h₂⟩
        have z0 := (inv_pos.mpr u).trans_le h₁
        exact ⟨(le_inv_comm₀ l z0).mpr h₂, (inv_le_comm₀ z0 u).mpr h₁⟩
      · rintro ⟨h₁, h₂⟩
        have z0 := inv_pos.mp (l.trans_le h₁)
        exact ⟨(inv_le_comm₀ z0 u).mp h₂, (le_inv_comm₀ l z0).mp h₁⟩
    · have l : (I.lower k : ℝ) < 0 := Rat.cast_lt_zero.mpr l
      have u : (I.upper k : ℝ) < 0 := Rat.cast_lt_zero.mpr u
      constructor
      · rintro ⟨h₁, h₂⟩
        have z0 := h₂.trans_lt (inv_neg''.mpr l)
        exact ⟨(le_inv_of_neg l z0).mpr h₂, (inv_le_of_neg z0 u).mpr h₁⟩
      · rintro ⟨h₁, h₂⟩
        have z0 := inv_neg''.mp (h₂.trans_lt u)
        exact ⟨(inv_le_of_neg z0 u).mp h₂, (le_inv_of_neg l z0).mp h₁⟩

/-- Regular rational streams up to overlap are the real numbers with their arithmetic. Every real
lies in a nested ordered stream of width `2⁻ᵏ` at level `k`. Two regular streams overlap exactly
when their reals agree; sums, negatives and products of regular streams are regular and describe
the sum, the negative and the product. The real of a stream is nonzero exactly when the endpoints
have the same sign from some level on. The inverse of a regular stream that avoids zero is regular
and describes the reciprocal. -/
theorem regular_streams_are_reals :
    (∀ x : ℝ, ∃ I : Stream ℚ, Nested (· ≤ ·) I ∧ (∀ k, width I k = (1 / 2) ^ k) ∧ Regular I ∧
      LiesIn x I) ∧
    (∀ I : Stream ℚ, Regular I → ∃! x : ℝ, LiesIn x I) ∧
    (∀ (I : Stream ℚ) (x : ℝ), Regular I → LiesIn x I →
      (Regular (-I) ∧ LiesIn (-x) (-I)) ∧
      (x ≠ 0 ↔ ∃ N, ∀ k, N ≤ k →
        (0 < I.lower k ∧ 0 < I.upper k) ∨ (I.lower k < 0 ∧ I.upper k < 0)) ∧
      (AvoidsZero I → Regular I⁻¹ ∧ LiesIn x⁻¹ I⁻¹)) ∧
    ∀ (I J : Stream ℚ) (x y : ℝ), Regular I → Regular J → LiesIn x I → LiesIn y J →
      (Overlap (· ≤ ·) I J ↔ x = y) ∧ (Regular (I + J) ∧ LiesIn (x + y) (I + J)) ∧
        (Regular (I * J) ∧ LiesIn (x * y) (I * J)) := by
  have unique : ∀ {I : Stream ℚ}, Regular I → ∃! x : ℝ, LiesIn x I := fun {I} h =>
    ((shrinking_tfae (J := I) ⟨h.1, h.2.1⟩).out 1 2).mp h.2.2
  have regular : ∀ {I : Stream ℚ} {x : ℝ}, Keeps (· ≤ ·) I → Ordered (· ≤ ·) I → LiesIn x I →
      (∀ z, LiesIn z I → z = x) → Regular I := fun {I x} h o hx u =>
    ⟨h, o, ((shrinking_tfae (J := I) ⟨h, o⟩).out 1 2).mpr
      (ExistsUnique.intro x hx u)⟩
  refine ⟨fun x => ?_, fun I => unique, fun I x hI hx => ⟨?_, ⟨fun h => ?_, ?_⟩, fun a => ?_⟩,
    fun I J x y hI hJ hx hy => ⟨⟨fun h => ?_, fun h k => ?_⟩, ?_, ?_⟩⟩
  · let I : Stream ℚ :=
      ⟨fun k => ⌊(2 : ℝ) ^ k * x⌋ / 2 ^ k, fun k => (⌊(2 : ℝ) ^ k * x⌋ + 1) / 2 ^ k⟩
    have w : ∀ k, width I k = (1 / 2) ^ k := fun k => by
      change ((⌊(2 : ℝ) ^ k * x⌋ : ℚ) + 1) / 2 ^ k - ⌊(2 : ℝ) ^ k * x⌋ / 2 ^ k = _
      rw [one_div, inv_pow]
      ring
    have o : Ordered (· ≤ ·) I := fun k => sub_nonneg.mp (by
      change 0 ≤ width I k
      rw [w]
      positivity)
    have step : ∀ k, I.lower k ≤ I.lower (k + 1) ∧ I.upper (k + 1) ≤ I.upper k := by
      intro k
      have h₁ := Int.floor_le ((2 : ℝ) ^ k * x)
      have h₂ := Int.lt_floor_add_one ((2 : ℝ) ^ k * x)
      have a : 2 * ⌊(2 : ℝ) ^ k * x⌋ ≤ ⌊(2 : ℝ) ^ (k + 1) * x⌋ := Int.le_floor.mpr (by
        push_cast
        rw [pow_succ]
        linarith)
      have b : ⌊(2 : ℝ) ^ (k + 1) * x⌋ + 1 ≤ 2 * (⌊(2 : ℝ) ^ k * x⌋ + 1) :=
        Int.add_one_le_iff.mpr (Int.floor_lt.mpr (by
          push_cast
          rw [pow_succ]
          linarith))
      have a' : (2 : ℚ) * ⌊(2 : ℝ) ^ k * x⌋ ≤ ⌊(2 : ℝ) ^ (k + 1) * x⌋ := by exact_mod_cast a
      have b' : (⌊(2 : ℝ) ^ (k + 1) * x⌋ : ℚ) + 1 ≤ 2 * (⌊(2 : ℝ) ^ k * x⌋ + 1) := by
        exact_mod_cast b
      have p : (0 : ℚ) < 2 ^ k := by positivity
      constructor
      · change (⌊(2 : ℝ) ^ k * x⌋ : ℚ) / 2 ^ k ≤ ⌊(2 : ℝ) ^ (k + 1) * x⌋ / 2 ^ (k + 1)
        rw [div_le_div_iff₀ p (by positivity), pow_succ (2 : ℚ)]
        linarith [mul_le_mul_of_nonneg_right a' p.le]
      · change ((⌊(2 : ℝ) ^ (k + 1) * x⌋ : ℚ) + 1) / 2 ^ (k + 1) ≤
          (⌊(2 : ℝ) ^ k * x⌋ + 1) / 2 ^ k
        rw [div_le_div_iff₀ (by positivity) p, pow_succ (2 : ℚ)]
        linarith [mul_le_mul_of_nonneg_right b' p.le]
    have n : Nested (· ≤ ·) I := fun k m hm =>
      ⟨monotone_nat_of_le_succ (fun k => (step k).1) hm,
        antitone_nat_of_succ_le (fun k => (step k).2) hm⟩
    refine ⟨I, n, w, ⟨fun k y => ⟨fun h => ⟨k, fun m hm g => h ((n k m hm).1.trans g)⟩,
      fun h => ⟨k, fun m hm g => h (g.trans (n k m hm).2)⟩⟩, o, fun ε hε => ?_⟩, fun k => ?_⟩
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℚ) < 1)
      exact ⟨m, (w m).trans_lt hm⟩
    · have p : (0 : ℝ) < 2 ^ k := by positivity
      change (((⌊(2 : ℝ) ^ k * x⌋ : ℚ) / 2 ^ k : ℚ) : ℝ) ≤ x ∧
        x ≤ ((((⌊(2 : ℝ) ^ k * x⌋ : ℚ) + 1) / 2 ^ k : ℚ) : ℝ)
      push_cast
      rw [div_le_iff₀ p, le_div_iff₀ p, mul_comm x]
      exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have e := (lies_in_operations.2 I · |>.1)
    have m : LiesIn (-x) (-I) := (e _).mpr (by rwa [neg_neg])
    exact ⟨regular ((structure_preserved.1 I).2.2.1.mpr hI.1)
      ((structure_preserved.1 I).1.mpr hI.2.1) m
      fun z hz => neg_eq_iff_eq_neg.mp ((unique hI).unique ((e z).mp hz) hx), m⟩
  · obtain ⟨ε, hε, hεx⟩ := exists_rat_btwn (abs_pos.mpr h)
    obtain ⟨m, hm⟩ := hI.2.2 ε (Rat.cast_pos.mp hε)
    have hw : (I.upper m : ℝ) - I.lower m < ε := by
      have : I.upper m - I.lower m < ε := hm
      exact_mod_cast this
    obtain ⟨h₁, h₂⟩ := hx m
    rcases lt_or_gt_of_ne h with g | g
    · rw [abs_of_neg g] at hεx
      have : I.upper m < 0 := Rat.cast_lt_zero.mp (show (I.upper m : ℝ) < 0 by linarith)
      obtain ⟨N, hN⟩ := (hI.1 m 0).2 this.not_ge
      exact ⟨N, fun k hk => .inr (have u := lt_of_not_ge (hN k hk); ⟨(hI.2.1 k).trans_lt u, u⟩)⟩
    · rw [abs_of_pos g] at hεx
      have : 0 < I.lower m := Rat.cast_pos.mp (show (0 : ℝ) < I.lower m by linarith)
      obtain ⟨N, hN⟩ := (hI.1 m 0).1 this.not_ge
      exact ⟨N, fun k hk => .inl (have l := lt_of_not_ge (hN k hk); ⟨l, l.trans_le (hI.2.1 k)⟩)⟩
  · rintro ⟨N, hN⟩ rfl
    obtain ⟨h₁, h₂⟩ := hx N
    rcases hN N le_rfl with ⟨g, _⟩ | ⟨_, g⟩
    · exact (Rat.cast_nonpos.mp h₁).not_gt g
    · exact (Rat.cast_nonneg.mp h₂).not_gt g
  · have e := fun z => (lies_in_operations.2 I z).2 a
    have m : LiesIn x⁻¹ I⁻¹ := (e _).mpr (by rwa [inv_inv])
    exact ⟨regular ((inverse_laws.2.2 I a).2.2.mpr hI.1) ((inverse_laws.2.2 I a).1.mpr hI.2.1) m
      fun z hz => inv_eq_iff_eq_inv.mp ((unique hI).unique ((e z).mp hz) hx), m⟩
  · obtain ⟨r, hr⟩ := (overlap_iff_common_real (I := fun b : Bool => cond b I J)
      (by rintro (_ | _); exacts [hJ.1, hI.1])).mp (by
        rintro (_ | _) (_ | _) k
        exacts [⟨hJ.2.1 k, hJ.2.1 k⟩, ⟨(h k).2, (h k).1⟩, h k, ⟨hI.2.1 k, hI.2.1 k⟩])
    exact ((unique hI).unique hx (hr true)).trans ((unique hJ).unique (hr false) hy)
  · subst h
    exact ⟨Rat.cast_le.mp ((hx k).1.trans (hy k).2), Rat.cast_le.mp ((hy k).1.trans (hx k).2)⟩
  · have e := fun z => (lies_in_operations.1 I J hI.1 hI.2.1 hJ.1 hJ.2.1 z).2
    have m := (e _).mpr ⟨x, y, hx, hy, rfl⟩
    refine ⟨regular ((structure_preserved.2 I J).2.2.1 hI.1 hJ.1)
      ((structure_preserved.2 I J).1 hI.2.1 hJ.2.1) m fun z hz => ?_, m⟩
    obtain ⟨x', y', hx', hy', rfl⟩ := (e z).mp hz
    rw [(unique hI).unique hx' hx, (unique hJ).unique hy' hy]
  · have e := fun z => (lies_in_operations.1 I J hI.1 hI.2.1 hJ.1 hJ.2.1 z).1
    have m := (e _).mpr ⟨x, y, hx, hy, rfl⟩
    refine ⟨regular (product_keeps_bounds hI.1 hI.2.1 hJ.1 hJ.2.1)
      (structure_preserved.2 I J).2.2.2.1 m fun z hz => ?_, m⟩
    obtain ⟨x', y', hx', hy', rfl⟩ := (e z).mp hz
    rw [(unique hI).unique hx' hx, (unique hJ).unique hy' hy]

end D5.S3.Analysis.IntervalStreams.RealArithmetic
