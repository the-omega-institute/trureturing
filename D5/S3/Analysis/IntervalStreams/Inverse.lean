/- GID: D5/S3/Analysis/IntervalStreams/Inverse
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/Inverse
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Away from zero, inverting interval streams preserves and reflects their structure. -/

module

public import D5.S3.Analysis.IntervalStreams.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inverses of interval streams, compared by levelwise overlap. -/

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.Inverse

open Set
open scoped Pointwise Interval
open D5.S3.Analysis.IntervalStreams.LevelwiseOverlap
open D5.S3.Analysis.IntervalStreams.Arithmetic

universe u

variable {α : Type u}

/-- Inverted intervals: the reciprocal of the upper endpoint, then of the lower endpoint. -/
instance instInv [Inv α] : Inv (Stream α) :=
  ⟨fun I => ⟨fun k => (I.upper k)⁻¹, fun k => (I.lower k)⁻¹⟩⟩

/-- At every level both endpoints are positive or both are negative. -/
def AvoidsZero [Zero α] [LT α] (I : Stream α) : Prop :=
  ∀ k, (0 < I.lower k ∧ 0 < I.upper k) ∨ (I.lower k < 0 ∧ I.upper k < 0)

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

private theorem inv_flip {x y : α} (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))
    (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  rcases h with h | h
  · exact inv_anti₀ h.1 hxy
  · exact (inv_le_inv_of_neg h.2 h.1).mpr hxy

omit [LinearOrder α] [IsStrictOrderedRing α] in
private theorem inv_inv' (I : Stream α) : I⁻¹⁻¹ = I := by
  cases I
  change Stream.mk _ _ = _
  congr <;> funext k <;> exact inv_inv _

private theorem avoids_inv {I : Stream α} (h : AvoidsZero I) : AvoidsZero I⁻¹ := fun k =>
  (h k).imp (fun g => ⟨inv_pos.mpr g.2, inv_pos.mpr g.1⟩)
    fun g => ⟨inv_neg''.mpr g.2, inv_neg''.mpr g.1⟩

private theorem overlap_inv {I J : Stream α} (hI : AvoidsZero I) (hJ : AvoidsZero J)
    (h : Overlap (· ≤ ·) I J) : Overlap (· ≤ ·) I⁻¹ J⁻¹ := fun k => by
  obtain ⟨h₁, h₂⟩ := h k
  rcases hI k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hJ k with ⟨c, d⟩ | ⟨c, d⟩
  · exact ⟨inv_flip (.inl ⟨c, b⟩) h₂, inv_flip (.inl ⟨a, d⟩) h₁⟩
  · exact absurd (a.trans_le h₁) d.not_gt
  · exact absurd (c.trans_le h₂) b.not_gt
  · exact ⟨inv_flip (.inr ⟨c, b⟩) h₂, inv_flip (.inr ⟨a, d⟩) h₁⟩

private theorem nested_inv {I : Stream α} (s : AvoidsZero I) (h : Nested (· ≤ ·) I) :
    Nested (· ≤ ·) I⁻¹ := fun k m hm => by
  obtain ⟨h₁, h₂⟩ := h k m hm
  have hs : (0 < I.lower k ∧ 0 < I.lower m ∧ 0 < I.upper m ∧ 0 < I.upper k) ∨
      (I.lower k < 0 ∧ I.lower m < 0 ∧ I.upper m < 0 ∧ I.upper k < 0) := by
    rcases s k with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases s m with ⟨c, d⟩ | ⟨c, d⟩
    · exact .inl ⟨a, c, d, b⟩
    · linarith
    · linarith
    · exact .inr ⟨a, c, d, b⟩
  exact ⟨inv_flip (hs.imp (fun h => ⟨h.2.2.1, h.2.2.2⟩) fun h => ⟨h.2.2.1, h.2.2.2⟩) h₂,
    inv_flip (hs.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) h₁⟩

private theorem keeps_inv {I : Stream α} (s : AvoidsZero I) (h : Keeps (· ≤ ·) I) :
    Keeps (· ≤ ·) I⁻¹ := by
  have kl : ∀ {k x}, x < I.lower k → ∃ N, ∀ m, N ≤ m → x < I.lower m := fun {k x} hx =>
    let ⟨N, hN⟩ := (h k x).1 hx.not_ge; ⟨N, fun m hm => lt_of_not_ge (hN m hm)⟩
  have ku : ∀ {k x}, I.upper k < x → ∃ N, ∀ m, N ≤ m → I.upper m < x := fun {k x} hx =>
    let ⟨N, hN⟩ := (h k x).2 hx.not_ge; ⟨N, fun m hm => lt_of_not_ge (hN m hm)⟩
  intro k x
  rcases s k with g | g
  · obtain ⟨N, hN⟩ := kl g.1
    have p : ∀ m, N ≤ m → 0 < I.upper m := fun m hm =>
      (s m).elim And.right fun f => absurd (hN m hm) f.1.not_gt
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx : x < (I.upper k)⁻¹ := lt_of_not_ge hx
      rcases le_or_gt x 0 with x0 | x0
      · exact ⟨N, fun m hm => not_le.mpr (x0.trans_lt (inv_pos.mpr (p m hm)))⟩
      obtain ⟨M, hM⟩ := ku ((lt_inv_comm₀ x0 g.2).mp hx)
      exact ⟨max N M, fun m hm => not_le.mpr ((lt_inv_comm₀ x0
        (p m ((le_max_left _ _).trans hm))).mpr (hM m ((le_max_right _ _).trans hm)))⟩
    · have hx : (I.lower k)⁻¹ < x := lt_of_not_ge hx
      have x0 := (inv_pos.mpr g.1).trans hx
      obtain ⟨M, hM⟩ := kl ((inv_lt_comm₀ g.1 x0).mp hx)
      exact ⟨max N M, fun m hm => not_le.mpr ((inv_lt_comm₀
        (hN m ((le_max_left _ _).trans hm)) x0).mpr (hM m ((le_max_right _ _).trans hm)))⟩
  · obtain ⟨N, hN⟩ := ku g.2
    have p : ∀ m, N ≤ m → I.lower m < 0 := fun m hm =>
      (s m).elim (fun f => absurd (hN m hm) f.2.not_gt) And.left
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have hx : x < (I.upper k)⁻¹ := lt_of_not_ge hx
      have x0 := hx.trans (inv_neg''.mpr g.2)
      obtain ⟨M, hM⟩ := ku ((lt_inv_of_neg x0 g.2).mp hx)
      exact ⟨max N M, fun m hm => not_le.mpr ((lt_inv_of_neg x0
        (hN m ((le_max_left _ _).trans hm))).mpr (hM m ((le_max_right _ _).trans hm)))⟩
    · have hx : (I.lower k)⁻¹ < x := lt_of_not_ge hx
      rcases le_or_gt 0 x with x0 | x0
      · exact ⟨N, fun m hm => not_le.mpr ((inv_neg''.mpr (p m hm)).trans_le x0)⟩
      obtain ⟨M, hM⟩ := kl ((inv_lt_of_neg g.1 x0).mp hx)
      exact ⟨max N M, fun m hm => not_le.mpr ((inv_lt_of_neg
        (p m ((le_max_left _ _).trans hm)) x0).mpr (hM m ((le_max_right _ _).trans hm)))⟩

/-- Laws of the inverse. The inverse of an ordered stream is ordered exactly when at each level the
endpoints have the same sign or both are zero. A stream times its inverse overlaps `1` exactly when
no interval is `[0, 0]`. Among streams that avoid zero, two overlap exactly when their inverses do,
and such a stream is ordered, nested or keeps its bounds exactly when its inverse does. -/
theorem inverse_laws :
    (∀ I : Stream α, (Ordered (· ≤ ·) I → (Ordered (· ≤ ·) I⁻¹ ↔
        ∀ k, ((0 < I.lower k ∧ 0 < I.upper k) ∨ (I.lower k < 0 ∧ I.upper k < 0)) ∨
          (I.lower k = 0 ∧ I.upper k = 0))) ∧
      (Overlap (· ≤ ·) (I * I⁻¹) (const 1) ↔ ∀ k, ¬ (I.lower k = 0 ∧ I.upper k = 0))) ∧
    (∀ I J : Stream α, AvoidsZero I → AvoidsZero J →
      (Overlap (· ≤ ·) I⁻¹ J⁻¹ ↔ Overlap (· ≤ ·) I J)) ∧
    ∀ I : Stream α, AvoidsZero I → (Ordered (· ≤ ·) I⁻¹ ↔ Ordered (· ≤ ·) I) ∧
      (Nested (· ≤ ·) I⁻¹ ↔ Nested (· ≤ ·) I) ∧ (Keeps (· ≤ ·) I⁻¹ ↔ Keeps (· ≤ ·) I) := by
  refine ⟨fun I => ⟨fun o => ⟨fun h k => ?_, fun h k => ?_⟩, forall_congr' fun k => ?_⟩,
    fun I J hI hJ => ⟨fun h => ?_, overlap_inv hI hJ⟩,
    fun I hI => ⟨⟨fun h k => ?_, fun h k => inv_flip (hI k) (h k)⟩,
      ⟨fun h => inv_inv' I ▸ nested_inv (avoids_inv hI) h, nested_inv hI⟩,
      ⟨fun h => inv_inv' I ▸ keeps_inv (avoids_inv hI) h, keeps_inv hI⟩⟩⟩
  · have h : (I.upper k)⁻¹ ≤ (I.lower k)⁻¹ := h k
    have o := o k
    rcases lt_or_ge 0 (I.lower k) with a | a
    · exact .inl (.inl ⟨a, a.trans_le o⟩)
    rcases lt_or_ge (I.upper k) 0 with b | b
    · exact .inl (.inr ⟨o.trans_lt b, b⟩)
    have l := h.trans (inv_nonpos.mpr a)
    have u := (inv_nonneg.mpr b).trans h
    exact .inr ⟨le_antisymm a (inv_nonneg.mp u), le_antisymm (inv_nonpos.mp l) b⟩
  · change (I.upper k)⁻¹ ≤ (I.lower k)⁻¹
    rcases h k with a | ⟨a, b⟩
    · exact inv_flip a (o k)
    · rw [a, b]
  · have range := product_range I I⁻¹ k
    change (_ ≤ (1 : α) ∧ (1 : α) ≤ _) ↔ _
    rw [← mem_Icc, range]
    constructor
    · rintro ⟨x, hx, y, _, h⟩ ⟨a, b⟩
      rw [a, b, uIcc_self, mem_singleton_iff] at hx
      simp [hx] at h
    · intro h
      by_cases a : I.lower k = 0
      · have b : I.upper k ≠ 0 := fun b => h ⟨a, b⟩
        exact ⟨_, right_mem_uIcc, _, left_mem_uIcc, mul_inv_cancel₀ b⟩
      · exact ⟨_, left_mem_uIcc, _, right_mem_uIcc, mul_inv_cancel₀ a⟩
  · have := overlap_inv (avoids_inv hI) (avoids_inv hJ) h
    rwa [inv_inv', inv_inv'] at this
  · have := inv_flip (avoids_inv hI k) (h k)
    change ((I.lower k)⁻¹)⁻¹ ≤ ((I.upper k)⁻¹)⁻¹ at this
    rwa [inv_inv, inv_inv] at this

/-- A modulus of the inverse, when both endpoints have absolute value at least `δ` from level `N`
on. The endpoints may have different signs. -/
theorem inverse_modulus {I : Stream α} {μ : α → ℕ} (hI : Modulus μ I) {δ : α} {N : ℕ}
    (hδ : 0 < δ) (hN : ∀ k, N ≤ k → δ ≤ |I.lower k| ∧ δ ≤ |I.upper k|) :
    Modulus (fun ε => max N (μ (δ ^ 2 * ε))) I⁻¹ := by
  intro ε hε k hk
  obtain ⟨hl, hu⟩ := hN k ((le_max_left _ _).trans hk)
  have h := hI (δ ^ 2 * ε) (by positivity) k ((le_max_right _ _).trans hk)
  have l0 : I.lower k ≠ 0 := abs_pos.mp (hδ.trans_le hl)
  have u0 : I.upper k ≠ 0 := abs_pos.mp (hδ.trans_le hu)
  have e : width I⁻¹ k = width I k / (I.lower k * I.upper k) := by
    change (I.lower k)⁻¹ - (I.upper k)⁻¹ = (I.upper k - I.lower k) / _
    field_simp
  have hp : δ ^ 2 ≤ |I.lower k| * |I.upper k| := by
    rw [sq]
    exact mul_le_mul hl hu hδ.le (abs_nonneg _)
  rw [e, abs_div, abs_mul, div_le_iff₀ (lt_of_lt_of_le (by positivity) hp)]
  calc |width I k| ≤ δ ^ 2 * ε := h
    _ ≤ |I.lower k| * |I.upper k| * ε := mul_le_mul_of_nonneg_right hp hε.le
    _ = _ := mul_comm _ _

end D5.S3.Analysis.IntervalStreams.Inverse
