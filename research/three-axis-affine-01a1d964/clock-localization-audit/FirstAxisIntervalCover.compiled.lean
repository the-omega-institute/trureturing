module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
Source draft for the integer-clock audit. The proof has been inspected against
the pinned source APIs and awaits Lean elaboration.

For the Robin consumer use the interval of fixed parameters, the decreasing
phase `f B = Lₑ(B) / α₂(Lₑ(B))`, speeds `c * σₑ` and `C * σₑ`, and
`r = Real.sqrt (43 / 9) / (J₀ + 2)`. The joint box inverse supplies a positive
integer denominator. Convert it to a natural number and cap it by the ceiling
of a constant times `σₑ⁻¹`. The resulting cover counts actual intersecting
integer strips for each denominator and gives their covering diameters.
-/

open Set

namespace ClockLocalization

/-- Two-sided bounds on a decreasing phase give a finite interval cover of its
integer strips, with a uniform cardinality bound up to the denominator cap. -/
public theorem integerStripIntervalCover
    (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (m M r : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 ≤ r) (H : ℕ)
    (hspeed : ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      m * (y - x) ≤ f x - f y ∧ f x - f y ≤ M * (y - x)) :
    ∃ (P : ℕ → Finset ℤ) (left : ℕ → ℤ → ℝ),
      ∀ h : ℕ, 1 ≤ h → h ≤ H →
        ((P h).card : ℝ) ≤ (H : ℝ) * M * (b - a) + 2 * r + 1 ∧
        (∀ p : ℤ, p ∈ P h ↔
          ∃ x ∈ Icc a b, |(h : ℝ) * f x - (p : ℝ)| ≤ r) ∧
        (∀ (p : ℤ) (x : ℝ), x ∈ Icc a b →
          |(h : ℝ) * f x - (p : ℝ)| ≤ r →
          x ∈ Icc (left h p) (left h p + 2 * r / ((h : ℝ) * m))) := by
  classical
  let strip (h : ℕ) (p : ℤ) : Set ℝ :=
    {x ∈ Icc a b | |(h : ℝ) * f x - (p : ℝ)| ≤ r}
  let low (h : ℕ) : ℝ := (h : ℝ) * f b - r
  let high (h : ℕ) : ℝ := (h : ℝ) * f a + r
  let candidates (h : ℕ) : Finset ℤ := Finset.Icc ⌈low h⌉ ⌊high h⌋
  let P (h : ℕ) : Finset ℤ := (candidates h).filter fun p => (strip h p).Nonempty
  refine ⟨P, fun h p => sInf (strip h p), ?_⟩
  intro h hh hH
  have hhReal : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hend := hspeed ha hb hab
  have hwidth : high h - low h ≤ (H : ℝ) * M * (b - a) + 2 * r := by
    have hhH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hscaled := mul_le_mul_of_nonneg_left hend.2 hhReal.le
    have hcap := mul_le_mul_of_nonneg_right hhH (mul_nonneg hM (sub_nonneg.mpr hab))
    dsimp [high, low]
    calc
      (h : ℝ) * f a + r - ((h : ℝ) * f b - r) =
          (h : ℝ) * (f a - f b) + 2 * r := by ring
      _ ≤ (H : ℝ) * M * (b - a) + 2 * r := by
        have hbound := hscaled.trans hcap
        rw [← mul_assoc] at hbound
        linarith only [hbound]
  refine ⟨?_, ?_, ?_⟩
  · have hfiltered : ((P h).card : ℝ) ≤ ((candidates h).card : ℝ) := by
      exact Nat.cast_le.mpr
        (Finset.card_filter_le (candidates h) (fun p => (strip h p).Nonempty))
    apply hfiltered.trans
    by_cases hround : ⌈low h⌉ ≤ ⌊high h⌋ + 1
    · have hcardInt : ((candidates h).card : ℤ) = ⌊high h⌋ + 1 - ⌈low h⌉ :=
        Int.card_Icc_of_le (⌈low h⌉) (⌊high h⌋) hround
      have hcardReal : ((candidates h).card : ℝ) =
          ((⌊high h⌋ : ℤ) : ℝ) + 1 - ((⌈low h⌉ : ℤ) : ℝ) := by
        exact_mod_cast hcardInt
      rw [hcardReal]
      linarith [Int.floor_le (high h), Int.le_ceil (low h)]
    · have hzero : (candidates h).card = 0 := by
        change (Finset.Icc ⌈low h⌉ ⌊high h⌋).card = 0
        rw [Int.card_Icc]
        exact Int.toNat_of_nonpos (by omega)
      rw [hzero, Nat.cast_zero]
      have hbudget : 0 ≤ (H : ℝ) * M * (b - a) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg H) hM) (sub_nonneg.mpr hab)
      linarith
  · intro p
    change p ∈ (candidates h).filter (fun p => (strip h p).Nonempty) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, x, hx⟩
      exact ⟨x, hx.1, hx.2⟩
    · rintro ⟨x, hx, hxphase⟩
      have hfa : f x ≤ f a :=
        sub_nonneg.mp ((mul_nonneg hm.le (sub_nonneg.mpr hx.1)).trans
          (hspeed ha hx hx.1).1)
      have hfb : f b ≤ f x :=
        sub_nonneg.mp ((mul_nonneg hm.le (sub_nonneg.mpr hx.2)).trans
          (hspeed hx hb hx.2).1)
      have hphase := abs_le.mp hxphase
      have hlo : low h ≤ (p : ℝ) := by
        dsimp [low]
        linarith [mul_le_mul_of_nonneg_left hfb hhReal.le]
      have hhi : (p : ℝ) ≤ high h := by
        dsimp [high]
        linarith [mul_le_mul_of_nonneg_left hfa hhReal.le]
      refine ⟨?_, ⟨x, hx, hxphase⟩⟩
      change p ∈ Finset.Icc ⌈low h⌉ ⌊high h⌋
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
  · intro p x hx hxphase
    let length : ℝ := 2 * r / ((h : ℝ) * m)
    have hlength : 0 ≤ length := by dsimp [length]; positivity
    have hxstrip : x ∈ strip h p := ⟨hx, hxphase⟩
    change x ∈ Icc (sInf (strip h p)) (sInf (strip h p) + length)
    refine ⟨csInf_le ⟨a, fun y hy => hy.1.1⟩ hxstrip, ?_⟩
    have hleft : x - length ≤ sInf (strip h p) := by
      apply le_csInf ⟨x, hxstrip⟩
      intro y hy
      change y ∈ Icc a b ∧ |(h : ℝ) * f y - (p : ℝ)| ≤ r at hy
      by_cases hyx : y ≤ x
      · have hgap := (hspeed hy.1 hx hyx).1
        have hscaled := mul_le_mul_of_nonneg_left hgap hhReal.le
        have hdiff : (h : ℝ) * (f y - f x) ≤ 2 * r := by
          calc
            (h : ℝ) * (f y - f x) =
                ((h : ℝ) * f y - (p : ℝ)) - ((h : ℝ) * f x - (p : ℝ)) := by ring
            _ ≤ 2 * r := by linarith [(abs_le.mp hy.2).2, (abs_le.mp hxphase).1]
        have hdist : x - y ≤ length := by
          apply (le_div_iff₀ (mul_pos hhReal hm)).mpr
          calc
            (x - y) * ((h : ℝ) * m) = (h : ℝ) * (m * (x - y)) := by ring
            _ ≤ 2 * r := hscaled.trans hdiff
        linarith
      · linarith [le_of_lt (lt_of_not_ge hyx)]
    linarith

end ClockLocalization
