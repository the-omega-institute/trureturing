/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ground-mass feasibility for two positive geometric heat moments. -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative summable masses on every natural level, without an input cutoff.
Finite witnesses certify sharpness of the scalar moment problem, not the value
or geometric realization of an original exterior column. -/

noncomputable section
open Filter Topology
namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.PositiveHeatMomentFloor

/-- Exact readings, including normalization; `HasSum` includes summability. -/
structure Readings (q m₁ m₂ : ℝ) (p : ℕ → ℝ) : Prop where
  total : HasSum p 1
  first : HasSum (fun n => p n * q ^ n) m₁
  second : HasSum (fun n => p n * (q ^ n) ^ 2) m₂

/-- No support, head, energy, or multiplicity restriction is imposed. -/
def Law (q m₁ m₂ : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ Readings q m₁ m₂ p

/-- A genuine finitely supported probability witness with specified ground mass. -/
def FiniteWitness (q m₁ m₂ w : ℝ) : Prop :=
  ∃ p, Law q m₁ m₂ p ∧ p 0 = w ∧ ∃ N, ∀ n, N ≤ n → p n = 0

/-- The strict lower endpoint and the secant upper endpoint. -/
def lower (q m₁ m₂ : ℝ) : ℝ := (m₂ - q * m₁) / (1 - q)
def upper (x y m₁ m₂ : ℝ) : ℝ :=
  (m₂ - (x + y) * m₁ + x * y) / ((1 - x) * (1 - y))

private lemma polynomial {q m₁ m₂ : ℝ} {p : ℕ → ℝ}
    (h : Readings q m₁ m₂ p) (a b c : ℝ) :
    HasSum (fun n => p n * (a + b * q ^ n + c * (q ^ n) ^ 2))
      (a + b * m₁ + c * m₂) := by
  convert ((h.total.mul_left a).add (h.first.mul_left b)).add
    (h.second.mul_left c) using 1
  · funext n; ring
  · simp only [mul_one]

private lemma certificate {q m₁ m₂ : ℝ} {p : ℕ → ℝ}
    (h : Law q m₁ m₂ p) (a b c : ℝ)
    (hf : ∀ n, n ≠ 0 → 0 ≤ a + b * q ^ n + c * (q ^ n) ^ 2) :
    p 0 * (a + b + c) ≤ a + b * m₁ + c * m₂ ∧
    (a + b * m₁ + c * m₂ = p 0 * (a + b + c) →
      ∀ n, n ≠ 0 → p n * (a + b * q ^ n + c * (q ^ n) ^ 2) = 0) := by
  let f := fun n => p n * (a + b * q ^ n + c * (q ^ n) ^ 2) -
    if n = 0 then p 0 * (a + b + c) else 0
  have hs : HasSum f (a + b * m₁ + c * m₂ - p 0 * (a + b + c)) :=
    (polynomial h.2 a b c).sub (hasSum_ite_eq 0 _)
  have hn : ∀ n, 0 ≤ f n := by
    intro n
    by_cases hz : n = 0
    · simp [f, hz]
    · simpa [f, hz] using mul_nonneg (h.1 n) (hf n hz)
  refine ⟨by have hh : 0 ≤ ∑' n, f n := tsum_nonneg hn; rw [hs.tsum_eq] at hh; linarith, ?_⟩
  intro he n hz
  have hh := le_hasSum hs n (fun k _ => hn k)
  have : f n = 0 := le_antisymm (by linarith) (hn n)
  simpa [f, hz] using this

private lemma bounds {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < q ^ n ∧ q ^ n ≤ 1 := ⟨pow_pos hq _, pow_le_one₀ hq.le hq1.le⟩

/-- Passage from the usual nonnegative summable input to exact readings. -/
theorem law_of_summable {q m₁ m₂ : ℝ} {p : ℕ → ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hp : Summable p) (hn : ∀ n, 0 ≤ p n)
    (ht : ∑' n, p n = 1)
    (h₁ : ∑' k, p k * (q ^ k) ^ 1 = m₁)
    (h₂ : ∑' k, p k * (q ^ k) ^ 2 = m₂) : Law q m₁ m₂ p := by
  have hs (k : ℕ) : Summable (fun n => p n * (q ^ n) ^ k) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hn n) (pow_nonneg (pow_nonneg hq.le n) k))
      (fun n => mul_le_of_le_one_right (hn n)
        (pow_le_one₀ (bounds hq hq1 n).1.le (bounds hq hq1 n).2)) hp
  refine ⟨hn, ⟨ht ▸ hp.hasSum, ?_, ?_⟩⟩
  · convert (hs 1).hasSum using 1
    · simp only [pow_one]
    · exact h₁.symm
  · exact h₂ ▸ (hs 2).hasSum

private lemma secant_sign {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (j n : ℕ) :
    0 ≤ q ^ j * q ^ (j + 1) - (q ^ j + q ^ (j + 1)) * q ^ n + (q ^ n) ^ 2 := by
  have ha := (pow_right_strictAnti₀ hq hq1).antitone
  have hh : 0 ≤ (q ^ n - q ^ j) * (q ^ n - q ^ (j + 1)) := by
    by_cases hn : n ≤ j
    · exact mul_nonneg (sub_nonneg.mpr (ha hn)) (sub_nonneg.mpr (ha (by omega)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha (by omega)))
        (sub_nonpos.mpr (ha (by omega)))
  nlinarith only [hh]

/-- Necessity for every adjacent pair, and the lower bound's exact equality case. -/
theorem necessary {q m₁ m₂ : ℝ} {p : ℕ → ℝ}
    (hq : 0 < q) (hq1 : q < 1) (h : Law q m₁ m₂ p) :
    0 ≤ p 0 ∧ lower q m₁ m₂ ≤ p 0 ∧
    (∀ j, 1 ≤ j → p 0 ≤ upper (q ^ j) (q ^ (j + 1)) m₁ m₂) ∧
    (p 0 = lower q m₁ m₂ ↔ m₁ - m₂ = q * (1 - m₁)) := by
  have hex (n : ℕ) (hn : n ≠ 0) : q ^ n ≤ q := by
    simpa using (pow_right_strictAnti₀ hq hq1).antitone (show 1 ≤ n by omega)
  have A := certificate h 0 q (-1) (fun n hn => by
    nlinarith [mul_nonneg (bounds hq hq1 n).1.le (sub_nonneg.mpr (hex n hn))])
  have B := certificate h q (-(q + 1)) 1 (fun n hn => by
    nlinarith [mul_nonneg (sub_nonneg.mpr (bounds hq hq1 n).2)
      (sub_nonneg.mpr (hex n hn))])
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨h.1 0, (div_le_iff₀ hd).mpr (by nlinarith [A.1]), ?_, ?_⟩
  · intro j hj
    have C := (certificate h (q ^ j * q ^ (j + 1))
      (-(q ^ j + q ^ (j + 1))) 1 (fun n _ => by
        simpa only [neg_mul, one_mul, sub_eq_add_neg] using secant_sign hq hq1 j n)).1
    have hx : q ^ j < 1 := pow_lt_one₀ hq.le hq1 (by omega)
    have hy : q ^ (j + 1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)
    apply (le_div_iff₀ (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))).mpr
    nlinarith only [C]
  · constructor
    · intro he
      have ha := A.2 (by unfold lower at he; have := (eq_div_iff hd.ne').mp he; nlinarith)
      have hz (n : ℕ) : p n * (q - (q + 1) * q ^ n + (q ^ n) ^ 2) = 0 := by
        by_cases hn : n = 0
        · subst n; ring
        · have hh := ha n hn
          have hx := (bounds hq hq1 n).1
          have hh' : (p n * (q - q ^ n)) * q ^ n = 0 := by nlinarith only [hh]
          have hh0 := (mul_eq_zero.mp hh').resolve_right hx.ne'
          calc
            _ = (p n * (q - q ^ n)) * (1 - q ^ n) := by ring
            _ = 0 := by rw [hh0, zero_mul]
      have hs := polynomial h.2 q (-(q + 1)) 1
      have heq : q - (q + 1) * m₁ + m₂ = 0 := by
        have hh := hs.tsum_eq.symm
        simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hh
        simpa only [hz, tsum_zero] using hh
      nlinarith
    · intro he
      have hb := B.2 (by nlinarith)
      have hz (n : ℕ) : p n * (0 + q * q ^ n + -1 * (q ^ n) ^ 2) =
          if n = 0 then p 0 * (q - 1) else 0 := by
        by_cases hn : n = 0
        · subst n
          change p 0 * (0 + q * 1 + -1 * 1 ^ 2) = p 0 * (q - 1)
          ring
        · have hh := hb n hn
          have hx : q ^ n < 1 := pow_lt_one₀ hq.le hq1 hn
          have hh' : (p n * (q - q ^ n)) * (1 - q ^ n) = 0 := by nlinarith only [hh]
          have hh0 := (mul_eq_zero.mp hh').resolve_right (sub_pos.mpr hx).ne'
          simp only [hn, ite_false]
          calc
            _ = (p n * (q - q ^ n)) * q ^ n := by ring
            _ = 0 := by rw [hh0, zero_mul]
      have hh := (polynomial h.2 0 q (-1)).tsum_eq
      simp_rw [hz] at hh
      simp only [tsum_ite_eq] at hh
      apply (eq_div_iff hd.ne').mpr
      nlinarith

/-- Ground-only readings are rigid. -/
theorem ground_only {q m₂ : ℝ} {p : ℕ → ℝ} (hq : 0 < q) (hq1 : q < 1)
    (h : Law q 1 m₂ p) : p 0 = 1 ∧ m₂ = 1 := by
  have C := certificate h 1 (-1) 0 (fun n _ => by
    have := (bounds hq hq1 n).2; nlinarith)
  have hz (n : ℕ) (hn : n ≠ 0) : p n = 0 := by
    have hh := C.2 (by ring) n hn
    have hx : q ^ n < 1 := pow_lt_one₀ hq.le hq1 hn
    nlinarith [h.1 n]
  have he : p = fun n => if n = 0 then p 0 else 0 := by
    funext n; by_cases hn : n = 0 <;> simp [hn, hz]
  have ht := h.2.total.tsum_eq
  have hs := h.2.second.tsum_eq
  rw [he] at ht hs
  have ht0 : p 0 = 1 := by simpa using ht
  refine ⟨ht0, ?_⟩
  simpa [ite_mul, ht0] using hs.symm

/-- Every positive number below q has an adjacent geometric bracket. -/
theorem adjacent_bracket {q r : ℝ} (_hq : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hrq : r < q) : ∃ j, 1 ≤ j ∧ q ^ (j + 1) ≤ r ∧ r ≤ q ^ j := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr hq1
  have he : ∃ k, q ^ k ≤ r := ⟨k, hk.le⟩
  let k := Nat.find he
  have hk : q ^ k ≤ r := Nat.find_spec he
  have hk1 : 1 < k := by
    by_contra hh
    have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; linarith
    have hk2 : k = 1 := by omega
    have : q ≤ r := by simpa [hk2] using hk
    linarith
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · simpa [show k - 1 + 1 = k by omega] using hk
  · exact (not_le.mp (Nat.find_min he (show k - 1 < k by omega))).le

private def atom (i : ℕ) (a : ℝ) (n : ℕ) : ℝ := if n = i then a else 0

private lemma atom_sum (q : ℝ) (i k : ℕ) (a : ℝ) :
    HasSum (fun n => atom i a n * (q ^ n) ^ k) (a * (q ^ i) ^ k) := by
  convert hasSum_ite_eq i (a * (q ^ i) ^ k) using 1
  funext n
  by_cases hn : n = i <;> simp [atom, hn]

/-- A signed ground coefficient is allowed internally; all excited coefficients
are nonnegative. Interpolation makes the final ground coefficient nonnegative. -/
private lemma pair_profile {q d r : ℝ} (hd : 0 ≤ d) {i j : ℕ}
    (hi : i ≠ 0) (hj : j ≠ 0) (hab : q ^ j < q ^ i)
    (ha : q ^ i < 1) (hb : q ^ j < 1) (hrb : q ^ j ≤ r) (hra : r ≤ q ^ i) :
    ∃ p, Readings q (1 - d) (1 - d - d * r) p ∧
      p 0 = upper (q ^ i) (q ^ j) (1 - d) (1 - d - d * r) ∧
      (∀ n, n ≠ 0 → 0 ≤ p n) ∧ ∃ N, ∀ n, N ≤ n → p n = 0 := by
  let a := d * (r - q ^ j) / ((q ^ i - q ^ j) * (1 - q ^ i))
  let b := d * (q ^ i - r) / ((q ^ i - q ^ j) * (1 - q ^ j))
  let p := fun n => atom 0 (1 - a - b) n + atom i a n + atom j b n
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hd (sub_nonneg.mpr hrb))
    (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr ha.le))
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hd (sub_nonneg.mpr hra))
    (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hb.le))
  have H (k : ℕ) := ((atom_sum q 0 k (1 - a - b)).add
    (atom_sum q i k a)).add (atom_sum q j k b)
  have h0 : p 0 = 1 - a - b := by simp [p, atom, hi.symm, hj.symm]
  have hab0 := (sub_pos.mpr hab).ne'
  have ha1 := (sub_pos.mpr ha).ne'
  have hb1 := (sub_pos.mpr hb).ne'
  have he : 1 - a - b = upper (q ^ i) (q ^ j) (1 - d) (1 - d - d * r) := by
    dsimp [a, b, upper]
    field_simp [hab0, ha1, hb1]
    ring
  refine ⟨p, ⟨?_, ?_, ?_⟩, h0.trans he, ?_, max i j + 1, ?_⟩
  · convert H 0 using 1 <;> simp only [pow_zero, mul_one] <;> ring
  · convert H 1 using 1
    · funext n; dsimp [p]; simp only [pow_one]; ring
    · dsimp [a, b]; field_simp [hab0, ha1, hb1]; ring
  · convert H 2 using 1
    · funext n; dsimp [p]; ring
    · dsimp [a, b]; field_simp [hab0, ha1, hb1]; ring
  · intro n hn
    simp only [p, atom, hn, ite_false, zero_add]
    exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  · intro n hn
    have hni : n ≠ i := by omega
    have hnj : n ≠ j := by omega
    simp [p, atom, hni, hnj, show n ≠ 0 by omega]

private lemma interpolate {q m₁ m₂ u v w : ℝ} {p s : ℕ → ℝ}
    (hp : Readings q m₁ m₂ p) (hs : Readings q m₁ m₂ s)
    (hp0 : p 0 = u) (hs0 : s 0 = v)
    (hnp : ∀ n, n ≠ 0 → 0 ≤ p n) (hns : ∀ n, n ≠ 0 → 0 ≤ s n)
    (hfp : ∃ N, ∀ n, N ≤ n → p n = 0) (hfs : ∃ N, ∀ n, N ≤ n → s n = 0)
    (hw : 0 ≤ w) (hvu : v < u) (hvw : v ≤ w) (hwu : w ≤ u) :
    FiniteWitness q m₁ m₂ w := by
  let t := (w - v) / (u - v)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr hvu.le)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hvu)).mpr (by linarith)
  let z := fun n => t * p n + (1 - t) * s n
  have hz : z 0 = w := by
    dsimp [z, t]; rw [hp0, hs0]; field_simp [(sub_pos.mpr hvu).ne']; ring
  obtain ⟨N, hN⟩ := hfp
  obtain ⟨M, hM⟩ := hfs
  refine ⟨z, ⟨?_, ⟨?_, ?_, ?_⟩⟩, hz, max N M, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simpa [hn, hz] using hw
    · exact add_nonneg (mul_nonneg ht (hnp n hn))
        (mul_nonneg (sub_nonneg.mpr ht1) (hns n hn))
  · convert (hp.total.mul_left t).add (hs.total.mul_left (1 - t)) using 1
    ring
  · convert (hp.first.mul_left t).add (hs.first.mul_left (1 - t)) using 1
    · funext n; dsimp [z]; ring
    · ring
  · convert (hp.second.mul_left t).add (hs.second.mul_left (1 - t)) using 1
    · funext n; dsimp [z]; ring
    · ring
  · intro n hn
    simp [z, hN n (by omega), hM n (by omega)]

/-- Complete finite-support sufficiency for every candidate in the sharp interval.
The adjacent bracket is selected by r, independently of the candidate ground mass. -/
theorem sufficient {q m₁ m₂ w : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < 1 - m₁) (hr : 0 < (m₁ - m₂) / (1 - m₁))
    (hrq : (m₁ - m₂) / (1 - m₁) < q) {j : ℕ} (hj : 1 ≤ j)
    (hy : q ^ (j + 1) ≤ (m₁ - m₂) / (1 - m₁))
    (hx : (m₁ - m₂) / (1 - m₁) ≤ q ^ j)
    (hw : 0 ≤ w) (hl : lower q m₁ m₂ < w)
    (hu : w ≤ upper (q ^ j) (q ^ (j + 1)) m₁ m₂) :
    FiniteWitness q m₁ m₂ w := by
  let d := 1 - m₁
  let r := (m₁ - m₂) / d
  have he : m₁ - d * r = m₂ := by dsimp [d, r]; field_simp [hd.ne']; ring
  have T : Tendsto (fun k : ℕ => upper q (q ^ k) m₁ m₂) atTop (𝓝 (lower q m₁ m₂)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
    convert (((tendsto_const_nhds (x := m₂)).sub
      (((tendsto_const_nhds (x := q)).add hp).mul_const m₁)).add
      (hp.const_mul q)).div ((tendsto_const_nhds (x := 1 - q)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp))
      (show (1 - q) * (1 - (0 : ℝ)) ≠ 0 by positivity) using 1 <;>
      simp [upper, lower]
    funext k
    rfl
  have ev : ∀ᶠ k : ℕ in atTop, upper q (q ^ k) m₁ m₂ < w := T.eventually (gt_mem_nhds hl)
  obtain ⟨k, hk1, hkr, hkw⟩ : ∃ k : ℕ, 1 < k ∧ q ^ k ≤ r ∧ upper q (q ^ k) m₁ m₂ < w := by
    have er := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).eventually (gt_mem_nhds hr)
    obtain ⟨k, hk⟩ := ((eventually_gt_atTop 1).and (er.and ev)).exists
    exact ⟨k, hk.1, hk.2.1.le, hk.2.2⟩
  obtain ⟨p, hp, hp0, hpn, hpf⟩ := pair_profile (q := q) (d := d) (r := r) hd.le (by omega : j ≠ 0)
    (by omega : j + 1 ≠ 0) (pow_lt_pow_right_of_lt_one₀ hq hq1 (by omega))
    (pow_lt_one₀ hq.le hq1 (by omega)) (pow_lt_one₀ hq.le hq1 (by omega)) hy hx
  obtain ⟨s, hs, hs0, hsn, hsf⟩ := pair_profile (q := q) (d := d) (r := r) hd.le (by decide : 1 ≠ 0)
    (by omega : k ≠ 0) (by simpa using pow_lt_pow_right_of_lt_one₀ hq hq1 hk1)
    (by simpa using hq1) (pow_lt_one₀ hq.le hq1 (by omega)) hkr (by simpa only [pow_one] using hrq.le)
  simp only [he, show 1 - d = m₁ by dsimp [d]; ring, pow_one] at hp hp0 hs hs0
  exact interpolate hp hs hp0 hs0 hpn hsn hpf hsf hw (hkw.trans_le hu) hkw.le hu

/-- Exact feasibility, with finite witnesses, in the nondegenerate case. -/
theorem sharp_iff {q m₁ m₂ w : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < 1 - m₁) (hr : 0 < (m₁ - m₂) / (1 - m₁))
    (hrq : (m₁ - m₂) / (1 - m₁) < q) {j : ℕ} (hj : 1 ≤ j)
    (hy : q ^ (j + 1) ≤ (m₁ - m₂) / (1 - m₁))
    (hx : (m₁ - m₂) / (1 - m₁) ≤ q ^ j) :
    (∃ p, Law q m₁ m₂ p ∧ p 0 = w) ↔
      0 ≤ w ∧ lower q m₁ m₂ < w ∧ w ≤ upper (q ^ j) (q ^ (j + 1)) m₁ m₂ := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, hl, hu, he⟩ := necessary hq hq1 hp
    refine ⟨h0, lt_of_le_of_ne hl ?_, hu j hj⟩
    intro hh
    have hh := he.mp hh.symm
    have := (div_lt_iff₀ hd).mp hrq
    linarith
  · rintro ⟨h0, hl, hu⟩
    obtain ⟨p, hp, hp0, _⟩ := sufficient hq hq1 hd hr hrq hj hy hx h0 hl hu
    exact ⟨p, hp, hp0⟩

/-- The r = q boundary and the ground-only endpoint have finite witnesses. -/
theorem two_level_witness {q w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    FiniteWitness q (w + (1 - w) * q) (w + (1 - w) * q ^ 2) w := by
  let p := fun n => atom 0 w n + atom 1 (1 - w) n
  have H (k : ℕ) := (atom_sum q 0 k w).add (atom_sum q 1 k (1 - w))
  refine ⟨p, ⟨?_, ⟨?_, ?_, ?_⟩⟩, by simp [p, atom], 2, ?_⟩
  · intro n
    dsimp [p, atom]
    exact add_nonneg (by split <;> positivity) (by split <;> linarith)
  · convert H 0 using 1 <;> simp only [pow_zero, mul_one] <;> ring
  · convert H 1 using 1
    · funext n; dsimp [p]; simp only [pow_one]; ring
    · simp
  · convert H 2 using 1
    · funext n; dsimp [p]; ring
    · simp
  · intro n hn
    simp [p, atom, show n ≠ 0 by omega, show n ≠ 1 by omega]

/-- Feasible nonground-only readings supply exactly the required ratio range. -/
theorem ratio_bounds {q m₁ m₂ : ℝ} {p : ℕ → ℝ} (hq : 0 < q) (hq1 : q < 1)
    (h : Law q m₁ m₂ p) (hm : m₁ ≠ 1) :
    0 < 1 - m₁ ∧ 0 < (m₁ - m₂) / (1 - m₁) ∧ (m₁ - m₂) / (1 - m₁) ≤ q := by
  have hle : m₁ ≤ 1 := hasSum_le (fun n => mul_le_of_le_one_right (h.1 n)
    (bounds hq hq1 n).2) h.2.first h.2.total
  have hd : 0 < 1 - m₁ := sub_pos.mpr (lt_of_le_of_ne hle hm)
  have hpos : 0 < m₁ - m₂ := by
    have C := certificate h 0 1 (-1) (fun n _ => by
      nlinarith [mul_nonneg (bounds hq hq1 n).1.le
        (sub_nonneg.mpr (bounds hq hq1 n).2)])
    have hnon : 0 ≤ m₁ - m₂ := by nlinarith [C.1]
    by_contra hh
    have hz (n : ℕ) (hn : n ≠ 0) : p n = 0 := by
      have hh := C.2 (by nlinarith) n hn
      have hf : 0 < q ^ n * (1 - q ^ n) := mul_pos (pow_pos hq _)
        (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hn))
      have hh' : p n * (q ^ n * (1 - q ^ n)) = 0 := by nlinarith only [hh]
      exact (mul_eq_zero.mp hh').resolve_right hf.ne'
    have hs := (polynomial h.2 1 (-1) 0).tsum_eq
    have hz' (n : ℕ) : p n * (1 + -1 * q ^ n + 0 * (q ^ n) ^ 2) = 0 := by
      by_cases hn : n = 0 <;> simp [hn, hz]
    simp_rw [hz'] at hs
    simp only [tsum_zero] at hs
    linarith
  have B := (certificate h q (-(q + 1)) 1 (fun n hn => by
    have hxq : q ^ n ≤ q := by simpa using
      (pow_right_strictAnti₀ hq hq1).antitone (show 1 ≤ n by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr (bounds hq hq1 n).2)
      (sub_nonneg.mpr hxq)])).1
  exact ⟨hd, div_pos hpos hd, (div_le_iff₀ hd).mpr (by nlinarith [B])⟩

/-- For feasible input at r = q the ground mass is unique, with a two-level witness. -/
theorem boundary {q m₁ m₂ : ℝ} {p : ℕ → ℝ} (hq : 0 < q) (hq1 : q < 1)
    (h : Law q m₁ m₂ p) (he : m₁ - m₂ = q * (1 - m₁)) :
    p 0 = lower q m₁ m₂ ∧ FiniteWitness q m₁ m₂ (p 0) := by
  have hw := (necessary hq hq1 h).2.2.2.mpr he
  have hh := (eq_div_iff (sub_pos.mpr hq1).ne').mp hw
  have hm₁ : p 0 + (1 - p 0) * q = m₁ := by nlinarith
  have hm₂ : p 0 + (1 - p 0) * q ^ 2 = m₂ := by
    have H := congrArg (fun z : ℝ => (1 + q) * z) hm₁
    nlinarith only [H, he]
  have hw1 := le_hasSum h.2.total 0 (fun n _ => h.1 n)
  refine ⟨hw, ?_⟩
  simpa only [hm₁, hm₂] using two_level_witness (q := q) (h.1 0) hw1

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.PositiveHeatMomentFloor
