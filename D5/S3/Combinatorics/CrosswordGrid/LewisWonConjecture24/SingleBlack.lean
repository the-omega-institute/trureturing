/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/SingleBlack
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound a pair of single-black line factors by its balanced value. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

/-- Exact correction for two nonnegative capacities with fixed sum.
The first-order term depends only on the total degree correction. -/
private theorem balanced_pair_correction {x y u v B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hB : 0 < B) (hs : x + y = 2 * B) (hsmall : u + v ≤ B ^ 2 / 2) :
    Real.sqrt (x ^ 2 + u) * Real.sqrt (y ^ 2 + v) ≤
      B ^ 2 + (u + v) / 2 + 3 * (u + v) ^ 2 / (2 * B ^ 2) := by
  let z := x - B
  let w := |z|
  let U := u + v
  have hU : 0 ≤ U := add_nonneg hu hv
  have hxz : x = B + z := by dsimp [z]; ring
  have hyz : y = B - z := by linarith
  have hw : 0 ≤ w := abs_nonneg _
  have hwB : w ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
  have hwz : w ^ 2 = z ^ 2 := sq_abs _
  have hw2 : w ^ 2 ≤ B ^ 2 := by nlinarith
  rw [hwz] at hw2
  have hz4 : (z ^ 2) ^ 2 ≤ B ^ 2 * z ^ 2 :=
    by simpa only [pow_two] using mul_le_mul_of_nonneg_right hw2 (sq_nonneg z)
  have hlin : z * (v - u) ≤ w * U := by
    calc
      z * (v - u) ≤ |z * (v - u)| := le_abs_self _
      _ = w * |v - u| := abs_mul _ _
      _ ≤ w * U := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by dsimp [U]; linarith,
        by dsimp [U]; linarith⟩) hw
  have hquad : z ^ 2 * U ≤ z ^ 2 * (B ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hsmall (sq_nonneg z)
  have hcross : u * v ≤ U ^ 2 := by dsimp [U]; nlinarith
  have hsq : (x ^ 2 + u) * (y ^ 2 + v) ≤ B ^ 4 + B ^ 2 * U + 3 * U ^ 2 := by
    have hlin' := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * B by positivity)
    have hcomplete := sq_nonneg (B * w - 2 * U)
    rw [hxz, hyz]
    nlinarith only [hz4, hlin', hquad, hcross, hcomplete, congrArg (fun t => B ^ 2 * t) hwz]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ x ^ 2 + u)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hsq.trans ?_⟩
  let E := 3 * U ^ 2 / (2 * B ^ 2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have heq : 2 * B ^ 2 * E = 3 * U ^ 2 := by
    dsimp [E]
    field_simp
  change B ^ 4 + B ^ 2 * U + 3 * U ^ 2 ≤ (B ^ 2 + U / 2 + E) ^ 2
  nlinarith only [heq, sq_nonneg (U / 2 + E)]

/-- Flooring either of the capacities at n/16 is safe in the sparse range.
The raw capacities may be negative since the zero-based ranks are subtracted
before flooring. -/
private theorem floored_pair_correction {n x y u v B : ℝ}
    (hn : 0 < n) (hx : x ≤ n) (hy : y ≤ n)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hB : 3 * n / 8 ≤ B)
    (hs : x + y = 2 * B) (hsmall : u + v ≤ n ^ 2 / 128) :
    Real.sqrt ((max (n / 16) x) ^ 2 + u) * Real.sqrt ((max (n / 16) y) ^ 2 + v) ≤
      B ^ 2 + (u + v) / 2 + 3 * (u + v) ^ 2 / (2 * B ^ 2) := by
  have hBp : 0 < B := by linarith
  have hB2 : (3 * n / 8) ^ 2 ≤ B ^ 2 := by gcongr
  have hsmall' : u + v ≤ B ^ 2 / 2 := by nlinarith only [hsmall, hB2, sq_nonneg n]
  have floor_case {s t : ℝ}
      (hsu : 0 ≤ s) (htv : 0 ≤ t) (h : s + t ≤ n ^ 2 / 128) :
      Real.sqrt ((n / 16) ^ 2 + s) * Real.sqrt (n ^ 2 + t) ≤ B ^ 2 := by
    have h1 : Real.sqrt ((n / 16) ^ 2 + s) ≤ n / 8 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h, htv, sq_nonneg n]⟩
    have h2 : Real.sqrt (n ^ 2 + t) ≤ 9 * n / 8 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h, hsu, sq_nonneg n]⟩
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans (by nlinarith only [hB2])
  have hf {z : ℝ} (hz : z ≤ n) : 0 ≤ max (n / 16) z ∧ max (n / 16) z ≤ n :=
    ⟨(by positivity : 0 ≤ n / 16).trans (le_max_left _ _), max_le (by linarith) hz⟩
  have hbase : B ^ 2 ≤ B ^ 2 + (u + v) / 2 + 3 * (u + v) ^ 2 / (2 * B ^ 2) := by
    have h₁ : 0 ≤ (u + v) / 2 := by positivity
    have h₂ : 0 ≤ 3 * (u + v) ^ 2 / (2 * B ^ 2) := by positivity
    linarith
  by_cases hxf : x ≤ n / 16
  · rw [max_eq_left hxf]
    have hsy : Real.sqrt ((max (n / 16) y) ^ 2 + v) ≤ Real.sqrt (n ^ 2 + v) := by
      apply Real.sqrt_le_sqrt
      have := hf hy
      gcongr
      exact this.2
    exact ((mul_le_mul_of_nonneg_left hsy (Real.sqrt_nonneg _)).trans
      (floor_case hu hv hsmall)).trans hbase
  by_cases hyf : y ≤ n / 16
  · rw [max_eq_left hyf, mul_comm]
    have hsx : Real.sqrt ((max (n / 16) x) ^ 2 + u) ≤ Real.sqrt (n ^ 2 + u) := by
      apply Real.sqrt_le_sqrt
      have := hf hx
      gcongr
      exact this.2
    exact ((mul_le_mul_of_nonneg_left hsx (Real.sqrt_nonneg _)).trans
      (floor_case hv hu (by linarith))).trans hbase
  rw [max_eq_right (le_of_not_ge hxf), max_eq_right (le_of_not_ge hyf)]
  exact balanced_pair_correction (by linarith) (by linarith) hu hv hBp hs hsmall'

/-- A finite, explicit version of the single-interior-black line estimate.
With k black cells in total, a such rows, and c special columns, the degree
corrections cancel the first-order loss from the c - 1 special columns. -/
private theorem single_black_pair_upper {n k a c x y d e : ℝ}
    (hn : 0 < n) (hk : 0 ≤ k) (hsparse : 256 * k ≤ n)
    (ha₀ : 0 ≤ a) (ha : a ≤ k) (hc₀ : 1 ≤ c) (hc : c ≤ k)
    (hx : x ≤ n) (hy : y ≤ n) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcap : x + y = n - c - a + 1) (hdeg : d + e = c - 1) :
    let Q := n * Real.exp (64 * k / n)
    Real.sqrt ((max (n / 16) x) ^ 2 + Q * d) *
        Real.sqrt ((max (n / 16) y) ^ 2 + Q * e) ≤
      (n / 2) ^ 2 - n * a / 2 + 113 * k ^ 2 := by
  dsimp only
  let Q := n * Real.exp (64 * k / n)
  let B := (n - c - a + 1) / 2
  let U := Q * (c - 1)
  have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have hB : 3 * n / 8 ≤ B := by dsimp [B]; linarith
  have hB2 : n ^ 2 / 8 ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 3 * n / 8)]
  have hQ : Q ≤ n + 128 * k := by
    let z := 64 * k / n
    have hz₀ : 0 ≤ z := by dsimp [z]; positivity
    have hz : z ≤ 1 / 2 := by dsimp [z]; apply (div_le_iff₀ hn).2; linarith
    have hexp : Real.exp z ≤ 1 + 2 * z := by
      refine (Real.exp_bound_div_one_sub_of_interval hz₀ (by linarith)).trans ?_
      apply (div_le_iff₀ (show 0 < 1 - z by linarith)).2
      nlinarith [mul_nonneg hz₀ (show 0 ≤ 1 - 2 * z by linarith)]
    calc
      Q ≤ n * (1 + 2 * z) := mul_le_mul_of_nonneg_left hexp hn.le
      _ = n + 128 * k := by dsimp [z]; field_simp; ring
  have hQ' : Q ≤ 2 * n := by linarith
  have hU₀ : 0 ≤ U := mul_nonneg hQ₀ (by linarith)
  have hU : U ≤ 2 * n * k := by
    dsimp [U]
    exact mul_le_mul hQ' (by linarith) (by linarith) (by positivity)
  have hUsmall : U ≤ n ^ 2 / 128 := by
    nlinarith only [hU, mul_le_mul_of_nonneg_left hsparse hn.le]
  have hsum : Q * d + Q * e = U := by rw [← mul_add, hdeg]
  have h₂ := floored_pair_correction hn hx hy (mul_nonneg hQ₀ hd) (mul_nonneg hQ₀ he)
    hB (show x + y = 2 * B by dsimp [B]; linarith) (hsum ▸ hUsmall)
  change Real.sqrt ((max (n / 16) x) ^ 2 + Q * d) *
      Real.sqrt ((max (n / 16) y) ^ 2 + Q * e) ≤ _
  rw [hsum] at h₂
  refine h₂.trans ?_
  have hBp : 0 < B := by linarith
  have hErr : 3 * U ^ 2 / (2 * B ^ 2) ≤ 48 * k ^ 2 := by
    apply (div_le_iff₀ (show 0 < 2 * B ^ 2 by positivity)).2
    have huSq : U ^ 2 ≤ (2 * n * k) ^ 2 := by gcongr
    have hbSq := mul_le_mul_of_nonneg_left hB2 (show 0 ≤ 96 * k ^ 2 by positivity)
    nlinarith only [huSq, hbSq]
  have hQloss : U ≤ n * (c - 1) + 128 * k ^ 2 := by
    dsimp [U]
    have h₃ := mul_le_mul_of_nonneg_right hQ (show 0 ≤ c - 1 by linarith)
    nlinarith only [h₃, mul_le_mul_of_nonneg_left (show c - 1 ≤ k by linarith) hk]
  have hsSq : (c + a - 1) ^ 2 ≤ (2 * k) ^ 2 := by
    gcongr
    · linarith
    · linarith
  dsimp [B] at *
  nlinarith only [hErr, hQloss, hsSq]

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
