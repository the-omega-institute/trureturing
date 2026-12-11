/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/Tabulation
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.certified_row_octant; instance=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.batches; result=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/Tabulation.certified_floor
   digest: Rational clock enclosures certify exact physical octant bins and their reflections. -/

import D5.S3.Arith.GoldenResource.RobinRationalBasis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Rational clock enclosures certify exact physical octant bins and their reflections. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins

noncomputable def code (x : ℝ) : ℤ := ⌊8 * Int.fract x⌋

private theorem code_range (x : ℝ) : 0 ≤ code x ∧ code x < 8 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold code
  constructor
  · exact Int.floor_nonneg.mpr (by positivity)
  · exact Int.floor_lt.mpr (by push_cast; linarith)

noncomputable def bin (x : ℝ) : Fin 8 :=
  ⟨(code x).toNat, (by have h := code_range x; omega)⟩

/-- Away from an octant boundary, inversion sends each code to its reversed code. -/
theorem bin_reverse (x : ℝ) (interior : (code x : ℝ) < 8 * Int.fract x) :
    bin (-x) = (bin x).rev := by
  have code0 := (code_range x).1
  have outside_origin : Int.fract x ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at interior
    have nonnegative : (0 : ℝ) ≤ (code x : ℝ) := by exact_mod_cast code0
    exact (not_lt_of_ge nonnegative) interior
  have upper : 8*Int.fract x < (code x : ℝ)+1 := Int.lt_floor_add_one _
  have reflected : code (-x) = 7 - code x := by
    unfold code at ⊢ interior upper
    rw [Int.fract_neg outside_origin]
    apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  apply Fin.ext
  simp only [bin, Fin.val_mk, Fin.val_rev, reflected]
  have bounded := (code_range x).2
  omega

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins


namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins
open D5.S3.Arith.GoldenResource.RobinRationalBasis

private def atanhPrefixQ (t : ℚ) (K : ℕ) : ℚ :=
  2 * ∑ j ∈ Finset.range K, t ^ (2*j+1) / (2*j+1 : ℕ)

private theorem cast_atanhPrefixQ (t : ℚ) (K : ℕ) :
    (atanhPrefixQ t K : ℝ) = atanhPartial (t : ℝ) K := by
  unfold atanhPrefixQ atanhPartial
  push_cast
  rfl

/-- The exact atanh rational computation encloses a logarithm for arguments from one to two. -/
theorem log_rational_bracket (y lo hi : ℚ) (K : ℕ)
    (hy1 : 1 ≤ y) (hy2 : y < 2)
    (left : lo ≤ atanhPrefixQ ((y-1)/(y+1)) K)
    (right : atanhPrefixQ ((y-1)/(y+1)) K +
      2 * ((y-1)/(y+1))^(2*K+1) / ((2*K+1 : ℕ)*(1-((y-1)/(y+1))^2)) ≤ hi) :
    (lo : ℝ) ≤ Real.log (y : ℝ) ∧ Real.log (y : ℝ) ≤ (hi : ℝ) := by
  have h1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have h2 : (y : ℝ) < 2 := by exact_mod_cast hy2
  have h := log_expansion_remainder_bound h1 h2 K
  have leftR : (lo : ℝ) ≤ (atanhPrefixQ ((y-1)/(y+1)) K : ℝ) := by exact_mod_cast left
  have rightR := (show ((atanhPrefixQ ((y-1)/(y+1)) K +
      2 * ((y-1)/(y+1))^(2*K+1) / ((2*K+1 : ℕ)*(1-((y-1)/(y+1))^2))) : ℝ) ≤ (hi : ℝ)
        by exact_mod_cast right)
  push_cast at leftR rightR
  rw [cast_atanhPrefixQ] at leftR rightR
  push_cast at leftR rightR
  unfold logRemainder at h
  simp only [atanhParameter] at h
  constructor <;> linarith [h.1, h.2]

def Enclosed (x : ℝ) (lo hi : ℚ) : Prop := (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

theorem enclosed_rat (x : ℚ) : Enclosed (x : ℝ) x x := ⟨le_rfl, le_rfl⟩

theorem enclosed_add {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B) :
    Enclosed (x+y) (a+b) (A+B) := by
  constructor
  · exact_mod_cast add_le_add hx.1 hy.1
  · exact_mod_cast add_le_add hx.2 hy.2

theorem enclosed_mul {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Enclosed (x*y) (a*b) (A*B) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have hb : (0 : ℝ) ≤ b := by exact_mod_cast b0
  constructor
  · exact_mod_cast mul_le_mul hx.1 hy.1 hb (ha.trans hx.1)
  · exact_mod_cast mul_le_mul hx.2 hy.2 (hb.trans hy.1) (ha.trans (hx.1.trans hx.2))

theorem enclosed_div {x y : ℝ} {a A b B : ℚ}
    (hx : Enclosed x a A) (hy : Enclosed y b B)
    (a0 : 0 ≤ a) (b0 : 0 < b) : Enclosed (x/y) (a/B) (A/b) := by
  have ha : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have hb : (0 : ℝ) < b := by exact_mod_cast b0
  constructor
  · exact_mod_cast div_le_div₀ (ha.trans hx.1) hx.1 (hb.trans_le hy.1) hy.2
  · exact_mod_cast div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hb hy.1

theorem enclosed_widen {x : ℝ} {l u lo hi : ℚ}
    (h : Enclosed x l u) (lower : lo ≤ l) (upper : u ≤ hi) : Enclosed x lo hi := by
  exact ⟨(show (lo : ℝ) ≤ (l : ℝ) by exact_mod_cast lower).trans h.1,
    h.2.trans (show (u : ℝ) ≤ (hi : ℝ) by exact_mod_cast upper)⟩

private theorem pi_box :
    Enclosed Real.pi (314159265358979323846 / 10^20) (314159265358979323847 / 10^20) := by
  constructor
  · convert Real.pi_gt_d20.le using 1 <;> norm_num
  · convert Real.pi_lt_d20.le using 1 <;> norm_num

private theorem log_three_halves :
    Enclosed (Real.log (3/2)) (40546510810816438197/10^20) (40546510810816438198/10^20) := by
  rw [show (3/2:ℝ) = ((3/2:ℚ) : ℝ) by norm_num]
  exact log_rational_bracket (3/2) _ _ 24 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

private theorem log_four_thirds :
    Enclosed (Real.log (4/3)) (28768207245178092743/10^20) (28768207245178092744/10^20) := by
  rw [show (4/3:ℝ) = ((4/3:ℚ) : ℝ) by norm_num]
  exact log_rational_bracket (4/3) _ _ 24 (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel)

private theorem log_two_box :
    Enclosed (Real.log 2) (69314718055994530940/10^20) (69314718055994530942/10^20) := by
  rw [show (2:ℝ) = (3/2)*(4/3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact enclosed_widen (enclosed_add log_three_halves log_four_thirds) (by norm_num) (by norm_num)

private theorem log_three_box :
    Enclosed (Real.log 3) (109861228866810969137/10^20) (109861228866810969140/10^20) := by
  rw [show (3:ℝ) = 2*(3/2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact enclosed_widen (enclosed_add log_two_box log_three_halves) (by norm_num) (by norm_num)

def rateScale : ℤ := 10^18

def ordinateScale : ℤ := 10^9

def rateLo (third : Bool) : ℤ :=
  if third then 1398796610264239111 else 882542400610606373

def rateHi (third : Bool) : ℤ :=
  if third then 1398796610264239113 else 882542400610606375

noncomputable def clockRate (third : Bool) : ℝ :=
  4 * Real.log (if third then 3 else 2) / Real.pi

theorem clockRate_bounds (third : Bool) :
    ((rateLo third : ℝ) / (rateScale : ℝ)) ≤ clockRate third ∧
      clockRate third ≤ ((rateHi third : ℝ) / (rateScale : ℝ)) := by
  have range {x : ℝ} {a b : ℚ} (hx : Enclosed x a b) (a0 : 0 ≤ a) :=
    enclosed_div (enclosed_mul (enclosed_rat 4) hx (by norm_num) a0)
      pi_box (by positivity) (by norm_num)
  cases third
  · have h := enclosed_widen (range log_two_box (by norm_num))
      (lo := 882542400610606373/10^18) (hi := 882542400610606375/10^18)
      (by norm_num) (by norm_num)
    norm_num [Enclosed, clockRate, rateLo, rateHi, rateScale] at h ⊢
    exact h
  · have h := enclosed_widen (range log_three_box (by norm_num))
      (lo := 1398796610264239111/10^18) (hi := 1398796610264239113/10^18)
      (by norm_num) (by norm_num)
    norm_num [Enclosed, clockRate, rateLo, rateHi, rateScale] at h ⊢
    exact h

/-- The integer enclosure comes from the exact nine-decimal table entry,
its three-unit uncertainty and a proven rational clock-rate bracket. -/
def certifies (third : Bool) (ordinate floor : ℤ) : Bool :=
  decide (3 ≤ ordinate ∧
    floor * (rateScale * ordinateScale) < (ordinate-3) * rateLo third ∧
    (ordinate+3) * rateHi third < (floor+1) * (rateScale * ordinateScale))

theorem certified_floor (third : Bool) (ordinate floor : ℤ) (γ : ℝ)
    (h : certifies third ordinate floor = true)
    (low : ((ordinate-3 : ℤ) : ℝ) / (ordinateScale : ℝ) ≤ γ)
    (high : γ ≤ ((ordinate+3 : ℤ) : ℝ) / (ordinateScale : ℝ)) :
    (floor : ℝ) < γ * clockRate third ∧ γ * clockRate third < (floor : ℝ)+1 := by
  have certificate := of_decide_eq_true h
  have rate := clockRate_bounds third
  have d₁ : (0 : ℝ) < rateScale := by norm_num [rateScale]
  have d₂ : (0 : ℝ) < ordinateScale := by norm_num [ordinateScale]
  have lowerPositive : (0 : ℝ) ≤ ((ordinate-3 : ℤ) : ℝ) / (ordinateScale : ℝ) := by
    apply div_nonneg _ d₂.le
    exact_mod_cast sub_nonneg.mpr certificate.1
  have ratePositive : (0 : ℝ) ≤ (rateLo third : ℝ) / (rateScale : ℝ) := by
    cases third <;> norm_num [rateLo, rateScale]
  have γPositive := lowerPositive.trans low
  have lowProduct := mul_le_mul low rate.1 ratePositive γPositive
  have highProduct := mul_le_mul high rate.2 (ratePositive.trans rate.1)
    (γPositive.trans high)
  have bound₁ : (floor : ℝ) * ((rateScale : ℝ)*(ordinateScale : ℝ)) <
      ((ordinate-3 : ℤ) : ℝ) * (rateLo third : ℝ) := by exact_mod_cast certificate.2.1
  have bound₂ : (((ordinate+3 : ℤ) : ℝ) * (rateHi third : ℝ)) <
      ((floor+1 : ℤ) : ℝ) * ((rateScale : ℝ)*(ordinateScale : ℝ)) := by
    exact_mod_cast certificate.2.2
  constructor
  · apply lt_of_lt_of_le _ lowProduct
    rw [div_mul_div_comm, mul_comm (ordinateScale : ℝ) (rateScale : ℝ), lt_div_iff₀ (mul_pos d₁ d₂)]
    exact bound₁
  · apply lt_of_le_of_lt highProduct
    rw [div_mul_div_comm, mul_comm (ordinateScale : ℝ) (rateScale : ℝ), div_lt_iff₀ (mul_pos d₁ d₂)]
    push_cast at bound₂ ⊢
    exact bound₂

/-- The integer floor of eight times the angle fixes the bin and guarantees
strict distance from both bin endpoints. -/
theorem fractional_bin_from_floor (x : ℝ) (floor : ℤ)
    (low : (floor : ℝ) < 8 * x) (high : 8 * x < (floor : ℝ)+1) :
    code x = floor % 8 ∧ (code x : ℝ) < 8 * Int.fract x := by
  let q : ℤ := floor / 8
  let r : ℤ := floor % 8
  have r0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have r8 : r < 8 := Int.emod_lt_of_pos _ (by norm_num)
  have split : floor = 8*q+r := by omega
  have floorx : ⌊x⌋ = q := by
    apply Int.floor_eq_iff.mpr
    have rr : (r : ℝ) < 8 := by exact_mod_cast r8
    have step : r + 1 ≤ 8 := by omega
    have stepR : (r : ℝ)+1 ≤ 8 := by exact_mod_cast step
    have nonneg : (0 : ℝ) ≤ r := by exact_mod_cast r0
    have casted : (floor : ℝ) = 8*(q : ℝ)+(r : ℝ) := by exact_mod_cast split
    rw [casted] at low high
    exact ⟨by linarith, by linarith⟩
  have frac : 8 * Int.fract x = 8*x - 8*(q : ℝ) := by rw [Int.fract, floorx]; ring
  have casted : (floor : ℝ) = 8*(q : ℝ)+(r : ℝ) := by exact_mod_cast split
  rw [casted] at low high
  have code_eq : code x = r := by
    unfold code
    apply Int.floor_eq_iff.mpr
    rw [frac]
    exact ⟨by linarith, by linarith⟩
  exact ⟨code_eq, by rw [code_eq, frac]; linarith⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows


namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting

abbrev Row := ℤ × ℤ × ℤ

/-- Flatten the two lexicographic octant indices into one row-major address. -/
def address (left right : ℤ) : ℕ :=
  (left % 8).toNat * 8 + (right % 8).toNat

/-- Each table row contributes once at its positive address and once at
the common reflection of that address. -/
def histogram (rows : Array Row) : Array ℕ :=
  rows.foldl (fun counts row =>
      let positive := address row.2.1 row.2.2
      (counts.modify positive (· + 1)).modify (63 - positive) (· + 1))
    (Array.replicate 64 0)

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting
