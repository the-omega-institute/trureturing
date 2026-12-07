/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RationalRecoilPhase
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RationalRecoilPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coprime rational recoil phases have an attained parity-dependent chord maximum. -/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase

/-- Distance from the unit phase at the indicated numerator and positive period. -/
noncomputable def phaseDistance (numerator period : ℤ) : ℝ :=
  ‖Complex.exp (Complex.I * ((Real.pi * (numerator : ℝ) / (period : ℝ) : ℝ) : ℂ)) - 1‖

private theorem distance_at_offset (m q d z : ℤ) (hq : 0 < q)
    (hoffset : m = q + d + 2 * q * z) (hd : |d| ≤ q) :
    phaseDistance m q = 2 * Real.cos (Real.pi * |(d : ℝ)| / (2 * (q : ℝ))) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcast : (m : ℂ) = (q : ℂ) + (d : ℂ) + 2 * (q : ℂ) * (z : ℂ) := by
    exact_mod_cast hoffset
  have ht :
      Complex.I * ((Real.pi * (m : ℝ) / (q : ℝ) : ℝ) : ℂ) =
        Complex.I * ((Real.pi + Real.pi * (d : ℝ) / (q : ℝ) : ℝ) : ℂ) +
          (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    rw [hcast]
    field_simp
  have habs : |(d : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hd
  have hx : |Real.pi * (d : ℝ) / (2 * (q : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * (q : ℝ))]
    calc
      _ ≤ Real.pi * (q : ℝ) / (2 * (q : ℝ)) := by gcongr
      _ = _ := by field_simp
  have hcos : 0 ≤ Real.cos (Real.pi * (d : ℝ) / (2 * (q : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
  unfold phaseDistance
  rw [ht, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hangle :
      (Real.pi + Real.pi * (d : ℝ) / (q : ℝ)) / 2 =
        Real.pi / 2 - -(Real.pi * (d : ℝ) / (2 * (q : ℝ))) := by ring
  rw [hangle, Real.sin_pi_div_two_sub, Real.cos_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) hcos)]
  congr 1
  rw [← Real.cos_abs (Real.pi * (d : ℝ) / (2 * (q : ℝ))),
    abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * (q : ℝ))]

/-- A rational recoil step has an attained sharp chord distance. -/
theorem phase_distance_max (p q : ℤ) (hq : 0 < q) (hcop : IsCoprime p q) :
    let sample : ℤ → ℤ → ℝ := phaseDistance
    let maximum := if p % 2 = q % 2 then 2 else 2 * Real.cos (Real.pi / (2 * (q : ℝ)))
    (∀ n : ℤ, sample (p * (2 * n + 1)) q ≤ maximum) ∧
      ∃ n : ℤ, sample (p * (2 * n + 1)) q = maximum := by
  dsimp only
  let offset : ℤ := if p % 2 = q % 2 then 0 else 1
  have ho : 0 ≤ offset := by dsimp only [offset]; split <;> omega
  have hoq : offset ≤ q := by dsimp only [offset]; split <;> omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hco :
      2 * Real.cos (Real.pi * (offset : ℝ) / (2 * (q : ℝ))) =
        if p % 2 = q % 2 then 2 else 2 * Real.cos (Real.pi / (2 * (q : ℝ))) := by
    by_cases h : p % 2 = q % 2 <;> simp [offset, h]
  rw [← hco]
  constructor
  · intro n
    let m := p * (2 * n + 1)
    let d := m % (2 * q) - q
    let z := m / (2 * q)
    have bounds : 0 ≤ m % (2 * q) ∧ m % (2 * q) < 2 * q :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hd : |d| ≤ q := abs_le.mpr (by dsimp only [d]; omega)
    have hdecomp : m = q + d + 2 * q * z := by
      dsimp only [d, z]
      have h := Int.emod_add_mul_ediv m (2 * q)
      omega
    have hmpar : m % 2 = p % 2 := by
      dsimp only [m]
      rw [Int.mul_emod, show (2 * n + 1) % 2 = 1 from by omega]
      simp
    have hmin : offset ≤ |d| := by
      by_cases h : p % 2 = q % 2
      · simp [offset, h]
      · have hdne : d ≠ 0 := by
          intro hz
          have hm' : m = q + 2 * (q * z) := by rw [hdecomp, hz]; ring
          have hmod : m % 2 = q % 2 := by rw [hm']; omega
          exact h (hmpar.symm.trans hmod)
        simpa [offset, h] using Int.one_le_abs hdne
    rw [distance_at_offset m q d z hq hdecomp hd]
    have hminR : (offset : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hmin
    have hmaxR : |(d : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hd
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · calc
        _ ≤ Real.pi * (q : ℝ) / (2 * (q : ℝ)) := by gcongr
        _ = Real.pi / 2 := by field_simp
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    · gcongr
  · obtain ⟨u, v, huv⟩ := hcop
    let chosen := q - offset
    have parity : (chosen - p) % 2 = 0 := by
      dsimp only [chosen, offset]
      split <;> omega
    have ht : 2 * ((chosen - p) / 2) = chosen - p := by
      rw [mul_comm]
      exact Int.ediv_mul_cancel (Int.dvd_iff_emod_eq_zero.mpr parity)
    let n := u * ((chosen - p) / 2)
    have hbez : u * p = 1 - v * q := by linarith only [huv]
    have hm : p * (2 * n + 1) = q + (-offset) + 2 * q * (-(v * ((chosen - p) / 2))) := by
      calc
        _ = p + (u * p) * (2 * ((chosen - p) / 2)) := by dsimp [n]; ring
        _ = p + (1 - v * q) * (2 * ((chosen - p) / 2)) := by rw [hbez]
        _ = p + (2 * ((chosen - p) / 2)) + 2 * q * (-(v * ((chosen - p) / 2))) := by ring
        _ = chosen + 2 * q * (-(v * ((chosen - p) / 2))) := by
          nth_rw 1 [ht]
          ring
        _ = _ := by dsimp only [chosen]; ring
    refine ⟨n, ?_⟩
    have hd : |(-offset)| ≤ q := by simpa [abs_of_nonneg ho] using hoq
    rw [distance_at_offset _ q (-offset) _ hq hm hd]
    simp [abs_of_nonneg (show 0 ≤ (offset : ℝ) by exact_mod_cast ho)]

end D5.S3.Quantum.Analysis.NullConeGravity.RationalRecoilPhase
