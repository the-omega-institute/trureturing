import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import NativeSlotAllocation
namespace NativeSlotAsymptotic
open Real Filter NativeSlotAllocation NativeSlotMask
open scoped Topology
noncomputable section

def rate (C g : ℝ) := C*g^((2:ℝ)/3)

theorem scale (C g : ℝ) (hc : 0 < C) (hg : 0 < g) :
    rate C g * √(rate C g) = C*√C*g := by
  unfold rate
  rw [Real.sqrt_mul hc.le,Real.sqrt_eq_rpow (g^((2:ℝ)/3)),
    ← Real.rpow_mul hg.le]
  have t : g^((2:ℝ)/3)*g^(((2:ℝ)/3)*(1/2)) = g := by
    rw [← Real.rpow_add hg]
    norm_num
  linear_combination C*√C*t

theorem tends (C : ℝ) (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => rate C (g n)) atTop (𝓝 0) := by
  have t := (hg.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).const_mul C
  simpa [rate,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)] using t

def threshold (C g : ℝ) :=
  6*g + 15*(1-2*rate C g)^2/(C*√C*√(1-rate C g))

theorem thresholdLimit (C : ℝ) (hc : 0 < C) (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => threshold C (g n)) atTop (𝓝 (15/(C*√C))) := by
  have t := tends C g hg
  have a := (((t.const_mul 2).const_sub 1).pow 2).const_mul 15
  have b := (t.const_sub 1).sqrt.const_mul (C*√C)
  have v := (hg.const_mul 6).add (a.div b (by rw [sub_zero,Real.sqrt_one,mul_one]; positivity))
  simpa [threshold,Pi.div_def] using v

theorem feasible (C : ℝ) (hc : 0 < C) (hs : 15 < C*√C) (g u : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < g n) (hg : Tendsto g atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 1)) :
    ∀ᶠ n in atTop, ∀ M : Mask,
      let p := rate C (g n)
      0 ≤ allocation p (g n) (30*g n*(1-2*p)^2/√(p*(1-p))) (u n) M := by
  have h := (thresholdLimit C hc g hg).eventually_lt hu
    ((div_lt_one (by positivity : 0 < C*√C)).mpr hs)
  filter_upwards [hp,h,(tends C g hg).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n a b d
  have p : 0 < rate C (g n) := by unfold rate; positivity
  apply NativeSlotAllocation.book _ _ (1-2*rate C (g n)) _ p (le_of_lt d) a.le
  rw [scale C (g n) hc a]
  apply le_trans _ b.le
  unfold threshold
  exact le_of_eq (by field_simp)

#print axioms feasible
#print axioms thresholdLimit
#print axioms scale
#print axioms tends
end
end NativeSlotAsymptotic
