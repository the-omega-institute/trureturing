import NativePrimeInvariant
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace NativePrimeSmooth
open NativePrimeInvariant NativePrimeOrderNoise NativePrimeSigned NativePrimeSignedOrder
open NativeHopfRigidity NativeHopfStability NativeWords NativeGainRH Quaternion Real Filter
open scoped ContDiff
local notation "Q" => Quaternion ℝ
noncomputable section

def test (z : Fin 5 → ℝ) := expNegInvGlue (z 1 - 3/4)

theorem smooth : ContDiff ℝ ∞ test := by
  unfold test
  exact expNegInvGlue.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).sub contDiff_const)

theorem flat (x y : ℝ) (hx : |x| ≤ 1/4) (p : Q) (hp : fits x y |mid x y| p) :
    test (obs p) = 0 := by
  have b : |signed x| ≤ 1/2 := by
    rw [formula]
    apply abs_sin_le_abs.trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have m : |mid x y| ≤ 1/4 := by
    rw [mid,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have d : |signed y| ≤ 1 := by rw [formula]; exact abs_sin_le_one _
    linarith [mul_le_of_le_one_right (abs_nonneg (signed x)) d]
  have e : obs (rotor x y) 1 = signed x := congrArg Prod.fst (splitRead x y)
  have c := (hp.2 1).1
  rw [e,abs_le] at c
  apply expNegInvGlue.zero_of_nonpos
  linarith [le_abs_self (signed x)]

theorem fails : ¬ ∃ g : ℝ → ℝ, ∀ p : Q, normSq p = 1 → test (obs p) = g (tag p) := by
  rintro ⟨g,h⟩
  let q : Q := ⟨3/5,4/5,0,0⟩
  have a := h q (by norm_num [q,normSq_def'])
  have b := h 1 (map_one _)
  have eq : tag q = tag 1 := by norm_num [q,tag,H,axis]
  have pos : 0 < test (obs q) := by
    apply expNegInvGlue.pos_of_pos
    norm_num [obs,leftRead,H,axis,q]
  have z : test (obs 1) = 0 := by
    apply expNegInvGlue.zero_of_nonpos
    norm_num [obs,leftRead,H,axis]
  rw [a,eq,← b,z] at pos
  exact lt_irrefl _ pos

theorem tail : ∀ᶠ i in atTop, ∀ j : ℕ, ∀ p : Q,
    fits (squareError i) (squareError j) |mid (squareError i) (squareError j)| p →
    test (obs p) = 0 := by
  filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))]
    with i a
  exact fun j p => flat _ _ (le_of_lt a) p

#print axioms fails
#print axioms tail
#print axioms smooth
#print axioms flat
end
end NativePrimeSmooth
