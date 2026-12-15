import NativeSlotCosine
import NativeSlotAbsorb
namespace NativeSlotCost
open NativeSlotOrbit NativeSlotCosine NativeSlotAbsorb Filter Asymptotics
noncomputable section

def cap (a : Pair) : ℤ := |100000*a.1 + 173205*a.2| + |a.2|
def size (a : Pair) := |ev a / 30|

theorem one (a : Pair) : 3000000 * size a ≤ (cap a : ℝ) := by
  have l : (173205:ℝ)/100000 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r : Real.sqrt 3 ≤ 173206/100000 := (Real.sqrt_le_iff).mpr (by norm_num)
  have t : |100000 * Real.sqrt 3 - 173205| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have e := mul_le_mul_of_nonneg_right t (abs_nonneg (a.2:ℝ))
  rw [← abs_mul,one_mul] at e
  unfold size cap ev
  push_cast
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 30)]
  have h := abs_add_le (100000*(a.1:ℝ)+173205*a.2) ((100000*Real.sqrt 3-173205)*a.2)
  rw [show 100000*(a.1:ℝ)+173205*a.2+(100000*Real.sqrt 3-173205)*a.2 =
    100000*(a.1+a.2*Real.sqrt 3) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 100000)] at h
  linarith

theorem sumCap (l : List Pair) :
    3000000 * (l.map size).sum ≤ ((l.map cap).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add (one a) ih

def totalCost := ((coeff.drop 4).map size).sum

theorem budget : totalCost ≤ 1201.2 := by
  have e : ((coeff.drop 4).map cap).sum = 3603582450 := by decide +kernel
  have h := sumCap (coeff.drop 4)
  rw [e] at h
  norm_num at h
  simp only [totalCost,List.map_drop]
  linarith

def cost (p : ℝ) :=
  10*(0.05316543+0.14462702)*p^3*(1-p)^3*totalCost

theorem bound (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : cost p ≤ 2376*p^3 := by
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hu) (show 1-p ≤ 1 by linarith) 3
  have a := mul_le_mul_of_nonneg_left budget
    (show 0 ≤ (1-p)^3 by positivity)
  have b : (1-p)^3*totalCost ≤ 1201.2 := by linarith
  unfold cost
  linarith [mul_le_mul_of_nonneg_left b (pow_nonneg hp 3),pow_nonneg hp 3]

theorem absorbCost {p D : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (hu : ∀ᶠ n in atTop, p n ≤ 1) (hd : ∀ᶠ n in atTop, 0 ≤ D n)
    (h : p =o[atTop] D) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, cost (p n) ≤ c * D n * p n ^ 2 := by
  filter_upwards [hp,hu,reserve hp hd h 2 2376 c (by norm_num) hc] with n a b t
  exact (bound _ a b).trans t

#print axioms absorbCost
end
end NativeSlotCost
