import NativePrimePairs
import NativePrimeFixed
import D5.S3.Weil.Mertens.Estimates
namespace NativePrimeDelay
open NativeWords NativePrimeFixed NativePrimePairs NativePrimeReach NativeGateInterval
open NativeGateWord NativePrimeAxis Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

theorem arc (n : ℕ) (hn : 0 < n) : |squareError n| < 8 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : |Mertens.E₁Λ ((n:ℝ)^2)| ≤ Real.log 4 + 4 :=
    Mertens.sum_mangoldt_div_eq_log (by nlinarith)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  obtain ⟨a,c⟩ := abs_le.mp e
  unfold squareError
  rw [abs_lt]
  constructor <;> linarith [one_half_lt_eulerMascheroniConstant,eulerMascheroniConstant_lt_two_thirds]

theorem energyEq (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    D i = D j ↔ |squareError i| = |squareError j| := by
  obtain ⟨a,b⟩ := abs_lt.mp (arc i hi)
  obtain ⟨c,d⟩ := abs_lt.mp (arc j hj)
  rw [globalEq,NativePrimeFixed.small (_ - _) (by linarith) (by linarith),
    NativePrimeFixed.small (_ + _) (by linarith) (by linarith),abs_eq_abs,sub_eq_zero,
    eq_neg_iff_add_eq_zero]

theorem opposite (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (ne : i ≠ j)
    (e : D i = D j) : squareError i + squareError j = 0 := by
  rcases abs_eq_abs.mp ((energyEq i j hi hj).mp e) with h|h
  · exact (ne (NativePrimeDistinct.injective i j hi.ne' hj.ne' h)).elim
  · exact eq_neg_iff_add_eq_zero.mp h

theorem delay (i j r : ℕ) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r) :
    (D i = D j ∧ D (i+r) = D (j+r)) ↔ i = j := by
  constructor
  · rintro ⟨a,b⟩
    by_contra ne
    have x := opposite i j hi hj ne a
    have y := opposite (i+r) (j+r) (by omega) (by omega) (by omega) b
    have z := NativePrimePairs.product i j (i+r) (j+r) hi.ne' hj.ne' (by omega) (by omega)
      (x.trans y.symm)
    nlinarith
  · rintro rfl; exact ⟨rfl,rfl⟩

def same (u : Axis) (p q : Q) (v w : Word) (i j : ℕ) (k l : ℤ) :=
  obs u p v i k = obs u q v j l ∧ obs u p w i k = obs u q w j l

theorem distinguish (u u' : Axis) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (v w : Word) (a : idx v ≠ idx w) (i j r : ℕ) (hi : 0 < i) (hj : 0 < j) (hr : 0 < r)
    (k l m n : ℤ) :
    (same u p q v w i j k l ∧ same u' p q v w (i+r) (j+r) m n) ↔ i = j := by
  unfold same
  rw [fixed u p q hp hq v w a,fixed u' p q hp hq v w a,delay i j r hi hj hr]

#print axioms arc
#print axioms energyEq
#print axioms delay
#print axioms distinguish
end
end NativePrimeDelay
