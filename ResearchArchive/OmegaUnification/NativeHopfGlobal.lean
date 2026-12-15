import NativeHopfCofactor
import Mathlib.Tactic.NormNum
namespace NativeHopfGlobal
open NativeHopfStability NativeHopfRigidity NativeHopfCofactor Quaternion
local notation "Q" => Quaternion ℝ
noncomputable section

def five (q : Q) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (cross q,(H q (axis 0 1)).imK,(H q ⟨0,0,0,1⟩).imI,
    -(H q ⟨0,0,0,1⟩).imJ,-(H q (axis 1 0)).imK)

def readSq (x y z : ℝ) := x^2 + y^2 - z^2

theorem globalSq (q : Q) :
    cross (star q)^2 = readSq (five q).1 (five q).2.2.1 (five q).2.2.2.2 := by
  rw [transpose]
  simp [five,readSq,cross,H,axis]
  ring

theorem ambiguity :
    ∃ p q : Q, normSq p = 1 ∧ normSq q = 1 ∧ five p = five q ∧
      cross (star p) = -(24/25) ∧ cross (star q) = 24/25 := by
  refine ⟨⟨3/5,0,0,-(4/5)⟩,⟨0,3/5,4/5,0⟩,?_⟩
  norm_num [five,cross,H,axis,normSq_def']

theorem noise (x y z a b c ε : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (ha : |a-x| ≤ ε) (hb : |b-y| ≤ ε) (hc : |c-z| ≤ ε) :
    |readSq a b c - readSq x y z| ≤ 3*ε*(2+ε) := by
  have bound (u w : ℝ) (h : |u| ≤ 1) (e : |w-u| ≤ ε) :
      |w^2-u^2| ≤ ε*(2+ε) := by
    rw [sq_sub_sq,abs_mul]
    have l : |w+u| ≤ 2+ε := by
      linarith [abs_add_le w u,abs_sub_abs_le_abs_sub w u]
    rw [mul_comm ε]
    exact mul_le_mul l e (abs_nonneg _) (by linarith [abs_nonneg (w+u)])
  have r := abs_le.mp (bound x a hx ha)
  have s := abs_le.mp (bound y b hy hb)
  have t := abs_le.mp (bound z c hz hc)
  unfold readSq
  rw [abs_le]
  constructor <;> linarith

#print axioms globalSq
#print axioms ambiguity
#print axioms noise
end
end NativeHopfGlobal
