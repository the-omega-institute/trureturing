import NativeHopfPeak
namespace NativeHopfOrderPeak
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfPeak
local notation "Q" => Quaternion ℝ
noncomputable section

def X (c s : ℝ) : Q := ⟨c,s,0,0⟩
def Y (d t : ℝ) : Q := ⟨d,0,t,0⟩

variable {c s d t : ℝ}

theorem scalar (c s d t : ℝ) :
    (X c s * Y d t).re = c*d ∧ (Y d t * X c s).re = c*d := by
  simp [X,Y,mul_comm]

theorem relative (a : c^2+s^2 = 1) (b : d^2+t^2 = 1) :
    (star (X c s * Y d t) * (Y d t * X c s)).re = 1-2*(s*t)^2 := by
  simp [X,Y]
  linear_combination (d^2+t^2)*a + b

theorem separation (a : c^2+s^2 = 1) (b : d^2+t^2 = 1)
    (v w : Q) (hv : dot v v = 1) (hw : dot w w = 1) :
    8*(1-|dot v w|)*(s*t)^2*(1-(s*t)^2) ≤
      peak v w (X c s * Y d t) (Y d t * X c s) := by
  have x : normSq (X c s) = 1 := by simpa [X,normSq_def',sq] using a
  have y : normSq (Y d t) = 1 := by simpa [Y,normSq_def',sq] using b
  have l := (NativeHopfFrame.sharp hv hw _).mpr le_rfl (X c s * Y d t) (Y d t * X c s)
    (by rw [map_mul,x,y,one_mul]) (by rw [map_mul,x,y,one_mul])
  rw [drift,relative a b] at l
  unfold peak
  generalize loss _ _ v = u at *
  generalize loss _ _ w = z at *
  linarith [le_max_left u z,le_max_right u z]

theorem aligned (a : c^2+s^2 = 1) (b : d^2+t^2 = 1) :
    peak (axis 1 0) (axis 0 1) (X c s * Y d t) (Y d t * X c s) =
      16*(s*t)^2*max (d^2) (c^2) := by
  rw [peak,mul_max_of_nonneg _ _ (by positivity : 0 ≤ 16*(s*t)^2)]
  congr 1
  · simp [loss,H,X,Y,axis,normSq_def']
    linear_combination 16*(s*t)^2*d^2*a
  · simp [loss,H,X,Y,axis,normSq_def']
    linear_combination 16*(s*t)^2*c^2*b

def readout (v w p : Q) := (H p v,H p w)

theorem obstruction (a : c^2+s^2 = 1) (b : d^2+t^2 = 1)
    (v w : Q) (hv : dot v v = 1) (hw : dot w w = 1)
    (h : |dot v w| < 1) (lo : 0 < (s*t)^2) (hi : (s*t)^2 < 1)
    (F : ℝ → Q × Q) :
    ¬ (F (X c s * Y d t).re = readout v w (X c s * Y d t) ∧
       F (Y d t * X c s).re = readout v w (Y d t * X c s)) := by
  rintro ⟨u,z⟩
  rw [(scalar c s d t).1] at u
  rw [(scalar c s d t).2] at z
  have l := separation a b v w hv hw
  rw [← chord] at l
  unfold readout at u z
  rw [← u,← z,dist_self,zero_pow (by decide : 2 ≠ 0)] at l
  exact (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h)) lo) (sub_pos.mpr hi)).not_ge l

#print axioms obstruction
#print axioms scalar
#print axioms relative
#print axioms separation
#print axioms aligned
end
end NativeHopfOrderPeak
