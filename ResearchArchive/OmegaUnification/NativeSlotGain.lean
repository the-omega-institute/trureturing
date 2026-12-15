import NativeSlotScanRate
namespace NativeSlotGain
open Real NativeSlotScanRate NativeSlotScalarCode NativeSlotEighteen
open NativeSlotIsolatedHit NativeSlotRobustHit
noncomputable section

def scale (B : ℝ) (v : Vec) : Vec := exp (B/2) • v

theorem gain (B : ℝ) (v w : Vec) :
    ‖scale B v - scale B w‖ = exp (B/2)*‖v-w‖ := by
  unfold scale
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]

theorem margin (y h z g B : ℝ) (q : 0 ≤ h) (r : 0 ≤ g)
    (a : y+17*h ≤ B) (b : z+17*g ≤ B)
    (k : Fin 18) (ne : ¬(Hit y h k ↔ Hit z g k)) :
    log 2 / 72 ≤ ‖scale B (readings y h) - scale B (readings z g)‖ := by
  rw [gain]
  have l := mul_le_mul_of_nonneg_left (separation y h z g B q r a b k ne) (exp_pos (B/2)).le
  unfold floorSignal at l
  rw [← mul_div_assoc,← mul_assoc,← exp_add,show B/2 + -B/2 = 0 by ring,exp_zero,one_mul] at l
  exact l

theorem cost {E : Type*} [PseudoMetricSpace E] (F : Vec → E) (B L d : ℝ)
    (cap : 18*log 2 ≤ B) (pos : 0 ≤ L)
    (lip : ∀ v w, dist (F v) (F w) ≤ L*‖v-w‖)
    (gap : ∀ y h z g : ℝ, 0 < y → 0 < h → 0 < z → 0 < g →
      y+17*h ≤ B → z+17*g ≤ B → Hit y h 0 → ¬Hit z g 0 →
      d ≤ dist (F (readings y h)) (F (readings z g))) :
    d * exp (B/2) / NativeSlotScanRate.C ≤ L := by
  obtain ⟨p,y,h,z,g,a,b,c,e,f,i,j,k,l⟩ := NativeSlotScanRate.close B cap
  have s := (gap y h z g a b c e f i j k).trans ((lip _ _).trans (mul_le_mul_of_nonneg_left l pos))
  apply (div_le_iff₀ p).mpr
  calc
    _ ≤ L * (NativeSlotScanRate.C * exp (-B/2)) * exp (B/2) :=
      mul_le_mul_of_nonneg_right s (exp_pos _).le
    _ = _ := by
      rw [mul_assoc,mul_assoc,← exp_add,show -B/2+B/2 = 0 by ring,exp_zero,mul_one]

#print axioms gain
#print axioms margin
#print axioms cost
end
end NativeSlotGain
