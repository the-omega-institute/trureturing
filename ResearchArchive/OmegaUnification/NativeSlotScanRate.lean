import NativeSlotScalarCode
import NativeSlotRobustHit
namespace NativeSlotScanRate
open Real NativeSlotScalarCode NativeSlotEighteen NativeSlotProjectedCorner
open NativeSlotDirectional NativeSlotIsolatedHit NativeSlotRobustHit
noncomputable section

theorem separation (y h z g B : ℝ) (q : 0 ≤ h) (r : 0 ≤ g)
    (a : y+17*h ≤ B) (b : z+17*g ≤ B)
    (k : Fin 18) (ne : ¬(Hit y h k ↔ Hit z g k)) :
    floorSignal B / 72 ≤ ‖readings y h - readings z g‖ := by
  by_contra! lt
  let e := ‖readings y h - readings z g‖
  have prec : 72*e < floorSignal B := by unfold e; linarith
  have obs (i : Fin 18) : |scan y h i.val - scan z g i.val| ≤ e := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,readings] using
      norm_le_pi_norm (readings y h - readings z g) i
  have pad : padded (scan y h) := edge y h
  apply ne
  exact (robust _ y h B e pad (fun _ => by simp [e]) q a prec k).trans
    (robust _ z g B e pad obs r b prec k).symm

def C := exp (19*log 2/2) * (1+‖readings (log 2) (log 2)‖)

theorem close (B : ℝ) (cap : 18*log 2 ≤ B) :
    0 < C ∧ ∃ y h z g : ℝ, 0 < y ∧ 0 < h ∧ 0 < z ∧ 0 < g ∧
    y+17*h ≤ B ∧ z+17*g ≤ B ∧ Hit y h 0 ∧ ¬Hit z g 0 ∧
    ‖readings y h - readings z g‖ ≤ C * exp (-B/2) := by
  have a := log_pos (by norm_num : (1:ℝ)<2)
  let n := ⌊B/log 2 - 18⌋₊
  have l : (n:ℝ) ≤ B/log 2 - 18 := Nat.floor_le (by
    have t := (le_div_iff₀ a).mpr cap
    linarith)
  have u : B/log 2 - 18 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have lo := (le_div_iff₀ a).mp (show (n:ℝ)+18 ≤ B/log 2 by linarith)
  have hi := (div_lt_iff₀ a).mp (show B/log 2 < (n:ℝ)+19 by linarith)
  let z := log 2/20
  have empty (i : Fin 18) : atom (z+i.val*z) = 0 := by
    have b : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have c : 1 < exp (z+i.val*z) := Real.one_lt_exp_iff.mpr (by unfold z; positivity)
    have e : exp (z+i.val*z) < 2 := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)]
      unfold z
      nlinarith
    have f : ⌊exp (z+i.val*z)⌋₊ = 1 := (Nat.floor_eq_iff (exp_pos _).le).mpr (by rw [Nat.cast_one, one_add_one_eq_two]; exact ⟨c.le,e⟩)
    simp [atom,mass,f,c.ne']
  have zero : readings z z = 0 := by
    funext i
    simp [readings,scan,empty]
  refine ⟨by unfold C; positivity,((n:ℝ)+1)*log 2,log 2,z,z,by positivity,a,
    by unfold z; positivity,by unfold z; positivity,by linarith,by unfold z; linarith,?_,?_,?_⟩
  · rw [← support]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,dyadic]
    positivity
  · rw [← support,empty]
    simp

  · rw [zero,sub_zero,scaling,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← exp_nat_mul]
    unfold C
    rw [mul_right_comm,← exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by linarith)) (by linarith) (norm_nonneg _) (exp_pos _).le

#print axioms separation
#print axioms close
end
end NativeSlotScanRate
