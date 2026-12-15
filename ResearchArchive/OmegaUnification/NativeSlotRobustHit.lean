import NativeSlotEighteen
namespace NativeSlotRobustHit
open Real NativeSlotCycle NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotIsolatedHit
noncomputable section

def delta (v : ℝ → ℝ) (k : Fin 18) :=
  v (k.val-1 : ℝ) - 2*v k.val + v (k.val+1 : ℝ)

def padded (v : ℝ → ℝ) :=
  v (-1) = v 0 + (v 0 + v 17)/17 ∧ v 18 = v 17 + (v 0 + v 17)/17

theorem noise (v : ℝ → ℝ) (e : ℝ) (pad : padded v)
    (b : ∀ i : Fin 18, |v i.val| ≤ e) (k : Fin 18) : |delta v k| ≤ 4*e := by
  have z := abs_le.mp (b 0)
  have t := abs_le.mp (b 17)
  norm_num at z t
  unfold delta
  by_cases a : k.val = 0
  · have r := abs_le.mp (b 1)
    norm_num at r
    rw [a]
    norm_num
    rw [pad.1,abs_le]
    constructor <;> linarith
  by_cases c : k.val = 17
  · have r := abs_le.mp (b 16)
    norm_num at r
    rw [c]
    norm_num
    rw [pad.2,abs_le]
    constructor <;> linarith
  have l := abs_le.mp (b ⟨k.val-1,by omega⟩)
  have r := abs_le.mp (b ⟨k.val+1,by omega⟩)
  simp only [Nat.cast_sub (show 1 ≤ k.val by omega),Nat.cast_one] at l
  simp only [Nat.cast_add,Nat.cast_one] at r
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (b k)]

def floorSignal (B : ℝ) := exp (-B/2)*log 2

theorem lower (y h B : ℝ) (k : Fin 18) (cap : y+k.val*h ≤ B) (hit : Hit y h k) :
    floorSignal B ≤ atom (y+k.val*h) := by
  obtain ⟨m,a,p⟩ := hit
  unfold atom mass floorSignal
  rw [a,Nat.floor_natCast,ite_eq_left rfl,ArithmeticFunction.vonMangoldt_apply,ite_eq_left p]
  have r : (2:ℝ) ≤ m.minFac := by
    exact_mod_cast (Nat.minFac_prime p.ne_one).two_le
  exact mul_le_mul (exp_le_exp.mpr (by linarith))
    (log_le_log (by norm_num) r) (log_nonneg (by norm_num)) (exp_pos _).le

theorem robust (v : ℝ → ℝ) (y h B e : ℝ) (pad : padded v)
    (b : ∀ i : Fin 18, |v i.val - scan y h i.val| ≤ e)
    (q : 0 ≤ h) (cap : y+17*h ≤ B) (prec : 72*e < floorSignal B)
    (k : Fin 18) :
    Hit y h k ↔ floorSignal B / 18 < |delta v k| := by
  have r : padded (fun t => v t - scan y h t) := by
    unfold padded
    dsimp
    rw [pad.1,pad.2,(edge y h).1,(edge y h).2]
    constructor <;> ring
  have t := noise _ e r b k
  rw [show delta (fun t => v t - scan y h t) k =
      delta v k - delta (scan y h) k by unfold delta; ring] at t
  have n := abs_sub_abs_le_abs_sub (delta v k) (delta (scan y h) k)
  have u := abs_sub_abs_le_abs_sub (delta (scan y h) k) (delta v k)
  rw [abs_sub_comm (delta (scan y h) k)] at u
  have d : delta (scan y h) k = atom (y+k.val*h)*alt k / 9 := isolate y h k
  constructor
  · intro a
    have i : (k.val:ℝ) ≤ 17 := by exact_mod_cast (show k.val ≤ 17 by omega)
    have j := lower y h B k (le_trans (by gcongr) cap) a
    have w := u.trans t
    rw [d,abs_div,abs_mul,show |alt k| = 1 by simp [alt,abs_pow],mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<9)] at w
    linarith [le_abs_self (atom (y+k.val*h))]
  intro a
  by_contra z
  have w := n.trans t
  rw [d,not_ne_iff.mp (mt (support y h k).mp z),zero_mul,zero_div,abs_zero] at w
  linarith

#print axioms robust
end
end NativeSlotRobustHit
