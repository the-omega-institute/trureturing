import NativeSlotDirect
namespace NativeSlotDirectRadius
open Real NativeSlotCycle NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotIsolatedHit NativeSlotRobustHit
open NativeSlotDirect NativeSlotDecoder NativeSlotScalarCode
noncomputable section

theorem last (w : ℝ → ℝ) (e : ℝ) (pad : padded w)
    (b : ∀ i : Fin 18, |w i.val| ≤ e) : |delta w 17| ≤ 2*e := by
  have a := abs_le.mp (b 0)
  have c := abs_le.mp (b 16)
  have d := abs_le.mp (b 17)
  norm_num [delta] at a c d ⊢
  rw [pad.2,abs_le]
  constructor <;> linarith

theorem closed (v : ℝ → ℝ) (y h B e : ℝ) (pad : padded v)
    (b : ∀ i : Fin 18, |v i.val - scan y h i.val| ≤ e)
    (q : 0 < h) (cap : y+17*h ≤ B) (prec : 72*e ≤ floorSignal B)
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
    have strict : floorSignal B < atom (y+k.val*h) ∨
        |delta (scan y h) k| - |delta v k| ≤ 2*e := by
      by_cases f : k.val = 17
      · right
        have eq : k = 17 := Fin.ext f
        subst k
        have l := last _ e r b
        rw [show delta (fun t => v t - scan y h t) 17 =
          delta v 17 - delta (scan y h) 17 by unfold delta; ring] at l
        exact u.trans l
      left
      have ii : (k.val:ℝ) < 17 := by exact_mod_cast (show k.val < 17 by omega)
      have lt : y+k.val*h < B := lt_of_lt_of_le (by nlinarith) cap
      apply lt_of_lt_of_le _ (lower y h _ k le_rfl a)
      unfold floorSignal
      exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) (log_pos (by norm_num))
    rw [d,abs_div,abs_mul,show |alt k| = 1 by simp [alt,abs_pow],mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<9)] at w strict
    have pos : 0 < floorSignal B := by unfold floorSignal; positivity
    rcases strict with f|f <;> linarith [le_abs_self (atom (y+k.val*h))]
  intro a
  by_contra z
  have w := n.trans t
  rw [d,not_ne_iff.mp (mt (support y h k).mp z),zero_mul,zero_div,abs_zero] at w
  linarith


def Works (B e : ℝ) := ∀ y h, Valid B y h → ∀ x : Vec, ‖x-readings y h‖ ≤ e →
  ∀ k, decode B x k ↔ Hit y h k

theorem exactRadius (B e : ℝ) (pos : 0 < B) : Works B e ↔ 72*e ≤ floorSignal B := by
  constructor
  · intro works
    by_contra! big
    have a := log_pos (by norm_num : (1:ℝ)<2)
    have ep : 0 < e := by
      have f : 0 < floorSignal B := by unfold floorSignal; positivity
      linarith
    let z := min B (log 2)/20
    have zp : 0 < z := by unfold z; positivity
    have cap : z+17*z ≤ B := by unfold z; linarith [min_le_left B (log 2)]
    have empty (i : Fin 18) : atom (z+i.val*z) = 0 := by
      have b : (i.val : ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
      have c : 1 < exp (z+i.val*z) := Real.one_lt_exp_iff.mpr (by positivity)
      have l : exp (z+i.val*z) < 2 := by
        rw [← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)]
        have t : 20*z ≤ log 2 := by unfold z; linarith [min_le_right B (log 2)]
        nlinarith
      have f : ⌊exp (z+i.val*z)⌋₊ = 1 := (Nat.floor_eq_iff (exp_pos _).le).mpr
        (by rw [Nat.cast_one,one_add_one_eq_two]; exact ⟨c.le,l⟩)
      simp [atom,mass,f,c.ne']
    have zero : readings z z = 0 := by
      funext i
      simp [readings,scan,empty]
    let x : Vec := fun i => if i = 1 then -e else e
    have b : ‖x-readings z z‖ ≤ e := by
      rw [zero,sub_zero,pi_norm_le_iff_of_nonneg ep.le]
      intro i
      unfold x
      split <;> simp [abs_of_pos ep]
    have t : decode B x 1 := by
      unfold decode
      norm_num [delta,extend,x]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have hit := (works z z ⟨zp,zp,cap⟩ x b 1).mp t
    exact (support z z 1).mpr hit (empty 1)
  intro p y h v x b k
  apply (closed (extend x) y h B e (pad x) _ v.2.1 v.2.2 p k).symm
  intro i
  rw [sample]
  simpa only [Pi.sub_apply,Real.norm_eq_abs,readings] using
    (norm_le_pi_norm (x-readings y h) i).trans b

#print axioms exactRadius
end
end NativeSlotDirectRadius
