import NativeSlotDirectRadius
namespace NativeSlotIntegerGain
open Real NativeSlotCycle NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotEighteen NativeSlotIsolatedHit NativeSlotRobustHit
open NativeSlotDirect NativeSlotDecoder NativeSlotScalarCode NativeSlotDirectRadius
noncomputable section

def cut (B : ℝ) := log ((⌈exp B⌉₊ : ℝ)-1)
def level (B : ℝ) :=
  (floorSignal B + min (3*floorSignal B/2) (floorSignal (cut B)))/2

theorem better (B : ℝ) (p : 0 < B) :
    floorSignal B < level B ∧ level B < floorSignal (cut B) ∧
    level B ≤ 5*floorSignal B/4 := by
  have h := Nat.le_ceil (exp B)
  have j := Nat.ceil_lt_add_one (exp_pos B).le
  have l : cut B < B := by
    unfold cut
    rw [log_lt_iff_lt_exp (by linarith [one_lt_exp_iff.mpr p])]
    linarith
  have g : floorSignal B < floorSignal (cut B) := by
    unfold floorSignal
    exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) (log_pos (by norm_num))
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  unfold level
  rcases le_total (3*floorSignal B/2) (floorSignal (cut B)) with h1|h1
  · rw [min_eq_left h1]
    constructor <;> [linarith; constructor <;> linarith]
  rw [min_eq_right h1]
  constructor <;> [linarith; constructor <;> linarith]

theorem integerCap (y h B : ℝ) (k : Fin 18) (hit : Hit y h k)
    (lt : y+k.val*h < B) : y+k.val*h ≤ cut B := by
  obtain ⟨m,r,_⟩ := hit
  have t : (m:ℝ) < exp B := by rw [← r]; exact exp_lt_exp.mpr lt
  have j : m < ⌈exp B⌉₊ := by exact_mod_cast t.trans_le (Nat.le_ceil _)
  have l : (m:ℝ)+1 ≤ (⌈exp B⌉₊:ℝ) := by exact_mod_cast j
  unfold cut
  have p : 0 < (⌈exp B⌉₊:ℝ)-1 := by linarith [exp_pos (y+k.val*h)]
  rw [le_log_iff_exp_le p,r]
  linarith

theorem calibrated (v : ℝ → ℝ) (y h B e : ℝ) (pad : padded v)
    (b : ∀ i : Fin 18, |v i.val - scan y h i.val| ≤ e)
    (q : 0 < h) (cap : y+17*h ≤ B) (posB : 0 < B) (prec : 72*e ≤ level B)
    (k : Fin 18) :
    Hit y h k ↔ level B / 18 < |delta v k| := by
  obtain ⟨_,gain,bound⟩ := better B posB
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
    have strict : level B < atom (y+k.val*h) ∨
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
      exact gain.trans_le (lower y h _ k (integerCap y h B k a lt) a)
    rw [d,abs_div,abs_mul,show |alt k| = 1 by simp [alt,abs_pow],mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<9)] at w strict
    have pos : 0 < floorSignal B := by unfold floorSignal; positivity
    rcases strict with f|f <;> linarith [le_abs_self (atom (y+k.val*h))]
  intro a
  by_contra z
  have w := n.trans t
  rw [d,not_ne_iff.mp (mt (support y h k).mp z),zero_mul,zero_div,abs_zero] at w
  linarith



def rule (B : ℝ) (x : Vec) (k : Fin 18) :=
  level B / 18 < |delta (extend x) k|

theorem improved (B : ℝ) (p : 0 < B) :
    ¬Works B (level B/72) ∧
    ∀ y h, Valid B y h → ∀ x : Vec, ‖x-readings y h‖ ≤ level B/72 →
      ∀ k, rule B x k ↔ Hit y h k := by
  constructor
  · intro w
    linarith [(exactRadius B _ p).mp w,(better B p).1]
  intro y h v x b k
  apply (calibrated (extend x) y h B (level B/72) (pad x) _ v.2.1 v.2.2 p (by linarith) k).symm
  intro i
  rw [sample]
  simpa only [Pi.sub_apply,Real.norm_eq_abs,readings] using
    (norm_le_pi_norm (x-readings y h) i).trans b

#print axioms improved
end
end NativeSlotIntegerGain
