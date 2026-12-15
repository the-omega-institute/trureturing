import NativeSlotRobustHit
import NativeSlotFrame
namespace NativeSlotPairedScan
open NativeSlotCycle NativeSlotLocalGap NativeSlotFrame NativeSlotDirectional NativeSlotRobustHit
open NativeSlotIsolatedHit NativeSlotProjectedCorner NativeSlotEighteen NativeSlotHeightLaw
noncomputable section
set_option maxHeartbeats 4000000

def packet (y h : ℝ) (i : Fin 9) : H :=
  ⟨scan y h (2*i.val),scan y h (2*i.val+1),0,0⟩

def ch (y h : ℝ) (i : Fin 9) (j : Fin 8) :=
  NativeSlotFrame.read ⟨1/2,-1/2,-1/2,-1/2⟩ (packet y h i) 0 j

theorem spectralPair (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h)
    (i : Fin 9) :
    Jump (fun t => full (y-2*i.val*t) (h+t)) 0 (packet y h i).a ∧
    Jump (fun t => full (y-(2*i.val+1)*t) (h+t)) 0 (packet y h i).b :=
  ⟨measure rh y h _ p q,measure rh y h _ p q⟩

def raw (u v : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  let i : Fin 9 := ⟨⌊t⌋₊ / 2 % 9, Nat.mod_lt _ (by decide)⟩
  if ⌊t⌋₊ % 2 = 0 then (u i+v i)/4 else (v i-u i)/4

def decode (u v : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  let f := raw u v
  if t = -1 then f 0 + (f 0+f 17)/17 else
  if t = 18 then f 17 + (f 0+f 17)/17 else f t

theorem paired (w : ℝ → ℝ) (e : ℝ) (pad : padded w)
    (a : ∀ i : Fin 9, |w (2*i.val)-w (2*i.val+1)| ≤ e/2)
    (b : ∀ i : Fin 9, |w (2*i.val)+w (2*i.val+1)| ≤ e/2)
    (k : Fin 18) : |delta w k| ≤ 3*e/2 := by
  have a0 := abs_le.mp (a 0)
  have b0 := abs_le.mp (b 0)
  have a1 := abs_le.mp (a 1)
  have b1 := abs_le.mp (b 1)
  have a2 := abs_le.mp (a 2)
  have b2 := abs_le.mp (b 2)
  have a3 := abs_le.mp (a 3)
  have b3 := abs_le.mp (b 3)
  have a4 := abs_le.mp (a 4)
  have b4 := abs_le.mp (b 4)
  have a5 := abs_le.mp (a 5)
  have b5 := abs_le.mp (b 5)
  have a6 := abs_le.mp (a 6)
  have b6 := abs_le.mp (b 6)
  have a7 := abs_le.mp (a 7)
  have b7 := abs_le.mp (b 7)
  have a8 := abs_le.mp (a 8)
  have b8 := abs_le.mp (b 8)
  have l := pad.1
  have r := pad.2
  norm_num at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8
  fin_cases k <;> norm_num [delta,abs_le]
  · constructor <;> linarith only [a8,b8,a0,b0,l]
  · constructor <;> linarith only [a0,b0,a1,b1]
  · constructor <;> linarith only [a0,b0,a1,b1]
  · constructor <;> linarith only [a1,b1,a2,b2]
  · constructor <;> linarith only [a1,b1,a2,b2]
  · constructor <;> linarith only [a2,b2,a3,b3]
  · constructor <;> linarith only [a2,b2,a3,b3]
  · constructor <;> linarith only [a3,b3,a4,b4]
  · constructor <;> linarith only [a3,b3,a4,b4]
  · constructor <;> linarith only [a4,b4,a5,b5]
  · constructor <;> linarith only [a4,b4,a5,b5]
  · constructor <;> linarith only [a5,b5,a6,b6]
  · constructor <;> linarith only [a5,b5,a6,b6]
  · constructor <;> linarith only [a6,b6,a7,b7]
  · constructor <;> linarith only [a6,b6,a7,b7]
  · constructor <;> linarith only [a7,b7,a8,b8]
  · constructor <;> linarith only [a7,b7,a8,b8]
  · constructor <;> linarith only [a8,b8,a0,b0,r]

theorem error (u v : Fin 9 → ℝ) (y h e : ℝ)
    (hu : ∀ i, |u i - ch y h i 0| ≤ e) (hv : ∀ i, |v i - ch y h i 1| ≤ e)
    (k : Fin 18) : |delta (decode u v) k - delta (scan y h) k| ≤ 3*e/2 := by
  let w := fun t => decode u v t - scan y h t
  have pad : padded w := by
    unfold padded w
    rw [(edge y h).1,(edge y h).2]
    norm_num [decode]
    constructor <;> ring
  have both (i : Fin 9) :
      |w (2*i.val)-w (2*i.val+1)| ≤ e/2 ∧ |w (2*i.val)+w (2*i.val+1)| ≤ e/2 := by
    have a := abs_le.mp (hu i)
    have b := abs_le.mp (hv i)
    norm_num [ch,NativeSlotFrame.read,action,rot,sg,mul,dot,packet,conjH] at a b
    fin_cases i <;> norm_num [w,decode,raw,abs_le] at a b ⊢ <;>
      constructor <;> constructor <;> linarith only [a,b]
  rw [show delta (decode u v) k - delta (scan y h) k = delta w k by unfold delta w; ring]
  exact paired w e pad (fun i => (both i).1) (fun i => (both i).2) k

theorem locate (u v : Fin 9 → ℝ) (y h B e : ℝ)
    (hu : ∀ i, |u i - ch y h i 0| ≤ e) (hv : ∀ i, |v i - ch y h i 1| ≤ e)
    (q : 0 ≤ h) (cap : y+17*h ≤ B) (prec : 27*e < floorSignal B)
    (k : Fin 18) : Hit y h k ↔ floorSignal B / 18 < |delta (decode u v) k| := by
  have t := error u v y h e hu hv k
  have n := abs_sub_abs_le_abs_sub (delta (decode u v) k) (delta (scan y h) k)
  have u := abs_sub_abs_le_abs_sub (delta (scan y h) k) (delta (decode u v) k)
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

#print axioms spectralPair
#print axioms error
#print axioms locate
end
end NativeSlotPairedScan
