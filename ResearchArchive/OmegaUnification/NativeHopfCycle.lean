import NativeHopfHex
namespace NativeHopfCycle
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime NativeHopfHex
local notation "Q" => Quaternion ℝ
noncomputable section

def right (g : Fin 64) := star (spin (g.val % 8))

theorem cube (g : Fin 64) : right g * right g * right g = -1 := by
  unfold right
  generalize g.val % 8 = i
  unfold spin sgn
  split_ifs <;> ext <;> norm_num

theorem cycle (g : Fin 64) (v : Q) :
    H (right g) (H (right g) (H (right g) v)) = v := by
  rw [← compose,← compose,cube]
  simp [H]

theorem exchange_iff (g : Fin 64) (v w : Q) (a : H (right g) v = w) :
    H (right g) w = v ↔ v = w := by
  constructor
  · intro b
    have e := cycle g v
    rw [a,b,a] at e
    exact e.symm
  · intro e
    rw [← e] at a ⊢
    exact a

def step (g : Fin 64) (p : Q) := spin (g.val/8)*p*right g

def first : Q := axis 1 0

set_option maxHeartbeats 3000000 in
theorem frame (g : Fin 64) (z : Q) :
    dot z first ^ 2 + dot z (H (right g) first) ^ 2 +
      dot z (H (right g) (H (right g) first)) ^ 2 = dot z z := by
  unfold right
  generalize g.val % 8 = i
  unfold spin sgn
  split_ifs <;> norm_num [dot,H,first,axis] <;> ring

theorem total (g : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    loss p q first + loss (step g p) (step g q) first +
      loss (step g (step g p)) (step g (step g q)) first = 8*drift p q := by
  have hr : normSq (right g) = 1 := by rw [right,normSq_star,unit]
  have a : dot first first = 1 := by norm_num [first,axis,dot]
  have b := direction hr (v := first) rfl a
  have e : (H (right g) first).re = 0 := by simp [H,first,axis]; ring
  have c := direction hr e b
  have t : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
  rw [normSq_def'] at t
  have d : dot (star p*q) (star p*q) = drift p q := by unfold dot drift; linarith
  unfold step
  rw [transport (unit _),transport (unit _),transport (unit _),
    loss_eq hp hq a,loss_eq hp hq b,loss_eq hp hq c]
  linarith [frame g (star p*q)]

#print axioms total
#print axioms exchange_iff
#print axioms cycle
end
end NativeHopfCycle
