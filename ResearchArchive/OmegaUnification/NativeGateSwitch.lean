import NativeHopfCycle
namespace NativeGateSwitch
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime
open NativeHopfHex NativeHopfCycle
local notation "Q" => Quaternion ℝ
noncomputable section

def sense (g : Fin 64) :=
  sgn (g.val % 8) 4 * sgn (g.val % 8) 2 * sgn (g.val % 8) 1

set_option maxHeartbeats 2000000 in
theorem permute (g : Fin 64) (v : Q) :
    (H (right g) v).imI^2 = (if sense g = 1 then v.imJ^2 else v.imK^2) ∧
    (H (right g) v).imJ^2 = (if sense g = 1 then v.imK^2 else v.imI^2) ∧
    (H (right g) v).imK^2 = (if sense g = 1 then v.imI^2 else v.imJ^2) := by
  unfold right sense
  generalize g.val % 8 = i
  unfold spin sgn
  by_cases a : i / 4 % 2 = 0 <;> by_cases b : i / 2 % 2 = 0 <;>
    by_cases c : i % 2 = 0 <;> norm_num [H,a,b,c] <;> constructor <;> try constructor
  all_goals ring

theorem sign (g : Fin 64) : sense g = 1 ∨ sense g = -1 := by
  unfold sense sgn
  split_ifs <;> norm_num

theorem projection (g h : Fin 64) :
    (H (right g) (H (right h) first)).imI^2 = if sense g = sense h then 0 else 1 := by
  obtain ⟨_,j,k⟩ := permute h first
  rw [(permute g _).1,j,k]
  rcases sign g with a|a <;> rcases sign h with b|b <;> norm_num [a,b,first,axis]

theorem switched (g h : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (j : (star p*q).imJ = 0) (k : (star p*q).imK = 0) :
    loss (step h (step g p)) (step h (step g q)) first =
      if sense g = sense h then loss (step g p) (step g q) first else 0 := by
  have hr (i : Fin 64) : normSq (right i) = 1 := by rw [right,normSq_star,unit]
  have a : dot first first = 1 := by norm_num [first,axis,dot]
  have b (i : Fin 64) := direction (hr i) (v := first) rfl a
  have e : (H (right h) first).re = 0 := by simp [H,first,axis]; ring
  have c := direction (hr g) e (b h)
  have d (v : Q) : dot (star p*q) v ^ 2 = (star p*q).imI^2 * v.imI^2 := by
    simp only [dot,j,k,zero_mul,add_zero,mul_pow]
  have z : (H (right g) first).imI^2 = 0 := by
    rw [(permute g _).1]
    simp [first,axis]
  have w : drift p q = (star p*q).imI^2 := by
    have t : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    rw [normSq_def',j,k] at t
    unfold drift
    linarith
  unfold step
  rw [transport (unit _),transport (unit _),transport (unit _),
    loss_eq hp hq c,loss_eq hp hq (b g),d,d,projection,z,w]
  split <;> ring

#print axioms switched
#print axioms projection
end
end NativeGateSwitch
