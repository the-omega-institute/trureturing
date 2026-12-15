import NativeGateSwitch
namespace NativeGateWord
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime
open NativeHopfHex NativeHopfCycle NativeGateSwitch
local notation "Q" => Quaternion ℝ
abbrev Word := List (Fin 64)
noncomputable section

def run : Word → Q → Q
  | [], p => p
  | g::w, p => run w (step g p)

def back : Word → Q
  | [] => first
  | g::w => H (right g) (back w)

def count (w : Word) := (w.map (fun g => if sense g = 1 then 1 else 2 : Fin 64 → ℕ)).sum

theorem pull (w : Word) (p q : Q) :
    loss (run w p) (run w q) first = loss p q (back w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons g w ih =>
    rw [run,run,ih,back,step,step,transport (unit _)]

theorem components (w : Word) :
    (back w).imI^2 = (if count w % 3 = 0 then 1 else 0) ∧
    (back w).imJ^2 = (if count w % 3 = 2 then 1 else 0) ∧
    (back w).imK^2 = (if count w % 3 = 1 then 1 else 0) := by
  induction w with
  | nil => norm_num [back,first,axis,count]
  | cons g w ih =>
    obtain ⟨i,j,k⟩ := permute g (back w)
    obtain ⟨a,b,c⟩ := ih
    have t : count (g::w) = (if sense g = 1 then 1 else 2) + count w := by
      simp [count]
    rw [back,i,j,k,a,b,c,t]
    by_cases u : sense g = 1
    · simp only [u,ite_true]
      split_ifs <;> first | omega | norm_num
    · simp only [u,ite_false]
      split_ifs <;> first | omega | norm_num

theorem law (w : Word) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (j : (star p*q).imJ = 0) (k : (star p*q).imK = 0) :
    loss (run w p) (run w q) first =
      if count w % 3 = 0 then 0 else 4*drift p q := by
  obtain ⟨a,b,c⟩ := components w
  have u : dot (back w) (back w) = 1 := by
    unfold dot
    simp only [← sq,a,b,c]
    split_ifs <;> first | omega | norm_num
  have d : drift p q = (star p*q).imI^2 := by
    have t : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    rw [normSq_def',j,k] at t
    unfold drift
    linarith
  rw [pull,loss_eq hp hq u]
  simp only [dot,j,k,zero_mul,add_zero,mul_pow,a,d]
  split <;> ring

#print axioms law
end
end NativeGateWord
