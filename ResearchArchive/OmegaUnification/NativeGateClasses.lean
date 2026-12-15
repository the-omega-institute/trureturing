import NativeGateWord
namespace NativeGateClasses
open Quaternion NativeHopfStability NativeHopfFrame NativeHopfCycle NativeGateWord
local notation "Q" => Quaternion ℝ
noncomputable section

def probe : Q := ⟨0,2/7,3/7,6/7⟩
def readout (w : Word) (p q : Q) := loss (run w p) (run w q) first
def coord (r : ℕ) (z : Q) :=
  if r = 0 then z.imI^2 else if r = 1 then z.imK^2 else z.imJ^2

theorem formula (w : Word) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    readout w p q = 4*(drift p q - coord (count w % 3) (star p*q)) := by
  obtain ⟨a,b,c⟩ := components w
  have u : dot (back w) (back w) = 1 := by
    unfold dot
    simp only [← sq,a,b,c]
    split_ifs <;> first | omega | norm_num
  rw [readout,pull,loss_eq hp hq u]
  have h : count w % 3 = 0 ∨ count w % 3 = 1 ∨ count w % 3 = 2 := by omega
  rcases h with t|t|t <;> simp only [t,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,
    show (1:ℕ) ≠ 0 by decide,show (1:ℕ) ≠ 2 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,ite_true,ite_false,sq_eq_zero_iff] at a b c <;>
    simp only [coord,t,dot,a,b,c,mul_zero,zero_add,add_zero,mul_pow] <;> norm_num

theorem separate (v w : Word) :
    readout v 1 probe = readout w 1 probe ↔ count v % 3 = count w % 3 := by
  have hp : normSq probe = 1 := by norm_num [probe,normSq_def]
  rw [formula v _ _ (map_one _) hp,formula w _ _ (map_one _) hp]
  have h (u : Word) : count u % 3 = 0 ∨ count u % 3 = 1 ∨ count u % 3 = 2 := by omega
  rcases h v with a|a|a <;> rcases h w with b|b|b <;>
    norm_num [a,b,coord,probe,drift]

theorem classify (v w : Word) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 → readout v p q = readout w p q) ↔
      count v % 3 = count w % 3 := by
  constructor
  · intro h
    exact (separate v w).mp (h 1 probe (map_one _) (by norm_num [probe,normSq_def]))
  · intro h p q hp hq
    rw [formula v p q hp hq,formula w p q hp hq,h]

#print axioms formula
#print axioms separate
#print axioms classify
end
end NativeGateClasses
