import NativeGateClasses
namespace NativeGateBounds
open NativeGateWord NativeGateSwitch NativeGateClasses NativeHopfStability Quaternion
local notation "Q" => Quaternion ℝ
noncomputable section

def peak (w : Word) (g : Fin 64) (p q : Q) :=
  max (readout w p q) (readout (w ++ [g]) p q)

theorem distinct (w : Word) (g : Fin 64) :
    count w % 3 ≠ count (w ++ [g]) % 3 := by
  rw [show count (w ++ [g]) = count w + (if sense g = 1 then 1 else 2) by simp [count]]
  split <;> omega

theorem sumBound (z : Q) (i j : ℕ) (hi : i < 3) (hj : j < 3) (ne : i ≠ j) :
    coord i z + coord j z ≤ z.imI^2 + z.imJ^2 + z.imK^2 := by
  unfold coord
  split_ifs <;> first | omega | linarith [sq_nonneg z.imI,sq_nonneg z.imJ,sq_nonneg z.imK]

theorem bounds (w : Word) (g : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1) :
    2*drift p q ≤ peak w g p q ∧ peak w g p q ≤ 4*drift p q := by
  have d : (star p*q).imI^2 + (star p*q).imJ^2 + (star p*q).imK^2 = drift p q := by
    have h : normSq (star p*q) = 1 := by rw [map_mul,normSq_star,hp,hq,mul_one]
    rw [normSq_def'] at h
    unfold drift
    linarith
  have h := sumBound (star p*q) _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (distinct w g)
  rw [d] at h
  have nn (r : ℕ) : 0 ≤ coord r (star p*q) := by unfold coord; split_ifs <;> positivity
  rw [peak,formula _ _ _ hp hq,formula _ _ _ hp hq]
  constructor
  · rw [le_max_iff]
    by_cases a : coord (count w % 3) (star p*q) ≤ drift p q/2
    · left; linarith
    · right; linarith
  · apply max_le
    · linarith [nn (count w % 3)]
    · linarith [nn (count (w ++ [g]) % 3)]

theorem sharpLower : ∃ q : Q, normSq q = 1 ∧ 0 < drift 1 q ∧
    peak [] 0 1 q = 2*drift 1 q := by
  let q : Q := ⟨1/3,2/3,0,2/3⟩
  have h : normSq q = 1 := by norm_num [q,normSq_def]
  refine ⟨q,h,?_,?_⟩
  · norm_num [q,drift]
  rw [peak,formula _ _ _ (map_one _) h,formula _ _ _ (map_one _) h]
  norm_num [q,count,sense,NativeHopfHex.sgn,coord,drift]

theorem sharpUpper : ∃ q : Q, normSq q = 1 ∧ 0 < drift 1 q ∧
    peak [] 0 1 q = 4*drift 1 q := by
  let q : Q := ⟨0,0,1,0⟩
  have h : normSq q = 1 := by norm_num [q,normSq_def]
  refine ⟨q,h,?_,?_⟩
  · norm_num [q,drift]
  rw [peak,formula _ _ _ (map_one _) h,formula _ _ _ (map_one _) h]
  norm_num [q,count,sense,NativeHopfHex.sgn,coord,drift]

#print axioms sharpLower
#print axioms sharpUpper
#print axioms bounds
end
end NativeGateBounds
