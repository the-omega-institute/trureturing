import NativeGateLevels
namespace NativeGateDelay
open NativeGateWord NativeGateLevels NativeGateFull NativeHopfFour NativeHopfCycle
open NativeHopfRigidity NativeHopfStability Quaternion
open NativeHopfHex (unit spin sgn)
local notation "Q" => Quaternion ℝ
noncomputable section

theorem probe (g : Fin 64) (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (h : H p first = H q first) (k : H (step g p) first = H (step g q) first) :
    q = p ∨ q = -p := by
  have ai : star first = -first := by ext <;> norm_num [first,axis]
  have ne : first * H (right g) first ≠ H (right g) first * first := by
    unfold right
    generalize g.val % 8 = i
    unfold spin sgn
    split_ifs <;> intro e <;>
      have j := congrArg (fun z : Q => z.imJ) e <;>
      have l := congrArg (fun z : Q => z.imK) e <;>
      first | solve | norm_num [first,axis,H] at j
            | solve | norm_num [first,axis,H] at l
  have e := congrArg (H (star (spin (g.val/8)))) k
  unfold step at e
  rw [NativeHopfTime.recover (unit _),NativeHopfTime.recover (unit _)] at e
  exact (pair hp hq ai ne).mp ⟨h,e⟩

theorem delayed (v w : Word) (g : Fin 64) :
    (projected v w ∧ H (step g (run v 1)) first = H (step g (run w 1)) first) ↔
    (full v w ∨ ∀ x, run w x = -run v x) := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨a,b,ha,hb,f⟩ := normal v
    obtain ⟨c,d,hc,hd,j⟩ := normal w
    have m : normSq (run v 1) = 1 := by simp [f,gate,map_mul,normSq_star,ha,hb]
    have n : normSq (run w 1) = 1 := by simp [j,gate,map_mul,normSq_star,hc,hd]
    have r : c = a ∨ c = -a := by
      have y := (oneTwo a b c d 1 1 ha hb hc hd (map_one _) (map_one _)).mp (by
        intro x
        have t := (h x).symm
        rw [j,f] at t
        simpa only [gate,one_mul,star_one,mul_one,first,axis,I] using t)
      simpa using y.1
    have t (x : Q) : run w x * star (run w 1) = run v x * star (run v 1) := by
      rw [j,j,f,f,extract _ _ _ hd,extract _ _ _ hb]
      rcases r with u|u <;> simp [u,H]
    have z : star (run v 1) ≠ 0 := normSq_ne_zero.mp (by rw [normSq_star,m]; norm_num)
    rcases probe g _ _ m n (h 1) k with u|u
    · left
      intro x
      apply mul_right_cancel₀ z
      simpa only [u] using (t x).symm
    · right
      intro x
      apply mul_right_cancel₀ z
      have e := t x
      rw [u,star_neg,mul_neg] at e
      rw [neg_mul]
      exact neg_eq_iff_eq_neg.mp e
  · rintro (h|h)
    · exact ⟨(forget v w).1 h,by rw [h 1]⟩
    · constructor
      · intro x
        simp [h,H]
      · simp [h,step,H]

#print axioms probe
#print axioms delayed
end
end NativeGateDelay
