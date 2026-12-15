import NativeHopfFour
import NativeGateClasses
namespace NativeGateFull
open NativeGateWord NativeHopfFour NativeHopfRigidity NativeHopfCycle Quaternion
open NativeHopfHex (spin unit)
local notation "Q" => Quaternion ℝ
noncomputable section

theorem normal (w : Word) :
    ∃ a b : Q, normSq a = 1 ∧ normSq b = 1 ∧ ∀ x, run w x = gate a b x := by
  induction w with
  | nil => exact ⟨1,1,map_one _,map_one _,fun x => by simp [run,gate]⟩
  | cons g w ih =>
    obtain ⟨a,b,u,v,t⟩ := ih
    refine ⟨a*spin (g.val/8),b*spin (g.val%8),?_,?_,?_⟩
    · rw [map_mul,u,unit,mul_one]
    · rw [map_mul,v,unit,mul_one]
    · intro x
      rw [run,t,← NativeHopfFour.compose]
      rfl

theorem extract (a b x : Q) (hb : normSq b = 1) :
    gate a b x * star (gate a b 1) = H a x := by
  simp only [gate,H,mul_one,star_mul,star_star,mul_assoc]
  rw [← mul_assoc (star b) b,star_mul_self,hb,coe_one,one_mul]

theorem three (v w : Word) :
    (run v 1 = run w 1 ∧ run v I = run w I ∧ run v J = run w J) ↔
      ∀ x, run v x = run w x := by
  refine ⟨?_,fun h => ⟨h _,h _,h _⟩⟩
  rintro ⟨h,p,q⟩
  obtain ⟨a,b,ha,hb,f⟩ := normal v
  obtain ⟨c,d,hc,hd,g⟩ := normal w
  have eq (x : Q) (e : run v x = run w x) : H a x = H c x := by
    rw [← extract a b x hb,← extract c d x hd,← f,← f,← g,← g,e,h]
  have ai : star I = -I := by ext <;> norm_num [I]
  have ne : I*J ≠ J*I := by
    intro k
    have z := congrArg (fun x : Q => x.imK) k
    norm_num [I,J] at z
  have r := (pair ha hc ai ne).mp ⟨eq I p,eq J q⟩
  intro x
  have u : normSq (run w 1) = 1 := by simp [g,gate,map_mul,normSq_star,hc,hd]
  apply mul_right_cancel₀ (show star (run w 1) ≠ 0 from
    normSq_ne_zero.mp (by rw [normSq_star,u]; norm_num))
  calc
    _ = H a x := by rw [← h,f,f,extract _ _ _ hb]
    _ = H c x := by rcases r with k|k <;> simp [k,H]
    _ = _ := by rw [g,g,extract _ _ _ hd]

theorem strict :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      NativeGateClasses.readout [0] p q = NativeGateClasses.readout [8] p q) ∧
    run [0] 1 ≠ run [8] 1 := by
  constructor
  · apply (NativeGateClasses.classify _ _).mpr
    norm_num [count,NativeGateSwitch.sense,NativeHopfHex.sgn]
  · intro h
    have e := congrArg (fun q : Q => q.re) h
    norm_num [run,step,right,spin,NativeHopfHex.sgn] at e

#print axioms strict
#print axioms three
end
end NativeGateFull
