import NativePrimeStages
namespace NativePrimeRelative
open NativeHopfCycle NativeHopfRaw NativeHopfHex NativeHopfRigidity NativePrimeStages
open Quaternion Real
local notation "Q" => Quaternion ℝ
noncomputable section

def rel (g : Fin 64) (p q : Q) := star (step g p) * step g q

theorem update (g : Fin 64) (p q : Q) :
    rel g p q = H (spin (g.val%8)) (star p*q) := by
  have u : star (spin (g.val/8))*spin (g.val/8) = 1 := by
    rw [star_mul_self,unit,coe_one]
  simp only [rel,step,right,star_mul,star_star,H,mul_assoc]
  rw [← mul_assoc (star (spin (g.val/8))) (spin (g.val/8)),u,one_mul]

theorem isometry (i : ℕ) (a b : Q) :
    normSq (H (spin i) a - H (spin i) b) = normSq (a-b) := by
  rw [H,H,← sub_mul,← mul_sub,map_mul,map_mul,normSq_star,unit,one_mul,mul_one]

theorem displacement (i : ℕ) (x : ℝ) :
    normSq (H (spin i) (rot x) - rot x) = 2*sin (π*x/256)^2 := by
  have e : (H (spin i) (rot x) - rot x) * spin i = spin i * rot x - rot x * spin i := by
    rw [sub_mul,H,mul_assoc _ (star _),star_mul_self,unit,coe_one,mul_one]
  have t := congrArg normSq e
  rw [map_mul,unit,mul_one] at t
  rw [t]
  simp [normSq_def,spin,rot,sgn]
  split_ifs <;> ring

theorem gap (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    normSq (rel g (step g p) (step g (p*rot x)) - rel g p (p*rot x)) =
      2*sin (π*x/256)^2 := by
  have e : star p*p = 1 := by rw [star_mul_self,hp,coe_one]
  rw [update g (step g p)]
  change normSq (H _ (rel g p (p*rot x)) - rel g p (p*rot x)) = _
  rw [update,← mul_assoc,e,one_mul,isometry,displacement]

theorem sameRelative (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    rel g (step g p) (step g (p*rot x)) = rel g p (p*rot x) ↔
      sin (π*x/256) = 0 := by
  rw [← sub_eq_zero,← normSq_eq_zero,gap g p hp x]
  simp

theorem samePair (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    (step g (step g p),step g (step g (p*rot x))) =
      (step g p,step g (p*rot x)) ↔
    step g (step g p) = step g p ∧ sin (π*x/256) = 0 := by
  rw [Prod.mk.injEq,← sameRelative g p hp x]
  unfold rel
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,by rw [a,b]⟩
  · rintro ⟨a,b⟩
    rw [a] at b
    have u : normSq (star (step g p)) = 1 := by
      simp [step,right,map_mul,normSq_star,unit,hp]
    exact ⟨a,mul_left_cancel₀ (normSq_ne_zero.mp (by rw [u]; norm_num)) b⟩

theorem link (t : Bool) (g : Fin 64) (p : Q) (hp : normSq p = 1) (x : ℝ) :
    stage t g p x = 2 * normSq
      (rel g (step g p) (step g (p*rot x)) - rel g p (p*rot x)) := by
  rw [gap g p hp]
  obtain ⟨_,u,v⟩ := splitLoss g p hp x
  cases t <;> linarith

#print axioms sameRelative
#print axioms samePair
#print axioms link
#print axioms gap
end
end NativePrimeRelative
