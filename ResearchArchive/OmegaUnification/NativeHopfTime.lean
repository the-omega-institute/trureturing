import NativeHopfFrame

namespace NativeHopfTime
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame
local notation "Q" => Quaternion ℝ
noncomputable section
variable {l r v : Q}

theorem compose (p q v : Q) : H (p*q) v = H p (H q v) := by
  simp only [H,star_mul,mul_assoc]

theorem transport (hl : normSq l = 1) (p q r v : Q) :
    loss (l*p*r) (l*q*r) v = loss p q (H r v) := by
  rw [loss,compose (l*q) r,compose (l*p) r,compose l q,compose l p]
  unfold H
  rw [← sub_mul,← mul_sub,map_mul,map_mul,normSq_star,hl,one_mul,mul_one]
  rfl

theorem direction (hr : normSq r = 1) (hv : v.re = 0) (hn : dot v v = 1) :
    dot (H r v) (H r v) = 1 := by
  have h : normSq v = 1 := by rw [normSq_def',hv]; unfold dot at hn; linarith
  have e : (H r v).re = 0 := by simp [H,hv]; ring
  have m : normSq (H r v) = 1 := by rw [H,map_mul,map_mul,normSq_star,hr,h,one_mul,one_mul]
  rw [normSq_def',e] at m
  unfold dot
  generalize H r v = z at *
  linarith

def delay (l r v p q : Q) := loss p q v + loss (l*p*r) (l*q*r) v

theorem sharp_time (hl : normSq l = 1) (hr : normSq r = 1)
    (hv : v.re = 0) (hn : dot v v = 1) (K : ℝ) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      K*drift p q ≤ delay l r v p q) ↔ K ≤ 4*(1-|dot v (H r v)|) := by
  simp only [delay,transport hl]
  exact sharp hn (direction hr hv hn) K

theorem left_only (hl : normSq l = 1) (hv : v.re = 0) (hn : dot v v = 1) (K : ℝ) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      K*drift p q ≤ delay l 1 v p q) ↔ K ≤ 0 := by
  rw [sharp_time hl (map_one _) hv hn]
  simp [H,hn]

theorem best (hl : normSq l = 1) (hr : normSq r = 1)
    (hv : v.re = 0) (hn : dot v v = 1) :
    (∀ p q : Q, normSq p = 1 → normSq q = 1 →
      4*drift p q ≤ delay l r v p q) ↔ dot v (H r v) = 0 := by
  rw [sharp_time hl hr hv hn,← abs_eq_zero]
  constructor <;> intro h <;> linarith [abs_nonneg (dot v (H r v))]

theorem recover (hl : normSq l = 1) (p r v : Q) :
    H (star l) (H (l*p*r) v) = H p (H r v) := by
  have e : star l * l = 1 := by rw [star_mul_self,hl,coe_one]
  rw [compose (l*p) r,compose l p,← compose (star l) l,e]
  simp [H]

theorem same_fibers (hl : normSq l = 1) (p q r v : Q) :
    (H p v = H q v ∧ H (l*p*r) v = H (l*q*r) v) ↔
    (H p v = H q v ∧ H p (H r v) = H q (H r v)) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact (recover hl p r v).symm.trans ((congrArg (H (star l)) h).trans (recover hl q r v))
  · rw [compose (l*p) r,compose (l*q) r,compose l p,compose l q,h]

#print axioms recover
#print axioms same_fibers
#print axioms transport
#print axioms sharp_time
#print axioms left_only
#print axioms best
end
end NativeHopfTime
