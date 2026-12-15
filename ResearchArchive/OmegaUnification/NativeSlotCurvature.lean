import NativeSlotEventual
namespace NativeSlotCurvature
open Real NativeSlotFinitePrime NativeSlotHeightLaw NativeSlotCycle
open NativeSlotFiniteProbe NativeSlotInterior NativeSlotDirect NativeSlotRobustHit
noncomputable section
set_option maxHeartbeats 4000000

def bend (t x : ℝ) := value (x+t) - 2*value x + value (x-t)

theorem paired (rh : RiemannHypothesis) (x h t : ℝ) (p : 0 < x-t)
    (q : 0 < h) (pt : 0 < t)
    (dec : ∀ a b : ℝ, x ≤ a → a < b → b ≤ x+17*h → bend t b < bend t a) :
    0 < full (x+t) h - 2*full x h + full (x-t) h := by
  rw [full_eq rh _ _ (by linarith) q.le,full_eq rh x _ (by linarith) q.le,
    full_eq rh (x-t) _ p q.le]
  have eq : slots (x+t) h - 2*slots x h + slots (x-t) h =
      (∑ i : Fin 18, bend t (x+i.val*h)*alt i)/18 := by
    unfold slots
    rw [← mul_div_assoc,← sub_div,← add_div,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold bend
    rw [show x+t+i.val*h = x+i.val*h+t by ring, show x-t+i.val*h = x+i.val*h-t by ring]
    ring
  rw [eq]
  apply div_pos _ (by norm_num)
  norm_num [Fin.sum_univ_succ,alt]
  have d0 := dec (x+0*h) (x+1*h) (by linarith) (by linarith) (by linarith)
  have d1 := dec (x+2*h) (x+3*h) (by linarith) (by linarith) (by linarith)
  have d2 := dec (x+4*h) (x+5*h) (by linarith) (by linarith) (by linarith)
  have d3 := dec (x+6*h) (x+7*h) (by linarith) (by linarith) (by linarith)
  have d4 := dec (x+8*h) (x+9*h) (by linarith) (by linarith) (by linarith)
  have d5 := dec (x+10*h) (x+11*h) (by linarith) (by linarith) (by linarith)
  have d6 := dec (x+12*h) (x+13*h) (by linarith) (by linarith) (by linarith)
  have d7 := dec (x+14*h) (x+15*h) (by linarith) (by linarith) (by linarith)
  have d8 := dec (x+16*h) (x+17*h) (by linarith) (by linarith) (by linarith)
  norm_num at d0
  linarith

theorem positive (rh : RiemannHypothesis) (y h t : ℝ)
    (p : 0 < y-2*t) (q : t < h) (pt : 0 < t)
    (dec : ∀ a b : ℝ, y-t ≤ a → a < b → b ≤ y+t+17*(h+t) → bend t b < bend t a) :
    0 < test 1 (probe y h t) := by
  have a := paired rh (y-t) (h+t) t (by linarith) (by linarith) pt
    (fun x z l m n => dec x z l m (by linarith))
  have b := paired rh (y+t) (h-t) t (by linarith) (by linarith) pt
    (fun x z l m n => dec x z (by linarith) m (by linarith))
  rw [sub_add_cancel,show y-t-t = y-2*t by ring] at a
  rw [add_sub_cancel_right,show y+t+t = y+2*t by ring] at b
  norm_num [test,delta,extend,NativeSlotRawProbe.identity,traceAt]
  field_simp
  simp only [mul_comm t (2:ℝ),← sub_eq_add_neg]
  linarith

#print axioms positive
end
end NativeSlotCurvature
