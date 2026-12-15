import NativeSlotRawPhase
import NativeSlotGauge
namespace NativeSlotPhaseArc
open Real NativeSlotRawPhase NativeSlotSharpRaw NativeSlotTangent NativeSlotGauge
open NativeSlotHorizontal (Y norm3)
noncomputable section

def arc (s : ℝ) : Y := (cos s,0,-sin s)
def speed (r : ℝ) : Y := (0,0,-r)

theorem observe (f : V → ℂ) (s : Stable f (4/21)) (a : Works f)
    (x : ℝ) (u : ℝ → V) (w : V) (h : u 0 = graph x)
    (d : ∀ i, HasDerivAt (fun t => u t i) (w i) 0) :
    HasDerivAt (fun t => arc (readPhase f x (u t))) (speed (rate x w)) 0 := by
  have b : readPhase f x (u 0) = 0 := by
    have j : graph x = NativeSlotOffset.data x := by
      funext i
      simp only [graph,NativeSlotOffset.data,add_comm x]
    rw [h,j]
    unfold readPhase NativeSlotAngle.phase
    simp only [forced f _ s a x]
    change arctan ((sin (6*x)*cos (6*x)-cos (6*x)*sin (6*x)) / _) = 0
    rw [mul_comm (sin (6*x)),sub_self,zero_div,arctan_zero]
  have l := response f s a x u w h d
  simpa [arc,speed,b,Function.comp_def] using
    l.cos.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk l.sin.neg)

abbrev Q := NativeSlotHorizontal.V
abbrev energy := NativeSlotHorizontal.cost
abbrev expense := NativeSlotEquivalence.cost

theorem least (q v : Q) (hq : energy q = 1) (r : ℝ) (e : J q v = speed r) :
    r^2/4 ≤ energy v ∧ (r^2/4 = energy v ↔ v = liftAt q (speed r)) := by
  have m := NativeSlotHorizontal.minimum q.1 q.2.1 q.2.2.1 q.2.2.2 hq v v rfl
  unfold NativeSlotHorizontal.horiz at m
  unfold J at e
  rw [e] at m
  have t : norm3 (speed r) = r^2 := by simp [speed,norm3]
  rw [t] at m
  refine ⟨?_,eq_comm.trans m.2⟩
  unfold energy
  rw [m.1]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem sharp (x r : ℝ) (q : Q) (hq : energy q = 1) :
    rate x (liftRate x r) = r ∧ J q (liftAt q (speed r)) = speed r ∧
    expense (liftRate x r) = 21 * energy (liftAt q (speed r)) := by
  have e := decode q hq (speed r)
  refine ⟨(realization x r).1,e,?_⟩
  unfold expense
  rw [(realization x r).2,← (least q _ hq r e).2.mpr rfl]
  ring

theorem tangentLift (q : Q) (e : H q = arc 0) (r : ℝ) :
    NativeSlotHorizontal.radial q.1 q.2.1 q.2.2.1 q.2.2.2 (liftAt q (speed r)) = 0 := by
  rcases q with ⟨a,b,c,d⟩
  have k := congrArg (fun y : Y => y.2.2) e
  simp only [H,NativeSlotVertical.hopf,arc,sin_zero,neg_zero] at k
  simp only [NativeSlotHorizontal.radial,liftAt,NativeSlotHorizontal.back,speed]
  linear_combination -r/2*k

theorem joint (x r : ℝ) (q v : Q) (w : V) (hq : energy q = 1)
    (a : rate x w = r) (b : J q v = speed r) :
    11/2*r^2 ≤ expense w + energy v ∧
    (11/2*r^2 = expense w + energy v ↔ w = liftRate x r ∧ v = liftAt q (speed r)) := by
  have i := optimal x r w a
  have j := least q v hq r b
  unfold expense
  rw [← i.2,← j.2]
  constructor
  · linarith [i.1,j.1]
  · constructor
    · intro t
      constructor <;> linarith [i.1,j.1]
    · rintro ⟨m,n⟩
      linarith

#print axioms tangentLift
#print axioms joint
#print axioms observe
#print axioms least
#print axioms sharp
end
end NativeSlotPhaseArc
