import NativeSlotHorizontal
namespace NativeSlotGauge
open NativeSlotHorizontal NativeSlotVertical
noncomputable section

def turn (x y : ℝ) : V → V
  | (a,b,c,d) => (a*x-b*y,b*x+a*y,c*x+d*y,d*x-c*y)
def H (q : V) := hopf q.1 q.2.1 q.2.2.1 q.2.2.2
def J (q : V) := obs q.1 q.2.1 q.2.2.1 q.2.2.2
def liftAt (q : V) := back q.1 q.2.1 q.2.2.1 q.2.2.2
def phase (q r : V) :=
  (radial q.1 q.2.1 q.2.2.1 q.2.2.2 r,spin q.1 q.2.1 q.2.2.1 q.2.2.2 r)

theorem turnCost (q : V) (x y : ℝ) : cost (turn x y q) = (x^2+y^2)*cost q := by
  rcases q with ⟨a,b,c,d⟩
  simp only [cost,turn]
  ring

theorem recover (q r : V) (hq : cost q = 1) (hr : cost r = 1) (e : H q = H r) :
    turn (phase q r).1 (phase q r).2 q = r ∧ (phase q r).1^2+(phase q r).2^2 = 1 := by
  have g : turn (phase q r).1 (phase q r).2 q = r := by
    have k := congrArg (liftAt r) e
    rcases q with ⟨a,b,c,d⟩
    rcases r with ⟨u,v,w,z⟩
    simp only [cost,H,hopf,liftAt,back,Prod.mk.injEq] at hq hr k
    simp only [turn,phase,radial,spin,vertical,Prod.mk.injEq]
    exact ⟨by linear_combination k.1 + u/2*hq + u/2*hr,
      by linear_combination k.2.1 + v/2*hq + v/2*hr,
      by linear_combination k.2.2.1 + w/2*hq + w/2*hr,
      by linear_combination k.2.2.2 + z/2*hq + z/2*hr⟩
  refine ⟨g,?_⟩
  have k := congrArg cost g
  rwa [turnCost,hq,hr,mul_one] at k

variable (q p : V) (x y : ℝ) (h : x^2+y^2 = 1)
include h

theorem invariant : H (turn x y q) = H q := by
  rcases q with ⟨a,b,c,d⟩
  simp only [H,hopf,turn,Prod.mk.injEq]
  exact ⟨by linear_combination (a^2+b^2-c^2-d^2)*h,
    by linear_combination 2*(b*c+a*d)*h,by linear_combination 2*(b*d-a*c)*h⟩

theorem velocity : J (turn x y q) (turn x y p) = J q p := by
  rcases q with ⟨a,b,c,d⟩
  rcases p with ⟨u,v,w,z⟩
  simp only [J,obs,turn,Prod.mk.injEq]
  exact ⟨by linear_combination 2*(a*u+b*v-c*w-d*z)*h,
    by linear_combination 2*(v*c+b*w+u*d+a*z)*h,
    by linear_combination 2*(v*d+b*z-u*c-a*w)*h⟩

omit h in
theorem transport (s : Y) : liftAt (turn x y q) s = turn x y (liftAt q s) := by
  rcases q with ⟨a,b,c,d⟩
  rcases s with ⟨u,v,w⟩
  simp only [liftAt,turn,back,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

omit h in
theorem uniquePhase (hq : cost q = 1) : phase q (turn x y q) = (x,y) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [cost] at hq
  simp only [phase,radial,spin,vertical,turn,Prod.mk.injEq]
  exact ⟨by linear_combination x*hq,by linear_combination y*hq⟩

omit h in
theorem decode (hq : cost q = 1) (s : Y) : J q (liftAt q s) = s := by
  rcases q with ⟨a,b,c,d⟩
  rcases s with ⟨u,v,w⟩
  simp only [cost] at hq
  simp only [J,liftAt,obs,back,Prod.mk.injEq]
  exact ⟨by linear_combination u*hq,by linear_combination v*hq,by linear_combination w*hq⟩

omit h in
theorem classify (r v : V) (hq : cost q = 1) (hr : cost r = 1) (e : H q = H r) :
    J r v = J q p ↔ ∃ t : ℝ, v = slide r.1 r.2.1 r.2.2.1 r.2.2.2
      (turn (phase q r).1 (phase q r).2 p) t := by
  obtain ⟨a,b⟩ := recover q r hq hr e
  have k := velocity q p _ _ b
  rw [a] at k
  rw [← k]
  exact fiber r.1 r.2.1 r.2.2.1 r.2.2.2 hr _ _

#print axioms uniquePhase
#print axioms decode
#print axioms classify
#print axioms turnCost
#print axioms recover
#print axioms invariant
#print axioms velocity
#print axioms transport
end
end NativeSlotGauge
