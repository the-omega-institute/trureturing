import NativeSlotGauge
namespace NativeSlotCircle
open NativeSlotHorizontal NativeSlotGauge
noncomputable section

def pick (x y : ℝ) : V := ((1+x)/2,y/2,y/2,(x-1)/2)
def chord (p q : V) := cost (p-q)
def SectionAt (f : ℝ → ℝ → V) := ∀ x y : ℝ, x^2+y^2 = 1 →
  cost (f x y) = 1 ∧ H (f x y) = (x,0,-y)
def Bound (f : ℝ → ℝ → V) (K : ℝ) := ∀ x y u v : ℝ,
  x^2+y^2 = 1 → u^2+v^2 = 1 →
  chord (f x y) (f u v) ≤ K*((x-u)^2+(y-v)^2)

theorem exactMap (x y : ℝ) :
    cost (pick x y) = (1+x^2+y^2)/2 ∧
    H (pick x y) = (x,(x^2+y^2-1)/2,-y) := by
  simp only [cost,pick,H,NativeSlotVertical.hopf,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem sectionPick : SectionAt pick := by
  intro x y h
  rw [(exactMap x y).1,(exactMap x y).2,add_assoc,h]
  norm_num

theorem scale (x y u v : ℝ) :
    chord (pick x y) (pick u v) = ((x-u)^2+(y-v)^2)/2 := by
  simp only [chord,cost,pick,Prod.fst_sub,Prod.snd_sub]
  ring

theorem poles (f : ℝ → ℝ → V) (h : SectionAt f) :
    chord (f 1 0) (f (-1) 0) = 2 := by
  obtain ⟨a,b⟩ := h 1 0 (by norm_num)
  obtain ⟨c,d⟩ := h (-1) 0 (by norm_num)
  have i := congrArg Prod.fst b
  have j := congrArg Prod.fst d
  generalize f 1 0 = p at a i ⊢
  generalize f (-1) 0 = q at c j ⊢
  rcases p with ⟨u,v,w,z⟩
  rcases q with ⟨r,s,t,l⟩
  simp only [cost,H,NativeSlotVertical.hopf] at a c i j
  have hw : w = 0 := by nlinarith [sq_nonneg z]
  have hz : z = 0 := by nlinarith [sq_nonneg w]
  have hr : r = 0 := by nlinarith [sq_nonneg s]
  have hs : s = 0 := by nlinarith [sq_nonneg r]
  subst w z r s
  simp only [chord,cost,Prod.fst_sub,Prod.snd_sub]
  linear_combination a+c

theorem sharp : IsLeast {K : ℝ | ∃ f, SectionAt f ∧ Bound f K} (1/2) := by
  constructor
  · refine ⟨pick,sectionPick,?_⟩
    intro x y u v _ _
    rw [scale]
    exact le_of_eq (by ring)
  · rintro k ⟨f,h,b⟩
    have j := b 1 0 (-1) 0 (by norm_num) (by norm_num)
    rw [poles f h] at j
    linarith

def vel (x y r : ℝ) : V := (-y*r/2,x*r/2,x*r/2,-y*r/2)

theorem motion (x y r : ℝ) (h : x^2+y^2 = 1) :
    J (pick x y) (vel x y r) = (-y*r,0,-x*r) ∧
    cost (vel x y r) = r^2/2 ∧
    cost (liftAt (pick x y) (-y*r,0,-x*r)) = r^2/4 := by
  simp only [J,pick,vel,obs,cost,liftAt,back,Prod.mk.injEq]
  refine ⟨⟨by ring,by ring,by ring⟩,?_,?_⟩
  · linear_combination r^2/2*h
  · linear_combination (x^2+y^2+2)*r^2/8*h

#print axioms motion
#print axioms exactMap
#print axioms sectionPick
#print axioms scale
#print axioms poles
#print axioms sharp
end
end NativeSlotCircle
