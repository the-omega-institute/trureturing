import NativeSlotShrink
namespace NativeSlotPlane
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotJoint NativeSlotSearch
open NativeSlotArcExact NativeSlotArcCover NativeSlotTwoBits NativeSlotShrink

def snap (a : ℚ) : ℚ := if 0 < a then 1/2 else -1/2
def plane (x : R) : R := (snap x.1,0,snap x.2.2)
def prep (x : R) := if near x [8] || near x [11] then x else plane x
def send2 (x : R) := encode (prep x)
def recv2 (x : R) := decodeWord (prep x)
def good (x : R) (w : W) :=
  let v := recv2 x (send2 x w)
  evalQ w = evalQ v ∨ evalQ w = -evalQ v

theorem poles : direct [8] = (0,-1,0) ∧ direct [11] = (0,1,0) := by
  simp only [direct,NativeSlotOrbit.read,show view (state [8]) = (0,-4,0) by decide,
    show view (state [11]) = (0,4,0) by decide]
  norm_num [scale]

theorem axes (w : W) :
    direct w = (1,0,0) ∨ direct w = (-1,0,0) ∨ direct w = (0,0,1) ∨
    direct w = (0,0,-1) ∨ direct w = direct [8] ∨ direct w = direct [11] := by
  have check : ∀ q ∈ NativeSlotGate.units,
      view q = (4,0,0) ∨ view q = (-4,0,0) ∨ view q = (0,4,0) ∨
      view q = (0,-4,0) ∨ view q = (0,0,4) ∨ view q = (0,0,-4) := by decide +kernel
  rw [poles.1,poles.2,direct,NativeSlotOrbit.read]
  rcases check (state w) (NativeSlotGate.invariant _) with e|e|e|e|e|e <;>
    rw [e] <;> norm_num [scale]

noncomputable def dot (u v : V) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

theorem planar (x : R) (w : W) (a : 0 < dot (direct w) (embed x))
    (b : direct w ≠ direct [8]) (c : direct w ≠ direct [11]) :
    d (direct w) (embed (plane x)) < 2/3 := by
  rcases axes w with e|e|e|e|e|e
  all_goals try exact (b e).elim
  all_goals try exact (c e).elim
  all_goals
    rw [e] at a ⊢
    norm_num [dot,embed] at a
    simp only [plane,embed,snap,d]
    split_ifs <;> norm_num <;> linarith

theorem retained (x : R) (w : W) (h : d (direct w) (embed x) < 2/3) : good x w := by
  apply decodeOK (prep x) w
  unfold prep
  split
  · exact h
  rename_i n
  simp only [Bool.or_eq_true,test,not_or] at n
  apply planar
  · have j := unit w
    have k : 0 ≤ energy (embed x) := by unfold energy; positivity
    unfold energy at j k
    unfold dot
    unfold d at h
    linarith
  · exact fun e => n.1 (e ▸ h)
  · exact fun e => n.2 (e ▸ h)

theorem exclude (u v x : V) (h : d u v = 2) (q : d v x ≤ (59/100)^2) :
    ¬ d u x < 2/3 := by
  have l (a b c : ℝ) : (a-b)^2 ≤ 7/4*(a-c)^2+7/3*(b-c)^2 := by
    linarith only [sq_nonneg (3*(a-c)+4*(b-c))]
  unfold d at *
  linarith only [h,q,l u.1 v.1 x.1,l u.2.1 v.2.1 x.2.1,l u.2.2 v.2.2 x.2.2]

theorem direction (u v x : V) (b : energy v = 1)
    (p : d u v ≤ 2-Real.sqrt 2) (q : d v x ≤ (59/100)^2) : 0 < dot u x := by
  have k (i j l : ℝ) : 2*i*(j-l) ≤ i^2+(j-l)^2 := by nlinarith [sq_nonneg (i-(j-l))]
  have r : (14:ℝ)/10 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold energy at *
  unfold dot
  unfold d at *
  linarith only [b,p,q,r,k u.1 v.1 x.1,k u.2.1 v.2.1 x.2.1,k u.2.2 v.2.2 x.2.2]

theorem arcSafe (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (w : W)
    (p : d (direct w) (arc t) ≤ 2-Real.sqrt 2)
    (x : R) (q : d (arc t) (embed x) ≤ (59/100)^2) : good x w := by
  have h := (circle t ht).1
  have z : (arc t).2.1 = 0 := rfl
  have a : d (direct [8]) (arc t) = 2 := by rw [poles.1]; simp only [d,z]; linarith
  have b : d (direct [11]) (arc t) = 2 := by rw [poles.2]; simp only [d,z]; linarith
  have c : energy (arc t) = 1 := by simp only [energy,z]; linarith
  apply decodeOK (prep x) w
  have m : prep x = plane x := by
    unfold prep
    apply ite_eq_right
    simp only [Bool.or_eq_true,test,not_or]
    exact ⟨exclude _ _ _ a q,exclude _ _ _ b q⟩
  rw [m]
  apply planar _ _ (direction _ _ _ c p q)
  · intro e; rw [e,a] at p; linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  · intro e; rw [e,b] at p; linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]

theorem cover (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : W, w.length ≤ 1 ∧ d (direct w) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) ≤ (59/100)^2 → good x w := by
  obtain ⟨w,l,p⟩ := upper t ht
  exact ⟨w,l,p,arcSafe t ht w p⟩

#print axioms exclude
#print axioms direction
#print axioms arcSafe
#print axioms cover
theorem sampleOK : good (1/2,1/2,-1/2) [2] := by
  have j : recv2 (1/2,1/2,-1/2) (send2 (1/2,1/2,-1/2) [2]) = [55] := by decide +kernel
  unfold good
  rw [j]
  left
  rw [words,words]
  exact congrArg decode (by decide +kernel)

#print axioms sampleOK
#eval recv2 (1/2,1/2,-1/2) (send2 (1/2,1/2,-1/2) [2])
#print axioms axes
#print axioms poles
#print axioms planar
#print axioms retained
end NativeSlotPlane
