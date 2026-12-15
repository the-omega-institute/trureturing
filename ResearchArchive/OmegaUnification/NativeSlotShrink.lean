import NativeSlotArcExact
namespace NativeSlotShrink
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotJoint NativeSlotSearch
open NativeSlotArcExact NativeSlotArcCover NativeSlotTwoBits

def adjust (x : R) : R :=
  if 1/2 ≤ x.1^2+x.2.1^2+x.2.2^2 then (2/3*x.1,2/3*x.2.1,2/3*x.2.2) else x
def send (x : R) := encode (adjust x)
def recv (x : R) := decodeWord (adjust x)
def works (x : R) (w : W) :=
  let v := recv x (send x w)
  evalQ w = evalQ v ∨ evalQ w = -evalQ v

noncomputable def energy (x : V) := x.1^2+x.2.1^2+x.2.2^2
noncomputable def shrink (x : V) : V := (2/3*x.1,2/3*x.2.1,2/3*x.2.2)

theorem unit (w : W) : energy (direct w) = 1 := by
  have check : ∀ q ∈ NativeSlotGate.units, let v := view q
    v.1^2+v.2.1^2+v.2.2^2 = 16 := by decide +kernel
  rw [direct,NativeSlotOrbit.read]
  have h := check (state w) (NativeSlotGate.invariant _)
  generalize view (state w) = v at h ⊢
  rcases v with ⟨a,b,c⟩
  simp only [energy,scale] at h ⊢
  have j : (a:ℝ)^2+(b:ℝ)^2+(c:ℝ)^2 = 16 := by exact_mod_cast h
  linarith

theorem identity (u x : V) :
    d u (shrink x) = 2/3*d u x + energy u/3 - 2/9*energy x := by
  simp only [shrink,d,energy]
  ring

theorem adjustEq (x : R) :
    embed (adjust x) = if 1/2 ≤ energy (embed x) then shrink (embed x) else embed x := by
  have e : (1/2 ≤ energy (embed x)) ↔ (1/2 ≤ x.1^2+x.2.1^2+x.2.2^2) := by
    simp only [energy,embed]
    norm_cast
    rw [show (1:ℝ)/2 = ↑((1:ℚ)/2) by norm_num, Rat.cast_le]
  unfold adjust
  split <;> rename_i h
  · rw [ite_eq_left (e.mpr h)]
    simp [embed,shrink]
  · rw [ite_eq_right (mt e.mp h)]

theorem retained (w : W) (x : R) (h : d (direct w) (embed x) < 2/3) : works x w := by
  apply decodeOK (adjust x) w
  rw [adjustEq]
  split
  · rw [identity,unit]
    linarith
  · exact h

theorem improve (u v x : V) (a : energy u = 1) (b : energy v = 1)
    (p : d u v ≤ 2-Real.sqrt 2) (q : d v x ≤ (3/20)^2) :
    1/2 ≤ energy x ∧ d u (shrink x) < 2/3 := by
  have k (i j : ℝ) : i^2 ≤ 3/2*j^2+3*(i-j)^2 := by
    linarith only [sq_nonneg (2*i-3*j)]
  have l (i j m : ℝ) : (i-2/3*m)^2 ≤ 8/7*(i-2/3*j)^2+32/9*(j-m)^2 := by
    linarith only [sq_nonneg (3*i-2*j-14*(j-m))]
  have z : d u (shrink v) < 51/100 := by
    rw [identity,a,b]
    have r : (141:ℝ)/100 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  simp only [energy,shrink,d] at b q z ⊢
  constructor
  · linarith only [b,q,k v.1 x.1,k v.2.1 x.2.1,k v.2.2 x.2.2]
  · linarith only [z,q,l u.1 v.1 x.1,l u.2.1 v.2.1 x.2.1,l u.2.2 v.2.2 x.2.2]

theorem arcGuarantee (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w : W, w.length ≤ 1 ∧ d (direct w) (arc t) ≤ 2-Real.sqrt 2 ∧
      ∀ x : R, d (arc t) (embed x) ≤ (3/20)^2 → works x w := by
  obtain ⟨w,k,p⟩ := upper t ht
  refine ⟨w,k,p,?_⟩
  intro x q
  have b : energy (arc t) = 1 := by
    rw [energy,show (arc t).2.1 = 0 by rfl]
    simpa using (circle t ht).1
  obtain ⟨h,j⟩ := improve _ _ _ (unit w) b p q
  apply decodeOK (adjust x) w
  rw [adjustEq,ite_eq_left h]
  exact j

theorem repaired : works (75434448/100000000,0,-68754028/100000000) [2] := by
  have j : recv (75434448/100000000,0,-68754028/100000000)
      (send (75434448/100000000,0,-68754028/100000000) [2]) = [55] := by decide +kernel
  unfold works
  rw [j]
  left
  rw [words,words]
  exact congrArg decode (by decide +kernel)

#print axioms repaired
#print axioms unit
#print axioms identity
#print axioms adjustEq
#print axioms retained
#print axioms improve
#print axioms arcGuarantee
#eval recv (75434448/100000000,0,-68754028/100000000)
  (send (75434448/100000000,0,-68754028/100000000) [2])
end NativeSlotShrink
