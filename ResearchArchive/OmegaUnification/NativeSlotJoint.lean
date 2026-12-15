import NativeSlotMargin
namespace NativeSlotJoint
open NativeSlotRational NativeSlotFiber NativeSlotOrbit NativeSlotSuffix NativeSlotMargin
open NativeSlotGate (units invariant)
noncomputable section
abbrev V := ℝ × ℝ × ℝ
def d (x y : V) := (x.1-y.1)^2+(x.2.1-y.2.1)^2+(x.2.2-y.2.2)^2
def direct (w : List Gate) := image (evalQ w)
def B (w : List Gate) (e : ℝ) := 0 < scalar r r r w + e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem gap (w v : List Gate) (h : direct w ≠ direct v) :
    2 ≤ d (direct w) (direct v) := by
  have check : ∀ p ∈ units, ∀ q ∈ units, view p ≠ view q →
      let a := view p
      let b := view q
      32 ≤ (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2 := by decide +kernel
  unfold direct at *
  rw [read,read] at h ⊢
  have j := check (state w) (invariant _) (state v) (invariant _) (fun a => h (congrArg scale a))
  generalize view (state w) = a at j ⊢
  generalize view (state v) = b' at j ⊢
  rcases a with ⟨a,b,c⟩
  rcases b' with ⟨i,k,l⟩
  simp only [scale,d] at j ⊢
  have p : (32:ℝ) ≤ ((a:ℝ)-i)^2+((b:ℝ)-k)^2+((c:ℝ)-l)^2 := by exact_mod_cast j
  linarith

def Unique (D E : ℝ) := ∀ (w v : List Gate) (x : V) (e f : ℝ),
  d (direct w) x ≤ D → d (direct v) x ≤ D → |e| ≤ E → |f| ≤ E →
  (B w e ↔ B v f) → evalQ w = evalQ v ∨ evalQ w = -evalQ v

theorem safe (D E : ℝ) (p : D < 1/2) (q : E < r) : Unique D E := by
  intro w v x e f a b c g z
  apply identify
  · change direct w = direct v
    by_contra h
    have j := gap w v h
    have l (u v x : ℝ) : (u-v)^2 ≤ 2*(u-x)^2+2*(v-x)^2 := by
      nlinarith [sq_nonneg (u+v-2*x)]
    unfold d at a b j
    linarith only [j,p,a,b,l (direct w).1 (direct v).1 x.1,
      l (direct w).2.1 (direct v).2.1 x.2.1,l (direct w).2.2 (direct v).2.2 x.2.2]
  · apply Bool.eq_iff_iff.mpr
    exact (robust w e (c.trans_lt q)).symm.trans (z.trans (robust v f (g.trans_lt q)))

theorem exactRegion (D E : ℝ) (d0 : 0 ≤ D) (e0 : 0 ≤ E) :
    Unique D E ↔ D < 1/2 ∧ E < r := by
  refine ⟨fun h => ?_,fun a => safe D E a.1 a.2⟩
  have p : 0 < r := by unfold r; positivity
  have z (w : List Gate) : B w 0 ↔ signBit (state w) = true :=
    robust w 0 (by simpa using p)
  constructor
  · by_contra! a
    have j := h [] [4] (1/2,0,-1/2) 0 0
    have x : direct [] = (1,0,0) := by norm_num [direct,image,evalQ,axisQ]
    have y : direct [4] = (0,0,-1) := by
      rw [direct,read,show view (state [4]) = (0,0,-4) by decide]
      norm_num [scale]
    have l := j (by rw [x]; norm_num [d]; linarith)
      (by rw [y]; norm_num [d]; linarith) (by simpa using e0) (by simpa using e0)
      (by rw [z,z]; decide)
    have b : direct [] = direct [4] := (complete [] [4]).mpr l []
    rw [x,y] at b
    norm_num at b
  · by_contra! a
    obtain ⟨e,m,_,k⟩ := boundary
    have j := h [] [5] (direct []) e 0
    have l := j (by simpa [d] using d0)
      (by rw [show direct [] = direct [5] from needed.1]; simpa [d] using d0)
      (m.trans_le a) (by simpa using e0) (by rw [z]; unfold B; rw [k]; norm_num; decide)
    have b : image (evalQ (63 :: [])) = image (evalQ (63 :: [5])) :=
      (complete [] [5]).mpr l [63]
    apply needed.2
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,b]

#print axioms exactRegion
#print axioms gap
#print axioms safe
end
end NativeSlotJoint
