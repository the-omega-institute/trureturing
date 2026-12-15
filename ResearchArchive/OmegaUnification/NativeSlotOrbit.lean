import NativeSlotFiber
namespace NativeSlotOrbit
open NativeSlotRational NativeSlotFiber
open NativeSlotGate (Q units run invariant)

def samples : List (List Gate) := [[63],[1,35],[30],[57],[43],[60],[53],[58],[37],[47],[52],[62],[55],[59],[61],[50],[7],[14],[21],[28],[35],[42],[49],[56]]
def state (w : List Gate) := run (w.map pair)
set_option maxHeartbeats 2000000 in
theorem cover : samples.map state = units ∧ ∀ w ∈ samples, w.length ≤ 2 := by decide +kernel

theorem reach (q : Q) : q ∈ units ↔ ∃ w, state w = q ∧ w.length ≤ 2 := by
  constructor
  · intro h
    rw [← cover.1,List.mem_map] at h
    obtain ⟨w,a,b⟩ := h
    exact ⟨w,b,cover.2 w a⟩
  · rintro ⟨w,rfl,_⟩
    exact invariant _

def view : Q → ℤ × ℤ × ℤ
  | (a,b,c,d) => (a*a+b*b-c*c-d*d,2*(b*c+a*d),2*(b*d-a*c))
def turn : Q → Q | (a,b,c,d) => (-b,a,d,-c)
def orbit (p : Q) := [p,turn p,turn (turn p),turn (turn (turn p))]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem table : ∀ p ∈ units, (orbit p).Nodup ∧ (∀ q ∈ orbit p, q ∈ units) ∧
    ∀ q ∈ units, (view q == view p) = (orbit p).contains q := by decide +kernel

noncomputable def scale : ℤ × ℤ × ℤ → ℝ × ℝ × ℝ
  | (a,b,c) => (a/4,b/4,c/4)

theorem faithful : Function.Injective scale := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [scale] using h

theorem read (w : List Gate) : image (evalQ w) = scale (view (state w)) := by
  rw [words]
  unfold state
  generalize run (w.map pair) = q
  rcases q with ⟨a,b,c,d⟩
  simp only [image,decode,axisQ,scale,view,Prod.mk.injEq]
  push_cast
  constructor
  · ring
  · constructor <;> ring

theorem same (w v : List Gate) :
    image (evalQ w) = image (evalQ v) ↔ state w ∈ orbit (state v) := by
  rw [read,read,faithful.eq_iff]
  have h := (table (state v) (invariant _)).2.2 (state w) (invariant _)
  simpa using congrArg (fun b => b = true) h

open scoped Quaternion
theorem rotate (p : Q) :
    decode (turn p) = decode p * (⟨0,1,0,0⟩ : ℍ[ℚ]) := by
  rcases p with ⟨a,b,c,d⟩
  apply Quaternion.ext <;> simp [turn,decode,neg_div]

theorem counts : units.Nodup ∧ units.length = 24 ∧
    (units.map view).dedup.length = 6 := by decide +kernel

#print axioms rotate
#print axioms counts
#print axioms cover
#print axioms reach
#print axioms table
#print axioms faithful
#print axioms read
#print axioms same
end NativeSlotOrbit
