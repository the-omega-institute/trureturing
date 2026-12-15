import Mathlib.Tactic
namespace NativeSlotGate
abbrev Q := ℤ × ℤ × ℤ × ℤ
def units : List Q := [(2,0,0,0),
  (-2,0,0,0),
  (0,2,0,0),
  (0,-2,0,0),
  (0,0,2,0),
  (0,0,-2,0),
  (0,0,0,2),
  (0,0,0,-2),
  (1,1,1,1),
  (1,1,1,-1),
  (1,1,-1,1),
  (1,1,-1,-1),
  (1,-1,1,1),
  (1,-1,1,-1),
  (1,-1,-1,1),
  (1,-1,-1,-1),
  (-1,1,1,1),
  (-1,1,1,-1),
  (-1,1,-1,1),
  (-1,1,-1,-1),
  (-1,-1,1,1),
  (-1,-1,1,-1),
  (-1,-1,-1,1),
  (-1,-1,-1,-1)]
def rot (i : Fin 8) : Q :=
  (1,if i.val/4 = 0 then 1 else -1,if i.val/2%2 = 0 then 1 else -1,
    if i.val%2 = 0 then 1 else -1)
def conjQ : Q → Q | (a,b,c,d) => (a,-b,-c,-d)
def mul : Q → Q → Q
  | (a,b,c,d),(w,x,y,z) =>
    (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def twice : Q → Q | (a,b,c,d) => (2*a,2*b,2*c,2*d)
def axial : Q → ℤ | (a,b,c,d) => a*a+b*b-c*c-d*d

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem closed : ∀ i : Fin 8, ∀ q ∈ units,
    (∃ p ∈ units, mul (rot i) q = twice p) ∧
    (∃ p ∈ units, mul q (conjQ (rot i)) = twice p) := by decide +kernel

theorem values : ∀ q ∈ units, axial q = 4 ∨ axial q = 0 ∨ axial q = -4 := by decide +kernel

def half : Q → Q | (a,b,c,d) => (a/2,b/2,c/2,d/2)
theorem cancel (q : Q) : half (twice q) = q := by
  rcases q with ⟨a,b,c,d⟩
  simp [half,twice]

abbrev Gate := Fin 8 × Fin 8
def step (g : Gate) (q : Q) :=
  half (mul (half (mul (rot g.1) q)) (conjQ (rot g.2)))
def run : List Gate → Q
  | [] => (2,0,0,0)
  | g :: w => step g (run w)

theorem invariant (w : List Gate) : run w ∈ units := by
  induction w with
  | nil => decide
  | cons g w ih =>
    obtain ⟨p,hp,a⟩ := (closed g.1 _ ih).1
    obtain ⟨r,hr,b⟩ := (closed g.2 _ hp).2
    rw [run,step,a,cancel,b,cancel]
    exact hr

theorem sharp (t : ℝ) :
    (∃ w, (axial (run w) : ℝ)/4 = 1-2*t) ↔ t = 0 ∨ t = 1/2 ∨ t = 1 := by
  constructor
  · rintro ⟨w,h⟩
    rcases values _ (invariant w) with a|a|a
    · left; rw [a] at h; norm_num at h; linarith
    · right; left; rw [a] at h; norm_num at h; linarith
    · right; right; rw [a] at h; norm_num at h; linarith
  · rintro (rfl|rfl|rfl)
    · exact ⟨[(0,0)],by rw [show axial (run [(0,0)]) = 4 by decide]; norm_num⟩
    · exact ⟨[(0,1)],by rw [show axial (run [(0,1)]) = 0 by decide]; norm_num⟩
    · exact ⟨[(0,6)],by rw [show axial (run [(0,6)]) = -4 by decide]; norm_num⟩

#print axioms cancel
#print axioms invariant
#print axioms sharp
#print axioms closed
#print axioms values
end NativeSlotGate
