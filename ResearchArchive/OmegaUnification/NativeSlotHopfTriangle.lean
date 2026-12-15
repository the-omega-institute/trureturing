import NativeSlotHopfComplex
namespace NativeSlotHopfTriangle
open NativeSlotHorizontal NativeSlotHopfComplex
noncomputable section
set_option maxHeartbeats 3000000

def inner3 (a b : Base) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def det3 (a b c : Base) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)+a.2.1*(b.2.2*c.1-b.1*c.2.2)+
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def triangle (a b c : Base) : ℂ :=
  ⟨(1+inner3 a b+inner3 b c+inner3 c a)/4,det3 a b c/4⟩

theorem formula (p : ℕ → Base) :
    recoverC p 2 = triangle (p 0) (p 1) (p 2) := by
  apply Complex.ext <;>
    simp only [recoverC,decode,imag,chain,plane,J,triangle,inner3,det3] <;> ring

theorem reversal (a b c : Base) :
    triangle a c b = star (triangle a b c) := by
  apply Complex.ext <;> simp [triangle,inner3,det3] <;> ring

theorem same (a b c : Base) :
    triangle a c b = triangle a b c ↔ det3 a b c = 0 := by
  rw [reversal]
  constructor
  · intro h
    have e := congrArg Complex.im h
    simp [triangle] at e
    linarith
  intro h
  apply Complex.ext <;> simp [triangle,h]

#print axioms same
#print axioms formula
#print axioms reversal
end
end NativeSlotHopfTriangle
