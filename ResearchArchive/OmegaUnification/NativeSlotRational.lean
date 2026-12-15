import NativeSlotGate
import Mathlib.Algebra.Quaternion
open scoped Quaternion
namespace NativeSlotRational
-- Definitions from trureturing 17f9291b38539eee5027e60fa1c88079a7a7191f
-- HurwitzChiralParity, NativeCyclicSpinObstruction, HurwitzGateRelation.
def doubledRotor (i j k : Bool) : ℍ[ℤ] :=
  ⟨1, if i then 1 else -1, if j then 1 else -1, if k then 1 else -1⟩

def twoSided (a b : ℍ[ℚ]) (q : ℍ[ℚ]) : ℍ[ℚ] := a * q * star b

abbrev Spin := Fin 8
abbrev Gate := Fin 64

/-- The left factor is the outer index of the author's ordered product. -/
def left (g : Gate) : Spin := ⟨g.val / 8, Nat.div_lt_of_lt_mul g.isLt⟩

/-- The right factor is the inner index of the author's ordered product. -/
def right (g : Gate) : Spin := ⟨g.val % 8, Nat.mod_lt _ (by decide)⟩

/-- Positive signs precede negative signs, with the last sign varying fastest. -/
def rotor (u : Spin) : ℍ[ℚ] :=
  let v := doubledRotor (u.val / 4 == 0) (u.val / 2 % 2 == 0) (u.val % 2 == 0)
  ⟨(v.re : ℚ) / 2, (v.imI : ℚ) / 2, (v.imJ : ℚ) / 2, (v.imK : ℚ) / 2⟩

/-- The signed bilateral action on the full rational quaternion space. -/
def action (g : Gate) : ℍ[ℚ] → ℍ[ℚ] :=
  twoSided (rotor (left g)) (rotor (right g))


open NativeSlotGate (Q rot mul half twice conjQ units)

def decode : Q → ℍ[ℚ] | (a,b,c,d) => ⟨a/2,b/2,c/2,d/2⟩
theorem product (p q r : Q) (h : mul p q = twice r) :
    decode p * decode q = decode r := by
  rcases p with ⟨a₁,b₁,c₁,d₁⟩
  rcases q with ⟨a₂,b₂,c₂,d₂⟩
  rcases r with ⟨a₃,b₃,c₃,d₃⟩
  simp only [mul,twice,Prod.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  have A := congrArg (Int.cast : ℤ → ℚ) a
  have B := congrArg (Int.cast : ℤ → ℚ) b
  have C := congrArg (Int.cast : ℤ → ℚ) c
  have D := congrArg (Int.cast : ℤ → ℚ) d
  push_cast at A B C D
  apply Quaternion.ext <;> simp only [decode,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul] <;> linarith

theorem spin (i : Spin) : decode (rot i) = rotor i := by
  fin_cases i <;> rfl

theorem conjugate (q : Q) : decode (conjQ q) = star (decode q) := by
  rcases q with ⟨a,b,c,d⟩
  apply Quaternion.ext <;> simp [decode,conjQ,neg_div]

def pair (g : Gate) := (left g,right g)
theorem single (g : Gate) (q : Q) (h : q ∈ units) :
    decode (NativeSlotGate.step (pair g) q) = action g (decode q) := by
  obtain ⟨p,hp,a⟩ := (NativeSlotGate.closed (left g) q h).1
  obtain ⟨r,_,b⟩ := (NativeSlotGate.closed (right g) p hp).2
  simp only [NativeSlotGate.step,pair,a,NativeSlotGate.cancel,b]
  rw [← product _ _ _ b,← product _ _ _ a,conjugate,spin,spin]
  rfl

def evalQ : List Gate → ℍ[ℚ]
  | [] => 1
  | g :: w => action g (evalQ w)

theorem words (w : List Gate) : evalQ w = decode (NativeSlotGate.run (w.map pair)) := by
  induction w with
  | nil => apply Quaternion.ext <;> norm_num [evalQ,NativeSlotGate.run,decode]
  | cons g w ih =>
    rw [evalQ,ih,List.map_cons,NativeSlotGate.run,single _ _ (NativeSlotGate.invariant _)]

def axisQ (q : ℍ[ℚ]) : ℚ := q.re^2 + q.imI^2 - q.imJ^2 - q.imK^2

theorem readout (w : List Gate) :
    (axisQ (evalQ w) : ℝ) = (NativeSlotGate.axial (NativeSlotGate.run (w.map pair)) : ℝ)/4 := by
  rw [words]
  generalize NativeSlotGate.run (w.map pair) = q
  rcases q with ⟨a,b,c,d⟩
  simp only [axisQ,decode,NativeSlotGate.axial]
  push_cast
  ring

theorem endpoint (t : ℝ) :
    (∃ w : List Gate, (axisQ (evalQ w) : ℝ) = 1-2*t) ↔ t = 0 ∨ t = 1/2 ∨ t = 1 := by
  constructor
  · rintro ⟨w,h⟩
    rw [readout] at h
    exact (NativeSlotGate.sharp t).mp ⟨_,h⟩
  · rintro (rfl|rfl|rfl)
    · refine ⟨[0],?_⟩
      rw [readout,show NativeSlotGate.axial (NativeSlotGate.run ([(0 : Gate)].map pair)) = 4 by decide]
      norm_num
    · refine ⟨[1],?_⟩
      rw [readout,show NativeSlotGate.axial (NativeSlotGate.run ([(1 : Gate)].map pair)) = 0 by decide]
      norm_num
    · refine ⟨[6],?_⟩
      rw [readout,show NativeSlotGate.axial (NativeSlotGate.run ([(6 : Gate)].map pair)) = -4 by decide]
      norm_num

#print axioms readout
#print axioms endpoint
#print axioms product
#print axioms spin
#print axioms conjugate
#print axioms single
#print axioms words
end NativeSlotRational
