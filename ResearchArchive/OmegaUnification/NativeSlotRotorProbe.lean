import Mathlib.Tactic
namespace NativeSlotRotorProbe

structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def mul (x y : Q) : Q :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,
   x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩

def sign (n : ℕ) : ℤ := if n%2 = 0 then 1 else -1
def rotor (n : ℕ) : Q := ⟨1,sign n,sign (n/2),sign (n/4)⟩
def star (x : Q) : Q := ⟨x.a,-x.b,-x.c,-x.d⟩
def probe : Q := ⟨30,30,17,4⟩
def out (i : Fin 64) := mul (mul (rotor (i.val/8)) probe) (star (rotor (i.val%8)))
def dot (x y : Q) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def score (i j : Fin 64) := (dot (out i) (out j)).natAbs

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem norm : ∀ i, dot (out i) (out i) = 33680 := by decide +kernel
theorem bound : ∀ i j, i ≠ j → score i j ≤ 30984 := by decide +kernel
theorem sharp : score 1 32 = 30984 := by decide +kernel

noncomputable def overlap (i j : Fin 64) : ℝ := (score i j : ℝ)/33680

theorem threshold (i j : Fin 64) (h : i ≠ j) : overlap i j < 23/25 := by
  have b : (score i j : ℝ) ≤ 30984 := by exact_mod_cast bound i j h
  unfold overlap
  linarith

theorem decode (i : Fin 64) (z : Fin 64 → ℝ)
    (h : ∀ j, |z j - overlap i j| < 1348/33680) :
    ∀ j, i ≠ j → z j < z i := by
  intro j ne
  have b : (score i j : ℝ) ≤ 30984 := by exact_mod_cast bound i j ne
  have e : score i i = 33680 := by unfold score; rw [norm]; rfl
  have a := (abs_lt.mp (h i)).1
  have c := (abs_lt.mp (h j)).2
  unfold overlap at a c
  rw [e] at a
  norm_num at a
  linarith

#print axioms threshold
#print axioms decode
#print axioms bound
#print axioms norm
#print axioms sharp
end NativeSlotRotorProbe
