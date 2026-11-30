/- GID: D5/S3/Analytic/GateBodyTriangle
   generality: G
   mirror-B: D5/B/S3/Analytic/GateBodyTriangle
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: compute the body increments and signed endpoint counts of Hurwitz triangles -/

import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace D5.S3.Analytic.GateBodyTriangle

abbrev H := Quaternion ℚ

private instance : DecidableEq H := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun h => Quaternion.ext _ _ h.1 h.2.1 h.2.2.1 h.2.2.2,
      fun h => h ▸ ⟨rfl,rfl,rfl,rfl⟩⟩

/-- The most significant bit gives the Hamilton i coordinate, then j and k. -/
def sign (a : Fin 8) (j : Fin 3) : ℚ := if a.val.testBit (2-j.val) then 1 else -1

def unit (a : Fin 8) : H := ⟨1/2,sign a 0/2,sign a 1/2,sign a 2/2⟩

def gate (a b : Fin 8) (q : H) := unit a * q * star (unit b)

def first (a b : Fin 8) : H := gate a b 1
def second (a b : Fin 8) : H := gate a b (first a b)
def hamming (a b : Fin 8) : ℕ :=
  (List.finRange 3).countP fun j => decide (sign a j ≠ sign b j)

/-- The body-frame increment from p to q is the Hamilton quaternion p̄ q. -/
def body (p q : H) := star p * q

def imag (p : H) : H := ⟨0,p.imI,p.imJ,p.imK⟩

def pure (x y z : ℚ) : H := ⟨0,x,y,z⟩

def axis (j : Fin 3) (s : ℚ) : H :=
  match j.val with | 0 => pure s 0 0 | 1 => pure 0 s 0 | _ => pure 0 0 s

theorem equal_edge_real_parts (a b : Fin 8) :
    let u := first a b
    let v := second a b
    let c : ℚ := 1-(hamming a b:ℚ)/2
    (body 1 u).re = c ∧ (body u v).re = c ∧ (body v 1).re = c := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem sum_body_imaginary (a b : Fin 8) :
    let u := first a b
    let v := second a b
    let k : ℚ := -(hamming a b:ℚ)/2
    imag (body 1 u) + imag (body u v) + imag (body v 1) =
      pure (k*sign b 0) (k*sign b 1) (k*sign b 2) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem orthogonal_endpoint (a b : Fin 8) (h : hamming a b = 2) :
    ∃! j : Fin 3, second a b = axis j (sign b j) := by
  revert h
  unfold ExistsUnique
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- The number of left addresses on the orthogonal layer with the given right address and axis. -/
def axisCount (b : Fin 8) (j : Fin 3) : ℕ :=
  (List.finRange 8).countP fun a =>
    decide (hamming a b = 2 ∧ second a b = axis j (sign b j))

theorem one_per_right_axis (b : Fin 8) (j : Fin 3) : axisCount b j = 1 := by
  fin_cases b <;> fin_cases j <;> decide +kernel

def signedCount (j : Fin 3) (s : ℚ) : ℕ :=
  ((List.finRange 8).flatMap fun b => (List.finRange 8).map fun a => (a,b)).countP
    fun (a,b) => decide (hamming a b = 2 ∧ second a b = axis j s)

theorem signed_axis_counts (j : Fin 3) : signedCount j 1 = 4 ∧ signedCount j (-1) = 4 := by
  fin_cases j <;> decide +kernel

end D5.S3.Analytic.GateBodyTriangle
