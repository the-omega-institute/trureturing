/- GID: D5/S3/Analytic/BilateralHurwitzHopf
   generality: G
   mirror-B: D5/B/S3/Analytic/BilateralHurwitzHopf
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: classify the Hopf readings of bilateral order-three Hurwitz gates -/

import Mathlib.Algebra.Quaternion

namespace D5.S3.Analytic.BilateralHurwitzHopf

/-- Signs of a body diagonal in the fixed Hamilton basis. -/
inductive Octant where
  | ppp | ppn | pnp | pnn | npp | npn | nnp | nnn
  deriving DecidableEq

abbrev H := Quaternion ℚ

def unit : Octant → H
  | .ppp => ⟨1/2, 1/2, 1/2, 1/2⟩
  | .ppn => ⟨1/2, 1/2, 1/2, -1/2⟩
  | .pnp => ⟨1/2, 1/2, -1/2, 1/2⟩
  | .pnn => ⟨1/2, 1/2, -1/2, -1/2⟩
  | .npp => ⟨1/2, -1/2, 1/2, 1/2⟩
  | .npn => ⟨1/2, -1/2, 1/2, -1/2⟩
  | .nnp => ⟨1/2, -1/2, -1/2, 1/2⟩
  | .nnn => ⟨1/2, -1/2, -1/2, -1/2⟩

def opposite : Octant → Octant
  | .ppp => .nnn | .ppn => .nnp | .pnp => .npn | .pnn => .npp
  | .npp => .pnn | .npn => .pnp | .nnp => .ppn | .nnn => .ppp

def wrap {R : Type*} [CommRing R] (a b q : Quaternion R) : Quaternion R := a * q * b

def gate (a b : Octant) (q : H) : H := wrap (unit a) (star (unit b)) q

private instance : DecidableEq H := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun h => Quaternion.ext _ _ h.1 h.2.1 h.2.2.1 h.2.2.2,
     fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

theorem wrap_comp {R : Type*} [CommRing R] (a b c d q : Quaternion R) :
    wrap a b (wrap c d q) = wrap (a*c) (d*b) q := by simp only [wrap, mul_assoc]

private theorem unit_square (a : Octant) :
    unit a * unit a = -unit (opposite a) := by cases a <;> decide +kernel

private theorem unit_inverse (a : Octant) :
    unit (opposite a) * unit a = 1 := by cases a <;> decide +kernel

private theorem unit_star (a : Octant) : star (unit a) = unit (opposite a) := by
  cases a <;> decide +kernel

private theorem opposite_twice (a : Octant) : opposite (opposite a) = a := by
  cases a <;> rfl

theorem gate_square (a b : Octant) (q : H) :
    gate a b (gate a b q) = gate (opposite a) (opposite b) q := by
  unfold gate
  rw [wrap_comp, unit_square, unit_star b, unit_square, unit_star (opposite b)]
  simp [wrap]

theorem gate_cube (a b : Octant) (q : H) :
    gate a b (gate a b (gate a b q)) = q := by
  rw [gate_square]
  unfold gate
  rw [wrap_comp, unit_star b, unit_star (opposite b), opposite_twice,
      unit_inverse, unit_inverse]
  simp [wrap]

def first (a b : Octant) := gate a b 1
def second (a b : Octant) := gate a b (first a b)
def dot (q r : H) := q.re * r.re + q.imI * r.imI + q.imJ * r.imJ + q.imK * r.imK
def pureI : H := ⟨0,1,0,0⟩
def hopf (q : H) := q * pureI * star q

def differences (a b : Octant) : Nat :=
  (if (unit a).imI = (unit b).imI then 0 else 1) +
  (if (unit a).imJ = (unit b).imJ then 0 else 1) +
  (if (unit a).imK = (unit b).imK then 0 else 1)

theorem orthogonal_iff (a b : Octant) :
    (dot 1 (first a b) = 0 ∧ dot 1 (second a b) = 0 ∧
      dot (first a b) (second a b) = 0) ↔ differences a b = 2 := by
  cases a <;> cases b <;> decide +kernel

theorem hopf_class (a b : Octant) : differences a b = 2 →
    ((hopf (second a b) = hopf (first a b) ↔ (unit a).imI = (unit b).imI) ∧
     (hopf (second a b) = -hopf (first a b) ↔ (unit a).imI ≠ (unit b).imI)) := by
  cases a <;> cases b <;> decide +kernel

def allOctants : List Octant := [.ppp, .ppn, .pnp, .pnn, .npp, .npn, .nnp, .nnn]

def countClass (same : Bool) : Nat :=
  (allOctants.flatMap (fun a => allOctants.map (fun b => (a,b)))).countP (fun (a,b) =>
    decide (differences a b = 2) && (decide ((unit a).imI = (unit b).imI) == same))

theorem all_present (a : Octant) : a ∈ allOctants := by cases a <;> decide +kernel

theorem enumeration : allOctants.length = 8 ∧ allOctants.Nodup := by decide +kernel

theorem class_counts : countClass true = 8 ∧ countClass false = 16 := by decide +kernel

theorem example_same :
    first .ppp .pnn = ⟨0,0,0,1⟩ ∧ second .ppp .pnn = ⟨0,0,-1,0⟩ ∧
    hopf (first .ppp .pnn) = -pureI ∧ hopf (second .ppp .pnn) = -pureI := by decide +kernel

theorem example_antipodal :
    first .ppp .npn = pureI ∧ second .ppp .npn = ⟨0,0,0,-1⟩ ∧
    hopf (first .ppp .npn) = pureI ∧ hopf (second .ppp .npn) = -pureI := by decide +kernel

section ScalarExtension
variable {R : Type*} [Field R] [CharZero R]

/-- Coordinatewise inclusion of rational Hamilton quaternions in a characteristic-zero field. -/
def castQ (q : H) : Quaternion R := ⟨q.re, q.imI, q.imJ, q.imK⟩

private theorem castQ_mul (u v : H) : castQ (u*v) = (castQ u : Quaternion R) * castQ v := by
  apply Quaternion.ext <;>
    simp [castQ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

omit [CharZero R] in
private theorem castQ_neg (u : H) : castQ (-u) = -(castQ u : Quaternion R) := by
  apply Quaternion.ext <;> simp [castQ]

omit [CharZero R] in
private theorem castQ_one : castQ 1 = (1 : Quaternion R) := by
  apply Quaternion.ext
  · exact Rat.cast_one
  · exact Rat.cast_zero
  · exact Rat.cast_zero
  · exact Rat.cast_zero

omit [CharZero R] in
private theorem castQ_star (u : H) : castQ (star u) = star (castQ u : Quaternion R) := by
  apply Quaternion.ext <;> simp [castQ]

/-- The same bilateral action on arbitrary Hamilton quaternions, including real states. -/
def gateOver (a b : Octant) (q : Quaternion R) : Quaternion R :=
  castQ (unit a) * q * star (castQ (unit b))

theorem gateOver_square (a b : Octant) (q : Quaternion R) :
    gateOver a b (gateOver a b q) = gateOver (opposite a) (opposite b) q := by
  unfold gateOver
  rw [← castQ_star, ← castQ_star]
  change wrap (castQ (unit a)) (castQ (star (unit b)))
    (wrap (castQ (unit a)) (castQ (star (unit b))) q) = _
  rw [wrap_comp, ← castQ_mul, ← castQ_mul, unit_star b, unit_square, unit_square,
    unit_star (opposite b), castQ_neg, castQ_neg]
  simp [wrap]

theorem gateOver_cube (a b : Octant) (q : Quaternion R) :
    gateOver a b (gateOver a b (gateOver a b q)) = q := by
  rw [gateOver_square]
  unfold gateOver
  rw [← castQ_star, ← castQ_star]
  change wrap (castQ (unit (opposite a))) (castQ (star (unit (opposite b))))
    (wrap (castQ (unit a)) (castQ (star (unit b))) q) = _
  rw [wrap_comp, ← castQ_mul, ← castQ_mul, unit_star b, unit_star (opposite b),
    opposite_twice, unit_inverse, unit_inverse, castQ_one]
  simp [wrap]

end ScalarExtension

end D5.S3.Analytic.BilateralHurwitzHopf
