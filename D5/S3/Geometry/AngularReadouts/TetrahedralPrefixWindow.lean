/- GID: D5/S3/Geometry/AngularReadouts/TetrahedralPrefixWindow
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TetrahedralPrefixWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-sided score on four even-parity faces realizes a prefix OR with unique private faces, while one affine threshold cannot realize it. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D5.S3.Geometry.AngularReadouts.TetrahedralPrefixWindow

set_option autoImplicit false

/-- The fourth binary face label forced by vanishing tetrahedral coboundary. -/
def fourth (a x z : Bool) : Bool := (a ^^ x) ^^ z

/-- A local measurement on the three ordered, exposed faces. -/
def score (a x z : Bool) : ℤ := (a.toNat : ℤ) + x.toNat - 2 * z.toNat

def Allowed (a x z h : Bool) : Prop :=
  h = fourth a x z ∧ -1 ≤ score a x z ∧ score a x z ≤ 0

instance (a x z h : Bool) : Decidable (Allowed a x z h) := by
  unfold Allowed
  infer_instance

theorem allowed_iff (a x z h : Bool) :
    Allowed a x z h ↔ z = (a || x) ∧ h = fourth a x z := by
  cases a <;> cases x <;> cases z <;> cases h <;> decide

/-- Two comparisons between labelled faces suffice. Parity determines the private face.
    On the accepted boundary it is the meet, and the outgoing prefix is the join. -/
theorem face_order_iff (a x z h : Bool) :
    (h = fourth a x z ∧ h ≤ a ∧ a ≤ z) ↔
      (z = (a || x) ∧ h = (a && x)) := by
  cases a <;> cases x <;> cases z <;> cases h <;> decide

/-- The exposed faces may be identified across cells. Each fourth face stays private. -/
theorem glued_count {ι : Type*} [Fintype ι] [DecidableEq ι] (a x z : ι → Bool) :
    (∑ h : ι → Bool, ∏ i, if Allowed (a i) (x i) (z i) (h i) then (1 : ℕ) else 0) =
      (if ∀ i, z i = (a i || x i) then 1 else 0) := by
  classical
  rw [← Fintype.prod_sum (fun (i : ι) (h : Bool) =>
    if Allowed (a i) (x i) (z i) h then (1 : ℕ) else 0)]
  have localCount (u v w : Bool) :
      (∑ h : Bool, if Allowed u v w h then (1 : ℕ) else 0) =
        (if w = (u || v) then 1 else 0) := by
    cases u <;> cases v <;> cases w <;> decide
  simp_rw [localCount]
  rw [Finset.prod_boole]
  simp

private def linear (p q r s : ℚ) (a x z : Bool) : ℚ :=
  p * a.toNat + q * x.toNat + r * z.toNat + s * (fourth a x z).toNat

/-- The midpoint of two accepted four-face vectors is also the midpoint of two rejected ones. -/
theorem no_single_threshold (p q r s t : ℚ) :
    ¬ (∀ a x z : Bool, t ≤ linear p q r s a x z ↔ z = (a || x)) := by
  intro gate
  have empty := (gate false false false).2 rfl
  have full := (gate true true true).2 rfl
  have lone := mt (gate false false true).1 (by decide)
  have pair := mt (gate true true false).1 (by decide)
  simp [linear, fourth] at empty full lone pair
  linarith

/-- Digit 0, 1 or 2 encodes coefficient −1, 0 or 1. -/
def smallScore (p q r s : Fin 3) (a x z : Bool) : ℤ :=
  ((p.val : ℤ) - 1) * a.toNat + ((q.val : ℤ) - 1) * x.toNat +
    ((r.val : ℤ) - 1) * z.toNat + ((s.val : ℤ) - 1) * (fourth a x z).toNat

/-- Every unit-bounded integral score identifies a permitted and a forbidden boundary,
    even if the observer can use an arbitrary decision function of that score. -/
theorem no_unit_score (p q r s : Fin 3) (accept : ℤ → Prop) :
    ¬ (∀ a x z : Bool, accept (smallScore p q r s a x z) ↔ z = (a || x)) := by
  have collision : ∀ i j k l : Fin 3, ∃ a x u v : Bool,
      smallScore i j k l a x (a || x) = smallScore i j k l u v (!(u || v)) := by
    decide +kernel
  obtain ⟨a, x, u, v, same⟩ := collision p q r s
  intro gate
  have accepted := (gate a x (a || x)).2 rfl
  rw [same] at accepted
  have impossible := (gate u v (!(u || v))).1 accepted
  cases u <;> cases v <;> contradiction

end D5.S3.Geometry.AngularReadouts.TetrahedralPrefixWindow
