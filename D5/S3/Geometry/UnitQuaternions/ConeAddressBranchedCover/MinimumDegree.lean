/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDegree
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/MinimumDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two is the least degree at which every filled meridian fixes the full address algebra. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OperatorExtension

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDegree

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OperatorExtension
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open Function

/-- A degree-d cover of the punctured cell surface uses a sheet permutation
on each unbranched open edge. The reverse crossing uses the inverse. -/
abbrev SheetLabels (d : ℕ) := Edge → Equiv.Perm (Fin d)

private def across {d : ℕ} (x : SheetLabels d) (v : Vertex) (i : Fin 6) (s : Fin d) : Fin d :=
  let e := linkEdges v i
  if linkFaces v i = lowerFace e then x e s else (x e).symm s

/-- Sheet transport on one full, based meridian. -/
def returnSheet {d : ℕ} (x : SheetLabels d) (v : Vertex) (s : Fin d) : Fin d :=
  across x v 5 (across x v 4 (across x v 3 (across x v 2 (across x v 1 (across x v 0 s)))))

/-- Every closed lift of a puncture loop must fix the entire address algebra
for this algebra to continue through the filled puncture. -/
def ExtendsAtDegree (d : ℕ) : Prop :=
  ∃ x : SheetLabels d, ∀ (v : Vertex) (s : Fin d) (k : ℕ),
    0 < k → (returnSheet x v)^[k] s = s →
    ∀ A : Operator, A ∈ fixedAlgebra (fun _ : Unit => addressMeridian v ^ k)

private theorem one_sheet_fails : ¬ ExtendsAtDegree 1 := by
  rintro ⟨labels, fixes⟩
  obtain ⟨A, counterexample⟩ := one_sheet_meridian_obstructs 0
  have closes : (returnSheet labels 0)^[1] 0 = 0 := Subsingleton.elim _ _
  exact counterexample (by simpa using fixes 0 0 1 (by decide) closes A)

private def doubleLabels (x : Labels) : SheetLabels 2 :=
  fun e => if x e then Equiv.swap 0 1 else 1

private theorem double_loop_sheet :
    ∀ a b v s, let r := returnSheet (doubleLabels (normalLabels a b)) v
      r s ≠ s ∧ r (r s) = s := by
  decide +kernel

private theorem even_iterate {α : Type*} (f : α → α) (square : ∀ s, f (f s) = s)
    (m : ℕ) (s : α) : f^[2*m] s = s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    have h : f^[2] s = s := square s
    rw [h, ih]

private theorem double_meridian_power_identity (v : Vertex) (m : ℕ) :
    addressMeridian v ^ (2*m) = 1 := by
  apply (fixes_every_operator_iff _).1
  intro A
  rw [pow_mul, pow_two]
  have square := (fixes_every_operator_iff _).1 (double_sheet_meridian_fixes v)
  rw [square, one_pow]
  exact (fixes_every_operator_iff _).2 rfl A

/-- One-sheet covers retain a nontrivial meridian. A simple double cover returns
only after an even number of meridian turns, which fixes the full address algebra. -/
theorem minimum_cover_degree :
    IsLeast {d : ℕ | 0 < d ∧ ExtendsAtDegree d} 2 := by
  constructor
  · refine ⟨by decide, doubleLabels (normalLabels false false), ?_⟩
    intro v s k _ closed A
    let r := returnSheet (doubleLabels (normalLabels false false)) v
    have flips := fun s => (double_loop_sheet false false v s).1
    have square := fun s => (double_loop_sheet false false v s).2
    have even (m : ℕ) : r^[2*m] s = s := even_iterate r square m s
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
    · rw [hm, ← two_mul, double_meridian_power_identity]
      exact (fixes_every_operator_iff _).2 rfl A
    · change r^[k] s = s at closed
      rw [hm] at closed
      change r^[Nat.succ (2*m)] s = s at closed
      rw [Function.iterate_succ_apply', even] at closed
      exact False.elim (flips s closed)
  · intro d hd
    have pos : 0 < d := hd.1
    by_contra small
    have one : d = 1 := by omega
    subst d
    exact one_sheet_fails hd.2

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.MinimumDegree
