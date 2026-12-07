/- GID: D5/S3/Geometry/AngularReadouts/PairedFaceBoundary
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairedFaceBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cancellation across pairwise-glued binary faces fixes boundary parity and rules out a three-port splitter with fixed remaining boundary. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Geometry.AngularReadouts.PairedFaceBoundary

set_option autoImplicit false

variable {C I B : Type*} [Fintype C] [Fintype I] [Fintype B]

/-- Flags on an inner face occur twice; exposed faces have one flag each. -/
abbrev Pairing (C I B : Type*) := (C × Fin 4) ≃ ((I × Bool) ⊕ B)

def atFace (inner : I → ZMod 2) (outer : B → ZMod 2) : (I × Bool) ⊕ B → ZMod 2 :=
  Sum.elim (fun p => inner p.1) outer

def Extends (P : Pairing C I B) (outer : B → ZMod 2) : Prop :=
  ∃ inner : I → ZMod 2, ∀ c : C, ∑ j : Fin 4, atFace inner outer (P (c,j)) = 0

theorem boundary_sum (P : Pairing C I B) {outer : B → ZMod 2} (h : Extends P outer) :
    ∑ b, outer b = 0 := by
  obtain ⟨inner, cells⟩ := h
  have allFlags : (∑ p : C × Fin 4, atFace inner outer (P p)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [cells]
    simp
  rw [P.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type] at allFlags
  simpa [atFace, Fintype.sum_bool, CharTwo.add_self_eq_zero, CharTwo.two_eq_zero] using allFlags

/-- On three signal ports, uniform zero and uniform one cannot both extend with the same pins. -/
theorem no_three_port_splitter (P : Pairing C I (Fin 3 ⊕ B)) (pins : B → ZMod 2) :
    ¬ (Extends P (Sum.elim (fun _ => 0) pins) ∧
       Extends P (Sum.elim (fun _ => 1) pins)) := by
  rintro ⟨off,on⟩
  have h₀ := boundary_sum P off
  have h₁ := boundary_sum P on
  rw [Fintype.sum_sum_type] at h₀ h₁
  simp at h₀
  have impossible : (3 : ZMod 2) = 0 := by simpa [h₀] using h₁
  exact (by decide : (3 : ZMod 2) ≠ 0) impossible

end D5.S3.Geometry.AngularReadouts.PairedFaceBoundary
