/- GID: D5/S3/Geometry/AngularReadouts/SectionRayFamily
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayFamily
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native generic shared-slot family belongs to rational nonuniform VP exactly when the frame counts of its feasible instances are polynomially bounded. -/
import D5.S3.Geometry.AngularReadouts.SectionRayPolynomial
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.SectionRayFamily
open SectionRayPolynomial FreeSlotPolynomial SparseSlotOrientations BlueprintRayAddress IntervalTape
open MvPolynomial BoxWitnessSearch
set_option autoImplicit false

private theorem support_size (p : MvPolynomial Name ℚ) :
    p.support.card≤(p.totalDegree+1)^36 := by
  classical
  let f (m : ↥p.support) (s : Name) : Fin (p.totalDegree+1) :=
    ⟨m.val s,Nat.lt_succ_of_le (degreeOf_le_iff.mp (degreeOf_le_totalDegree p s) _ m.property)⟩
  have inj : Function.Injective f := by
    intro m a eq
    apply Subtype.ext
    ext s
    exact congrArg Fin.val (congrFun eq s)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,names] using Fintype.card_le_of_injective _ inj

variable (frames : ℕ → ℕ) (pins : (k : ℕ) → Pins (frames k)) (windows : ℕ → List Window)
    (color : ℕ → Fin 3) (box : ℕ → Ray)

noncomputable def family : Statement.Family ℚ where
  vars _ := Name
  poly k := polynomial (pins k) (windows k) (color k) (box k).1 (box k).2.1 (box k).2.2

theorem member_iff : family frames pins windows color box ∈ Statement.VP ℚ ↔
    ∃ a : ℕ, ∀ k, rectangular (pins k) (windows k) (color k) (box k)=true → frames k≤k^a+a := by
  let F := family frames pins windows color box
  have deg (k : ℕ) (ok : rectangular (pins k) (windows k) (color k) (box k)=true) :
      (F.poly k).totalDegree=frames k := degree _ _ _ _ _ _ ok
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun k ok => (deg k ok) ▸ (h k).2.1⟩
  · rintro ⟨a,h⟩
    apply SharedSlotBoxVP.sparse_family F (fun k => support_size (F.poly k))
    refine ⟨a+37,fun k => ?_⟩
    have bound : (F.poly k).totalDegree≤k^a+a := by
      by_cases ok : rectangular (pins k) (windows k) (color k) (box k)=true
      · rw [deg k ok]; exact h k ok
      · have zero : F.poly k=0 := not_not.mp ((nonzero ..).not.mpr ok)
        simp [zero]
    have vars : Fintype.card (F.vars k)=36 := names
    rw [vars]
    by_cases z : k=0
    · have ka : k^a≤1 := (Nat.pow_le_pow_left (by omega : k≤1) _).trans (by simp)
      omega
    · have := Nat.pow_le_pow_right (by omega : 0<k) (by omega : a≤a+37)
      omega

end D5.S3.Geometry.AngularReadouts.SectionRayFamily
