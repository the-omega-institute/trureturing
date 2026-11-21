import D5.S3.VertexAlgebra.LatticeHalfFockChargedTensorCoefficients

/-! Irreducibility of the actual twisted ground under the lattice charge lifts. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockGroundChargeIrreducibility

open LatticeGeneratingFieldLocality LatticeFiniteNegativeGeneration
open LatticeHalfFockChargedTensorCoefficients (ActualGround groundRepresentation groundAction)
open LatticeTwistedGroundRealization LatticeTwistedGroundRealization.SignQuotient

noncomputable section

private def groundSubrepresentation (D : LatticeData) (hu : IsUnit D.G.det)
    (U : Submodule ℂ (ActualGround D hu))
    (stable : ∀ (charge : Charge D) (g : ActualGround D hu),
      g ∈ U → groundAction D hu charge g ∈ U) :
    Subrepresentation (groundRepresentation D hu) where
  toSubmodule := U
  apply_mem_toSubmodule element g hg := by
    induction element using Quotient.inductionOn with
    | h representative =>
      obtain ⟨sign, charge⟩ := representative
      have decompose : (⟨sign, charge⟩ : Extension D) =
          (⟨sign, 0⟩ : Extension D) * ⟨0, charge⟩ := by
        apply SignExtension.ext <;> simp [HMul.hMul, Mul.mul]
      change groundRepresentation D hu
        ((QuotientGroup.mk' (K D)) (⟨sign, charge⟩ : Extension D)) g ∈
          U
      rw [decompose, map_mul, map_mul, Module.End.mul_apply]
      have hc := stable charge g hg
      change groundRepresentation D hu (QuotientGroup.mk (⟨sign, 0⟩ : Extension D))
        (groundAction D hu charge g) ∈ U
      have signs : sign = 0 ∨ sign = 1 := by fin_cases sign <;> simp
      rcases signs with hzero | hone
      · rw [hzero]
        change groundRepresentation D hu (QuotientGroup.mk' (K D) 1)
          (groundAction D hu charge g) ∈ U
        simpa only [map_one, Module.End.one_apply] using hc
      · rw [hone]
        have central : groundRepresentation D hu
            (QuotientGroup.mk (⟨1, 0⟩ : Extension D)) =
              -(1 : Module.End ℂ (ActualGround D hu)) :=
          (Classical.choose_spec
            (Classical.choose_spec (actual_twisted_ground_representation D hu))).2.2.1
        simpa only [central, LinearMap.neg_apply, Module.End.one_apply] using
          U.neg_mem hc

/-- A submodule of the actual ground stable under all lattice charge lifts is
bottom or top. The central sign acts by a scalar, so these lifts suffice for
stability under the full quotient representation. -/
theorem groundAction_stable_eq_bot_or_eq_top (D : LatticeData) (hu : IsUnit D.G.det)
    (U : Submodule ℂ (ActualGround D hu))
    (stable : ∀ (charge : Charge D) (g : ActualGround D hu),
      g ∈ U → groundAction D hu charge g ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let : (groundRepresentation D hu).IsIrreducible :=
    (Classical.choose_spec
      (Classical.choose_spec (actual_twisted_ground_representation D hu))).2.1
  rcases eq_bot_or_eq_top (groundSubrepresentation D hu U stable) with bottom | top
  · exact Or.inl (congrArg
      (fun V : Subrepresentation (groundRepresentation D hu) => V.toSubmodule) bottom)
  · exact Or.inr (congrArg
      (fun V : Subrepresentation (groundRepresentation D hu) => V.toSubmodule) top)

#print axioms groundAction_stable_eq_bot_or_eq_top

end

end D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockGroundChargeIrreducibility
