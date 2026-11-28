/- GID: D5/S3/VertexAlgebra/StateField/C48PrimaryGradeThree
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical primary and vacuum-descendant coordinates in grade three at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48VacuumWard

/-! The normalized vacuum pairing with the third Virasoro mode splits off the
grade-three vacuum descendant. Its kernel consists of the grade-three primaries. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48VacuumWard (central)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F) (ω : V) (form : BilinForm ℂ V)

local notation "μ" => modesOfStateField F.stateField
local notation "d" => μ (-2) ω F.vacuum

/-- The coefficient of the vacuum descendant, read by applying `L₃`. -/
def vacuumCoord : G.grade 3 →ₗ[ℂ] ℂ :=
  (96 : ℂ)⁻¹ • (form F.vacuum).comp ((μ 4 ω).comp (G.grade 3).subtype)

theorem vacuumCoord_apply (x : G.grade 3) :
    vacuumCoord G ω form x = form F.vacuum (μ 4 ω x) / 96 := by
  change (96 : ℂ)⁻¹ * form F.vacuum (μ 4 ω x) = _
  rw [div_eq_mul_inv, mul_comm]

/-- The grade-three primary summand, inside the grade itself. -/
def primary : Submodule ℂ (G.grade 3) := LinearMap.ker (vacuumCoord G ω form)

variable {G ω form}

private theorem conformal_mem (grades : LowerGrades G ω form) : ω ∈ G.grade 2 :=
  grades.conformal_span ▸ Submodule.mem_span_singleton_self ω

/-- The grade-three vacuum descendant `L₋₃𝟙`, as an element of grade three. -/
def vacuumDescendant (grades : LowerGrades G ω form) : G.grade 3 :=
  ⟨d, G.mode_mem (conformal_mem grades)
    (grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum) (-2)⟩

/-- The c=48 Virasoro commutator for the modes of the conformal state. -/
abbrev VirasoroRelations (F : StateFieldVertexAlgebra V) (ω : V) : Prop :=
  let mode := modesOfStateField F.stateField
  ∀ (m n : ℤ) (x : V), mode (m + 1) ω (mode (n + 1) ω x) =
    mode (n + 1) ω (mode (m + 1) ω x) +
      ((m - n : ℤ) : ℂ) • mode (m + n + 1) ω x + (central m n : ℂ) • x

theorem mode_three_descendant (vir : VirasoroRelations F ω) :
    μ 4 ω d = (96 : ℂ) • F.vacuum := by
  have h₄ : μ 4 ω F.vacuum = 0 := F.creativity ω 4 (by decide)
  have h₁ : μ 1 ω F.vacuum = 0 := F.creativity ω 1 (by decide)
  have h := vir 3 (-3) F.vacuum
  simpa [central, h₄, h₁] using h

theorem mode_two_conformal (vir : VirasoroRelations F ω) :
    μ 3 ω ω = (24 : ℂ) • F.vacuum := by
  have create : μ (-1) ω F.vacuum = ω := F.creation ω
  have h₃ : μ 3 ω F.vacuum = 0 := F.creativity ω 3 (by decide)
  have h₁ : μ 1 ω F.vacuum = 0 := F.creativity ω 1 (by decide)
  have h := vir 2 (-2) F.vacuum
  norm_num [central, create, h₃, h₁] at h
  exact h

private theorem mode_three_eq_smul (grades : LowerGrades G ω form) (x : G.grade 3) :
    μ 4 ω x = (96 * vacuumCoord G ω form x) • F.vacuum := by
  have hx : μ 4 ω x ∈ G.grade 0 := G.mode_mem (conformal_mem grades) x.property 4
  rw [grades.vacuum_span] at hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  rw [vacuumCoord_apply, ← ha, map_smul, smul_eq_mul, grades.vacuum_norm, mul_one,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (96 : ℂ) ≠ 0)]

/-- The kernel of the vacuum coordinate is precisely the joint kernel of
the positive Virasoro modes on grade three. -/
theorem mem_primary_iff (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (h₁ : G.grade 1 = ⊥) (x : G.grade 3) :
    x ∈ primary G ω form ↔ ∀ m : ℤ, 0 < m → μ (m + 1) ω x = 0 := by
  constructor
  · intro hx
    have h₃ : μ 4 ω x = 0 := by
      rw [mode_three_eq_smul grades, LinearMap.mem_ker.mp hx, mul_zero, zero_smul]
    have h₂ : μ 3 ω x = 0 := by
      have hm : μ 3 ω x ∈ G.grade 1 := G.mode_mem (conformal_mem grades) x.property 3
      simpa only [h₁, Submodule.mem_bot] using hm
    have h₁x : μ 2 ω x = 0 := by
      have hm : μ 2 ω x ∈ G.grade 2 := G.mode_mem (conformal_mem grades) x.property 2
      rw [grades.conformal_span] at hm
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm
      have h := vir 2 1 x
      norm_num [central, h₂, h₃] at h
      rw [← hb, map_smul, mode_two_conformal vir, smul_smul] at h
      have scalar := congrArg (form F.vacuum) h
      rw [map_smul, smul_eq_mul, grades.vacuum_norm, mul_one, map_zero] at scalar
      have hb₀ := (mul_eq_zero.mp scalar).resolve_right (by norm_num : (24 : ℂ) ≠ 0)
      rw [← hb, hb₀, zero_smul]
    intro m hm
    obtain rfl | rfl | rfl | hlarge : m = 1 ∨ m = 2 ∨ m = 3 ∨ 3 < m := by omega
    · exact h₁x
    · exact h₂
    · exact h₃
    · have hmem : μ (m + 1) ω x ∈ G.grade (3 - m) := by
        simpa only [show 2 + 3 - (m + 1) - 1 = 3 - m by omega] using
          G.mode_mem (conformal_mem grades) x.property (m + 1)
      simpa only [G.negative (3 - m) (by omega), Submodule.mem_bot] using hmem
  · intro hx
    have h₃ : μ 4 ω x = 0 := hx 3 (by decide)
    exact LinearMap.mem_ker.mpr (by rw [vacuumCoord_apply, h₃, map_zero, zero_div])

private theorem vacuumCoord_descendant (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) :
    vacuumCoord G ω form (vacuumDescendant grades) = 1 := by
  rw [vacuumCoord_apply]
  change form F.vacuum (μ 4 ω d) / 96 = 1
  rw [mode_three_descendant vir, map_smul, smul_eq_mul, grades.vacuum_norm]
  norm_num

/-- Addition of a primary and a scalar multiple of `L₋₃𝟙` identifies their
product with grade three. The inverse subtracts the vacuum component. -/
def split (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) :
    (primary G ω form × ℂ) ≃ₗ[ℂ] G.grade 3 where
  __ := (primary G ω form).subtype.coprod (LinearMap.toSpanSingleton ℂ _ (vacuumDescendant grades))
  invFun x := (⟨x - vacuumCoord G ω form x • vacuumDescendant grades,
    LinearMap.mem_ker.mpr (by
      rw [map_sub, map_smul, vacuumCoord_descendant vir grades, smul_eq_mul, mul_one, sub_self])⟩,
    vacuumCoord G ω form x)
  left_inv := by
    rintro ⟨p, a⟩
    have hp : vacuumCoord G ω form p = 0 := LinearMap.mem_ker.mp p.property
    have ha : vacuumCoord G ω form ((p : G.grade 3) + a • vacuumDescendant grades) = a := by
      rw [map_add, map_smul, hp, vacuumCoord_descendant vir grades, smul_eq_mul, mul_one, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (p : G.grade 3) + a • vacuumDescendant grades -
        vacuumCoord G ω form ((p : G.grade 3) + a • vacuumDescendant grades) •
          vacuumDescendant grades = p
      rw [ha, add_sub_cancel_right]
    · exact ha
  right_inv x := sub_add_cancel x _

theorem split_apply (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (x : primary G ω form × ℂ) :
    (split vir grades x : V) = (x.1.1 : V) + x.2 • d :=
  rfl

theorem split_symm_apply (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (x : G.grade 3) :
    (((split vir grades).symm x).1.1, ((split vir grades).symm x).2) =
      (x - vacuumCoord G ω form x • vacuumDescendant grades, vacuumCoord G ω form x) :=
  rfl

/-- Transport the canonical coordinates to an injective inclusion with exactly
the primary space as its range. -/
def splitOfRange {P : Type*} [AddCommGroup P] [Module ℂ P] (vir : VirasoroRelations F ω)
    (grades : LowerGrades G ω form) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (hrange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype) :
    {e : (P × ℂ) ≃ₗ[ℂ] G.grade 3 // ∀ x : P × ℂ, (e x : V) = iP x.1 + x.2 • d} := by
  let j := (primary G ω form).equivMapOfInjective (G.grade 3).subtype Subtype.val_injective
  let p := (LinearEquiv.ofInjective iP hi).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨((p.trans j.symm).prodCongr (LinearEquiv.refl ℂ ℂ)).trans (split vir grades), ?_⟩
  intro x
  rw [LinearEquiv.trans_apply, split_apply]
  change (G.grade 3).subtype (j.symm (p x.1) : G.grade 3) + x.2 • d = _
  exact congrArg (fun v : V => v + x.2 • d)
    (Submodule.map_equivMapOfInjective_symm_apply _ Subtype.val_injective _ (p x.1))

#print axioms vacuumCoord_apply
#print axioms mode_three_descendant
#print axioms mode_two_conformal
#print axioms mem_primary_iff
#print axioms split_apply
#print axioms split_symm_apply
#print axioms splitOfRange

end

end D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
