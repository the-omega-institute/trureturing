import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

namespace Meridian

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => Equiv.Perm Corner) (fun _ => Fin 2 → Equiv.Perm Corner)

private def actual : Realization signature :=
  realize signature (fun _ _ => markedCone) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ A : Operator,
    (∀ p : Equiv.Perm Corner, A ∈ fixedAlgebra (R.readout () () p)) ↔ A ∈ fixedAlgebra normalMove

private def spike : Operator := fun i j => if i = 0 ∧ j = 0 then 1 else 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have trivialFix : spike ∈ fixedAlgebra (fun _ : Fin 2 => (1 : Equiv.Perm Corner)) := by
    rw [fixedAlgebra, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨_, rfl⟩
    change (1 : Equiv.Perm Address).permMatrix ℚ * _ = _ * (1 : Equiv.Perm Address).permMatrix ℚ
    simp
  have fixed := (h spike).mp (fun _ => trivialFix)
  rw [fixedAlgebra, Subalgebra.mem_centralizer_iff] at fixed
  have commutes := fixed _ ⟨((1,0) : Corner), rfl⟩
  have entry := congrArg (fun X : Operator => X (0,(1,0)) (0,(0,0))) commutes
  exact (by decide +kernel : ¬
    (((transport (normalMove ((1,0) : Corner))).permMatrix ℚ * spike) (0,(1,0)) (0,(0,0)) =
    (spike * (transport (normalMove ((1,0) : Corner))).permMatrix ℚ) (0,(1,0)) (0,(0,0)))) entry

def family : Registration arena (type_of% (@all_cones_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨all_cones_iff, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, Equiv.swap ((0,0) : Corner) (0,1), ?_⟩
    intro same
    have entry := congrArg (fun f : Fin 2 → Equiv.Perm Corner => f 1 (0,0)) same
    exact (by decide +kernel : ¬
      (markedCone (1 : Equiv.Perm Corner) 1 (0,0) =
       markedCone (Equiv.swap ((0,0) : Corner) (0,1)) 1 (0,0))) entry

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@all_cones_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants.all_cones_iff.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants.Meridian.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => markedCone) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Meridian

namespace Coordinates

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => fixedAlgebra coneMove) (fun _ => Operator)

private def actual : Realization signature :=
  realize signature (fun _ _ A => A.val) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R :=
    (∃ e : fixedAlgebra coneMove ≃ₗ[ℚ] ((Fin 2 × Fin 2 × (Fin 2 × Fin 2 × Fin 2)) → ℚ),
      ∀ A i j s t d, e A (i,j,s,t,d) = R.readout () () A (i,(0,s)) (j,(d,t))) ∧
    (∃ e : fixedAlgebra normalMove ≃ₗ[ℚ] ((Fin 2 × Fin 2 × Corner) → ℚ),
      ∀ A i j d, e A (i,j,d) = A.val (i,0) (j,d)) ∧
    (∃ e : fixedAlgebra (id : Equiv.Perm Corner → _) ≃ₗ[ℚ] ((Fin 2 × Fin 2 × Bool) → ℚ),
      ∀ A i j d, e A (i,j,d) = A.val (i,(0,0)) (j,if d then (0,0) else (0,1)))

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨⟨e, entries⟩, _⟩
  obtain ⟨A, hA⟩ := e.surjective (fun _ => (1 : ℚ))
  have atZero := entries A 0 0 0 0 0
  rw [hA] at atZero
  exact one_ne_zero atZero

def family : Registration arena (type_of% (@flat_coordinates)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨flat_coordinates, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    intro same
    have entry := congrArg (fun A : Operator => A 0 0) same
    exact (by decide +kernel : (0 : Operator) 0 0 ≠ (1 : Operator) 0 0) entry

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@flat_coordinates) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants.flat_coordinates.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants.Coordinates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => (fun A => A.val)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

end

end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
