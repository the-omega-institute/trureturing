import D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize

/-! Exact source readouts for projective gates and their quadratic identity. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates

open _root_.D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped LinearAlgebra.Projectivization RealInnerProductSpace

set_option autoImplicit false
universe u
noncomputable section

private abbrev ToySpace := EuclideanSpace ℝ (ULift.{u} (Fin 3))
private def axis : ToySpace.{u} := EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ ⟨0⟩
private theorem axis_ne : axis.{u} ≠ 0 :=
  (EuclideanSpace.basisFun (ULift.{u} (Fin 3)) ℝ).toBasis.ne_zero ⟨0⟩
private abbrev ray : ℙ ℝ ToySpace.{u} := Projectivization.mk ℝ axis axis_ne

private theorem space_rank : 3 ≤ Module.rank ℝ ToySpace.{u} := by
  rw [← Module.finrank_eq_rank]
  simp [ToySpace]

private theorem erasedGate_zero (k : ℙ ℝ ToySpace.{u}) : gate (1 : ℝ) k = 0 := by
  ext q
  change max 0 (D5.S3.Geometry.AngularReadouts.SignedCosineRigidity.squaredCosine
    (q : ToySpace.{u}) k.rep - 1) = 0
  apply max_eq_left
  rw [sub_nonpos, _root_.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity.squaredCosine]
  have hq : 0 < ‖(q : ToySpace.{u})‖ := norm_pos_iff.mpr q.property
  have hk : 0 < ‖k.rep‖ := norm_pos_iff.mpr k.rep_nonzero
  apply (div_le_one (mul_pos (pow_pos hq _) (pow_pos hk _))).2
  have h := norm_inner_le_norm (𝕜 := ℝ) (q : ToySpace.{u}) k.rep
  rw [Real.norm_eq_abs] at h
  rw [← mul_pow, ← sq_abs ⟪(q : ToySpace.{u}),k.rep⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig := realize sig (fun _ _ t => t) (fun e => nomatch e)
private def erased : Realization sig := realize sig (fun _ _ _ => 1) (fun e => nomatch e)

namespace Independence

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law out := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    3 ≤ Module.rank ℝ E → ∀ (t : ℝ), 0 < t → t < 1 →
      LinearIndependent ℝ (gate (E := E) (out.readout () () t))

private theorem bad : ¬ arena.{u}.Law erased := by
  intro h
  have hi := h (E := ToySpace.{u}) space_rank (1/2) (by norm_num) (by norm_num)
  have hn := hi.ne_zero ray.{u}
  exact hn (erasedGate_zero ray.{u})

def source : Registration arena.{u} (type_of% @linearIndependent_gate.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@linearIndependent_gate.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@linearIndependent_gate.{u}) (Realization sig) Unit Unit where
  unitName := .str ``linearIndependent_gate "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Independence

namespace Scaling

open _root_.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity (squaredCosine)

private def zeroScalar : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law out := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (q k : E) (s : ℝ), s ≠ 0 →
      squaredCosine q ((out.readout () () s) • k) = squaredCosine q k

private theorem bad : ¬ arena.{u}.Law zeroScalar := by
  intro h
  have hi := h axis.{u} axis.{u} 1 one_ne_zero
  change squaredCosine axis.{u} ((0 : ℝ) • axis.{u}) = squaredCosine axis.{u} axis.{u} at hi
  rw [zero_smul, squaredCosine, inner_zero_right, norm_zero, zero_pow (by decide), zero_div,
    squaredCosine, real_inner_self_eq_norm_sq, ← pow_add] at hi
  have hp : 0 < ‖axis.{u}‖ := norm_pos_iff.mpr axis_ne
  exact (ne_of_gt (div_pos (pow_pos (pow_pos hp _) _) (pow_pos hp _))) hi.symm

def source : Registration arena.{u} (type_of% @cosine_smul_right.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cosine_smul_right.{u}, zeroScalar, bad⟩
  sensitivity := sensitivity arena.Law actual zeroScalar bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cosine_smul_right.{u}) (Realization sig) Unit Unit where
  unitName := .str ``cosine_smul_right "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Scaling

namespace Quadratic

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law out := ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∀ (t : ℝ) (k : ℙ ℝ E) (q : {x : E // x ≠ 0}),
      ‖(q : E)‖^2 * gate (out.readout () () t) k q =
      max 0 (⟪NormedSpace.normalize k.rep, (q : E)⟫^2-t*‖(q : E)‖^2)

private theorem bad : ¬ arena.{u}.Law erased := by
  open _root_.D5.S3.Geometry.AngularReadouts.SignedCosineRigidity in
  intro h
  let q : {x : ToySpace.{u} // x ≠ 0} := ⟨axis, axis_ne⟩
  have hfalse := h (E := ToySpace.{u}) 0 ray q
  change ‖(q : ToySpace.{u})‖^2 * gate 1 ray q = _ at hfalse
  rw [show gate 1 ray q = 0 from congrFun (erasedGate_zero ray) q, mul_zero] at hfalse
  have htrue := gate_excess 0 (ray : ℙ ℝ ToySpace.{u}) q
  change ‖(q : ToySpace.{u})‖^2 * gate 0 ray q =
    max 0 (⟪NormedSpace.normalize ray.rep, (q : ToySpace.{u})⟫^2 - 0*‖(q : ToySpace.{u})‖^2) at htrue
  rw [← htrue] at hfalse
  have hgate : gate 0 (ray : ℙ ℝ ToySpace.{u}) q = 0 := by
    exact (mul_eq_zero.mp hfalse.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr q.2))
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ axis.{u} axis_ne
  change max 0 (squaredCosine axis.{u} ray.rep - 0) = 0 at hgate
  rw [← hr] at hgate
  change max 0 (squaredCosine axis.{u} ((r : ℝ) • axis.{u}) - 0) = 0 at hgate
  rw [cosine_smul_right _ _ _ r.ne_zero, sub_zero] at hgate
  have hn := norm_pos_iff.mpr axis_ne.{u}
  have hpos : 0 < squaredCosine axis.{u} axis.{u} := by
    unfold squaredCosine
    rw [real_inner_self_eq_norm_sq]
    exact div_pos (pow_pos (pow_pos hn _) _) (mul_pos (pow_pos hn _) (pow_pos hn _))
  rw [max_eq_right hpos.le] at hgate
  exact hpos.ne' hgate

def source : Registration arena.{u} (type_of% @gate_excess.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gate_excess.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gate_excess.{u}) (Realization sig) Unit Unit where
  unitName := .str ``gate_excess "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Quadratic

end

end Reg.D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
