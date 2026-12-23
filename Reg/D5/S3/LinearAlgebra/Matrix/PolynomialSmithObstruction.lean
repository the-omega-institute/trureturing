import D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Cast.CharZero
import LeanInformationAuditInterface.Contract.Registration

noncomputable section

set_option maxRecDepth 2048
universe u_1 u_2

namespace Reg.D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction

open LeanInformationAudit Polynomial _root_.Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace not_hasSmithNormalForm_of_evalTwo_rank_drop

private abbrev signature : Signature where
  Params := Σ R : Type u_1, CommRing R
  State := fun p => @Polynomial p.1 p.2.toSemiring
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Nat
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature.{u_1}
  Law aReadout := ∀ {R : Type u_1} {K : Type u_2} [r : CommRing R] [IsDomain R] [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (ρ : R →+* K) (a b : K),
    M.det ≠ 0 →
    (M.map (eval₂RingHom ρ a)).rank < n - aReadout.readout () ⟨R, r⟩ M.det →
    (M.map (eval₂RingHom ρ a)).rank < (M.map (eval₂RingHom ρ b)).rank →
    ¬ M.HasSmithNormalForm

private def observe : ∀ role p, signature.{u_1}.State p → signature.{u_1}.Output role p :=
  fun _ p z => @Polynomial.natDegree p.1 p.2.toSemiring z

private def actual : Realization signature.{u_1} :=
  realize signature.{u_1} observe (fun e => nomatch e)

private def rejected : Realization signature.{u_1} :=
  realize signature.{u_1} (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.{u_1, u_2}.Law rejected.{u_1} := by
  intro h
  let R := ULift.{u_1} ℚ
  let K := ULift.{u_2} ℚ
  let ρ : R →+* K := (ULift.ringEquiv : K ≃+* ℚ).symm.toRingHom.comp
    (ULift.ringEquiv : R ≃+* ℚ).toRingHom
  let M : Matrix (Fin 1) (Fin 1) R[X] := fun _ _ => X
  have Mdet : M.det = X := Matrix.det_unique M
  have hzero : M.map (eval₂RingHom ρ (0 : K)) = 0 := by
    apply Matrix.ext
    intro i j
    change eval₂ ρ 0 X = (0 : Matrix (Fin 1) (Fin 1) K) i j
    rw [eval₂_X, Matrix.zero_apply]
  have hone : M.map (eval₂RingHom ρ (1 : K)) = 1 := by
    apply Matrix.ext
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    change eval₂ ρ 1 X = (1 : Matrix (Fin 1) (Fin 1) K) i i
    rw [eval₂_X, Matrix.one_apply_eq]
  have h0 : (M.map (eval₂RingHom ρ (0 : K))).rank = 0 := by
    rw [hzero, Matrix.rank_zero]
  have h1 : (M.map (eval₂RingHom ρ (1 : K))).rank = 1 := by
    rw [hone, Matrix.rank_one, Fintype.card_fin]
  have bad := @h R K inferInstance inferInstance inferInstance 1 M ρ 0 1
    (by rw [Mdet]; exact X_ne_zero)
  have low : (M.map (eval₂RingHom ρ (0 : K))).rank < 1 := h0.symm ▸ Nat.zero_lt_one
  have drop : (M.map (eval₂RingHom ρ (0 : K))).rank <
      (M.map (eval₂RingHom ρ (1 : K))).rank := by rw [h0, h1]; decide
  apply bad low drop
  refine ⟨1, 1, fun _ => X, ?_, ?_, ?_, fun {_ _} _ => dvd_refl X⟩
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [Matrix.det_one]
    exact isUnit_one
  · rw [Matrix.one_mul, Matrix.mul_one]
    apply Matrix.ext
    intro i j
    rw [Subsingleton.elim j i]
    simp [M]

def family : Registration arena.{u_1, u_2} (type_of% (@_root_.Matrix.not_hasSmithNormalForm_of_evalTwo_rank_drop.{u_1, u_2})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Matrix.not_hasSmithNormalForm_of_evalTwo_rank_drop, rejected, rejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejectedLaw⟩
      intro k h
      cases k
      cases i
      exact (h rfl).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{u_1} ℚ, inferInstance⟩, 0, X, ?_⟩
    change (0 : (ULift.{u_1} ℚ)[X]).natDegree ≠ X.natDegree
    simp

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@_root_.Matrix.not_hasSmithNormalForm_of_evalTwo_rank_drop.{u_1, u_2}) (Realization signature.{u_1}) Type Unit where
  unitName := `Matrix.not_hasSmithNormalForm_of_evalTwo_rank_drop.__information_unit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction.not_hasSmithNormalForm_of_evalTwo_rank_drop.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u_1, u_2}⟩
  objectArena := .source ⟨arena.{u_1, u_2}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u_1, u_2} ⟨family.{u_1, u_2}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u_1} (fun _ p z => @Polynomial.natDegree p.1 p.2.toSemiring z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end not_hasSmithNormalForm_of_evalTwo_rank_drop

end Reg.D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction
