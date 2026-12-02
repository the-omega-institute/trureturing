import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat

/-! With unit moduli the reconstructed polynomial is constant. Removing
the degree bound would also admit the nonconstant polynomial X at a = 0. -/

namespace Reg.D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.GenusFive
  (bounded_pencil_reconstruction ward_pencil_reconstruction)

set_option autoImplicit false

universe u

private abbrev Degrees := WithBot ℕ

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Degrees)
    (fun _ => Degrees → Prop)

private def bounded : Realization signature :=
  realize _ (fun _ _ degree limit => degree ≤ limit) (fun e => nomatch e)

private def unbounded : Realization signature :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature bounded := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hle : (0 : Degrees) ≤ 0 := le_rfl
  exact (by decide : ¬ (1 : Degrees) ≤ 0) (Eq.mp (congrFun h 0) hle)

private def pencilLaw (readout : Realization signature) : Prop :=
  ∀ {K : Type u} [Field K] {M N : K[X]} (_hM : M.Monic) (_hN : N.Monic)
    (_hcop : IsCoprime M N) (R S : K[X]),
    ∃ U V : K[X], U * M + V * N = 1 ∧
      let Q₀ := (U * M * S + V * N * R) %ₘ (M * N)
      Q₀.degree < (M * N).degree ∧ Q₀ %ₘ M = R %ₘ M ∧ Q₀ %ₘ N = S %ₘ N ∧
        ∀ (a v : K), M.eval a ≠ 0 → N.eval a ≠ 0 → ∀ P : K[X],
          (readout.readout () () P.degree (M * N).degree ∧
            P %ₘ M = R %ₘ M ∧ P %ₘ N = S %ₘ N ∧ P.eval a = v) ↔
          P = Q₀ + C ((v - Q₀.eval a) / (M.eval a * N.eval a)) * (M * N)

private def wardLaw (readout : Realization signature) : Prop :=
  ∀ {K : Type u} [Field K] {D : K[X]} (_hD : D.Monic)
    (_hSquarefree : IsCoprime D D.derivative) (k : ℕ) (_hCentral : k = 0 ∨ D.eval 0 ≠ 0)
    (A₀ A₁ A₂ S : K[X]),
    ∃ Q₀ : K[X], Q₀.degree < (D ^ 3 * X ^ k).degree ∧
      Q₀ %ₘ D = A₀ %ₘ D ∧ Q₀.derivative %ₘ D = A₁ %ₘ D ∧
      hasseDeriv 2 Q₀ %ₘ D = A₂ %ₘ D ∧ Q₀ %ₘ (X ^ k) = S %ₘ (X ^ k) ∧
      ∀ (a v : K), D.eval a ≠ 0 → a ^ k ≠ 0 → ∀ P : K[X],
        (readout.readout () () P.degree (D ^ 3 * X ^ k).degree ∧
          P %ₘ D = A₀ %ₘ D ∧ P.derivative %ₘ D = A₁ %ₘ D ∧
          hasseDeriv 2 P %ₘ D = A₂ %ₘ D ∧ P %ₘ (X ^ k) = S %ₘ (X ^ k) ∧
          P.eval a = v) ↔
        P = Q₀ + C ((v - Q₀.eval a) / (D.eval a ^ 3 * a ^ k)) * (D ^ 3 * X ^ k)

private abbrev pencilArena : Arena := ⟨signature, pencilLaw.{u}⟩
private abbrev wardArena : Arena := ⟨signature, wardLaw.{u}⟩

private theorem pencilRejected : ¬ pencilArena.{u}.Law unbounded := by
  intro h
  obtain ⟨U, V, -, -, -, -, hp⟩ :=
    h (K := ULift.{u} ℚ) (M := 1) (N := 1) monic_one monic_one isCoprime_one_left 0 0
  have bad := (hp 0 0 (by simp) (by simp) X).mp (by simp [unbounded, realize, modByMonic_one])
  simp [modByMonic_one] at bad

private theorem wardRejected : ¬ wardArena.{u}.Law unbounded := by
  intro h
  obtain ⟨Q₀, hd, -, -, -, -, hp⟩ :=
    h (K := ULift.{u} ℚ) (D := 1) monic_one isCoprime_one_left 0 (Or.inl rfl) 0 0 0 0
  have hQ₀ : Q₀ = 0 := by
    have hrem : Q₀ %ₘ 1 = Q₀ := (modByMonic_eq_self_iff monic_one).mpr (by simpa using hd)
    simpa [modByMonic_one] using hrem.symm
  have bad := (hp 0 0 (by simp) (by simp) X).mp (by simp [unbounded, realize, modByMonic_one])
  simp [hQ₀] at bad

private def pencilFamily :
    Registration pencilArena.{u} (type_of% @bounded_pencil_reconstruction.{u}) where
  actual := bounded
  bridge := Iff.rfl
  variation := ⟨@bounded_pencil_reconstruction, unbounded, pencilRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ pencilRejected
  dependence := dependence

private def wardFamily : Registration wardArena.{u} (type_of% @ward_pencil_reconstruction.{u}) where
  actual := bounded
  bridge := Iff.rfl
  variation := ⟨@ward_pencil_reconstruction, unbounded, wardRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ wardRejected
  dependence := dependence

def pencilAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@bounded_pencil_reconstruction.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction.pencilUnit
  realizationName := ``pencilFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pencilArena⟩
  objectArena := .source ⟨pencilArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pencilArena ⟨pencilFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ degree limit => degree ≤ limit) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def wardAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@ward_pencil_reconstruction.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction.wardUnit
  realizationName := ``wardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨wardArena⟩
  objectArena := .source ⟨wardArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wardArena ⟨wardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ degree limit => degree ≤ limit) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg",
        "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.GenusFive.WardPencilReconstruction
