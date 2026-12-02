import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading

/-! The power of a unit supplies a readout in the affine Kummer comparison. -/

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit
open AlgebraicGeometry CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory Polynomial

noncomputable section

universe u

private abbrev Parameters := Σ T : Type u, Σ _ : CommRing T, ℕ

abbrev signature : DependentFamily.Signature.{u+1,u,0,u,0} where
  Params := Parameters.{u}
  State p := @Units p.1 p.2.1.toMonoid
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def power (_ : Unit) (p : Parameters.{u}) :
    signature.State p → signature.Output () p :=
  letI := p.2.1
  fun v => (show p.1 from ((show p.1ˣ from v) : p.1) ^ p.2.2)

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature power (fun e => nomatch e)

private def erased : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature (fun _ p _ => letI := p.2.1; (0 : p.1))
    (fun e => nomatch e)

private def law (R : DependentFamily.Realization signature.{u}) : Prop :=
  ∀ {K T : Type u} [Field K] [inst : CommRing T] [Algebra K T] {n : ℕ} [NeZero n]
    [Nontrivial T]
    (act : affine K T ⊗ affine K (AddMonoidAlgebra K (ZMod n)) ⟶ affine K T)
    (_hact : IsAffineRightAction act)
    [IsIso (lift (fst (affine K T) (affine K (AddMonoidAlgebra K (ZMod n)))) act)],
    ∃ (s : Kˣ) (v : Tˣ) (e : AdjoinRoot (X ^ n - C (s : K)) ≃ₐ[K] T),
      (v : T) ∈ weightSpace (actionPullback act) 1 ∧
      R.readout () ⟨T, inst, n⟩ v = algebraMap K T (s : K) ∧
      e (AdjoinRoot.root _) = (v : T) ∧
      ∀ i, weightSpace (actionPullback act) i = (Submodule.span K
        ({AdjoinRoot.root (X ^ n - C (s : K)) ^ i.val} : Set _)).map e.toLinearMap

abbrev arena : DependentFamily.Arena.{u+1,u,0,u,0} := ⟨signature, law⟩

private def tensorTerminal {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y : C} (hX : IsTerminal X) (hY : IsTerminal Y) : IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun A => lift (hX.from A) (hY.from A)) (by
    intro A f
    apply CartesianMonoidalCategory.hom_ext
    · exact hX.hom_ext _ _
    · exact hY.hom_ext _ _)

private theorem erased_fails : ¬ law erased.{u} := by
  let K := ULift.{u} ℚ
  let : Field K := inferInstanceAs (Field (ULift.{u} ℚ))
  let X := affine K K
  let G := affine K (AddMonoidAlgebra K (ZMod 1))
  let spec := algSpec (CommRingCat.of K)
  let : PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of K)) :=
    preservesLimitsOfSize_algSpec
  let hX : IsTerminal X := (terminalOpOfInitial (CommAlgCat.isInitialSelf (R := K))).isTerminalObj
    (algSpec (CommRingCat.of K))
  let trivialGroupAlgebra : AddMonoidAlgebra K (ZMod 1) ≃ₐ[K] K :=
    AddMonoidAlgebra.uniqueAlgEquiv K (ZMod 1)
  let hG : IsTerminal G := hX.ofIso (spec.mapIso (CommAlgCat.isoMk trivialGroupAlgebra).op)
  have hact : IsAffineRightAction (fst X G) :=
    ⟨hX.hom_ext _ _, hX.hom_ext _ _⟩
  let : IsIso (lift (fst X G) (fst X G)) :=
    isIso_of_isTerminal (tensorTerminal hX hG) (tensorTerminal hX hX) _
  intro h
  obtain ⟨s, _, _, _, hz, _, _⟩ := h (K := K) (T := K) (n := 1) (fst X G) hact
  exact s.ne_zero (by simpa [erased, DependentFamily.realize] using hz.symm)

abbrev sourceScope := type_of% (@exists_kummer_coordinate_of_affine_torsor.{u})

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_kummer_coordinate_of_affine_torsor, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    let K := ULift.{u} ℚ
    let : Field K := inferInstanceAs (Field (ULift.{u} ℚ))
    let two : K := ULift.up 2
    have htwo : two ≠ 0 := by
      intro h
      have hq : (2 : ℚ) = 0 := congrArg ULift.down h
      norm_num at hq
    let v : Kˣ := Units.mk0 two htwo
    refine ⟨⟨K, inferInstance, 1⟩, (1 : Kˣ), v, ?_⟩
    change (1 : K) ^ (1 : ℕ) ≠ two ^ (1 : ℕ)
    simp only [pow_one]
    intro h
    have hq : (1 : ℚ) = 2 := congrArg ULift.down h
    norm_num at hq

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, u, 0, u, 0, 0}
      (@exists_kummer_coordinate_of_affine_torsor.{u})
      (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading.exists_kummer_coordinate_of_affine_torsor.__information_unit
  realizationName := `Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature power (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
    definition := none
    coordinates := #[1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 12
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.Q43MuCoactionGrading
