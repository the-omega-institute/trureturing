import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Veronese.CompoundExteriorPower
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit

/-! Characteristic-polynomial observations for the ordered-minor exterior-power bridges. -/

namespace Reg.D5.S3.Combinatorics.Veronese.CompoundExteriorPower

open LeanInformationAudit Matrix Polynomial
open _root_.D5.S3.Combinatorics.Veronese.PrincipalMinors
open _root_.D5.S3.Combinatorics.Veronese.CompoundExteriorPower
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section

private theorem card_zero_minor : Fintype.card (MinorIndex 0 0) = 1 := by
  have : Unique (MinorIndex 0 0) :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun x => Subtype.ext (funext fun i => Fin.elim0 i) }
  exact Fintype.card_unique

private theorem card_one_minor : Fintype.card (MinorIndex 0 1) = 0 := by
  have : IsEmpty (MinorIndex 0 1) := ⟨fun x => Fin.elim0 (x.val 0)⟩
  exact Fintype.card_of_isEmpty

namespace RealCompound

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ n : ℕ, Matrix (Fin n) (Fin n) ℝ) (fun _ => ℕ) (fun _ => ℝ[X])

private def actual : Realization signature :=
  realize signature (fun _ p k => (compound p.2 k).charpoly) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
    R.readout () ⟨n, A⟩ k = (exteriorPower.map k A.toLin').charpoly

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (0 : Matrix (Fin 0) (Fin 0) ℝ) 0
  change (0 : ℝ[X]) = (exteriorPower.map 0
    (0 : Matrix (Fin 0) (Fin 0) ℝ).toLin').charpoly at he
  exact (LinearMap.charpoly_monic _).ne_zero he.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
  intro h
  change (compound (0 : Matrix (Fin 0) (Fin 0) ℝ) 0).charpoly =
    (compound (0 : Matrix (Fin 0) (Fin 0) ℝ) 1).charpoly at h
  have hd := congrArg Polynomial.natDegree h
  simp only [Matrix.charpoly_natDegree_eq_dim, card_zero_minor, card_one_minor] at hd
  omega

def evidence : Registration arena (type_of% @compound_charpoly_eq_exteriorPower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compound_charpoly_eq_exteriorPower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compound_charpoly_eq_exteriorPower) (Realization signature) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.Veronese.CompoundExteriorPower.compound_charpoly_eq_exteriorPower
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Veronese.CompoundExteriorPower.RealCompound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Veronese.CompoundExteriorPower
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end RealCompound

namespace GeneralMinors

universe u v

set_option linter.checkUnivs false in
/-- The entire source parameter fiber, with its original algebra dictionaries. -/
private abbrev Parameters :=
  Σ R : Type u, Σ V : Type v, Σ field : Field R, Σ group : AddCommGroup V,
    Σ mod : (letI := field; letI := group; Module R V), Σ n : ℕ,
      Σ _ : (letI := field; letI := group; letI := mod; Module.Basis (Fin n) R V),
        (letI := field; letI := group; letI := mod; Module.End R V)

private abbrev signature : Signature where
  Params := Parameters.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p :=
    letI := p.2.2.1
    Polynomial p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p k =>
    match p with
    | ⟨_, _, field, group, mod, _, b, f⟩ =>
      letI := field
      letI := group
      letI := mod
      (orderedMinors (LinearMap.toMatrix b b f) k).charpoly)
    (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ p _ =>
    letI := p.2.2.1
    0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {K : Type u} {V : Type v} [field : Field K] [group : AddCommGroup V]
    [mod : Module K V] [FiniteDimensional K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V) (f : Module.End K V) (k : ℕ),
    R.readout () ⟨K, V, field, group, mod, n, b, f⟩ k = (exteriorPower.map k f).charpoly

private def emptyFiber : Parameters.{u,v} :=
  ⟨ULift.{u} ℚ, PUnit.{v+1}, inferInstance, inferInstance, inferInstance, 0,
    Module.Basis.empty _, 0⟩

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  have he := h (Module.Basis.empty (PUnit.{v+1}) :
    Module.Basis (Fin 0) (ULift.{u} ℚ) PUnit.{v+1}) 0 0
  change (0 : Polynomial (ULift.{u} ℚ)) = (exteriorPower.map 0
    (0 : Module.End (ULift.{u} ℚ) PUnit.{v+1})).charpoly at he
  exact (LinearMap.charpoly_monic _).ne_zero he.symm

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  refine ⟨emptyFiber, 0, 1, ?_⟩
  intro h
  have hd := congrArg (fun p : Polynomial (ULift.{u} ℚ) => p.natDegree) h
  change (orderedMinors (LinearMap.toMatrix
    (Module.Basis.empty (PUnit.{v+1}) : Module.Basis (Fin 0) (ULift.{u} ℚ) PUnit.{v+1})
    (Module.Basis.empty (PUnit.{v+1})) 0) 0).charpoly.natDegree =
    (orderedMinors (LinearMap.toMatrix
    (Module.Basis.empty (PUnit.{v+1}) : Module.Basis (Fin 0) (ULift.{u} ℚ) PUnit.{v+1})
    (Module.Basis.empty (PUnit.{v+1})) 0) 1).charpoly.natDegree at hd
  simp only [Matrix.charpoly_natDegree_eq_dim, card_zero_minor, card_one_minor] at hd
  omega

def evidence : Registration arena.{u,v} (type_of% @minors_charpoly_eq_exteriorPower.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minors_charpoly_eq_exteriorPower, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact (h (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minors_charpoly_eq_exteriorPower.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := .str
    `D5.S3.Combinatorics.Veronese.CompoundExteriorPower.minors_charpoly_eq_exteriorPower
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Veronese.CompoundExteriorPower.GeneralMinors.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Veronese.CompoundExteriorPower
    definition := none
    coordinates := #[0, 1, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end GeneralMinors

end

end Reg.D5.S3.Combinatorics.Veronese.CompoundExteriorPower
