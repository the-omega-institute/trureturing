import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
import Reg.Support.UniverseSingleReadout
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Observe the rank power, inclusion–exclusion sign, and equality pattern in the counts. -/

namespace Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.AdditiveTripleSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open scoped BigOperators

set_option autoImplicit false
noncomputable section

section

universe u v

private abbrev rankSignature :=
  signature (Σ E : Type u, Σ g : AddCommGroup E, Σ _ : @Module (ZMod 3) E _ g.toAddCommMonoid, ℕ)
    (fun p => Set p.1) (fun _ => ℕ)

private def rankActual : Realization rankSignature :=
  realize rankSignature (fun _ p rows =>
    letI := p.2.1
    letI := p.2.2.1
    3 ^ (p.2.2.2 * (Module.finrank (ZMod 3) p.1 -
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) rows)))) (fun e => nomatch e)

private def rankRejected : Realization rankSignature :=
  realize rankSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev rankArena : Arena where
  signature := rankSignature
  Law R := ∀ {E : Type u} [g : AddCommGroup E] [m : Module (ZMod 3) E]
      [Module.Finite (ZMod 3) E] (n : ℕ) (rows : Set E),
    Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) // ∀ r ∈ rows, f r = 0} =
      R.readout () ⟨E, g, m, n⟩ rows

private theorem rankRejectedLaw : ¬ rankArena.{u}.Law rankRejected := by
  intro h
  have he := h (E := ULift.{u} (ZMod 3)) 0 ∅
  rw [natCard_annihilatingRows] at he
  simp [rankRejected, realize] at he

private theorem rankDependence : ObservationalDependence rankSignature.{u} rankActual := by
  intro role
  refine ⟨⟨ULift.{u} (ZMod 3), inferInstance, inferInstance, 1⟩, ∅, Set.univ, ?_⟩
  have hspan :
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (∅ : Set (ULift.{u} (ZMod 3)))) = 0 := by
    rw [Submodule.span_empty]
    simp
  simp [rankActual, realize, hspan]

def rankFamily : Registration rankArena (type_of% (@natCard_annihilatingRows.{u})) where
  actual := rankActual
  bridge := Iff.rfl
  variation := ⟨@natCard_annihilatingRows.{u}, rankRejected, rankRejectedLaw⟩
  sensitivity := sensitivity rankArena.Law rankActual rankRejected rankRejectedLaw
  dependence := rankDependence

private abbrev signSignature :=
  signature (Type v) (fun β => Finset β) (fun _ => ℤ)

private def signActual : Realization signSignature.{v} :=
  realize signSignature (fun _ _ s => (-1 : ℤ) ^ s.card) (fun e => nomatch e)

private def signRejected : Realization signSignature.{v} :=
  realize signSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev signArena : Arena where
  signature := signSignature.{v}
  Law R := ∀ {E : Type u} [AddCommGroup E] [Module (ZMod 3) E] [Module.Finite (ZMod 3) E]
      {β : Type v} (n : ℕ) (rows : Set E) (pairs : Finset β) (collisionRow : β → E),
    (Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) //
       (∀ r ∈ rows, f r = 0) ∧ ∀ b ∈ pairs, f (collisionRow b) ≠ 0} : ℤ) =
      ∑ s ∈ pairs.powerset, R.readout () β s *
        (3 : ℤ) ^ (n * (Module.finrank (ZMod 3) E -
          Module.finrank (ZMod 3) (Submodule.span (ZMod 3)
            (rows ∪ collisionRow '' (s : Set β)))))

private theorem signRejectedLaw : ¬ signArena.{u, v}.Law signRejected := by
  intro h
  have he := h (E := ULift.{u} (ZMod 3)) 0 ∅ (∅ : Finset (PUnit.{v + 1})) (fun _ => 0)
  rw [natCard_annihilatingRows_avoiding] at he
  simp [signRejected, realize] at he

private theorem signDependence : ObservationalDependence signSignature.{v} signActual := by
  intro role
  refine ⟨PUnit.{v + 1}, ∅, {PUnit.unit}, ?_⟩
  change (-1 : ℤ) ^ (0 : ℕ) ≠ (-1 : ℤ) ^ (1 : ℕ)
  decide

def signFamily :
    Registration signArena (type_of% (@natCard_annihilatingRows_avoiding.{u, v})) where
  actual := signActual
  bridge := Iff.rfl
  variation := ⟨@natCard_annihilatingRows_avoiding.{u, v}, signRejected, signRejectedLaw⟩
  sensitivity := sensitivity signArena.Law signActual signRejected signRejectedLaw
  dependence := signDependence

set_option linter.checkUnivs false in
private abbrev patternParams :=
  Σ E : Type u, Σ g : AddCommGroup E, Σ m : @Module (ZMod 3) E _ g.toAddCommMonoid,
    Σ ι : Type v, Σ n : ℕ, Σ _ : (ι → E),
      @LinearMap (ZMod 3) (ZMod 3) _ _ (RingHom.id (ZMod 3)) E (Fin n → ZMod 3) _ _ m _

private abbrev patternSignature :=
  signature patternParams (fun p => Setoid p.2.2.2.1) (fun _ => Bool)

private def patternActual : Realization patternSignature :=
  realize patternSignature (fun _ p π =>
    letI := p.2.1
    letI := p.2.2.1
    let observed := EqualityPattern p.2.2.2.2.2.1 π p.2.2.2.2.2.2
    @decide observed (Classical.propDecidable observed)) (fun e => nomatch e)

private def patternRejected : Realization patternSignature :=
  realize patternSignature (fun _ _ _ => false) (fun e => nomatch e)

private theorem patternDependence :
    ObservationalDependence patternSignature.{v, u} patternActual := by
  intro role
  let E := ULift.{u} (ZMod 3)
  let ι := ULift.{v} Bool
  let points : ι → E := fun _ => 0
  let f : E →ₗ[ZMod 3] (Fin 0 → ZMod 3) := 0
  let indiscrete : Setoid ι := Setoid.ker (fun _ => ())
  let discrete : Setoid ι := Setoid.ker id
  refine ⟨⟨E, inferInstance, inferInstance, ι, 0, points, f⟩, indiscrete, discrete, ?_⟩
  have hall : EqualityPattern points indiscrete f := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  have hnot : ¬ EqualityPattern points discrete f := by
    intro h
    have he := (h ⟨false⟩ ⟨true⟩).mp rfl
    change (⟨false⟩ : ι) = ⟨true⟩ at he
    exact Bool.noConfusion (congrArg ULift.down he)
  simp [patternActual, realize, hall, hnot]

private theorem singletonPatternPositive :
    0 < patternRankCount (E := ULift.{u} (ZMod 3)) (ι := PUnit.{v + 1}) 0
      (fun _ => 0) (Setoid.ker id) := by
  apply (patternRankCount_pos_iff _ _ _).mpr
  exact ⟨0, fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩⟩

private abbrev patternCountArena : Arena where
  signature := patternSignature
  Law R := ∀ {E : Type u} [g : AddCommGroup E] [m : Module (ZMod 3) E]
      {ι : Type v} [Finite ι] [Module.Finite (ZMod 3) E]
      (n : ℕ) (points : ι → E) (π : Setoid ι),
    (Nat.card {f : E →ₗ[ZMod 3] (Fin n → ZMod 3) //
      R.readout () ⟨E, g, m, ι, n, points, f⟩ π = true} : ℤ) = patternRankCount n points π

private theorem patternCountRejected : ¬ patternCountArena.{u, v}.Law patternRejected := by
  intro h
  have he := h (E := ULift.{u} (ZMod 3)) (ι := PUnit.{v + 1}) 0 (fun _ => 0) (Setoid.ker id)
  let _ : IsEmpty {f : ULift.{u} (ZMod 3) →ₗ[ZMod 3] (Fin 0 → ZMod 3) // False} :=
    ⟨fun f => f.property⟩
  have hz : 0 = patternRankCount (E := ULift.{u} (ZMod 3)) (ι := PUnit.{v + 1}) 0
      (fun _ => 0) (Setoid.ker id) := by
    simpa [patternRejected, realize] using he
  exact ne_of_gt singletonPatternPositive hz.symm

def patternCountFamily :
    Registration patternCountArena.{u, v} (type_of% (@natCard_equalityPattern.{u, v})) where
  actual := patternActual
  bridge := by simp only [patternCountArena, patternActual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [patternCountArena, patternActual, realize, decide_eq_true_eq] using
    @natCard_equalityPattern.{u, v}, patternRejected, patternCountRejected⟩
  sensitivity := sensitivity patternCountArena.Law patternActual patternRejected patternCountRejected
  dependence := patternDependence

private abbrev patternPosArena : Arena where
  signature := patternSignature
  Law R := ∀ {E : Type u} [g : AddCommGroup E] [m : Module (ZMod 3) E]
      {ι : Type v} [Finite ι] [Module.Finite (ZMod 3) E]
      (n : ℕ) (points : ι → E) (π : Setoid ι),
    0 < patternRankCount n points π ↔
      ∃ f : E →ₗ[ZMod 3] (Fin n → ZMod 3), R.readout () ⟨E, g, m, ι, n, points, f⟩ π = true

private theorem patternPosRejected : ¬ patternPosArena.{u, v}.Law patternRejected := by
  intro h
  exact ((h (E := ULift.{u} (ZMod 3)) (ι := PUnit.{v + 1}) 0
    (fun _ => 0) (Setoid.ker id)).mp singletonPatternPositive).elim (fun _ hf => Bool.noConfusion hf)

def patternPosFamily :
    Registration patternPosArena.{u, v} (type_of% (@patternRankCount_pos_iff.{u, v})) where
  actual := patternActual
  bridge := by simp only [patternPosArena, patternActual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [patternPosArena, patternActual, realize, decide_eq_true_eq] using
    @patternRankCount_pos_iff.{u, v}, patternRejected, patternPosRejected⟩
  sensitivity := sensitivity patternPosArena.Law patternActual patternRejected patternPosRejected
  dependence := patternDependence

end

def rankRegistration.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natCard_annihilatingRows.{u}) (Realization rankSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.natCard_annihilatingRows.__information_unit
  realizationName := ``rankFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena.{u}⟩
  objectArena := .source ⟨rankArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source rankArena.{u} ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rankSignature.{u} (fun _ p rows =>
    letI := p.2.1
    letI := p.2.2.1
    3 ^ (p.2.2.2 * (Module.finrank (ZMod 3) p.1 -
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) rows)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def signRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natCard_annihilatingRows_avoiding.{u, v}) (Realization signSignature.{v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.natCard_annihilatingRows_avoiding.__information_unit
  realizationName := ``signFamily
  realizationSource := none
  generated := false
  arena := .source ⟨signArena.{u,v}⟩
  objectArena := .source ⟨signArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source signArena.{u,v} ⟨signFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signSignature.{v} (fun _ _ s => (-1 : ℤ) ^ s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def patternCountRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@natCard_equalityPattern.{u, v}) (Realization patternSignature.{v,u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.natCard_equalityPattern.__information_unit
  realizationName := ``patternCountFamily
  realizationSource := none
  generated := false
  arena := .source ⟨patternCountArena.{u,v}⟩
  objectArena := .source ⟨patternCountArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source patternCountArena.{u,v} ⟨patternCountFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize patternSignature.{v,u} (fun _ p π =>
    letI := p.2.1
    letI := p.2.2.1
    let observed := EqualityPattern p.2.2.2.2.2.1 π p.2.2.2.2.2.2
    @decide observed (Classical.propDecidable observed)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
    definition := none
    coordinates := #[0, 3, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def patternPosRegistration.{u, v} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@patternRankCount_pos_iff.{u, v}) (Realization patternSignature.{v,u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.AdditiveTripleSpectrum.patternRankCount_pos_iff.__information_unit
  realizationName := ``patternPosFamily
  realizationSource := none
  generated := false
  arena := .source ⟨patternPosArena.{u,v}⟩
  objectArena := .source ⟨patternPosArena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source patternPosArena.{u,v} ⟨patternPosFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize patternSignature.{v,u} (fun _ p π =>
    letI := p.2.1
    letI := p.2.2.1
    let observed := EqualityPattern p.2.2.2.2.2.1 π p.2.2.2.2.2.2
    @decide observed (Classical.propDecidable observed)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
    definition := none
    coordinates := #[0, 3, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.AdditiveTripleSpectrum.CollisionCount
