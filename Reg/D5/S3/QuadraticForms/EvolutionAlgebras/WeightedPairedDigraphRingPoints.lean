import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift

/-! Source-bound observations of weighted paired product-basis coefficients. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra (Support)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
  (productBasis coeff_fe coeff_ff)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints (UnitWeights coeff_map coeff_cases)

noncomputable section

private abbrev TestRing.{r} := ULift.{r} ℤ
private abbrev TestVertices.{v} := ULift.{v} Bool
private abbrev testVertex.{v} : TestVertices.{v} := ⟨false⟩

namespace Map

def Inputs.{r,v,t} :=
  Σ S : Type r, Σ V : Type v, Σ ring : CommRing S, Σ _ : Fintype V, Σ _ : V → V → S,
    Σ T : Type t, Σ targetRing : CommRing T,
    Σ _ : (letI := ring; letI := targetRing; S →+* T), V ⊕ V

abbrev signature.{r,v,t} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{r,v,t}
    (fun p => p.2.1 ⊕ p.2.1) (fun p => p.2.2.2.2.2.1)

private def observe.{r,v,t} (p : Inputs.{r,v,t}) :
    (p.2.1 ⊕ p.2.1) → p.2.2.2.2.2.1 :=
  match p with
  | ⟨_, _, _, finite, w, _, targetRing, f, i⟩ => fun j =>
    letI := targetRing
    letI := finite
    productBasis (fun v u => f (w v u)) i j

def actual.{r,v,t} : Realization signature.{r,v,t} :=
  realize signature (fun _ => observe) (fun a => nomatch a)

def rejected.{r,v,t} : Realization signature.{r,v,t} :=
  realize signature (fun _ p =>
    match p with
    | ⟨_, _, _, _, _, _, targetRing, _, _⟩ => fun _ =>
      letI := targetRing
      0) (fun a => nomatch a)

abbrev arena.{r,v,t} : Arena where
  signature := signature.{r,v,t}
  Law A := ∀ {S : Type r} {V : Type v} [ring : CommRing S] [finite : Fintype V]
    {w : V → V → S} {T : Type t} [targetRing : CommRing T] (f : S →+* T) (i j : V ⊕ V),
    f (productBasis w i j) = A.readout () ⟨S, V, ring, finite, w, T, targetRing, f, i⟩ j

private def testMap.{r,t} : TestRing.{r} →+* TestRing.{t} :=
  (Int.castRingHom _).comp
    { toFun := ULift.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private theorem rejectedLaw.{r,v,t} : ¬ arena.{r,v,t}.Law rejected.{r,v,t} := by
  intro law
  have h := law (w := fun _ _ => 0) testMap.{r,t} (.inr testVertex.{v}) (.inl testVertex.{v})
  change testMap (productBasis (fun _ _ => 0) (.inr testVertex.{v}) (.inl testVertex.{v})) = 0 at h
  simp at h

private theorem depends.{r,v,t} : ObservationalDependence signature.{r,v,t} actual.{r,v,t} := by
  intro role
  refine ⟨⟨TestRing.{r}, TestVertices.{v}, inferInstance, inferInstance, fun _ _ => 0,
    TestRing.{t}, inferInstance, testMap.{r,t}, .inr testVertex⟩,
    .inl testVertex, .inr testVertex, fun h => ?_⟩
  change productBasis (fun (_ _ : TestVertices.{v}) => testMap.{r,t} 0) (.inr testVertex)
      (.inl testVertex) =
    productBasis (fun _ _ => testMap.{r,t} 0) (.inr testVertex) (.inr testVertex) at h
  simp at h

def evidence.{r,v,t} :
    Registration arena.{r,v,t} (type_of% @coeff_map.{r,v,t}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_map, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration.{r,v,t} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coeff_map.{r,v,t}) (Realization signature.{r,v,t}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints.coeff_map.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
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
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
    definition := none
    coordinates := #[0, 1, 4, 5, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Map

namespace Cases

abbrev Inputs.{r,v} :=
  Σ S : Type r, Σ V : Type v, Σ _ : CommRing S, Σ _ : Fintype V,
    Σ _ : V → V → Prop, Σ _ : V → V → S, V ⊕ V

abbrev signature.{r,v} : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{r,v}
    (fun p => p.2.1 ⊕ p.2.1) (fun p => p.1)

def actual.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ p j =>
    letI := p.2.2.1
    letI := p.2.2.2.1
    productBasis p.2.2.2.2.2.1 p.2.2.2.2.2.2 j) (fun a => nomatch a)

def rejected.{r,v} : Realization signature.{r,v} :=
  realize signature (fun _ p _ => letI := p.2.2.1; 1) (fun a => nomatch a)

abbrev arena.{r,v} : Arena where
  signature := signature.{r,v}
  Law A := ∀ {S : Type r} {V : Type v} [ring : CommRing S] [finite : Fintype V]
    {E : V → V → Prop} {w : V → V → S} (_hE : ∀ v, ¬ E v v) (_hw : UnitWeights E w)
    (i j : V ⊕ V), (Support E i j → IsUnit (productBasis w i j)) ∧
      (¬ Support E i j → A.readout () ⟨S, V, ring, finite, E, w, i⟩ j = 0)

private theorem rejectedLaw.{r,v} : ¬ arena.{r,v}.Law rejected.{r,v} := by
  intro law
  have h := (law (E := fun _ _ => False) (w := fun _ _ => (0 : TestRing.{r}))
    (fun _ h => h) (by simp [UnitWeights]) (.inr testVertex.{v}) (.inr testVertex.{v})).2
  have hOne := h (by simp [Support])
  change (1 : TestRing.{r}) = 0 at hOne
  exact one_ne_zero hOne

private theorem depends.{r,v} : ObservationalDependence signature.{r,v} actual.{r,v} := by
  intro role
  refine ⟨⟨TestRing.{r}, TestVertices.{v}, inferInstance, inferInstance, fun _ _ => False,
    fun _ _ => 0, .inr testVertex⟩, .inl testVertex, .inr testVertex, fun h => ?_⟩
  change productBasis (fun (_ _ : TestVertices.{v}) => (0 : TestRing.{r})) (.inr testVertex)
      (.inl testVertex) =
    productBasis (fun _ _ => (0 : TestRing.{r})) (.inr testVertex) (.inr testVertex) at h
  simp at h

def evidence.{r,v} :
    Registration arena.{r,v} (type_of% @coeff_cases.{r,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coeff_cases, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := depends

def registration.{r,v} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coeff_cases.{r,v}) (Realization signature.{r,v}) Unit Unit where
  unitName := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints.coeff_cases.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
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
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
    definition := none
    coordinates := #[0, 1, 4, 5, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cases

end

end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
