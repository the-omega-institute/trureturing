import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
import Reg.Support.UniverseSingleReadout

/-! The scalar coordinate read by the lifted action at the identity core. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization

open LeanInformationAudit
open _root_.D5.S3.FiniteGroups.CayleyDigraph.Subdivision
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints (UnitWeights)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
  (Coordinates)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
  (actionLinear actionLinear_apply tagPhase)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization

universe k s t q

noncomputable section

set_option linter.checkUnivs false in
abbrev Inputs :=
  Σ (K : Type k) (S : Type s) (Q : Type q) (a : CommRing K) (b : CommRing S)
    (g : Group Q) (m : ℕ) (_ : letI := a; letI := g; Cocycle K Q m),
    letI := a; letI := b; K →+* S

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,s,q}
    (fun ⟨_, _, _, a, b, g, _, c, φ⟩ =>
      letI := a; letI := b; letI := g; Extension c φ)
    (fun ⟨_, S, _, _, b, _, m, _, _⟩ =>
      letI := b; rootsOfUnity (m - 1) S)

def actual : Realization signature.{k,s,q} :=
  realize signature (fun _ ⟨_, _, _, a, b, g, _, _, _⟩ x =>
    letI := a; letI := b; letI := g; x.scalar) (fun e => nomatch e)

def rejected : Realization signature.{k,s,q} :=
  realize signature (fun _ ⟨_, _, _, _, b, _, _, _, _⟩ _ =>
    letI := b; 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{k,s,q}
  Law A := ∀ {K : Type k} {S : Type s} {Q : Type q} [a : CommRing K] [b : CommRing S]
    [g : Group Q] {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m)
    (φ : K →+* S) (x : Extension c φ),
    (pointParameters c φ (code := code) x).phase (.core 1) =
      A.readout () ⟨K, S, Q, a, b, g, m, c, φ⟩ x

private abbrev SampleK := ULift.{k} ℚ
private abbrev SampleS := ULift.{s} ℚ
private abbrev SampleQ := PUnit.{q + 1}

private def sampleCocycle : Cocycle SampleK.{k} SampleQ.{q} 3 where
  value _ _ := 1
  one_left _ := rfl
  one_right _ := rfl
  law _ _ _ := rfl

private def sampleMap : SampleK.{k} →+* SampleS.{s} :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

private def negativeRoot : rootsOfUnity (3 - 1) SampleS.{s} :=
  rootsOfUnity.mkOfPowEq (-1 : SampleS.{s}) (neg_one_pow_two (R := SampleS.{s}))

private theorem negativeRoot_ne_one : (negativeRoot : rootsOfUnity 2 SampleS.{s}) ≠ 1 := by
  intro h
  have he := congrArg (fun z : rootsOfUnity 2 SampleS.{s} => z.val.val) h
  have hr : (-1 : ℚ) = 1 := congrArg ULift.down he
  exact (by decide : (-1 : ℚ) ≠ 1) hr

private theorem rejectedLaw : ¬ arena.{k,s,q}.Law rejected := by
  intro h
  let x : Extension sampleCocycle.{k,q} sampleMap.{k,s} := ⟨negativeRoot, 1⟩
  have he := h (code := fun _ => 0) sampleCocycle sampleMap x
  rw [pointParameters_root] at he
  exact negativeRoot_ne_one he

def evidence : Registration arena.{k,s,q} (type_of% @pointParameters_root.{k,s,q}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pointParameters_root.{k,s,q}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := fun _ =>
    ⟨⟨SampleK, SampleS, SampleQ, inferInstance, inferInstance, inferInstance, 3,
      sampleCocycle, sampleMap⟩, ⟨negativeRoot, 1⟩, ⟨1, 1⟩, negativeRoot_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pointParameters_root.{k,s,q}) (Realization signature.{k,s,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization.pointParameters_root
      |>.str "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,s,q}⟩
  objectArena := .source ⟨arena.{k,s,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,s,q} ⟨evidence.{k,s,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
    definition := none
    coordinates := #[0, 1, 2, 6, 8, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

section Weights

set_option linter.checkUnivs false in
abbrev WeightInputs :=
  Σ (K : Type k) (Q : Type q) (a : CommRing K) (g : Group Q) (m : ℕ)
    (_ : Option Q → ℕ), letI := a; letI := g; Cocycle K Q m

abbrev weightSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature WeightInputs.{k,q}
    (fun ⟨_, _, _, _, _, code, _⟩ => Vertex code)
    (fun ⟨K, _, _, _, _, code, _⟩ => Vertex code → K)

def actualWeights : Realization weightSignature.{k,q} :=
  realize weightSignature (fun _ ⟨_, _, a, g, _, _, c⟩ v =>
    letI := a; letI := g; weight c v) (fun e => nomatch e)

def rejectedWeights : Realization weightSignature.{k,q} :=
  realize weightSignature (fun _ ⟨_, _, a, _, _, _, _⟩ _ _ =>
    letI := a; 0) (fun e => nomatch e)

abbrev weightArena : Arena where
  signature := weightSignature.{k,q}
  Law A := ∀ {K : Type k} {Q : Type q} [a : CommRing K] [g : Group Q] {m : ℕ}
    {code : Option Q → ℕ} (c : Cocycle K Q m),
    UnitWeights adj (A.readout () ⟨K, Q, a, g, m, code, c⟩)

private def sampleCode : Option SampleQ.{q} → ℕ := fun _ => 0

private theorem entryEdge : adj (.core 1) (entry (code := sampleCode.{q}) 1 none) :=
  ⟨none, rfl⟩

private theorem rejectedWeightsLaw : ¬ weightArena.{k,q}.Law rejectedWeights := by
  intro h
  exact not_isUnit_zero ((h (code := sampleCode) sampleCocycle _ _).1 entryEdge)

def weightEvidence : Registration weightArena.{k,q} (type_of% @unitWeights.{k,q}) where
  actual := actualWeights
  bridge := Iff.rfl
  variation := ⟨@unitWeights.{k,q}, rejectedWeights, rejectedWeightsLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedWeightsLaw
  dependence := by
    intro _
    let v : Vertex sampleCode.{q} := .core 1
    let u : Vertex sampleCode.{q} := entry 1 none
    refine ⟨⟨SampleK, SampleQ, inferInstance, inferInstance, 3, sampleCode,
      sampleCocycle⟩, v, u, ?_⟩
    intro h
    have hw := unitWeights sampleCocycle.{k,q} (code := sampleCode)
    exact ((hw v u).1 entryEdge).ne_zero
      ((congrFun h u).trans ((hw u u).2 (adj_irrefl u)))

def weightRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@unitWeights.{k,q}) (Realization weightSignature.{k,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization.unitWeights |>.str
      "__information_unit"
  realizationName := ``weightEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨weightArena.{k,q}⟩
  objectArena := .source ⟨weightArena.{k,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source weightArena.{k,q} ⟨weightEvidence.{k,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature actualWeights.readout actualWeights.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
    definition := none
    coordinates := #[0, 1, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Weights

section Naturality

set_option linter.checkUnivs false in
abbrev NaturalInputs :=
  Σ (K : Type k) (S : Type s) (Q : Type q) (a : CommRing K) (b : CommRing S)
    (g : Group Q) (m : ℕ) (code : Option Q → ℕ)
    (c : letI := a; letI := g; Cocycle K Q m)
    (φ : letI := a; letI := b; K →+* S)
    (_ : letI := a; letI := b; letI := g; Extension c φ), Coordinates S (Vertex code)

abbrev naturalSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature NaturalInputs.{k,s,q}
    (fun ⟨_, _, _, _, _, _, _, code, _, _, _, _⟩ => Vertex code ⊕ Vertex code)
    (fun ⟨_, S, _, _, _, _, _, _, _, _, _, _⟩ => S)

def actualAction : Realization naturalSignature.{k,s,q} :=
  realize naturalSignature (fun _ ⟨_, _, _, a, b, g, _, _, c, φ, p, x⟩ i =>
    letI := a; letI := b; letI := g; actionLinear (pointParameters c φ p) x i)
    (fun e => nomatch e)

def rejectedAction : Realization naturalSignature.{k,s,q} :=
  realize naturalSignature (fun _ ⟨_, _, _, _, b, _, _, _, _, _, _, _⟩ _ =>
    letI := b; 0) (fun e => nomatch e)

abbrev naturalArena : Arena where
  signature := naturalSignature.{k,s,q}
  Law A := ∀ {K : Type k} {S : Type s} {T : Type t} {Q : Type q}
    [a : CommRing K] [b : CommRing S] [CommRing T] [g : Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S)
    (f : S →+* T) (p : Extension c φ) (x : Coordinates S (Vertex code))
    (i : Vertex code ⊕ Vertex code),
    f (A.readout () ⟨K, S, Q, a, b, g, m, code, c, φ, p, x⟩ i) =
      actionLinear (pointParameters c (f.comp φ) (Extension.map c φ f p)) (f ∘ x) i

private def samplePoint : Extension sampleCocycle.{k,q} sampleMap.{k,s} := ⟨1, 1⟩

private def sampleIndex : Vertex sampleCode.{q} ⊕ Vertex sampleCode.{q} := .inl (.core 1)

private theorem sampleAction_atRoot (x : Coordinates SampleS.{s} (Vertex sampleCode.{q})) :
    actionLinear (pointParameters sampleCocycle sampleMap samplePoint.{k,s,q}) x sampleIndex =
      x sampleIndex := by
  let params := pointParameters sampleCocycle sampleMap (code := sampleCode) samplePoint.{k,s,q}
  have h := actionLinear_apply params x sampleIndex
  change actionLinear params x sampleIndex =
    ((params.phase (.core 1)).val : SampleS.{s}) * x sampleIndex at h
  simpa only [params, pointParameters_root, samplePoint, Subgroup.coe_one, Units.val_one,
    one_mul] using h

private theorem sampleAction_atOtherRoot (x : Coordinates SampleS.{s} (Vertex sampleCode.{q})) :
    actionLinear (pointParameters sampleCocycle sampleMap samplePoint.{k,s,q}) x (.inr (.core 1)) =
      x (.inr (.core 1)) := by
  let params := pointParameters sampleCocycle sampleMap (code := sampleCode) samplePoint.{k,s,q}
  have h := actionLinear_apply params x (.inr (.core 1))
  change actionLinear params x (.inr (.core 1)) =
    ((params.phase (.core 1)).val : SampleS.{s}) * x (.inr (.core 1)) at h
  simpa only [params, pointParameters_root, samplePoint, Subgroup.coe_one, Units.val_one,
    one_mul] using h

private theorem rejectedActionLaw : ¬ naturalArena.{k,s,t,q}.Law rejectedAction := by
  intro h
  let f : SampleS.{s} →+* SampleS.{t} :=
    ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom
  have he := h sampleCocycle sampleMap f samplePoint.{k,s,q} (fun _ => 1) sampleIndex
  rw [← pointAction_natural] at he
  change f 0 = f (actionLinear (pointParameters sampleCocycle sampleMap samplePoint.{k,s,q})
    (fun _ => 1) sampleIndex) at he
  rw [sampleAction_atRoot, map_zero, map_one] at he
  exact zero_ne_one he

def naturalEvidence : Registration naturalArena.{k,s,t,q} (type_of% @pointAction_natural.{k,s,t,q})
    where
  actual := actualAction
  bridge := Iff.rfl
  variation := ⟨@pointAction_natural.{k,s,t,q}, rejectedAction, rejectedActionLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedActionLaw
  dependence := by
    intro _
    let x : Coordinates SampleS.{s} (Vertex sampleCode.{q}) := Sum.elim (fun _ => 0) (fun _ => 1)
    refine ⟨⟨SampleK, SampleS, SampleQ, inferInstance, inferInstance, inferInstance, 3,
      sampleCode, sampleCocycle, sampleMap, samplePoint, x⟩, sampleIndex, .inr (.core 1), ?_⟩
    change actionLinear _ x sampleIndex ≠ actionLinear _ x (.inr (.core 1))
    rw [sampleAction_atRoot, sampleAction_atOtherRoot]
    exact (zero_ne_one : (0 : SampleS.{s}) ≠ 1)

def naturalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@pointAction_natural.{k,s,t,q}) (Realization naturalSignature.{k,s,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
      |>.str "pointAction_natural" |>.str "__information_unit"
  realizationName := ``naturalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨naturalArena.{k,s,t,q}⟩
  objectArena := .source ⟨naturalArena.{k,s,t,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source naturalArena.{k,s,t,q} ⟨naturalEvidence.{k,s,t,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize naturalSignature actualAction.readout actualAction.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
    definition := none
    coordinates := #[0, 1, 3, 8, 9, 10, 11, 13, 14]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Naturality

section Normalization

set_option linter.checkUnivs false in
abbrev NormalizationInputs :=
  Σ (K : Type k) (Q : Type q) (a : CommRing K) (g : Group Q) (m : ℕ)
    (_ : Option Q → ℕ), letI := a; letI := g; Cocycle K Q m

abbrev normalizationSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature NormalizationInputs.{k,q}
    (fun ⟨_, Q, _, _, _, _, _⟩ => Q)
    (fun ⟨K, _, a, _, m, code, _⟩ => letI := a; Vertex code → rootsOfUnity (m - 1) K)

def actualPhase : Realization normalizationSignature.{k,q} :=
  realize normalizationSignature (fun _ ⟨_, _, a, g, _, _, c⟩ x =>
    letI := a; letI := g; (normalizedParameters c x).phase) (fun e => nomatch e)

def rejectedPhase : Realization normalizationSignature.{k,q} :=
  realize normalizationSignature (fun _ ⟨_, _, a, g, _, _, c⟩ x _ =>
    letI := a; letI := g; c.value x x) (fun e => nomatch e)

abbrev normalizationArena : Arena where
  signature := normalizationSignature.{k,q}
  Law A := ∀ {K : Type k} {Q : Type q} [a : CommRing K] [g : Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (x : Q),
    A.readout () ⟨K, Q, a, g, m, code, c⟩ x (.core 1) = 1

private abbrev IntegerGroup := Multiplicative (ULift.{q} ℤ)

private def generator : IntegerGroup.{q} := Multiplicative.ofAdd ⟨1⟩

private def cochain (x : IntegerGroup.{q}) : rootsOfUnity 2 SampleK.{k} :=
  if x = Multiplicative.ofAdd ⟨2⟩ then negativeRoot else 1

private theorem cochain_one : cochain.{k,q} 1 = 1 := by
  rw [cochain, ite_eq_right]
  decide

private def coboundary : Cocycle SampleK.{k} IntegerGroup.{q} 3 where
  value x y := cochain x * cochain y / cochain (x * y)
  one_left x := by rw [cochain_one, one_mul, one_mul, div_self']
  one_right x := by rw [cochain_one, mul_one, mul_one, div_self']
  law x y z := by
    change cochain x * cochain y / cochain (x * y) *
        (cochain (x * y) * cochain z / cochain (x * y * z)) =
      cochain y * cochain z / cochain (y * z) *
        (cochain x * cochain (y * z) / cochain (x * (y * z)))
    rw [mul_assoc x y z]
    calc
      _ = (cochain x * cochain y * cochain z) / cochain (x * (y * z)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ = (cochain x * cochain y * cochain z * (cochain (x * (y * z)))⁻¹) *
              ((cochain (x * y))⁻¹ * cochain (x * y)) := by ac_rfl
          _ = _ := by rw [inv_mul_cancel, mul_one]
      _ = _ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ = (cochain x * cochain y * cochain z * (cochain (x * (y * z)))⁻¹) *
              ((cochain (y * z))⁻¹ * cochain (y * z)) := by rw [inv_mul_cancel, mul_one]
          _ = _ := by ac_rfl

private theorem coboundary_generator : (coboundary.{k,q}.value generator generator) ≠ 1 := by
  change cochain generator * cochain generator / cochain (generator * generator) ≠ 1
  have hg : cochain.{k,q} generator = 1 := by
    rw [cochain, ite_eq_right]
    decide
  have hp : cochain.{k,q} (generator * generator) = negativeRoot := by
    have he : generator.{q} * generator = Multiplicative.ofAdd ⟨2⟩ := rfl
    rw [cochain, ite_eq_left he]
  rw [hg, hp, mul_one, one_div]
  exact fun h => negativeRoot_ne_one (inv_eq_one.mp h)

private theorem rejectedPhaseLaw : ¬ normalizationArena.{k,q}.Law rejectedPhase := by
  intro h
  exact coboundary_generator.{k,q} (h (code := fun _ => 0) coboundary.{k,q} generator)

def normalizationEvidence : Registration normalizationArena.{k,q}
    (type_of% @normalizedParameters_root.{k,q}) where
  actual := actualPhase
  bridge := Iff.rfl
  variation := ⟨@normalizedParameters_root.{k,q}, rejectedPhase, rejectedPhaseLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedPhaseLaw
  dependence := by
    intro _
    let code : Option IntegerGroup.{q} → ℕ := fun _ => 0
    refine ⟨⟨SampleK, IntegerGroup, inferInstance, inferInstance, 3, code, coboundary⟩,
      generator, 1, ?_⟩
    intro he
    have hp := congrFun he (.core generator)
    change coboundary.{k,q}.value generator generator = coboundary.{k,q}.value 1 generator at hp
    rw [Cocycle.one_left] at hp
    exact coboundary_generator.{k,q} hp

def normalizationRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@normalizedParameters_root.{k,q}) (Realization normalizationSignature.{k,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
      |>.str "normalizedParameters_root" |>.str "__information_unit"
  realizationName := ``normalizationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨normalizationArena.{k,q}⟩
  objectArena := .source ⟨normalizationArena.{k,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normalizationArena.{k,q} ⟨normalizationEvidence.{k,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize normalizationSignature actualPhase.readout actualPhase.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
    definition := none
    coordinates := #[0, 1, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Normalization

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
