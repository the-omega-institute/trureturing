import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse

/-! Source-bound observations of the cap, ordered phase map and signal calibration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.RTDoubleSwap.PhaseConverse

noncomputable section

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def capActual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ g => 2*g) (fun e => nomatch e)

private def capErased : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev capsArena : Arena where
  signature := scalarSignature
  Law F := ∀ {g A B X Y : ℝ} (_hg : 0<g) (_ha : 0<A) (_hb : 0<B)
    (_hx : 0<X) (_hy : 0<Y) (_h : constraints g A B X Y),
    A≤F.readout () () g ∧ B≤2*g ∧ X≤2*g ∧ Y≤2*g

private theorem capsErasedFails : ¬ capsArena.Law capErased := by
  intro h
  have bad := @h 1 2 (32/25) (1/5) (9/5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [constraints])
  norm_num [capErased, realize] at bad

def capsFamily : Registration capsArena (type_of% @caps) where
  actual := capActual
  bridge := Iff.rfl
  variation := ⟨@caps, capErased, capsErasedFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    capsArena.Law capActual capErased capsErasedFails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    norm_num [capActual, realize]

private abbrev phaseSignature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => Fin 4 → ℝ × ℝ)

private def phaseActual : Realization phaseSignature :=
  realize phaseSignature (fun _ p t => phaseAt p.1 p.2.1 p.2.2 t) (fun e => nomatch e)

private def phaseErased : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ _ => (0,0)) (fun e => nomatch e)

private abbrev phaseArena : Arena where
  signature := phaseSignature
  Law F := ∀ {g A B X Y : ℝ} (_hg : 0<g) (_ha : 0<A) (_hb : 0<B)
    (_hx : 0<X) (_hy : 0<Y),
    constraints g A B X Y ↔
      ∃ c s d t : ℝ, record g A B X Y c s d t ∧
        Function.Injective (F.readout () ⟨c,s,d⟩ t)

private theorem phaseErasedFails : ¬ phaseArena.Law phaseErased := by
  intro h
  obtain ⟨c,s,d,t,_,hinj⟩ := (@h 1 2 (32/25) (1/5) (9/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mp (by norm_num [constraints])
  have bad : (0 : Fin 4) = 1 := hinj (by rfl)
  norm_num at bad

def phaseFamily : Registration phaseArena (type_of% @phase_equivalence) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@phase_equivalence, phaseErased, phaseErasedFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    phaseArena.Law phaseActual phaseErased phaseErasedFails
  dependence := by
    intro _
    refine ⟨⟨0,1,1⟩, 0, 1, ?_⟩
    intro h
    have hz := congrArg (fun f : Fin 4 → ℝ × ℝ => (f 2).2) h
    norm_num [phaseActual, realize, phaseAt] at hz

private def screenActual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ delta => 2*delta*(1-delta)) (fun e => nomatch e)

private def screenChanged : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 10) (fun e => nomatch e)

private abbrev screenArena : Arena where
  signature := scalarSignature
  Law F := ∀ {P Q k delta A B : ℝ}
    (_hP0 : 0<P) (_hP1 : P<1) (_hQ0 : 0<Q) (_hQ1 : Q<1)
    (_hd0 : 0<delta) (_hd1 : delta<1/4) (_ha : 0<A) (_hb : 0<B)
    (_hs : (4*Q^2*(1-Q))*(4*P^2-1)+(4*P^2*(1-P))*(1-4*Q^2) ≥
      (3/4)*(4*P^2*(1-P))),
    let X := 1-4*P^2+(4*P^2*(1-P))*k
    let Y := 1-4*Q^2+(4*Q^2*(1-Q))*k
    ¬ (0<X ∧ 0<Y ∧ constraints (F.readout () () delta) A B X Y)

private theorem screenChangedFails : ¬ screenArena.Law screenChanged := by
  intro h
  have bad := @h (49/50) (1/2) 40 (1/8) (61776/3125) (61776/3125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply bad
  norm_num [screenChanged, realize, constraints]

def screenFamily : Registration screenArena (type_of% @source_screen) where
  actual := screenActual
  bridge := Iff.rfl
  variation := ⟨@source_screen, screenChanged, screenChangedFails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    screenArena.Law screenActual screenChanged screenChangedFails
  dependence := by
    intro _
    refine ⟨(), 0, 1/2, ?_⟩
    norm_num [screenActual, realize]

def capsRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@caps) (Realization scalarSignature) Unit Unit where
  unitName := `RTDoubleSwap.PhaseConverse.caps.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse.capsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨capsArena⟩
  objectArena := .source ⟨capsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source capsArena ⟨capsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature capActual.readout capActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def phaseRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@phase_equivalence) (Realization phaseSignature) Unit Unit where
  unitName := `RTDoubleSwap.PhaseConverse.phase_equivalence.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse.phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature phaseActual.readout phaseActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse
    definition := none
    coordinates := #[10,11,12]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def screenRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@source_screen) (Realization scalarSignature) Unit Unit where
  unitName := `RTDoubleSwap.PhaseConverse.source_screen.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse.screenFamily
  realizationSource := none
  generated := false
  arena := .source ⟨screenArena⟩
  objectArena := .source ⟨screenArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source screenArena ⟨screenFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature screenActual.readout screenActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #[
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "arg", "arg", "fn", "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Recovery.ProjectiveTwist.DoubleSwapPhaseConverse
