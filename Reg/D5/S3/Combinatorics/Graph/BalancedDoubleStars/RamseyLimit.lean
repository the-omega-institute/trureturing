import D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for the copy criterion, Ramsey bounds, scaling and convergence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit

open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open SimpleGraph Filter Topology
open Finset

noncomputable section

private abbrev thresholdSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

private def thresholdActual : Realization thresholdSignature :=
  realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)

private def thresholdArena (law : (Nat → Nat) → Prop) : Arena where
  signature := thresholdSignature
  Law R := law (R.readout () ())

private theorem threshold_dependence :
    thresholdActual.readout () () 0 ≠ thresholdActual.readout () () 1 := by
  change ramsey 0 ≠ ramsey 1
  have h₀ := ramsey_le_linear 0
  have h₁ := spanning_order_le_ramsey 1
  omega

private def thresholdFamily {P : Prop} (law : (Nat → Nat) → Prop)
    (bridge : P ↔ law ramsey) (proof : P) (bad : Nat → Nat) (hbad : ¬ law bad) :
    Registration (thresholdArena law) P where
  actual := thresholdActual
  bridge := bridge
  variation := ⟨bridge.mp proof,
    realize thresholdSignature (fun _ _ a => bad a) (fun e => nomatch e), hbad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (thresholdArena law).Law thresholdActual
    (realize thresholdSignature (fun _ _ a => bad a) (fun e => nomatch e)) hbad
  dependence := fun _ => ⟨(), (0 : Nat), (1 : Nat), threshold_dependence⟩

private def upperLaw (r : Nat → Nat) : Prop := ∀ a, r a ≤ 3 * a + 2
private def lowerLaw (r : Nat → Nat) : Prop := ∀ a, 2 * a + 2 ≤ r a
private def forcingLaw (r : Nat → Nat) : Prop :=
  ∀ {a n : Nat}, r a ≤ n ↔ ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ
private def cloneLaw (r : Nat → Nat) : Prop :=
  ∀ (a q : Nat), 0 < q → q * (r a - 1) + 1 ≤ ramsey (q * (a + 1) - 1)
private def limitLaw (r : Nat → Nat) : Prop :=
  Tendsto (fun a : Nat => (r a : ℝ) / a) atTop
    (𝓝 (sSup ((fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2)))

private def upperArena : Arena where
  signature := thresholdSignature
  Law R := ∀ a, R.readout () () a ≤ 3 * a + 2

private def lowerArena : Arena where
  signature := thresholdSignature
  Law R := ∀ a, 2 * a + 2 ≤ R.readout () () a

private def forcingArena : Arena where
  signature := thresholdSignature
  Law R := ∀ {a n : Nat}, R.readout () () a ≤ n ↔
    ∀ χ : TopEdgeLabeling (Fin n) (Fin 3), HasCopy a χ

private def monoArena : Arena where
  signature := thresholdSignature
  Law R := Monotone (R.readout () ())

private def cloneArena : Arena where
  signature := thresholdSignature
  Law R := ∀ (a q : Nat), 0 < q → q * (R.readout () () a - 1) + 1 ≤ ramsey (q * (a + 1) - 1)

private def limitArena : Arena where
  signature := thresholdSignature
  Law R := Tendsto (fun a : Nat => (R.readout () () a : ℝ) / a) atTop
    (𝓝 (sSup ((fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2)))

private def upperEvidence : Registration upperArena (type_of% ramsey_le_linear) :=
  thresholdFamily upperLaw Iff.rfl ramsey_le_linear (fun _ => 3) (fun h => by
    have hn : 3 ≤ 3 * 0 + 2 := h 0
    omega)

private def lowerEvidence :
    Registration lowerArena (type_of% spanning_order_le_ramsey) :=
  thresholdFamily lowerLaw Iff.rfl spanning_order_le_ramsey (fun _ => 0)
    (fun h => by
      have hn : 2 * 0 + 2 ≤ 0 := h 0
      omega)

private def forcingEvidence :
    Registration forcingArena (type_of% @ramsey_le_iff_forces) :=
  thresholdFamily forcingLaw Iff.rfl (@ramsey_le_iff_forces) (fun _ => 0) (by
    intro h
    have hforce := (h (a := 0) (n := 0)).mp (le_refl 0)
    have hzero := (ramsey_le_iff_forces (a := 0) (n := 0)).mpr hforce
    have hmin := spanning_order_le_ramsey 0
    omega)

private def monoEvidence : Registration monoArena (type_of% ramsey_mono) :=
  thresholdFamily Monotone Iff.rfl ramsey_mono (fun a => 1 - a) (by
    intro h
    have hn : 1 - 0 ≤ 1 - 1 := h (show (0 : Nat) ≤ 1 by decide)
    omega)

private def cloneEvidence : Registration cloneArena (type_of% ramsey_clone) :=
  thresholdFamily cloneLaw Iff.rfl ramsey_clone (fun a => ramsey a + 1) (by
    intro h
    have hbad := h 0 1 Nat.zero_lt_one
    simp at hbad)

private theorem limitLaw_rejects_zero : ¬ limitLaw (fun _ => 0) := by
  intro h
  let S := (fun m : Nat => (↑(ramsey (m - 1) - 1) : ℝ) / m) '' Set.Ici 2
  have hb : BddAbove S := by
    refine ⟨3, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have hm' : 2 ≤ m := Set.mem_Ici.mp hm
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hu := ramsey_le_linear (m - 1)
    apply (div_le_iff₀ hm₀).mpr
    exact_mod_cast (show ramsey (m - 1) - 1 ≤ 3 * m by omega)
  have hp : 0 < (↑(ramsey (2 - 1) - 1) : ℝ) / (2 : Nat) := by
    have hmin := spanning_order_le_ramsey 1
    have hn : 0 < ramsey 1 - 1 := by omega
    exact div_pos (by exact_mod_cast hn) (by norm_num)
  have hs : 0 < sSup S := hp.trans_le (le_csSup hb ⟨2, by simp, rfl⟩)
  have ht : Tendsto (fun _ : Nat => (0 : ℝ)) atTop (𝓝 (sSup S)) := by
    simpa [limitLaw, S] using h
  exact hs.ne' (tendsto_nhds_unique ht tendsto_const_nhds)

private def limitEvidence :
    Registration limitArena (type_of% ramsey_ratio_tendsto) :=
  thresholdFamily limitLaw Iff.rfl ramsey_ratio_tendsto (fun _ => 0) limitLaw_rejects_zero

private def upperFamily : Registration upperArena (type_of% ramsey_le_linear) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := upperEvidence.variation
  sensitivity := upperEvidence.sensitivity
  dependence := upperEvidence.dependence

private def lowerFamily : Registration lowerArena (type_of% spanning_order_le_ramsey) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := lowerEvidence.variation
  sensitivity := lowerEvidence.sensitivity
  dependence := lowerEvidence.dependence

private def forcingFamily : Registration forcingArena (type_of% @ramsey_le_iff_forces) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := forcingEvidence.variation
  sensitivity := forcingEvidence.sensitivity
  dependence := forcingEvidence.dependence

private def monoFamily : Registration monoArena (type_of% ramsey_mono) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := monoEvidence.variation
  sensitivity := monoEvidence.sensitivity
  dependence := monoEvidence.dependence

private def cloneFamily : Registration cloneArena (type_of% ramsey_clone) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := cloneEvidence.variation
  sensitivity := cloneEvidence.sensitivity
  dependence := cloneEvidence.dependence

private def limitFamily : Registration limitArena (type_of% ramsey_ratio_tendsto) where
  actual := realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := limitEvidence.variation
  sensitivity := limitEvidence.sensitivity
  dependence := limitEvidence.dependence

private abbrev LeafParameters :=
  Σ n : Nat, Σ _ : TopEdgeLabeling (Fin n) (Fin 3), Σ _ : Fin 3, Fin n

private abbrev copySignature :=
  _root_.Reg.Support.SingleDependentReadout.signature LeafParameters
    (fun p => Fin p.1) (fun p => Finset (Fin p.1))

private def copyRejected : Realization copySignature :=
  realize copySignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def copyArena : Arena where
  signature := copySignature
  Law R := ∀ {a n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3)),
    HasCopy a χ ↔ ∃ (c : Fin 3) (x y : Fin n),
      let G := (χ.labelGraph c)ᶜ
      G.Adj x y ∧ a ≤ (R.readout () ⟨n, χ, c, x⟩ y).card ∧
        a ≤ (availableLeaves G y x).card ∧
        2 * a ≤ (availableLeaves G x y ∪ availableLeaves G y x).card

private def constantColoring : Coloring 6 := fun _ => 0

private theorem constant_hasCopy : HasCopy 6 constantColoring := by
  have hcard : Fintype.card (DoubleStarVertices 6) = 14 := by decide
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨1, f.toEmbedding, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  change (constantColoring.labelGraph 1)ᶜ.Adj (f u) (f v)
  rw [compl_adj, TopEdgeLabeling.labelGraph_adj]
  refine ⟨f.injective.ne huv.ne, ?_⟩
  rintro ⟨_, he⟩
  exact (by decide : (0 : Fin 3) ≠ 1) he

private theorem copyRejected_fails : ¬ copyArena.Law copyRejected := by
  intro h
  obtain ⟨c, x, y, _, h, _, _⟩ := (h constantColoring).mp constant_hasCopy
  change 6 ≤ (∅ : Finset (Fin 14)).card at h
  simp at h

private def copyFamily : Registration copyArena (type_of% @hasCopy_iff_leaf_counts) where
  actual := realize copySignature
    (fun _ p y => availableLeaves (p.2.1.labelGraph p.2.2.1)ᶜ p.2.2.2 y) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@hasCopy_iff_leaf_counts, copyRejected, copyRejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    copyArena.Law _ copyRejected copyRejected_fails
  dependence := by
    intro _
    refine ⟨⟨14, constantColoring, 1, 0⟩, (1 : Fin 14), (2 : Fin 14), ?_⟩
    change availableLeaves (constantColoring.labelGraph 1)ᶜ 0 1 ≠
      availableLeaves (constantColoring.labelGraph 1)ᶜ 0 2
    intro he
    have hz : (2 : Fin 14) ∈ availableLeaves (constantColoring.labelGraph 1)ᶜ 0 1 := by
      rw [availableLeaves, mem_erase, mem_neighborFinset]
      exact ⟨by decide, (compl_adj _ _ _).mpr ⟨by decide, fun ha =>
        let ⟨_, he⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp ha
        (by decide : (0 : Fin 3) ≠ 1) he⟩⟩
    rw [he, availableLeaves, mem_erase] at hz
    exact hz.1 rfl

def upperRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (ramsey_le_linear) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_le_linear "__information_unit"
  realizationName := ``upperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperArena ⟨upperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowerRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (spanning_order_le_ramsey) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``spanning_order_le_ramsey "__information_unit"
  realizationName := ``lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena⟩
  objectArena := .source ⟨lowerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source lowerArena ⟨lowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def forcingRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@ramsey_le_iff_forces) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_le_iff_forces "__information_unit"
  realizationName := ``forcingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨forcingArena⟩
  objectArena := .source ⟨forcingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source forcingArena ⟨forcingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def monoRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (ramsey_mono) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_mono "__information_unit"
  realizationName := ``monoFamily
  realizationSource := none
  generated := false
  arena := .source ⟨monoArena⟩
  objectArena := .source ⟨monoArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source monoArena ⟨monoFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cloneRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (ramsey_clone) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_clone "__information_unit"
  realizationName := ``cloneFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cloneArena⟩
  objectArena := .source ⟨cloneArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source cloneArena ⟨cloneFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def limitRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (ramsey_ratio_tendsto) (Realization thresholdSignature) Unit Unit where
  unitName := Lean.Name.str ``ramsey_ratio_tendsto "__information_unit"
  realizationName := ``limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena⟩
  objectArena := .source ⟨limitArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source limitArena ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize thresholdSignature (fun _ _ a => ramsey a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def copyRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@hasCopy_iff_leaf_counts) (Realization copySignature) Unit Unit where
  unitName := Lean.Name.str ``hasCopy_iff_leaf_counts "__information_unit"
  realizationName := ``copyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨copyArena⟩
  objectArena := .source ⟨copyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source copyArena ⟨copyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize copySignature
    (fun _ p y => availableLeaves (p.2.1.labelGraph p.2.2.1)ᶜ p.2.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "body",
        "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev LeafCardParameters :=
  Σ V : Type, Σ _ : Fintype V, Σ _ : DecidableEq V, Σ G : SimpleGraph V,
    Σ _ : DecidableRel G.Adj, V

private abbrev leafCardSignature : Signature where
  Params := LeafCardParameters
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def leafCardArena : Arena where
  signature := leafCardSignature
  Law R := ∀ {V : Type} [f : Fintype V] [e : DecidableEq V]
    {G : SimpleGraph V} [d : DecidableRel G.Adj] {x y : V}, G.Adj x y →
      (R.readout () ⟨V, f, e, G, d, x⟩ y).card = G.degree x - 1

private def leafCardRejected : Realization leafCardSignature :=
  realize leafCardSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem leafCardRejected_fails : ¬ leafCardArena.Law leafCardRejected := by
  intro h
  let G : SimpleGraph (Fin 3) := ⊤
  have h01 : G.Adj (0 : Fin 3) 1 := by decide
  have hdegree : G.degree (0 : Fin 3) = 2 := by decide
  have hbad := h (G := G) h01
  change 0 = G.degree (0 : Fin 3) - 1 at hbad
  omega

private def leafCardFamily : Registration leafCardArena (type_of% @availableLeaves_card) where
  actual := realize leafCardSignature
    (fun _ p y => @availableLeaves p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 y)
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@availableLeaves_card, leafCardRejected, leafCardRejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨leafCardRejected, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim,
        funext (fun e => nomatch e), leafCardRejected_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, 0⟩,
      (1 : Fin 3), (2 : Fin 3), ?_⟩
    change availableLeaves (⊤ : SimpleGraph (Fin 3)) 0 1 ≠ availableLeaves ⊤ 0 2
    decide

private def auditColoring (n : Nat) : TopEdgeLabeling (Fin n) (Fin 3) := fun _ => 0

private abbrev DegreeParameters := Σ n : Nat, Σ _ : TopEdgeLabeling (Fin n) (Fin 3), Fin n

private abbrev degreeSignature :=
  _root_.Reg.Support.SingleDependentReadout.signature DegreeParameters
    (fun _ => Fin 3) (fun _ => Nat)

private def degreeArena : Arena where
  signature := degreeSignature
  Law R := ∀ {n : Nat} (χ : TopEdgeLabeling (Fin n) (Fin 3)) (x : Fin n),
    (∑ c : Fin 3, R.readout () ⟨n, χ, x⟩ c) = 2 * (n - 1)

private def degreeRejected : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem degreeRejected_fails : ¬ degreeArena.Law degreeRejected := by
  intro h
  have hbad := h (auditColoring 2) 0
  change (∑ _ : Fin 3, (0 : Nat)) = 2 at hbad
  simp at hbad

private def degreeFamily : Registration degreeArena (type_of% @sum_omitted_degrees) where
  actual := realize degreeSignature
    (fun _ p c => ((p.2.1.labelGraph c)ᶜ).degree p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@sum_omitted_degrees, degreeRejected, degreeRejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    degreeArena.Law _ degreeRejected degreeRejected_fails
  dependence := by
    intro _
    refine ⟨⟨2, auditColoring 2, 0⟩, (0 : Fin 3), (1 : Fin 3), ?_⟩
    change (((auditColoring 2).labelGraph 0)ᶜ).degree (0 : Fin 2) ≠
      (((auditColoring 2).labelGraph 1)ᶜ).degree (0 : Fin 2)
    decide

def leafCardRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 1, 0, 0, 0, 0, 0}
    (@availableLeaves_card) (Realization leafCardSignature) Unit Unit where
  unitName := Lean.Name.str ``availableLeaves_card "__information_unit"
  realizationName := ``leafCardFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leafCardArena⟩
  objectArena := .source ⟨leafCardArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source leafCardArena ⟨leafCardFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize leafCardSignature
    (fun _ p y => @availableLeaves p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 y)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def degreeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@sum_omitted_degrees) (Realization degreeSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_omitted_degrees "__information_unit"
  realizationName := ``degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature
    (fun _ p c => ((p.2.1.labelGraph c)ᶜ).degree p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.BalancedDoubleStars.RamseyLimit
