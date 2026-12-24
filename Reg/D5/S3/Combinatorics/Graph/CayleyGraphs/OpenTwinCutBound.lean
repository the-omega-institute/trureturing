import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound
import D5.S3.Combinatorics.Graph.TriangleFactors.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! Source readouts for the Cayley criteria and equality completion. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors (blowUp)
open LeanInformationAudit SimpleGraph CayleyOpenTwins

universe u v p s o

private abbrev C4 := ULift.{u} (ZMod 4)
private def generators : Finset C4 := {⟨1⟩, ⟨3⟩}
private abbrev cycle : SimpleGraph C4 := addCayley (generators : Set C4)
private theorem cycle_connected : cycle.{u}.Connected := by decide
private theorem deletion_connected : (delete cycle.{u} 0).Connected := by decide
private theorem deletion_maxDegree : (delete cycle.{u} 0).maxDegree = 2 := by decide
private theorem cycle_regular : cycle.{u}.IsRegularOfDegree 2 := by
  change ∀ a : C4.{u}, cycle.degree a = 2
  decide
private theorem gens_zero : (0 : C4.{u}) ∉ (generators : Set C4) := by decide
private theorem gens_neg : ∀ a ∈ (generators : Set C4.{u}), -a ∈ (generators : Set C4) := by
  exact (by decide : ∀ a ∈ generators.{u}, -a ∈ generators.{u})

open scoped Classical Pointwise

noncomputable section

private abbrev singleReadout (P : Type p) (X : P → Type s) (O : P → Type o) :
    Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := O
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem singleReadout_sensitivity {P : Type p} {X : P → Type s} {O : P → Type o}
    (law : Realization (singleReadout P X O) → Prop)
    (actual rejected : Realization (singleReadout P X O)) (hbad : ¬ law rejected) :
    Sensitivity ⟨singleReadout P X O, law⟩ actual := by
  constructor
  · rintro ⟨⟩
    refine ⟨rejected, ?_, ?_, hbad⟩
    · rintro ⟨⟩ h
      exact (h rfl).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private abbrev signature.{w} : Signature :=
  singleReadout (Σ V : Type w, SimpleGraph V) (fun p => p.1) (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x => twinClassSize p.2 x) (fun e => nomatch e)

private abbrev arena.{w,z} : Arena where
  signature := signature.{w}
  Law r := ∀ {V : Type w} {A : Type z} [AddCommGroup A] [Fintype V] [Fintype A]
    (Y : SimpleGraph V) (x : V) {k q : ℕ}, 0 < q → 0 < k → Y.Connected →
    (delete Y x).Connected → Y.IsRegularOfDegree k → (delete Y x).maxDegree = k →
    ∀ (S : Set A), 0 ∉ S → (∀ a ∈ S, -a ∈ S) → Fintype.card A = Fintype.card V * q →
    (Nonempty (blowUp (delete Y x) q ↪g addCayley S) ↔
      (∃ t, (∀ y, r.readout () ⟨V, Y⟩ y = t) ∧
        Nat.card (AddAction.stabilizer A S) = t * q) ∧
      Nonempty (twinQuotient Y ≃g addCayley (quotientConnection S)) ∧
      (QuotientAddGroup.mk' (AddAction.stabilizer A S)) ⁻¹' quotientConnection S = S)

private theorem reg_at_two :
    (letI : DecidableRel cycle.{u}.Adj := fun _ _ => Classical.propDecidable _
     cycle.{u}.IsRegularOfDegree 2) := by
  intro a
  rw [← ncard_neighborSet]
  have ha := cycle_regular.{u}.degree_eq a
  rwa [← ncard_neighborSet] at ha

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def changeLift : C4.{u} ≃+ C4.{v} :=
  (AddEquiv.ulift : C4.{u} ≃+ ZMod 4).trans (AddEquiv.ulift : C4.{v} ≃+ ZMod 4).symm

private theorem cycle_witness : Nonempty (blowUp (delete cycle.{u} 0) 1 ↪g cycle.{v}) := by
  let e := changeLift.{u,v}
  refine ⟨{
    toFun := fun w => e w.1.val
    inj' := fun a b h => Prod.ext (Subtype.ext (e.injective h)) (Subsingleton.elim _ _)
    map_rel_iff' := ?_ }⟩
  intro a b
  change cycle.{v}.Adj (e a.1.val) (e b.1.val) ↔ cycle.{u}.Adj a.1.val b.1.val
  rw [CayleySquare.cayley_adj_iff _ gens_zero gens_neg,
    CayleySquare.cayley_adj_iff _ gens_zero gens_neg, ← e.map_sub]
  change (⟨(b.1.val - a.1.val).down⟩ : C4.{v}) ∈ (generators : Set C4.{v}) ↔
    b.1.val - a.1.val ∈ (generators : Set C4.{u})
  simp only [SetLike.mem_coe, generators, Finset.mem_insert, Finset.mem_singleton]
  simp only [ULift.ext_iff]

private theorem deletion_max_any (f : Fintype ↑({x : C4.{u} | x ≠ 0} : Set C4.{u}))
    (d : DecidableRel (delete cycle.{u} 0).Adj) :
    @SimpleGraph.maxDegree _ (delete cycle.{u} 0) f d = 2 := by
  exact (congrArg₂ (fun f d => @SimpleGraph.maxDegree _ (delete cycle.{u} 0) f d)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)).trans deletion_maxDegree.{u}

set_option maxHeartbeats 1200000 in
private theorem rejected_law : ¬ arena.{u,v}.Law rejected.{u} := by
  intro h
  have hc : Fintype.card C4.{v} = Fintype.card C4.{u} * 1 := by simp [ZMod.card]
  have hh := h (A := C4.{v}) cycle.{u} 0 (k := 2) (q := 1) (by decide) (by decide)
    cycle_connected deletion_connected reg_at_two
    (deletion_max_any _ _)
    (generators : Set C4.{v}) gens_zero gens_neg hc
  obtain ⟨⟨t, ht, hk⟩, _, _⟩ := hh.mp cycle_witness
  have ht0 : t = 0 := (ht 0).symm
  have hp : 0 < Nat.card (AddAction.stabilizer C4.{v} (generators : Set C4.{v})) := Nat.card_pos
  rw [ht0, Nat.zero_mul] at hk
  exact (Nat.ne_of_gt hp) hk

private def star : SimpleGraph (ULift.{u} (Fin 3)) where
  Adj a b := (a.down = 0 ∧ b.down ≠ 0) ∨ (b.down = 0 ∧ a.down ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ => by simp⟩

private theorem star_center_class : twinClassSize star.{u} ⟨0⟩ = 1 := by
  let w : {a // star.{u}.neighborSet a = star.neighborSet ⟨0⟩} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨0⟩, rfl⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply ULift.ext
        have h := Set.ext_iff.mp a.property ⟨0⟩
        exact (show a.val.down = 0 by simpa [star, SimpleGraph.mem_neighborSet] using h).symm
      right_inv := fun _ => rfl }
  exact (Nat.card_congr w).trans (by simp)

private theorem star_leaf_class : 2 ≤ twinClassSize star.{u} ⟨1⟩ := by
  let f (i : Fin 2) : {a // star.{u}.neighborSet a = star.neighborSet ⟨1⟩} :=
    ⟨⟨i.succ⟩, by ext j; simp [star, SimpleGraph.mem_neighborSet]⟩
  have hf : Function.Injective f := fun a b h =>
    Fin.succ_injective _ (congrArg (fun v => v.val.down) h)
  simpa [twinClassSize] using Nat.card_le_card_of_injective f hf

private theorem twinSize_dependence : ObservationalDependence signature.{u} actual.{u} := by
  rintro ⟨⟩
  refine ⟨⟨_, star.{u}⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  change twinClassSize star.{u} ⟨0⟩ ≠ twinClassSize star.{u} ⟨1⟩
  rw [star_center_class]
  have h := star_leaf_class.{u}
  omega

def source : Registration arena.{u,v} (type_of% (@fixed_group_criterion.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_group_criterion.{u,v}, rejected, rejected_law⟩
  sensitivity := singleReadout_sensitivity arena.Law actual rejected rejected_law
  dependence := twinSize_dependence

def fixedGroupRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@fixed_group_criterion.{u,v}) (Realization signature.{u}) Unit Unit := {
  unitName := `CayleyOpenTwins.fixed_group_criterion.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => twinClassSize p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 20
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev existenceArena.{w,z} : Arena where
  signature := signature.{z}
  Law r := ∀ {V : Type z} [Fintype V] (Y : SimpleGraph V) (x : V)
    {k q : ℕ}, 0 < q → 0 < k → Y.Connected → (delete Y x).Connected →
    Y.IsRegularOfDegree k → (delete Y x).maxDegree = k →
    ((∃ (A : Type w) (_ : AddCommGroup A) (_ : Fintype A) (S : Set A),
      0 ∉ S ∧ (∀ a ∈ S, -a ∈ S) ∧ Fintype.card A = Fintype.card V * q ∧
        Nonempty (blowUp (delete Y x) q ↪g addCayley S)) ↔
      (∃ t, (∀ y, r.readout () ⟨V, Y⟩ y = t) ∧
        ∃ (B : Type w) (_ : AddCommGroup B) (_ : Fintype B) (T : Set B),
          0 ∉ T ∧ (∀ b ∈ T, -b ∈ T) ∧ Nonempty (twinQuotient Y ≃g addCayley T)))

private def distinguish : Realization signature.{v} :=
  realize signature
    (fun _ p x => if h : Nonempty p.1 then if x = Classical.choice h then 1 else 0 else 0)
    (fun e => nomatch e)

private theorem distinguish_rejects : ¬ existenceArena.{u,v}.Law distinguish.{v} := by
  intro h
  have hc : Fintype.card C4.{u} = Fintype.card C4.{v} * 1 := by simp [ZMod.card]
  have hexists := h cycle.{v} 0 (k := 2) (q := 1) (by decide) (by decide)
    cycle_connected deletion_connected reg_at_two (deletion_max_any _ _)
  obtain ⟨t, ht, _⟩ := hexists.mp
    ⟨C4.{u}, inferInstance, inferInstance, generators, gens_zero, gens_neg, hc, cycle_witness⟩
  have hn : Nonempty C4.{v} := inferInstance
  let a : C4.{v} := Classical.choice hn
  obtain ⟨b, hb⟩ : ∃ b : C4.{v}, b ≠ a := by
    by_cases h0 : 0 = a
    · exact ⟨1, h0 ▸ (by decide : (1 : C4.{v}) ≠ 0)⟩
    · exact ⟨0, h0⟩
  have ha : 1 = t := by
    simpa only [distinguish, realize, dif_pos hn, if_pos (show a = Classical.choice hn from rfl)]
      using ht a
  have hbt : 0 = t := by
    simpa only [distinguish, realize, dif_pos hn, if_neg (show b ≠ Classical.choice hn from hb)]
      using ht b
  exact Nat.one_ne_zero (ha.trans hbt.symm)

def existenceSource : Registration existenceArena.{u,v} (type_of% (@exists_host_iff.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_host_iff.{u,v}, distinguish, distinguish_rejects⟩
  sensitivity := singleReadout_sensitivity existenceArena.Law actual distinguish distinguish_rejects
  dependence := twinSize_dependence

def existenceRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@exists_host_iff.{u,v}) (Realization signature.{v}) Unit Unit where
  unitName := `CayleyOpenTwins.exists_host_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound.existenceSource
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => twinClassSize p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev CompletionParams.{w} := Σ V : Type w, Σ _ : V, ℕ

private abbrev completionSignature.{w} : Signature :=
  singleReadout CompletionParams.{w}
    (fun p => {v : p.1 // v ≠ p.2.1} × Fin p.2.2) (fun p => p.1 × Fin p.2.2)

private def completionActual : Realization completionSignature.{u} :=
  realize completionSignature (fun _ _ v => (v.1.val, v.2)) (fun e => nomatch e)

private def completionRejected : Realization completionSignature.{u} :=
  realize completionSignature (fun _ p v => (p.2.1, v.2)) (fun e => nomatch e)

private abbrev completionArena.{w,z} : Arena where
  signature := completionSignature.{w}
  Law r := ∀ {V : Type w} {W : Type z} [Fintype V] [Fintype W]
    (Y : SimpleGraph V) (H : SimpleGraph W) (x : V) {k q d : ℕ},
    0 < q → 0 < k → Y.IsRegularOfDegree k → (delete Y x).maxDegree = k →
    (delete Y x).Connected → H.IsRegularOfDegree d →
    Fintype.card W = Fintype.card V * q →
    ∀ f : blowUp (delete Y x) q ↪g H, ∃ e : blowUp Y q ≃g H,
      ∀ v : {v : V // v ≠ x} × Fin q, e (r.readout () ⟨V, x, q⟩ v) = f v

private def cycleOne : {a : C4.{u} // a ≠ 0} × Fin 1 := (⟨⟨1⟩, by decide⟩, 0)
private def cycleTwo : {a : C4.{u} // a ≠ 0} × Fin 1 := (⟨⟨2⟩, by decide⟩, 0)

private theorem completion_rejects : ¬ completionArena.{u,v}.Law completionRejected.{u} := by
  intro h
  obtain ⟨f⟩ := cycle_witness.{u,v}
  have hc : Fintype.card C4.{v} = Fintype.card C4.{u} * 1 := by simp [ZMod.card]
  obtain ⟨e, he⟩ := h cycle.{u} cycle.{v} 0 (k := 2) (q := 1) (d := 2)
    (by decide) (by decide) reg_at_two (deletion_max_any _ _)
    deletion_connected reg_at_two hc f
  have h1 : e (0, 0) = f cycleOne := he cycleOne
  have h2 : e (0, 0) = f cycleTwo := he cycleTwo
  exact (by decide : cycleOne.{u} ≠ cycleTwo.{u}) (f.injective (h1.symm.trans h2))

def completionSource :
    Registration completionArena.{u,v} (type_of% (@completion_at_cut_bound.{u,v})) where
  actual := completionActual
  bridge := Iff.rfl
  variation := ⟨@completion_at_cut_bound.{u,v}, completionRejected, completion_rejects⟩
  sensitivity := singleReadout_sensitivity completionArena.Law
    completionActual completionRejected completion_rejects
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨C4.{u}, 0, 1⟩, cycleOne, cycleTwo, by decide⟩

def completionRegistration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@completion_at_cut_bound.{u,v}) (Realization completionSignature.{u}) Unit Unit where
  unitName := `CayleyOpenTwins.completion_at_cut_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound.completionSource
  realizationSource := none
  generated := false
  arena := .source ⟨completionArena⟩
  objectArena := .source ⟨completionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source completionArena ⟨completionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize completionSignature (fun _ _ v => (v.1.val, v.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound
    definition := none
    coordinates := #[0, 6, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.OpenTwinCutBound
