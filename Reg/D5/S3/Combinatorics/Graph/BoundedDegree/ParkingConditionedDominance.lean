import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Tactic.NormNum

/-! Source-bound observations of the conditional parking comparison. -/

namespace Reg.D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance

open Finset Parking LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

universe u i r t s o

private abbrev oneReadout (P : Type t) (X : P → Type s) (Y : P → Type o) : Signature where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Y
  Anchor := Empty
  finiteAnchor := inferInstance

private theorem singleSensitivity {P : Type t} {X : P → Type s} {Y : P → Type o}
    (law : Realization (oneReadout P X Y) → Prop)
    (actual bad : Realization (oneReadout P X Y)) (hbad : ¬law bad) :
    Sensitivity ⟨oneReadout P X Y, law⟩ actual := by
  refine ⟨fun i => ⟨bad, ?_, ?_, hbad⟩, fun e => nomatch e⟩
  · intro j h
    exact (h (Subsingleton.elim _ _)).elim
  · funext e
    exact nomatch e


private abbrev Single := ULift.{u} Unit
private abbrev onlyVertex : Single.{u} := ULift.up ()

private abbrev singletonGraph : SimpleGraph Single.{u} := ⊥
private instance singletonAdj : DecidableRel singletonGraph.{u}.Adj := fun _ _ =>
  isFalse (by simp [singletonGraph])

private theorem singleton_jammed {I : Finset Single.{u}} :
    jammed singletonGraph I ↔ I = {onlyVertex} := by
  unfold jammed
  rw [SimpleGraph.isMaximalIndepSet_iff]
  constructor
  · rintro ⟨_, hm⟩
    have hi : singletonGraph.{u}.IsIndepSet Set.univ := by
      intro x _ y _ _
      simp [singletonGraph]
    have hu := hm Set.univ hi (Set.subset_univ _)
    ext x
    have hx : x ∈ (I : Set Single.{u}) := hu (Set.mem_univ x)
    exact iff_of_true hx (mem_singleton.mpr (Subsingleton.elim _ _))
  · rintro rfl
    refine ⟨?_, fun _ _ _ x _ => mem_singleton.mpr (Subsingleton.elim x onlyVertex)⟩
    simpa only [coe_singleton] using
      Set.pairwise_singleton onlyVertex (fun x y => ¬singletonGraph.Adj x y)

private theorem singleton_jammedSets :
    jammedSets singletonGraph.{u} = {{onlyVertex}} := by
  ext I
  simp only [jammedSets, mem_filter, mem_powerset, subset_univ, true_and, singleton_jammed,
    mem_singleton]

private theorem singleton_univ : (univ : Finset Single.{u}) = {onlyVertex} := by
  ext x
  simp [Subsingleton.elim x onlyVertex]

private theorem singleton_cdf_zero : firstChoiceCDF singletonGraph.{u} 0 = 0 := by
  simp [firstChoiceCDF, singleton_jammedSets, filter_singleton]

private theorem singleton_mass_one : firstChoiceMass singletonGraph.{u} {onlyVertex} = 1 := by
  rw [firstChoiceMass, ite_eq_right Finset.univ_nonempty.ne_empty]
  have h : jammedThrough singletonGraph.{u} onlyVertex = {{onlyVertex}} := by
    simp [jammedThrough, singleton_jammedSets]
  rw [singleton_univ]
  simp [h, Fintype.card_unique]

private theorem singleton_cdf_one : firstChoiceCDF singletonGraph.{u} 1 = 1 := by
  simpa [firstChoiceCDF, singleton_jammedSets, filter_singleton] using singleton_mass_one.{u}

private theorem singleton_rankMono : FirstChoiceRankMonotone singletonGraph.{u} := by
  rw [FirstChoiceRankMonotone, singleton_jammedSets]
  intro a ha b hb _
  simp only [image_singleton, card_singleton, coe_singleton, Set.mem_singleton_iff] at ha hb
  simp [ha, hb]

private theorem singleton_static_one : static singletonGraph.{u} 1 = 1 := by
  rw [static]
  have h : ((univ : Finset Single.{u}).powerset.filter (jammed singletonGraph)) =
      {{onlyVertex}} := by
    ext I
    simp only [mem_filter, mem_powerset, subset_univ, true_and, singleton_jammed, mem_singleton]
  simp [h, filter_singleton]

private theorem singleton_residual_empty (k : ℕ) :
    seq (residualGraph singletonGraph.{u} onlyVertex) k univ =
      static (residualGraph singletonGraph.{u} onlyVertex) k := by
  have h : after singletonGraph.{u} univ onlyVertex = ∅ := by decide
  let : IsEmpty (after singletonGraph.{u} univ onlyVertex) :=
    ⟨fun x => by
      have hx : x.val ∈ (∅ : Finset Single.{u}) :=
        (congrArg (fun s : Finset Single.{u} => x.val ∈ s) h).mp x.property
      exact Finset.notMem_empty _ hx⟩
  have hempty : jammed (residualGraph singletonGraph.{u} onlyVertex) ∅ := by
    unfold jammed
    refine ⟨?_, fun _ _ _ x _ => isEmptyElim x⟩
    simpa only [coe_empty] using
      Set.pairwise_empty (fun x y => ¬(residualGraph singletonGraph.{u} onlyVertex).Adj x y)
  have hs : ((univ : Finset (after singletonGraph.{u} univ onlyVertex)).powerset.filter
      (jammed (residualGraph singletonGraph.{u} onlyVertex))) = {∅} := by
    ext I
    rw [Subsingleton.elim I ∅]
    simp [Finset.univ_eq_empty, filter_singleton, hempty]
  cases k <;> simp [seq, static, hs, Finset.univ_eq_empty, filter_singleton]

private abbrev GraphParams := Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V, SimpleGraph V

private abbrev SeqParams := Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
  Σ G : SimpleGraph V, DecidableRel G.Adj

private abbrev GraphReadout (X : Type) :=
  oneReadout GraphParams.{u} (fun _ => ℕ) (fun _ => X)

private def observeCDF : Realization (GraphReadout.{u} ℚ) :=
  realize _ (fun _ p k => @firstChoiceCDF p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e)

private def constantCDF (q : ℚ) : Realization (GraphReadout.{u} ℚ) :=
  realize _ (fun _ _ _ => q) (fun e => nomatch e)

private theorem observeCDF_dependence : ObservationalDependence (GraphReadout.{u} ℚ) observeCDF :=
  fun _ => ⟨⟨Single.{u}, inferInstance, inferInstance, singletonGraph⟩, 0, 1, by
    change firstChoiceCDF singletonGraph.{u} 0 ≠ firstChoiceCDF singletonGraph.{u} 1
    rw [singleton_cdf_zero, singleton_cdf_one]
    norm_num⟩

namespace firstChoiceCDF_le_static

private abbrev arena : Arena where
  signature := GraphReadout.{u} ℚ
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], FirstChoiceRankMonotone G → ∀ k : ℕ,
    R.readout () ⟨V, inferInstance, inferInstance, G⟩ k ≤ static G k

private theorem bad : ¬ arena.{u}.Law (constantCDF 2) := by
  intro h
  have he := h singletonGraph.{u} singleton_rankMono 1
  change (2 : ℚ) ≤ static singletonGraph.{u} 1 at he
  rw [singleton_static_one] at he
  norm_num at he

def family : Registration arena.{u} (type_of% @Parking.firstChoiceCDF_le_static.{u}) where
  actual := observeCDF
  bridge := Iff.rfl
  variation := ⟨@Parking.firstChoiceCDF_le_static.{u}, constantCDF 2, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law observeCDF
    (constantCDF 2) bad
  dependence := observeCDF_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.firstChoiceCDF_le_static.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.firstChoiceCDF_le_static.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (GraphReadout.{u} ℚ)
    (fun _ p k => @firstChoiceCDF p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end firstChoiceCDF_le_static


namespace firstChoiceCDF_succ

private abbrev arena : Arena where
  signature := GraphReadout.{u} ℚ
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (univ : Finset V).Nonempty → ∀ k : ℕ,
    R.readout () ⟨V, inferInstance, inferInstance, G⟩ (k + 1) =
      (∑ v : V, static (residualGraph G v) k) / (Fintype.card V : ℚ)

private theorem bad : ¬ arena.{u}.Law (constantCDF 0) := by
  intro h
  have he := h singletonGraph.{u} Finset.univ_nonempty 0
  have hactual := Parking.firstChoiceCDF_succ singletonGraph.{u} Finset.univ_nonempty 0
  change (0 : ℚ) = _ at he
  change firstChoiceCDF singletonGraph.{u} 1 = _ at hactual
  rw [singleton_cdf_one] at hactual
  exact zero_ne_one (he.trans hactual.symm)

def family : Registration arena.{u} (type_of% @Parking.firstChoiceCDF_succ.{u}) where
  actual := observeCDF
  bridge := Iff.rfl
  variation := ⟨@Parking.firstChoiceCDF_succ.{u}, constantCDF 0, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law observeCDF
    (constantCDF 0) bad
  dependence := observeCDF_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.firstChoiceCDF_succ.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.firstChoiceCDF_succ.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (GraphReadout.{u} ℚ)
    (fun _ p k => @firstChoiceCDF p.1 p.2.1 p.2.2.1 p.2.2.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end firstChoiceCDF_succ


namespace seq_le_static_of_residual

private abbrev signature :=
  oneReadout SeqParams.{u} (fun _ => ℕ) (fun _ => ℚ)

private def actual : Realization signature.{u} :=
  realize _ (fun _ p k => @seq p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 k (@univ p.1 p.2.1))
    (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize _ (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], FirstChoiceRankMonotone G →
      (∀ v : V, ∀ j : ℕ, seq (residualGraph G v) j univ ≤ static (residualGraph G v) j) →
      ∀ k : ℕ, R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ k ≤ static G k

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro h
  have he := h singletonGraph.{u} singleton_rankMono
    (fun v j => Subsingleton.elim onlyVertex v ▸ (singleton_residual_empty j).le) 1
  change (2 : ℚ) ≤ static singletonGraph.{u} 1 at he
  rw [singleton_static_one] at he
  norm_num at he

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Single.{u}, inferInstance, inferInstance, singletonGraph, inferInstance⟩, 0, 1, ?_⟩
  have h : seq singletonGraph.{u} 0 univ = 0 := by decide
  have h' : seq singletonGraph.{u} 1 univ = 1 := by
    have he : after singletonGraph.{u} univ onlyVertex = ∅ := by decide
    rw [seq, ite_eq_right Finset.univ_nonempty.ne_empty, singleton_univ, sum_singleton]
    change seq singletonGraph.{u} 0 (after singletonGraph.{u} {onlyVertex} onlyVertex) / _ = 1
    have he' : after singletonGraph.{u} {onlyVertex} onlyVertex = ∅ :=
      (congrArg (fun s => after singletonGraph.{u} s onlyVertex) singleton_univ).symm.trans he
    rw [he', seq]
    simp
  change seq singletonGraph.{u} 0 univ ≠ seq singletonGraph.{u} 1 univ
  rw [h, h']
  norm_num

def family : Registration arena.{u} (type_of% @Parking.seq_le_static_of_residual.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Parking.seq_le_static_of_residual.{u}, rejected, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law actual rejected bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.seq_le_static_of_residual.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.seq_le_static_of_residual.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p k => @seq p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 k (@univ p.1 p.2.1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end seq_le_static_of_residual


namespace jammedThrough_card_pos

private abbrev signature :=
  oneReadout (Σ V : Type u, Σ _ : Fintype V, DecidableEq V)
    (fun p => Finset (Finset p.1)) (fun _ => ℕ)

private def actual : Realization signature.{u} :=
  realize _ (fun _ _ F => F.card) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V),
    0 < R.readout () ⟨V, inferInstance, inferInstance⟩ (jammedThrough G v)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro h
  exact (Nat.lt_irrefl 0) (h singletonGraph.{u} onlyVertex)

def family : Registration arena.{u} (type_of% @Parking.jammedThrough_card_pos.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Parking.jammedThrough_card_pos.{u}, rejected, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law actual rejected bad
  dependence := fun _ => ⟨⟨Single.{u}, inferInstance, inferInstance⟩, ∅, {∅}, by
    change (∅ : Finset (Finset Single.{u})).card ≠ ({∅} : Finset (Finset Single.{u})).card
    simp⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.jammedThrough_card_pos.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.jammedThrough_card_pos.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jammedThrough_card_pos

namespace firstChoice_density

private abbrev signature :=
  oneReadout GraphParams.{u} (fun p => Finset p.1) (fun _ => ℚ)

private def actual : Realization signature.{u} :=
  realize _ (fun _ p I => @firstChoiceMass p.1 p.2.1 p.2.2.1 p.2.2.2 I) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Nonempty V] {I : Finset V}, I ∈ jammedSets G →
    R.readout () ⟨V, inferInstance, inferInstance, G⟩ I / ((1 : ℚ) / ((jammedSets G).card : ℚ)) =
      ((jammedSets G).card : ℚ) / (Fintype.card V : ℚ) * firstChoiceWeight G I

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro h
  have hI : ({onlyVertex} : Finset Single.{u}) ∈ jammedSets singletonGraph := by
    simp [singleton_jammedSets]
  have he := h singletonGraph.{u} hI
  have hactual := Parking.firstChoice_density singletonGraph.{u} hI
  change (0 : ℚ) / _ = _ at he
  rw [singleton_mass_one, singleton_jammedSets] at hactual
  rw [singleton_jammedSets] at he
  norm_num at he hactual
  exact zero_ne_one (he.trans hactual.symm)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Single.{u}, inferInstance, inferInstance, singletonGraph⟩, ∅, {onlyVertex}, ?_⟩
  have h : firstChoiceMass singletonGraph.{u} ∅ = 0 := by
    rw [firstChoiceMass, ite_eq_right Finset.univ_nonempty.ne_empty]
    simp [jammedThrough]
  change firstChoiceMass singletonGraph.{u} ∅ ≠ firstChoiceMass singletonGraph.{u} {onlyVertex}
  rw [h, singleton_mass_one]
  norm_num

def family : Registration arena.{u} (type_of% @Parking.firstChoice_density.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Parking.firstChoice_density.{u}, rejected, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law actual rejected bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.firstChoice_density.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.firstChoice_density.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p I => @firstChoiceMass p.1 p.2.1 p.2.2.1 p.2.2.2 I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end firstChoice_density


namespace jammedThrough_eq_map

private abbrev signature :=
  oneReadout GraphParams.{u} (fun p => p.1) (fun p => Finset (Finset p.1))

private def actual : Realization signature.{u} :=
  realize _ (fun _ p v => @jammedThrough p.1 p.2.1 p.2.2.1 p.2.2.2 v) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize _ (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V), R.readout () ⟨V, inferInstance, inferInstance, G⟩ v =
      (jammedSets (residualGraph G v)).map (completeFirstChoice G v)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro h
  have he := h singletonGraph.{u} onlyVertex
  change (∅ : Finset (Finset Single.{u})) = _ at he
  rw [← Parking.jammedThrough_eq_map] at he
  have hp := Parking.jammedThrough_card_pos singletonGraph.{u} onlyVertex
  rw [← he, card_empty] at hp
  exact (Nat.lt_irrefl 0) hp

private theorem dependence : ObservationalDependence signature.{u} actual := by
  let G : SimpleGraph (ULift.{u} Bool) := ⊤
  let v : ULift.{u} Bool := ⟨false⟩
  let w : ULift.{u} Bool := ⟨true⟩
  refine fun _ => ⟨⟨ULift.{u} Bool, inferInstance, inferInstance, G⟩, v, w, ?_⟩
  change jammedThrough G v ≠ jammedThrough G w
  intro he
  obtain ⟨I, hI⟩ := Finset.card_pos.mp (Parking.jammedThrough_card_pos G v)
  have hw : I ∈ jammedThrough G w := he ▸ hI
  have hv' := (Finset.mem_filter.mp hI).2
  have hw' := (Finset.mem_filter.mp hw).2
  have hj : jammed G I := by
    have him := (Finset.mem_filter.mp hI).1
    simpa only [jammedSets, mem_filter, mem_powerset, subset_univ, true_and] using him
  have ha : G.Adj v w := (SimpleGraph.top_adj _ _).mpr (by decide)
  exact hj.1 hv' hw' ha.ne ha

def family : Registration arena.{u} (type_of% @Parking.jammedThrough_eq_map.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Parking.jammedThrough_eq_map.{u}, rejected, bad⟩
  sensitivity := singleSensitivity arena.{u}.Law actual rejected bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Parking.jammedThrough_eq_map.{u}) (Realization arena.{u}.signature) Unit Unit where
  unitName := `Parking.jammedThrough_eq_map.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p v => @jammedThrough p.1 p.2.1 p.2.2.1 p.2.2.2 v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jammedThrough_eq_map


namespace lowerTail_le_of_monotone_fiber_expect

set_option linter.checkUnivs false in
private abbrev Params := Σ α : Type u, Σ R : Type r, Σ _ : Field R, Finset α

private abbrev signature :=
  oneReadout Params.{u, r} (fun p => p.1 → p.2.1) (fun p => p.2.1)

private def actual : Realization signature.{u, r} :=
  realize _ (fun _ p weight =>
    letI := p.2.2.1
    ∑ x ∈ p.2.2.2, weight x) (fun e => nomatch e)

private def rejected : Realization signature.{u, r} :=
  realize _ (fun _ p _ =>
    letI := p.2.2.1
    (1 : p.2.1) / 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, r}
  Law R := ∀ {α : Type u} {ι : Type i} {K : Type r}
    [LinearOrder ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset α) (rank : α → ι) (weight : α → K),
    0 < ∑ x ∈ s, weight x →
    MonotoneOn (fun n => (s.filter fun x => rank x = n).expect weight)
      ((s.image rank : Finset ι) : Set ι) → ∀ k : ι,
    (∑ x ∈ s.filter (fun x => rank x ≤ k), weight x) /
        R.readout () ⟨α, K, inferInstance, s⟩ weight ≤
      ((s.filter fun x => rank x ≤ k).card : K) / (s.card : K)

private instance liftOrdered : IsStrictOrderedRing (ULift.{r} ℚ) :=
  Function.Injective.isStrictOrderedRing
    ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) .rfl .rfl

private theorem bad : ¬ arena.{u, i, r}.Law rejected := by
  intro h
  have hpos : 0 < ∑ _x ∈ ({onlyVertex} : Finset Single.{u}), (1 : ULift.{r} ℚ) := by
    rw [sum_singleton]
    exact zero_lt_one
  have he := @h Single.{u} Single.{i} (ULift.{r} ℚ) _ _ _ _
    {onlyVertex} (fun _ => onlyVertex.{i}) (fun _ => 1) hpos
    (by intro a _ b _ _; rw [Subsingleton.elim a b]) onlyVertex.{i}
  simp [rejected, realize, filter_singleton] at he

private theorem dependence : ObservationalDependence signature.{u, r} actual := by
  intro _
  refine ⟨⟨Single.{u}, ULift.{r} ℚ, inferInstance, {onlyVertex}⟩,
    (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ _x ∈ ({onlyVertex} : Finset Single.{u}), (0 : ULift.{r} ℚ)) ≠
    (∑ _x ∈ ({onlyVertex} : Finset Single.{u}), (1 : ULift.{r} ℚ))
  simpa only [sum_singleton] using (zero_ne_one : (0 : ULift.{r} ℚ) ≠ 1)

def family :
    Registration arena.{u, i, r} (type_of% @Finset.lowerTail_le_of_monotone_fiber_expect.{u, i, r})
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Finset.lowerTail_le_of_monotone_fiber_expect.{u, i, r}, rejected, bad⟩
  sensitivity := singleSensitivity arena.{u, i, r}.Law actual rejected bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@Finset.lowerTail_le_of_monotone_fiber_expect.{u, i, r})
    (Realization arena.{u, i, r}.signature) Unit Unit where
  unitName := `Finset.lowerTail_le_of_monotone_fiber_expect.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, i, r}⟩
  objectArena := .source ⟨arena.{u, i, r}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, i, r} ⟨family.{u, i, r}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u, r} (fun _ p weight =>
    letI := p.2.2.1
    ∑ x ∈ p.2.2.2, weight x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
    definition := none
    coordinates := #[0, 2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end lowerTail_le_of_monotone_fiber_expect

end

end Reg.D5.S3.Combinatorics.Graph.BoundedDegree.ParkingConditionedDominance
