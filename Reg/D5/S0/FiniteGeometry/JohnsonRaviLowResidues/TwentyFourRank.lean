import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset Submodule
open scoped BigOperators
attribute [local instance] CappedAxes.submoduleFintype

noncomputable section

namespace WeightExchange

universe k v j

abbrev signature : Signature where
  Params := Σ V : Type v, V → ℕ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{v} :=
  realize signature (fun _ p u => p.2 u) (fun e => nomatch e)

private def rejected : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature.{v}
  Law R := ∀ {K : Type k} {V : Type v} {ι : Type j}
    [DivisionRing K] [AddCommGroup V] [Module K V] [Fintype ι]
    (L : Finset V) (weight : V → ℕ) {f : ι → V} (i : ι)
    (_hfL : ∀ j ≠ i, f j ∈ L) (_hf : LinearIndepOn K f ({i}ᶜ : Set ι))
    (_hmin : ∀ g : ι → V, (∀ i, g i ∈ L) → LinearIndependent K g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {u : V} (_huL : u ∈ L) (_hu : u ∉ span K (f '' ({i}ᶜ : Set ι))),
    weight (f i) ≤ R.readout () ⟨V, weight⟩ u

private def sampleWeight (x : ULift.{v} F) : ℕ := if x.down = 1 then 1 else 0

private theorem rejected_law : ¬ arena.{k,v,j}.Law rejected := by
  classical
  intro h
  let K := ULift.{k} F
  let V := ULift.{v} F
  let ι := ULift.{j} (Fin 1)
  let u : V := ULift.up 1
  let f : ι → V := fun _ => u
  let i : ι := ULift.up 0
  have hne : u ≠ 0 := fun eq => one_ne_zero (congrArg ULift.down eq)
  have hf : LinearIndependent K f := linearIndependent_unique_iff.mpr hne
  have hmin : ∀ g : ι → V, (∀ i, g i ∈ ({u} : Finset V)) → LinearIndependent K g →
      (∑ i, sampleWeight (f i)) ≤ ∑ i, sampleWeight (g i) := by
    intro g hg _
    have he : g = f := funext fun i => mem_singleton.mp (hg i)
    rw [he]
  have hempty : ({i}ᶜ : Set ι) = ∅ := by
    ext a
    simp [Subsingleton.elim a i]
  have hu : u ∉ span K (f '' ({i}ᶜ : Set ι)) := by simpa [hempty] using hne
  have bad := @h K V ι inferInstance inferInstance inferInstance inferInstance
    {u} sampleWeight f i (fun _ _ => mem_singleton_self u) (hf.linearIndepOn _) hmin
      u (mem_singleton_self u) hu
  change sampleWeight (ULift.up 1 : ULift.{v} F) ≤ 0 at bad
  simp [sampleWeight] at bad

def family : Registration arena.{k,v,j}
    (type_of% @weight_le_of_notMem_span_omitting.{k,v,j}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weight_le_of_notMem_span_omitting.{k,v,j}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨⟨ULift.{v} F, sampleWeight⟩, ULift.up 1, ULift.up 0, ?_⟩
    change sampleWeight (ULift.up 1 : ULift.{v} F) ≠ sampleWeight (ULift.up 0 : ULift.{v} F)
    simp [sampleWeight]

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@weight_le_of_notMem_span_omitting.{k,v,j}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.weight_le_of_notMem_span_omitting.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank.WeightExchange.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,v,j}⟩
  objectArena := .source ⟨arena.{k,v,j}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,v,j} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => p.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank
    definition := none
    coordinates := #[1, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms WeightExchange.family
#print axioms WeightExchange.registration

end WeightExchange

namespace HorizontalOverlap

open WrappedFibers

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ n : ℕ, Σ _ : Finset (Ambient n), Fin 4 → Ambient n)
    (fun p => Finset (Ambient p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p X => by
    classical
    exact shiftTripleCount (p.2.1.filter fun a => a ∈ span F (Set.range p.2.2)) X)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p X => actual.readout () p X + 1) (fun e => nomatch e)

def overlapLaw (R : Realization signature) : Prop :=
  ∀ {n : ℕ} (L B X Y : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (iMax : Fin 4)
    (_hfL : ∀ i, f i ∈ L) (_hf : LinearIndependent F f)
    (_hmin : ∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, (B.card - shiftCount B (f i))) ≤ ∑ i, (B.card - shiftCount B (g i)))
    (_hcap : ∀ i, B.card - shiftCount B (f i) ≤ B.card - shiftCount B (f iMax))
    (P : ℕ) (_hP : P ≤ ∑ i, (B.card - shiftCount B (f i)))
    (_hsplit : ∀ a ∈ L, a ∈ Submodule.span F (Set.range f) →
      B.card - shiftCount B a ≤
      (X.card - shiftCount X a) + (Y.card - shiftCount Y a)),
    let H := Submodule.span F (Set.range f)
    let D := horizontalShifts H L
    let c := B.card - shiftCount B (f iMax)
    let W := Exists.choose (Submodule.exists_isCompl H)
    let e := (coordinates H).toAddEquiv
    let C : Sum ↥W ↥W → Finset H := Sum.elim (productFiber e X) (productFiber e Y)
    ∀ I : Finset (Sum ↥W ↥W),
      R.readout () ⟨n, L, f⟩ X +
        (by classical exact shiftTripleCount (L.filter fun a => a ∈ H) Y) ≤
      rankGroupedBound D.card c P (∑ w ∈ I, (C w).card)
        (∑ w ∈ I, modThreeDefect (C w).card)
        (∑ w ∈ univ \ I, (C w).card)
        (∑ w ∈ univ \ I, (C w).card ^ 2)

def arena : Arena where
  signature := signature
  Law := overlapLaw

private def sampleBasis : Fin 4 → Ambient 4 := Pi.basisFun F (Fin 4)

private def sampleShifts : Finset (Ambient 4) :=
  insert 0 (univ.image sampleBasis)

private theorem sampleBasis_mem (i : Fin 4) : sampleBasis i ∈ sampleShifts :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro h
  have bad := @h 4 sampleShifts ∅ ∅ ∅ sampleBasis 0 sampleBasis_mem
    (Pi.basisFun F (Fin 4)).linearIndependent (by simp) (by simp) 0 (by simp) (by simp) ∅
  simp [rejected, actual, realize, shiftTripleCount, productFiber, rankGroupedBound] at bad

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro i
  let H := span F (Set.range sampleBasis)
  let shifts := sampleShifts.filter fun a => a ∈ H
  have hzero : (0 : Ambient 4) ∈ shifts :=
    mem_filter.mpr ⟨mem_insert_self _ _, Submodule.zero_mem H⟩
  refine ⟨⟨4, sampleShifts, sampleBasis⟩, ∅, {0}, ?_⟩
  change shiftTripleCount shifts ∅ ≠ shiftTripleCount shifts {0}
  have hpositive : 0 < shiftTripleCount shifts ({0} : Finset (Ambient 4)) := by
    rw [shiftTripleCount_eq_sum_shiftCount]
    have h := single_le_sum (f := fun a => shiftCount ({0} : Finset (Ambient 4)) a)
      (fun a _ => Nat.zero_le _) hzero
    exact Nat.zero_lt_one.trans_le (by simpa only [shiftCount_zero, card_singleton] using h)
  have hempty : shiftTripleCount shifts (∅ : Finset (Ambient 4)) = 0 := by simp [shiftTripleCount]
  rw [hempty]
  exact hpositive.ne

def family : Registration arena (type_of% @live_horizontal_rank_overlap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@live_horizontal_rank_overlap, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@live_horizontal_rank_overlap) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.live_horizontal_rank_overlap.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank.HorizontalOverlap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p X => by
    classical
    exact shiftTripleCount (p.2.1.filter fun a => a ∈ span F (Set.range p.2.2)) X)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms HorizontalOverlap.family
#print axioms HorizontalOverlap.registration

end HorizontalOverlap

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourRank
