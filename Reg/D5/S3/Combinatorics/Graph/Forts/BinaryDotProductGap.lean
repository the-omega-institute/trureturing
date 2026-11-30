import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
import Reg.Support.DependentFamily

/-! # Source-bound observations for the binary dot-product gap -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
open _root_.D5.S3.Combinatorics.Graph.Forts.CompatibleCollections (forts IsCompatible)
open _root_.D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.FullSpark (HasGraphPattern)

noncomputable section

private abbrev OneReadout (StateType OutputType : Type) : Signature where
  Params := Unit
  State _ := StateType
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := OutputType
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev BinaryMatrix := Matrix Vertex Vertex (ZMod 2)
private abbrev RealMatrix := Matrix Vertex Vertex ℝ
private abbrev VertexSet := Finset Vertex
private abbrev Collection := Finset VertexSet

private theorem sensitivity {A : Arena.{0, 0, 0, 0, 0}} {X Y : Type}
    (hS : A.signature = OneReadout X Y) (actual bad : Realization A.signature)
    (hbad : ¬ A.Law bad) : Sensitivity A actual := by
  cases A with
  | mk S law =>
    dsimp at hS
    subst S
    refine ⟨fun i => ⟨bad, ?_, ?_, hbad⟩, fun e => nomatch e⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · funext e
      exact nomatch e

private abbrev BinarySubspace := Submodule (ZMod 2) (Vertex → ZMod 2)

abbrev nullityArena : Arena where
  signature := OneReadout BinaryMatrix BinarySubspace
  Law R :=
    let K := R.readout () () binaryAdjacency
    Module.finrank (ZMod 2) K = 11

private theorem full_kernel_rejects_nullity :
    ¬ nullityArena.Law (realize (OneReadout BinaryMatrix BinarySubspace)
      (fun _ _ _ => ⊤) Empty.elim) := by
  change ¬ Module.finrank (ZMod 2) (⊤ : BinarySubspace) = 11
  simp

private theorem nullity_dependence : ObservationalDependence nullityArena.signature
    (realize (OneReadout BinaryMatrix BinarySubspace)
      (fun _ _ A => LinearMap.ker A.mulVecLin) Empty.elim) := by
  intro _
  refine ⟨(), binaryAdjacency, 0, fun h => ?_⟩
  have hk : LinearMap.ker binaryAdjacency.mulVecLin = (⊤ : BinarySubspace) := by
    change LinearMap.ker binaryAdjacency.mulVecLin = LinearMap.ker (0 : BinaryMatrix).mulVecLin at h
    simpa using h
  have hn : Module.finrank (ZMod 2) (LinearMap.ker binaryAdjacency.mulVecLin) = 11 := binary_nullity
  rw [hk] at hn
  simp at hn

def nullityEvidence : Registration nullityArena (type_of% binary_nullity) where
  actual := realize (OneReadout BinaryMatrix BinarySubspace)
    (fun _ _ A => LinearMap.ker A.mulVecLin) Empty.elim
  bridge := Iff.rfl
  variation := ⟨binary_nullity, _, full_kernel_rejects_nullity⟩
  sensitivity := sensitivity rfl _ _ full_kernel_rejects_nullity
  dependence := nullity_dependence

abbrev compatibleArena : Arena where
  signature := OneReadout (SimpleGraph Vertex) Collection
  Law R := kernelForts ⊆ R.readout () () graph ∧ IsCompatible kernelForts

private theorem empty_rejects_compatibility :
    ¬ compatibleArena.Law (realize (OneReadout (SimpleGraph Vertex) Collection)
      (fun _ _ _ => ∅) Empty.elim) := by
  intro h
  obtain ⟨F, hF⟩ := kernel_forts_compatible.2.1
  exact Finset.notMem_empty F (h.1 hF)

private theorem forts_dependence : ObservationalDependence compatibleArena.signature
    (realize (OneReadout (SimpleGraph Vertex) Collection) (fun _ _ G => forts G) Empty.elim) := by
  classical
  let v : Vertex := .inl 0
  let w : Vertex := .inr 0
  have hwv : w ≠ v := by decide
  intro _
  refine ⟨(), ⊥, ⊤, fun he => ?_⟩
  change forts (⊥ : SimpleGraph Vertex) = forts ⊤ at he
  let := Classical.decEq Vertex
  let (G : SimpleGraph Vertex) : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hbot : ({v} : VertexSet) ∈ forts (⊥ : SimpleGraph Vertex) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun x _ => ?_⟩
    have hz : finiteNeighbors (⊥ : SimpleGraph Vertex) x = ∅ := by
      ext y
      simp [finiteNeighbors]
    simp [hz]
  have ht : IsFort (⊤ : SimpleGraph Vertex) ({v} : VertexSet) :=
    (Finset.mem_filter.mp (he ▸ hbot)).2
  have hi : finiteNeighbors (⊤ : SimpleGraph Vertex) w ∩ {v} = {v} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, finiteNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.top_adj]
    exact ⟨And.right, fun hx => ⟨hx ▸ hwv, hx⟩⟩
  exact ht.2 w (by simpa only [Finset.mem_singleton] using hwv)
    (by rw [hi, Finset.card_singleton])

def compatibleEvidence : Registration compatibleArena (type_of% kernel_forts_compatible) where
  actual := realize (OneReadout (SimpleGraph Vertex) Collection) (fun _ _ G => forts G) Empty.elim
  bridge := Iff.rfl
  variation := ⟨kernel_forts_compatible, _, empty_rejects_compatibility⟩
  sensitivity := sensitivity rfl _ _ empty_rejects_compatibility
  dependence := forts_dependence

abbrev hittingArena : Arena where
  signature := OneReadout VertexSet ℕ
  Law R := ∀ (H : VertexSet), (∀ F ∈ kernelForts, (H ∩ F).Nonempty) → 11 ≤ R.readout () () H

private theorem all_vertices_hit (G : SimpleGraph Vertex) (C : Collection)
    (hC : C ⊆ forts G) : ∀ F ∈ C, ((Finset.univ : VertexSet) ∩ F).Nonempty := by
  classical
  intro F hF
  have hnonempty : F.Nonempty := by
    let := Classical.decEq Vertex
    let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    exact (Finset.mem_filter.mp (hC hF)).2.1
  obtain ⟨v, hv⟩ := hnonempty
  exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_univ _, hv⟩⟩

private theorem zero_rejects_hitting :
    ¬ hittingArena.Law (realize (OneReadout VertexSet ℕ) (fun _ _ _ => 0) Empty.elim) := by
  intro h
  have hbad : 11 ≤ 0 := h Finset.univ (all_vertices_hit graph _ kernel_forts_compatible.1)
  omega

private theorem cardinality_dependence : ObservationalDependence (OneReadout VertexSet ℕ)
    (realize (OneReadout VertexSet ℕ) (fun _ _ H => H.card) Empty.elim) := by
  intro _
  use (), ∅, {Sum.inl 0}
  simp [realize]

def hittingEvidence : Registration hittingArena (type_of% kernel_forts_hitting_lower_bound) where
  actual := realize (OneReadout VertexSet ℕ) (fun _ _ H => H.card) Empty.elim
  bridge := Iff.rfl
  variation := ⟨kernel_forts_hitting_lower_bound, _, zero_rejects_hitting⟩
  sensitivity := sensitivity rfl _ _ zero_rejects_hitting
  dependence := cardinality_dependence

private def patternMatrix (G : SimpleGraph Vertex) : RealMatrix := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

private theorem patternMatrix_spec (G : SimpleGraph Vertex) :
    HasGraphPattern G ℝ (patternMatrix G) := by
  classical
  intro i j _
  by_cases h : G.Adj i j <;> simp [patternMatrix, h]

abbrev rankArena : Arena where
  signature := OneReadout RealMatrix ℕ
  Law R := ∀ (A : RealMatrix), HasGraphPattern graph ℝ A → 7 ≤ R.readout () () A

private theorem zero_rejects_rank :
    ¬ rankArena.Law (realize (OneReadout RealMatrix ℕ) (fun _ _ _ => 0) Empty.elim) := by
  intro h
  have hbad : 7 ≤ 0 := h (patternMatrix graph) (patternMatrix_spec graph)
  omega

private theorem rank_dependence : ObservationalDependence rankArena.signature
    (realize (OneReadout RealMatrix ℕ) (fun _ _ A => A.rank) Empty.elim) := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change (0 : RealMatrix).rank ≠ (1 : RealMatrix).rank
  simp [Matrix.rank_one]

def rankEvidence : Registration rankArena (type_of% graph_pattern_rank_lower_bound) where
  actual := realize (OneReadout RealMatrix ℕ) (fun _ _ A => A.rank) Empty.elim
  bridge := Iff.rfl
  variation := ⟨graph_pattern_rank_lower_bound, _, zero_rejects_rank⟩
  sensitivity := sensitivity rfl _ _ zero_rejects_rank
  dependence := rank_dependence

abbrev gapArena : Arena where
  signature := OneReadout VertexSet ℕ
  Law R := ∃ (G : SimpleGraph Vertex) (C : Collection),
    C ⊆ forts G ∧ IsCompatible C ∧
      ∀ (A : RealMatrix) (H : VertexSet), HasGraphPattern G ℝ A →
        (∀ F ∈ C, (H ∩ F).Nonempty) →
          Module.finrank ℝ (LinearMap.ker A.mulVecLin) < R.readout () () H

private theorem zero_rejects_gap :
    ¬ gapArena.Law (realize (OneReadout VertexSet ℕ) (fun _ _ _ => 0) Empty.elim) := by
  rintro ⟨G, C, hC, _, h⟩
  have hbad : Module.finrank ℝ (LinearMap.ker (patternMatrix G).mulVecLin) < 0 :=
    h (patternMatrix G) Finset.univ (patternMatrix_spec G) (all_vertices_hit G C hC)
  exact Nat.not_lt_zero _ hbad

def gapEvidence : Registration gapArena (type_of% strict_gap) where
  actual := realize (OneReadout VertexSet ℕ) (fun _ _ H => H.card) Empty.elim
  bridge := Iff.rfl
  variation := ⟨strict_gap, _, zero_rejects_gap⟩
  sensitivity := sensitivity rfl _ _ zero_rejects_gap
  dependence := cardinality_dependence

def nullityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@binary_nullity) (Realization (OneReadout BinaryMatrix BinarySubspace)) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.binary_nullity.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.nullityEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨nullityArena⟩
  objectArena := .source ⟨nullityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source nullityArena ⟨nullityEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (OneReadout BinaryMatrix BinarySubspace)
    (fun _ _ A => LinearMap.ker A.mulVecLin) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def compatibleRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@kernel_forts_compatible) (Realization (OneReadout (SimpleGraph Vertex) Collection)) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.kernel_forts_compatible.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.compatibleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨compatibleArena⟩
  objectArena := .source ⟨compatibleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source compatibleArena ⟨compatibleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (OneReadout (SimpleGraph Vertex) Collection) (fun _ _ G => forts G) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def hittingRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@kernel_forts_hitting_lower_bound) (Realization (OneReadout (VertexSet) ℕ)) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.kernel_forts_hitting_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.hittingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨hittingArena⟩
  objectArena := .source ⟨hittingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hittingArena ⟨hittingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (OneReadout (VertexSet) ℕ) (fun _ _ H => H.card) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def rankRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@graph_pattern_rank_lower_bound) (Realization (OneReadout (RealMatrix) ℕ)) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.graph_pattern_rank_lower_bound.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.rankEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (OneReadout (RealMatrix) ℕ) (fun _ _ A => A.rank) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def gapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@strict_gap) (Realization (OneReadout (VertexSet) ℕ)) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.strict_gap.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap.gapEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (OneReadout (VertexSet) ℕ) (fun _ _ H => H.card) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Forts.BinaryDotProductGap
