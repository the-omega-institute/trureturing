import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification
import Reg.Support.UniverseSingleReadout

/-! The labeled adjacency observation in the power-of-two sharpness classification. -/

namespace Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification

open _root_.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
open _root_.D5.S3.Combinatorics.Graph.Fourier.GuptaSharpSpectralEquality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u

abbrev Parameters := Σ V : Type u, Σ r : ℕ, ZMod (2 ^ (r + 1)) ≃ V

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => SimpleGraph p.1)
    (fun p => Matrix (ZMod (2 ^ (p.2.1 + 1))) (ZMod (2 ^ (p.2.1 + 1))) ℚ)

def actual : Realization signature.{u} :=
  realize signature (fun _ p G => cyclicAdjacency G p.2.2) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open scoped Classical in
/-- Read the labeled adjacency in the sharpness criterion while retaining the natural
spectral equality clause and the complete source telescope. -/
abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} (r : ℕ) (G : SimpleGraph V) (π : ZMod (2 ^ (r + 1)) ≃ V)
    (_ : ∃ x y, G.Adj x y),
    (Sharp (G.comap π) ↔ PowerOfTwoClassification r (R.readout () ⟨V, r, π⟩ G)) ∧
    (edgeEnergy (G.comap π) = (2 ^ (r + 1)) ^ 2 * (((G.comap π).adjMatrix ℕ) ^ 4).trace ↔
      PowerOfTwoClassification r (cyclicAdjacency G π))

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let π : ZMod 2 ≃ ULift.{u} (ZMod 2) := Equiv.ulift.symm
  let G : SimpleGraph (ULift.{u} (ZMod 2)) := ⊤
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hEdge : ∃ x y, G.Adj x y :=
    ⟨π 0, π 1, (SimpleGraph.top_adj _ _).2 (fun he => hne (π.injective he))⟩
  have hclass : PowerOfTwoClassification 0 (cyclicAdjacency G π) := by
    intro i j
    by_cases he : i = j
    · subst j
      simp [cyclicAdjacency, SimpleGraph.adjMatrix_apply]
    · have hij : π i ≠ π j := fun h => he (π.injective h)
      simp [cyclicAdjacency, SimpleGraph.adjMatrix_apply, G, he, hij]
  have hsharp := (result 0 G π hEdge).1.mpr hclass
  have hzero : PowerOfTwoClassification 0 (0 : Matrix (ZMod 2) (ZMod 2) ℚ) :=
    (h 0 G π hEdge).1.mp hsharp
  have h01 := hzero 0 1
  simp [hne] at h01

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let π : ZMod 2 ≃ ULift.{u} (ZMod 2) := Equiv.ulift.symm
  refine ⟨⟨ULift.{u} (ZMod 2), 0, π⟩, ⊤, ⊥, ?_⟩
  intro h
  have h01 := congrArg (fun A : Matrix (ZMod 2) (ZMod 2) ℚ => A 0 1) h
  change cyclicAdjacency ⊤ π 0 1 = cyclicAdjacency ⊥ π 0 1 at h01
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have hij : π 0 ≠ π 1 := fun h => hne (π.injective h)
  have htop : cyclicAdjacency ⊤ π 0 1 = 1 := by
    rw [cyclicAdjacency, SimpleGraph.adjMatrix_apply]
    simp [hij]
  have hbot : cyclicAdjacency ⊥ π 0 1 = 0 := by
    rw [cyclicAdjacency, SimpleGraph.adjMatrix_apply]
    simp
  rw [htop, hbot] at h01
  exact one_ne_zero h01

def family : Registration arena.{u} (type_of% @result.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p G => cyclicAdjacency G p.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification
