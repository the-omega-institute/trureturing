import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap

open _root_.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
open _root_.D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation (cGraph Vertices)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout (signature sensitivity)

open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev gapSignature := signature Unit (fun _ => List ℕ) (fun _ => Set ℝ)

abbrev gapArena : Arena where
  signature := gapSignature
  Law R := ∀ (a : List ℕ), (∀ b ∈ a, 0 < b) → 2 ≤ a.sum →
    R.readout () () a ∩ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) ⊆ ({-1, 1} : Set ℝ)

private def gapObserve (_ _ : Unit) (a : List ℕ) : Set ℝ :=
  spectrum ℝ (seidel (cGraph a))

private def gapActual : Realization gapSignature :=
  realize gapSignature gapObserve (fun e => nomatch e)

private def gapRejected : Realization gapSignature :=
  realize gapSignature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private theorem gapRejected_fails : ¬ gapArena.Law gapRejected := by
  intro h
  have hpos : ∀ b ∈ ([2] : List ℕ), 0 < b := by simp
  have hz : (0 : ℝ) ∈ gapRejected.readout () () [2] ∩
      Set.Icc (-Real.sqrt 2) (Real.sqrt 2) := by
    have hnonneg := Real.sqrt_nonneg 2
    exact ⟨Set.mem_univ _, by exact ⟨by linarith, hnonneg⟩⟩
  simpa using h [2] hpos (by decide) hz

private theorem gapDepends : ObservationalDependence gapSignature gapActual := by
  obtain ⟨k, _, μ, _, _, hμ, _⟩ := sharp 1 zero_lt_one
  intro i
  cases i
  refine ⟨(), [], List.replicate (2 * k) 1, fun he => ?_⟩
  have hEmpty : IsEmpty (Vertices ([] : List ℕ).reverse) := inferInstanceAs (IsEmpty PEmpty)
  have h0 : gapActual.readout () () [] = ∅  := by
    let hsub : Subsingleton (Matrix (Vertices ([] : List ℕ).reverse) (Vertices ([] : List ℕ).reverse) ℝ) :=
      ⟨fun a b => funext fun u => (hEmpty.false u).elim⟩
    exact @spectrum.of_subsingleton ℝ _ _ _ _ hsub _
  rw [h0] at he
  change μ ∈ gapActual.readout () () (List.replicate (2 * k) 1) at hμ
  rw [← he] at hμ
  exact hμ

def gapFamily : Registration gapArena (type_of% @result) where
  actual := gapActual
  bridge := Iff.rfl
  variation := ⟨result, gapRejected, gapRejected_fails⟩
  sensitivity := sensitivity gapArena.Law gapActual gapRejected gapRejected_fails
  dependence := gapDepends

abbrev sharpSignature := signature Unit (fun _ => ℕ) (fun _ => Set ℝ)

abbrev sharpArena : Arena where
  signature := sharpSignature
  Law R := ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ μ : ℝ, Real.sqrt 2 < μ ∧ μ < Real.sqrt 2 + ε ∧
      μ ∈ R.readout () () k ∧ -μ ∈ R.readout () () k

private def sharpObserve (_ _ : Unit) (k : ℕ) : Set ℝ :=
  spectrum ℝ (seidel (cGraph (List.replicate (2 * k) 1)))

private def sharpActual : Realization sharpSignature :=
  realize sharpSignature sharpObserve (fun e => nomatch e)

private def sharpRejected : Realization sharpSignature :=
  realize sharpSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem sharpRejected_fails : ¬ sharpArena.Law sharpRejected := by
  intro h
  obtain ⟨k, _, μ, _, _, hμ, _⟩ := h 1 zero_lt_one
  exact (show μ ∈ (∅ : Set ℝ) from hμ).elim

private theorem sharpDepends : ObservationalDependence sharpSignature sharpActual := by
  obtain ⟨k, _, μ, _, _, hμ, _⟩ := sharp 1 zero_lt_one
  intro i
  cases i
  refine ⟨(), 0, k, fun he => ?_⟩
  have hEmpty : IsEmpty (Vertices (List.replicate (2 * 0) 1).reverse) :=
    inferInstanceAs (IsEmpty PEmpty)
  have h0 : sharpActual.readout () () 0 = ∅  := by
    let hsub : Subsingleton (Matrix (Vertices (List.replicate (2 * 0) 1).reverse) (Vertices (List.replicate (2 * 0) 1).reverse) ℝ) :=
      ⟨fun a b => funext fun u => (hEmpty.false u).elim⟩
    exact @spectrum.of_subsingleton ℝ _ _ _ _ hsub _
  rw [h0] at he
  change μ ∈ sharpActual.readout () () k at hμ
  rw [← he] at hμ
  exact hμ

def sharpFamily : Registration sharpArena (type_of% @sharp) where
  actual := sharpActual
  bridge := Iff.rfl
  variation := ⟨sharp, sharpRejected, sharpRejected_fails⟩
  sensitivity := sensitivity sharpArena.Law sharpActual sharpRejected sharpRejected_fails
  dependence := sharpDepends

def gapRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization gapSignature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap.result "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature
    (fun _ _ a => spectrum ℝ (seidel (cGraph a))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp) (Realization sharpSignature) Unit Unit where
  unitName := .str `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap.sharp "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap.sharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sharpSignature
    (fun _ _ k => spectrum ℝ (seidel (cGraph (List.replicate (2 * k) 1)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
