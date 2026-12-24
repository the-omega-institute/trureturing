import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Dynamics.Symbolic.BooleanORSupport
import D5.S1.Dynamics.Symbolic.PlanarBooleanOR

/-! Observe replacement feasibility on the enlarged support and entropy on the update map. -/

set_option autoImplicit false
noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Dynamics.Symbolic.BooleanORSupport
open _root_.D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation (Config orCA or_entropy_zero)
open _root_.D5.S1.Dynamics.Symbolic.PlanarBooleanOR (rule exact_entropy east north)
open _root_.Dynamics Set
open scoped Pointwise Classical

namespace Reg.D5.S1.Dynamics.Symbolic.BooleanORSupport

namespace Comparison

abbrev Inputs := Σ G : Type, Σ _ : AddCancelCommMonoid G, Σ _ : DecidableEq G, Finset G

abbrev signature : Signature where
  Params := Inputs
  State P := Finset P.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ P T => decide
    (@Replacements P.1 P.2.1 P.2.2.1 P.2.2.2 T)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

def simulation_iffArena : Arena where
  signature := signature
  Law R := ∀ {G : Type} [m : AddCancelCommMonoid G] [d : DecidableEq G] (S T : Finset G),
    S ⊆ T → (Simulates S T ↔ R.readout () ⟨G, m, d, S⟩ T = true)

private theorem simulation_iff_rejected : ¬ simulation_iffArena.Law rejected := by
  intro h
  have hf := (h (∅ : Finset ℤ) ∅ (Finset.Subset.refl _)).mp ⟨0, fun _ _ => rfl⟩
  cases hf

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  let P : Inputs := ⟨ℤ, inferInstance, inferInstance, ∅⟩
  refine ⟨P, ∅, {0}, ?_⟩
  change decide (Replacements (∅ : Finset ℤ) ∅) ≠ decide (Replacements (∅ : Finset ℤ) {0})
  have he : Replacements (∅ : Finset ℤ) ∅ := by simp [Replacements]
  have hn : ¬ Replacements (∅ : Finset ℤ) {0} := by
    intro h
    obtain ⟨n, hn, hu⟩ := h 0 (by simp)
    rw [Finset.nsmul_empty hn.ne'] at hu
    simp at hu
  simp [he, hn]

def simulation_iffFamily : Registration simulation_iffArena (type_of% (@simulation_iff)) where
  actual := actual
  bridge := by
    constructor
    · intro h G m d S T hST
      simpa [actual, realize] using h S T hST
    · intro h G m d S T hST
      simpa [actual, realize] using h S T hST
  variation := ⟨by
    intro G m d S T hST
    simpa [actual, realize] using simulation_iff S T hST, rejected, simulation_iff_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, simulation_iff_rejected⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration_simulation_iff : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@simulation_iff) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.Symbolic.BooleanORSupport.simulation_iff.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Symbolic.BooleanORSupport.Comparison.simulation_iffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simulation_iffArena⟩
  objectArena := .source ⟨simulation_iffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simulation_iffArena ⟨simulation_iffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P T => decide
    (@Replacements P.1 P.2.1 P.2.2.1 P.2.2.2 T)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BooleanORSupport
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Comparison

namespace Entropy

abbrev signature : Signature where
  Params := Type
  State I := (I → Bool) → (I → Bool)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := EReal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨Fin 2 → ℤ, orCA, rule, ?_⟩
  change coverEntropy (orCA : Config → Config) univ ≠ coverEntropy rule univ
  rw [or_entropy_zero, exact_entropy rule (fun _ _ => rfl)]
  exact (EReal.coe_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).ne

def entropy_of_tailArena : Arena where
  signature := signature
  Law R := ∀ {I : Type} (F H : (I → Bool) → (I → Bool)) (k : ℕ),
    (∀ (n : ℕ) (x : I → Bool), H^[n + k] x = F^[n] (H^[k] x)) →
      R.readout () I H ≤ coverEntropy F univ

private theorem entropy_of_tail_rejected : ¬ entropy_of_tailArena.Law rejected := by
  intro h
  have ht : (⊤ : EReal) ≤ coverEntropy (orCA : Config → Config) univ :=
    h orCA orCA 0 (fun _ _ => rfl)
  rw [or_entropy_zero] at ht
  exact (not_le.mpr EReal.zero_lt_top) ht

def entropy_of_tailFamily : Registration entropy_of_tailArena (type_of% (@entropy_of_tail)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@entropy_of_tail, rejected, entropy_of_tail_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, entropy_of_tail_rejected⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration_entropy_of_tail : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@entropy_of_tail) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.Symbolic.BooleanORSupport.entropy_of_tail.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Symbolic.BooleanORSupport.Entropy.entropy_of_tailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨entropy_of_tailArena⟩
  objectArena := .source ⟨entropy_of_tailArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source entropy_of_tailArena ⟨entropy_of_tailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BooleanORSupport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Entropy

namespace SupportEntropy

abbrev signature : Signature where
  Params := Σ G : Type, AddCancelCommMonoid G
  State P := (P.1 → Bool) → (P.1 → Bool)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := EReal
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨Fin 2 → ℤ, inferInstance⟩, orCA, rule, ?_⟩
  change coverEntropy (orCA : Config → Config) univ ≠ coverEntropy rule univ
  rw [or_entropy_zero, exact_entropy rule (fun _ _ => rfl)]
  exact (EReal.coe_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).ne

def resultArena : Arena where
  signature := signature
  Law R := ∀ {G : Type} [m : AddCancelCommMonoid G] [DecidableEq G] (S T : Finset G),
    S ⊆ T → Replacements S T → R.readout () ⟨G, m⟩ (step T) ≤ coverEntropy (step S) univ

private theorem result_rejected : ¬ resultArena.Law rejected := by
  intro h
  let S : Finset (Fin 2 → ℤ) := {east, north, east + north}
  have ht : (⊤ : EReal) ≤ coverEntropy (step S) univ :=
    h S S (Finset.Subset.refl _) (fun u hu => ⟨1, by decide, by simpa using hu⟩)
  have he : step S = rule := by
    funext x z
    apply Bool.eq_iff_iff.mpr
    simp [step, S, rule, add_assoc, or_assoc]
  rw [he, exact_entropy rule (fun _ _ => rfl)] at ht
  exact (not_le.mpr (EReal.coe_lt_top _)) ht

def resultFamily : Registration resultArena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, result_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, result_rejected⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def registration_result : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.Symbolic.BooleanORSupport.result.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Symbolic.BooleanORSupport.SupportEntropy.resultFamily
  realizationSource := none
  generated := false
  arena := .source ⟨resultArena⟩
  objectArena := .source ⟨resultArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source resultArena ⟨resultFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => coverEntropy F univ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.BooleanORSupport
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportEntropy

end Reg.D5.S1.Dynamics.Symbolic.BooleanORSupport
