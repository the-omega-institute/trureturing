import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
import Reg.Support.SingleDependentReadout

/-! The pair-marginal identity reads the expected cut cost of the input density. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability

open LeanInformationAudit Matrix
open _root_.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
open _root_.D5.S3.Quantum.TensorNetworks.PeriodicMPSParentIntersection (Word)
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open _root_.D5.S3.Quantum.Foundation.FiniteDiamondDistance (pureState)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ n, Weights n)
    (fun p => DensityState (Word p.1)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p ρ => disagreement p.2 ρ) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (w : Weights n) (ρ : DensityState (Word n)),
    R.readout () ⟨n, w⟩ ρ = ∑ p, (w p : ℝ) * pairDisagreement ρ p

private def basis {n : ℕ} (x : Word n) : DensityState (Word n) := by
  classical
  exact pureState (Pi.single x 1) (by simp [dotProduct, Pi.single_apply])

private theorem basis_cost {n : ℕ} (w : Weights n) (x : Word n) :
    disagreement w (basis x) = cutWeight w x := by
  classical
  have hp (y : Word n) : population (basis x) y = if y = x then 1 else 0 := by
    by_cases h : y = x <;> simp [population, basis, pureState, Matrix.vecMulVec_apply, h]
  simp [disagreement, hp, mul_ite]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := h (fun _ : Pair 0 => 0) (basis (fun _ => 0))
  norm_num [rejected, realize] at he

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  let p : Pair 2 := ⟨(0, 1), by decide⟩
  let w : Weights 2 := fun q => if q = p then 1 else 0
  refine ⟨⟨2, w⟩, basis (fun _ => 0), basis id, ?_⟩
  change disagreement w (basis (fun _ => 0)) ≠ disagreement w (basis id)
  rw [basis_cost, basis_cost]
  have hp : (p.val.1 : Fin 2) ≠ p.val.2 := ne_of_lt p.property
  have hd (q : Pair 2) : (if q.val.1 ≠ q.val.2 then (w q : ℝ) else 0) =
      if q = p then 1 else 0 := by
    by_cases hq : q = p
    · subst q
      simp [hp, w]
    · simp [w, hq]
  simp [cutWeight, hd]

def family : Registration arena (type_of% @disagreement_eq_pairMarginals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@disagreement_eq_pairMarginals, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@disagreement_eq_pairMarginals) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.unit
  realizationName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => disagreement p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev zeroSetArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (w : Weights n) (ρ : DensityState (Word n)),
    R.readout () ⟨n, w⟩ ρ = 0 ↔ supported (componentConstant w) ρ

private theorem zero_set_rejected : ¬ zeroSetArena.Law rejected := by
  intro h
  have he := h (fun _ : Pair 0 => 0) (basis (fun _ => 0))
  have hs : supported (componentConstant (fun _ : Pair 0 => 0)) (basis (fun _ => 0)) := by
    intro x hx
    exact (hx (fun i => Fin.elim0 i)).elim
  have hf := he.mpr hs
  norm_num [rejected, realize] at hf

def zeroSetFamily : Registration zeroSetArena (type_of% @disagreement_eq_zero_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@disagreement_eq_zero_iff, rejected, zero_set_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    zeroSetArena.Law actual rejected zero_set_rejected
  dependence := dependence

def zeroSetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@disagreement_eq_zero_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.zeroSetUnit
  realizationName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.zeroSetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨zeroSetArena⟩
  objectArena := .source ⟨zeroSetArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source zeroSetArena ⟨zeroSetFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => disagreement p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev exactRegionArena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (w : Weights n) {m M : ℝ} (_h : CutExtrema w m M) (e q d : ℝ),
    (∃ ρ : DensityState (Word n), R.readout () ⟨n, w⟩ ρ = e ∧ leakage ρ = q ∧
      nearestDistance ρ d) ↔
    0 ≤ q ∧ q ≤ 1 ∧ m * q ≤ e ∧ e ≤ M * q ∧ q ≤ d ∧ d ≤ Real.sqrt q

private theorem exact_region_rejected : ¬ exactRegionArena.Law rejected := by
  intro h
  let w : Weights 2 := fun _ => 0
  obtain ⟨m, M, he⟩ := exists_cutExtrema w (by decide)
  obtain ⟨ρ, hf, _, _⟩ := (h w he 0 0 0).mpr (by simp)
  norm_num [rejected, realize] at hf

def exactRegionFamily : Registration exactRegionArena (type_of% @exact_joint_region) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_joint_region, rejected, exact_region_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    exactRegionArena.Law actual rejected exact_region_rejected
  dependence := dependence

def exactRegionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_joint_region) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.exactRegionUnit
  realizationName := `Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability.exactRegionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactRegionArena⟩
  objectArena := .source ⟨exactRegionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactRegionArena ⟨exactRegionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ρ => disagreement p.2 ρ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration
#print axioms zeroSetRegistration
#print axioms exactRegionRegistration

end Reg.D5.S3.Quantum.TensorNetworks.GHZPairMarginalStability
