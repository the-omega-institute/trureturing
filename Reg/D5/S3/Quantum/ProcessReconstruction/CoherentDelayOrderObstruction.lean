import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction
import Reg.Support.SingleDependentReadout

/-! Source-bound evidence for the coherent effect readout. -/

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction
open scoped ComplexOrder Kronecker

open private breakDelay breakHistoryWeight singlet_binary_readout coherent_readout_eq_seam_pairing from
  D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction

noncomputable section

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => TwoQubit) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ E => coherentReadout sigma E) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

local notation "Z₁" => (pauliZ ⊗ₖ (1 : Qubit))

abbrev arena : Arena where
  signature := signature
  Law S :=
    (rho.PosSemidef ∧ trace rho = 1 ∧ swapStep rho = rho) ∧
    (sigma.PosSemidef ∧ trace sigma = 1 ∧ swapStep (Z₁ * rho * Z₁ᴴ) = sigma) ∧
    (∀ X : TwoQubit, X.IsHermitian → ∃ c : ℝ, 0 ≤ c ∧
      ∀ w : List (Σ n : ℕ, Fin n → Qubit),
        |(trace (delayWordOutput w X)).re| ≤ c * (trace (delayWordOutput w rho)).re) ∧
    (∀ w : List (Σ n : ℕ, Fin n → Qubit),
      (trace (delayWordOutput w sigma)).re ≤ 2 * (trace (delayWordOutput w rho)).re) ∧
    (∃ w : List (Σ n : ℕ, Fin n → Qubit),
      (trace (delayWordOutput w rho)).re = 1 / 6 ∧
      (trace (delayWordOutput w sigma)).re = 1 / 3) ∧
    (Pminus.PosSemidef ∧ (1 - Pminus).PosSemidef ∧
      coherentReadout rho Pminus = 0 ∧ coherentReadout sigma Pminus = 1 / 3) ∧
    (∀ c : ℝ, ¬ (∀ E : TwoQubit, E.PosSemidef → (1 - E).PosSemidef →
      S.readout () () E ≤ c * coherentReadout rho E)) ∧
    (∀ R : Type, ∀ (F G τ η : Qubit) (X : Matrix (PairIndex × R) (PairIndex × R) ℂ),
      breakDelay G η (breakDelay F τ X) = (τ ⊗ₖ η) ⊗ₖ breakHistoryWeight F G X)

private theorem rejected_not_law : ¬ arena.Law rejected := by
  intro h
  apply h.2.2.2.2.2.2.1 0
  intro E _ _
  change 0 ≤ 0 * coherentReadout rho E
  simp

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, Pminus, ?_⟩
  change coherentReadout sigma 0 ≠ coherentReadout sigma Pminus
  rw [coherent_readout_eq_seam_pairing, coherent_readout_eq_seam_pairing,
    singlet_binary_readout.2.2.2.2]
  norm_num [readout]

def family : Registration arena (type_of% @delay_order_separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨delay_order_separation, rejected, rejected_not_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@delay_order_separation) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction.mainUnit
  realizationName := `Reg.D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ E => coherentReadout sigma E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "body",
        "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.ProcessReconstruction.CoherentDelayOrderObstruction
