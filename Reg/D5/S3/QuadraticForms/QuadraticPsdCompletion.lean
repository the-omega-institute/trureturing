import D5.S3.QuadraticForms.QuadraticPsdCompletion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.QuadraticPsdCompletion (fin_five_diagonal_completion_with_factor)
open LeanInformationAudit

namespace Reg.D5.S3.QuadraticForms.QuadraticPsdCompletion

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

/-- Observe the squared row budget within the full existential completion law. -/
private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p : Fin 5 → ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (_hp : ∀ i, 0 ≤ p i)
    (_h : ∀ t : ℝ, (1 - diagonal p + (2 * t) • H + t^2 • (1 + diagonal p)).PosSemidef),
    ∃ Z L : Matrix (Fin 5) (Fin 5) ℝ,
      ((1/2 : ℝ) • (Z + Zᵀ) = H ∧
        (fromBlocks (1 - diagonal p) Z Zᵀ (1 + diagonal p)).PosSemidef) ∧
      (∀ i j, Z i j = Real.sqrt ((1 - p i) * (1 + p j)) * L i j) ∧
      (∀ i, R.readout () () (∑ j, (L i j)^2) 1) ∧
      (∀ j, ∑ i, (L i j)^2 ≤ 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hone : (1 : Matrix (Fin 5) (Fin 5) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hp : ∀ i : Fin 5, 0 ≤ (0 : Fin 5 → ℝ) i := fun _ => le_rfl
  have hpencil : ∀ t : ℝ,
      (1 - diagonal (0 : Fin 5 → ℝ) + (2 * t) • (0 : Matrix (Fin 5) (Fin 5) ℝ) +
        t^2 • (1 + diagonal (0 : Fin 5 → ℝ))).PosSemidef := by
    intro t
    simpa only [diagonal_zero', sub_zero, add_zero, smul_zero] using
      hone.add (hone.smul (sq_nonneg t))
  obtain ⟨Z, L, _, _, hr, _⟩ := h 0 0 hp hpencil
  exact hr (0 : Fin 5)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro he
  have hbad : (1 : ℝ) ≤ 0 := Eq.mp (congrFun he 0) (le_refl 0)
  exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hbad

def source : Registration arena (type_of% @fin_five_diagonal_completion_with_factor) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fin_five_diagonal_completion_with_factor, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fin_five_diagonal_completion_with_factor) (Realization signature) Type Unit where
  unitName := `D5.S3.QuadraticForms.QuadraticPsdCompletion.fin_five_diagonal_completion_with_factor.audit
  realizationName := `Reg.D5.S3.QuadraticForms.QuadraticPsdCompletion.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.QuadraticPsdCompletion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuadraticForms.QuadraticPsdCompletion
