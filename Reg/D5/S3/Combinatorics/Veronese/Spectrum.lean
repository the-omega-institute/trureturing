import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Veronese.Spectrum

/-! The spectrum law observes the original real characteristic polynomial across tail offsets. -/

namespace Reg.D5.S3.Combinatorics.Veronese.Spectrum

open LeanInformationAudit Matrix Polynomial
open _root_.D5.S3.Combinatorics.Veronese
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
noncomputable section

/-- Observe the real characteristic polynomial as the principal tail offset varies. -/
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℝ[X])

private def actual : Realization signature :=
  realize signature (fun _ p r => (determiningMatrix p.1 p.2 r).charpoly)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (b m r : ℕ) (_hb : 2 ≤ b) (_hd : 1 ≤ m - r - 1),
    ∃ roots : Fin (m - r - 1) → ℝ, StrictAnti roots ∧ (∀ i, 0 < roots i) ∧
      (R.readout () ⟨b, m⟩ r = ∏ i, (X - C (roots i)) ∧
        ((determiningMatrix b m r).map Complex.ofRealHom).charpoly =
          ∏ i, (X - C (roots i : ℂ)))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨roots, _, _, hr, _⟩ := h 2 2 0 (by decide) (by decide)
  change (0 : ℝ[X]) = ∏ i : Fin 1, (X - C (roots i)) at hr
  rw [Fin.prod_univ_one] at hr
  exact (monic_X_sub_C (roots 0)).ne_zero hr.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨2, 3⟩, 0, 1, ?_⟩
  intro h
  change (determiningMatrix 2 3 0).charpoly = (determiningMatrix 2 3 1).charpoly at h
  have hd := congrArg Polynomial.natDegree h
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
  omega

def evidence : Registration arena (type_of% @determiningMatrix_charpoly_eq_prod_X_sub_C) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨determiningMatrix_charpoly_eq_prod_X_sub_C, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@determiningMatrix_charpoly_eq_prod_X_sub_C) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Veronese.determiningMatrix_charpoly_eq_prod_X_sub_C.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Veronese.Spectrum.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Veronese.Spectrum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Veronese.Spectrum
