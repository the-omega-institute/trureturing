import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.BoxPolynomialRootBound
import Reg.Support.SingleDependentReadout

/-! Observation of the imaginary ordinate in the uniform box-polynomial root bound. -/

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Zeros.BoxPolynomialRootBound

noncomputable section

namespace Reg.D5.S3.Zeros.BoxPolynomialRootBound

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ z => z.im) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ m n : ℕ, ∀ z : ℂ, (partitionPolynomial m n).eval z = 0 →
    (R.readout () () z) ^ 2 ≤ (n : ℝ) * (m : ℝ) * ((m : ℝ) - 1) / 24

private theorem boundary_root : (partitionPolynomial 1 0).eval 0 = 0 := by
  unfold partitionPolynomial
  have hlist (l : List ℕ) :
      (l.length = 1 ∧ l.Pairwise (fun a b => b ≤ a) ∧ ∀ a ∈ l, a ≤ 0) ↔ l = [0] := by
    constructor
    · intro h
      exact List.eq_replicate_iff.mpr ⟨h.1, fun a ha => Nat.eq_zero_of_le_zero (h.2.2 a ha)⟩
    · rintro rfl
      simp
  have hs (hf : {l : List ℕ |
      l.length = 1 ∧ l.Pairwise (fun a b => b ≤ a) ∧ ∀ a ∈ l, a ≤ 0}.Finite) :
      hf.toFinset = ({[0]} : Finset (List ℕ)) := by
    ext l
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact hlist l
  erw [hs]
  rw [Finset.sum_singleton]
  change ((X + C ((0 : ℕ) : ℂ)) * 1).eval 0 = 0
  simp

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 1 0 0 boundary_root
  change (1 : ℝ) ^ 2 ≤ (↑(0 : ℕ) : ℝ) * ↑(1 : ℕ) * (↑(1 : ℕ) - 1) / 24 at hb
  norm_num at hb

def family : Registration arena (type_of% @partitionPolynomial_root_im_sq_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨partitionPolynomial_root_im_sq_le, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro role
    refine ⟨(), 0, Complex.I, ?_⟩
    change (0 : ℂ).im ≠ Complex.I.im
    simp

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@partitionPolynomial_root_im_sq_le) (Realization signature) Type Unit where
  unitName := `D5.S3.Zeros.BoxPolynomialRootBound.partitionPolynomial_root_im_sq_le.audit
  realizationName := `Reg.D5.S3.Zeros.BoxPolynomialRootBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => z.im) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.BoxPolynomialRootBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Zeros.BoxPolynomialRootBound
