import D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Source-realized audit of the conjugate region on the mirror line. The registration reads the
second clause of the conclusion, the comparison of the conjugate value with the upper endpoint
`d` of the region. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

/-- Parameter: the region constant `d`. State: the conjugate value. Observation:
`d ≤ s`. -/
private abbrev upperFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature ℝ (fun _ => ℝ) (fun _ => Bool)

namespace Region
def actual : Realization upperFamily :=
  realize upperFamily (fun _ d s => decide (d ≤ s)) (fun e => nomatch e)

private def rejected : Realization upperFamily :=
  realize upperFamily (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := upperFamily
  Law r := ∀ {K : Type u} [Field K] (σ : K →+* ℝ) (lam : K) {d : ℝ}, 2 < d →
    d ^ 2 ≤ -σ lam * (3 * d - 2) → ∀ {t₀ t : K}, (σ t₀ ≤ 2 / d - 1 ∨ d ≤ σ t₀) →
    Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t →
    σ t ≤ 2 / d - 1 ∨ r.readout () d (σ t) = true

private abbrev Q := ULift.{u} ℚ

private def castQ : Q.{u} →+* ℝ := (Rat.castHom ℝ).comp ULift.ringEquiv.toRingHom

private theorem castQ_up (q : ℚ) : castQ.{u} (ULift.up q) = (q : ℝ) := rfl

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have := h (K := Q.{u}) castQ (ULift.up (-10)) (d := 3) (by norm_num)
    (by rw [castQ_up]; norm_num) (t₀ := ULift.up 3) (t := ULift.up 3)
    (Or.inr (by rw [castQ_up]; norm_num)) Relation.ReflTransGen.refl
  simp only [rejected, realize, castQ_up, Bool.false_eq_true, or_false] at this
  norm_num at this

private theorem dependence : ObservationalDependence upperFamily actual := by
  intro _
  refine ⟨3, 3, 0, ?_⟩
  change decide ((3 : ℝ) ≤ 3) ≠ decide ((3 : ℝ) ≤ 0)
  norm_num

def source : Registration arena.{u} (type_of% @conj_region_of_reachable.{u}) where
  actual := actual
  bridge := by simp only [actual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @conj_region_of_reachable.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conj_region_of_reachable.{u}) (Realization upperFamily) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.conj_region_of_reachable.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress.Region.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize upperFamily
    (fun _ d s => decide (d ≤ s)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Region

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
