import D5.S3.HilbertOperators.CriticalRecordComplement
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace
open Filter Topology

namespace Reg.D5.S3.HilbertOperators.CriticalRecordComplement

open _root_.D5.S3.HilbertOperators.CriticalRecordComplement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u
noncomputable section

private abbrev signature : Signature.{u+1,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p n => readout p n) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u},
      let observe := R.readout () p
      TransportHypotheses p → CompressionLaw p observe

private abbrev E := EuclideanSpace ℂ (ULift.{u} Unit)
private abbrev G := WithLp 2 (E.{u} × E.{u})

private abbrev sample : Problem.{u} where
  H := E.{u}
  K := E.{u}
  I := G.{u}
  C := LinearIsometry.id
  L := fun n => if n=0 then ⊥ else ⊤
  P := fun _ => 0
  T := fun _ => 0

private theorem sample_transport (n : ℕ) (k : G.{u})
    (hk : k ∈ (LinearMap.range sample.{u}.C.toLinearMap)ᗮ) :
    sample.{u}.T n k ∈ sample.{u}.L n ∧ ‖sample.{u}.T n k‖ = ‖k‖ ∧
      (sample.{u}.T n k).snd = sample.{u}.P n k.snd := by
  have hz : k = 0 := by
    have hw := (Submodule.mem_orthogonal _ _).mp hk k ⟨k,rfl⟩
    simpa using hw
  subst k
  simp [sample]

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have hb := h sample.{u} ⟨sample_transport, by intro r; simp⟩
  have hz := (hb.bounds 0).2
  change (2 : ℝ) ≤ 1 at hz
  norm_num at hz

private def initial : E.{u} :=
  WithLp.toLp 2 (fun _ : ULift.{u} Unit => (1 : ℂ))

private theorem initial_ne_zero : initial.{u} ≠ 0 := by
  intro h
  have hz := congrArg (fun z : E.{u} => z (ULift.up ())) h
  simp [initial] at hz

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u},0,1,?_⟩
  change readout sample.{u} 0 ≠ readout sample.{u} 1
  have hz : readout sample.{u} 0 = 0 := by
    simp [readout, sample, Submodule.starProjection_bot]
  have ho : 0 < readout sample.{u} 1 := by
    simp only [readout, sample, Nat.one_ne_zero, ite_false, ClosedSubmodule.toSubmodule_top,
      Submodule.starProjection_top, ContinuousLinearMap.id_comp]
    have hn : (bulkInjection E.{u} E.{u}).toContinuousLinearMap ≠ 0 := by
      intro h
      have hx := congrArg (fun A : E.{u} →L[ℂ] G.{u} => A initial.{u}) h
      have hnorm := congrArg norm hx
      simp at hnorm
      exact initial_ne_zero hnorm
    exact pow_pos (norm_pos_iff.mpr hn) _
  rw [hz]
  exact ne_of_lt ho

def source : Registration arena.{u} (type_of% @critical_record_complement.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@critical_record_complement.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@critical_record_complement.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.CriticalRecordComplement.critical_record_complement.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.CriticalRecordComplement.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => readout p n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.CriticalRecordComplement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.CriticalRecordComplement
