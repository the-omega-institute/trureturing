import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.Analysis.TraceClass.TruncationCount
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Analysis.TraceClass.TruncationCount

open _root_.D5.S3.ConceptDynamics.InformationEscape
open HilbertSchmidt

universe u v

abbrev signature : DependentFamily.Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ a => a) (fun e => nomatch e)

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun realization =>
    ∀ {H : Type u} {ι : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Fintype ι] {w : Set H} (h : HilbertBasis w ℂ H)
      (v : ι → H) (_hv : Orthonormal ℂ v) (U P Q : H →L[ℂ] H)
      (_hU : ‖U‖ ≤ 1) (_hP : ‖P‖ ≤ 1) (a b : ℝ)
      (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hab : a + b ≤ 1)
      (_hunit : ∀ i, ‖U (v i)‖ = 1) (_hpre : ∀ i, ‖v i - Q (v i)‖ ≤ a)
      (_hpost : ∀ i, ‖U (v i) - P (U (v i))‖ ≤ b)
      (_hs : Summable (fun j => ‖(P.comp (U.comp Q)) (h j)‖ ^ 2)),
      (Fintype.card ι : ℝ) * (1 - realization.readout () () a - b) ^ 2 ≤
        ∑' j, ‖(P.comp (U.comp Q)) (h j)‖ ^ 2

abbrev sourceScope := type_of% (@card_mul_sq_retention_le_tsum.{u, v})

theorem source_bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro hl
  let H := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let basis := EuclideanSpace.basisFun (ULift.{u} (Fin 1)) ℂ
  let x : H := basis ⟨0⟩
  have hx : ‖x‖ = 1 := basis.orthonormal.1 _
  let modes : PUnit.{v+1} → H := fun _ => x
  have hmodes : Orthonormal ℂ modes :=
    ⟨fun _ => hx, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  obtain ⟨w, h, _⟩ := exists_hilbertBasis ℂ H
  let id := ContinuousLinearMap.id ℂ H
  have hid : ‖id‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hbad := @hl H PUnit.{v+1} _ _ _ _ w h modes hmodes id id 0 hid hid 1 0
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => hx) (fun _ => by simp [modes, hx])
    (fun _ => by simp [id]) (by simp)
  norm_num [erased, DependentFamily.realize] at hbad

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := source_bridge
  variation := ⟨card_mul_sq_retention_le_tsum, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hji
      exact (hji (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    exact ⟨(), (0 : ℝ), (1 : ℝ), (zero_ne_one : (0 : ℝ) ≠ 1)⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@card_mul_sq_retention_le_tsum.{u,v}) (DependentFamily.Realization signature) Unit Unit where
  unitName := `HilbertSchmidt.card_mul_sq_retention_le_tsum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.TraceClass.TruncationCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ a => a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.TraceClass.TruncationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Analysis.TraceClass.TruncationCount
