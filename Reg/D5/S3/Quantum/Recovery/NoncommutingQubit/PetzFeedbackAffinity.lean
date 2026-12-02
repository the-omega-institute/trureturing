import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the conditional affinity recursion and the pointwise disk bound. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity

open _root_.D5.S3.Analytic.Probability.AdaptiveTranscriptFisher
open _root_.D5.S3.Quantum.Recovery.PetzFeedbackAffinity
open _root_.D5.S3.TotalVariation.Bhattacharyya (bhattacharyya)
open _root_.UnitaryReconstruction.LiuWildProductProbes (FinitePOVM bornMass)
open scoped BigOperators ComplexOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v w

private abbrev Parameters := Σ M : Type u, M → Type v

private abbrev Curve (p : Parameters.{u, v}) := (m : p.1) → ℝ → p.2 m → ℝ

private abbrev signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u, v} Curve Curve

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ _ law => law) (fun e => nomatch e)

private def zeroReadout : Realization signature.{u, v} :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private def singletonPolicy : FeedbackPolicy.{u, v, w} PUnit.{u + 1} (fun _ => PUnit.{v + 1}) where
  History _ := PUnit
  historyFintype _ := inferInstance
  choose _ _ := .unit
  empty := Equiv.ofUnique _ _
  extend _ :=
    { toFun := fun _ => .unit
      invFun := fun _ => ⟨.unit, .unit⟩
      left_inv := by rintro ⟨⟨⟩, ⟨⟩⟩; rfl
      right_inv := by rintro ⟨⟩; rfl }

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {M : Type u} {O : M → Type v} [∀ m, Fintype (O m)]
    (P : FeedbackPolicy.{u, v, w} M O) (law : (m : M) → ℝ → O m → ℝ) {p q : ℝ}
    (_hp : ∀ m x, 0 ≤ law m p x) (_hq : ∀ m x, 0 ≤ law m q x) (n : ℕ),
    bhattacharyya (prefixMass P (R.readout () ⟨M, O⟩ law) (n + 1) p)
        (prefixMass P law (n + 1) q) =
      ∑ h, Real.sqrt (prefixMass P law n p h * prefixMass P law n q h) *
        bhattacharyya (law (P.choose n h) p) (law (P.choose n h) q)

private theorem zeroReadout_breaks : ¬ arena.{u, v, w}.Law zeroReadout := by
  intro h
  have h' := h singletonPolicy.{u, v, w} (fun _ _ _ => 1)
    (p := 0) (q := 1) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) 0
  change (∑ _ : PUnit.{w + 1}, Real.sqrt ((1 : ℝ) * 0 * (1 * 1))) =
    ∑ _ : PUnit.{w + 1}, Real.sqrt ((1 : ℝ) * 1) *
      ∑ _ : PUnit.{v + 1}, Real.sqrt ((1 : ℝ) * 1) at h'
  norm_num [Fintype.sum_unique] at h'

def prefixAffinityReadout :
    Registration arena.{u, v, w} (type_of% @prefix_bhattacharyya_succ.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prefix_bhattacharyya_succ.{u, v, w}, zeroReadout, zeroReadout_breaks⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual zeroReadout
    zeroReadout_breaks
  dependence := by
    intro _
    let p : Parameters.{u, v} := ⟨PUnit.{u + 1}, fun _ => PUnit.{v + 1}⟩
    refine ⟨p, (fun _ _ _ => 0), (fun _ _ _ => 1), ?_⟩
    intro e
    have h := congrFun (congrFun (congrFun e PUnit.unit) 0) PUnit.unit
    change (0 : ℝ) = 1 at h
    norm_num at h

set_option linter.style.longLine false in
def prefixAffinityAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@prefix_bhattacharyya_succ.{u, v, w}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.PetzFeedbackAffinity.prefix_bhattacharyya_succ.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity.prefixAffinityReadout
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨prefixAffinityReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ law => law) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev DiskParams := Σ _ : ℝ, Σ _ : ℝ, ℝ

private abbrev diskSignature :=
  Reg.Support.SingleDependentReadout.signature DiskParams (fun _ => ℝ) (fun _ => ℝ)

private def diskActual : Realization diskSignature :=
  realize diskSignature
    (fun _ p z => Real.sqrt ((1 + p.1 * p.2.2) ^ 2 - p.2.1 ^ 2 * z ^ 2))
    (fun e => nomatch e)

private def diskZero : Realization diskSignature :=
  realize diskSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev diskArena : Arena where
  signature := diskSignature
  Law R := ∀ {s b x z : ℝ} (_hstate : s ^ 2 + b ^ 2 ≤ 1) (_hb : b ^ 2 < 1)
    (_heffect : x ^ 2 + z ^ 2 ≤ 1),
    Real.sqrt (1 - b ^ 2) + s * x / Real.sqrt (1 - b ^ 2) ≤ R.readout () ⟨s, b, x⟩ z

private theorem diskZero_breaks : ¬ diskArena.Law diskZero := by
  intro h
  have h' := h (s := 0) (b := 0) (x := 0) (z := 0) (by norm_num) (by norm_num) (by norm_num)
  norm_num [diskZero, realize] at h'

def diskReadout : Registration diskArena (type_of% @affine_le_sqrt_of_disk) where
  actual := diskActual
  bridge := Iff.rfl
  variation := ⟨@affine_le_sqrt_of_disk, diskZero, diskZero_breaks⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity diskArena.Law diskActual diskZero
    diskZero_breaks
  dependence := by
    intro _
    refine ⟨⟨0, 1, 0⟩, 0, 1, ?_⟩
    change Real.sqrt ((1 + 0 * 0) ^ 2 - 1 ^ 2 * 0 ^ 2) ≠
      Real.sqrt ((1 + 0 * 0) ^ 2 - 1 ^ 2 * 1 ^ 2)
    norm_num

def diskAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@affine_le_sqrt_of_disk) (Realization diskSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.PetzFeedbackAffinity.affine_le_sqrt_of_disk.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity.diskReadout
  realizationSource := none
  generated := false
  arena := .source ⟨diskArena⟩
  objectArena := .source ⟨diskArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source diskArena ⟨diskReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize diskSignature
    (fun _ p z => Real.sqrt ((1 + p.1 * p.2.2) ^ 2 - p.2.1 ^ 2 * z ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev PovmParams := Σ ι : Type u, Fintype ι

private abbrev PovmState (p : PovmParams.{u}) :=
  @FinitePOVM (Fin 2) p.1 inferInstance inferInstance p.2

private abbrev PovmOutput (p : PovmParams.{u}) := Qubit → p.1 → ℝ

private abbrev povmSignature :=
  Reg.Support.UniverseSingleReadout.signature PovmParams.{u} PovmState PovmOutput

private def povmActual : Realization povmSignature.{u} :=
  realize povmSignature (fun _ p E => @bornMass (Fin 2) p.1 inferInstance inferInstance p.2 E)
    (fun e => nomatch e)

private def povmZero : Realization povmSignature.{u} :=
  realize povmSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev povmArena : Arena where
  signature := povmSignature.{u}
  Law R := ∀ {ι : Type u} [f : Fintype ι] (E : FinitePOVM (Fin 2) ι) {s b : ℝ}
    (_h : s ^ 2 + b ^ 2 ≤ 1),
    Real.sqrt (1 - b ^ 2) ≤ bhattacharyya (R.readout () ⟨ι, f⟩ E (affineQubitState s b))
      (bornMass E (affineQubitState s (-b)))

private def deterministicPOVM : FinitePOVM (Fin 2) (ULift.{u} (Fin 2)) where
  effect i := if i.down = 0 then 1 else 0
  positive i := by
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  complete := by
    rw [← Equiv.sum_comp Equiv.ulift.symm]
    simp

private def liftedZ : FinitePOVM (Fin 2) (ULift.{u} (Fin 2)) where
  effect i := zPOVM.effect i.down
  positive i := zPOVM.positive i.down
  complete := by
    rw [← Equiv.sum_comp Equiv.ulift.symm]
    exact zPOVM.complete

private theorem povmZero_breaks : ¬ povmArena.{u}.Law povmZero := by
  intro law
  have h := law liftedZ (s := 0) (b := 0) (by norm_num)
  change Real.sqrt (1 - (0 : ℝ)^2) ≤ bhattacharyya (fun _ => 0)
    (bornMass liftedZ (affineQubitState 0 (-0))) at h
  norm_num [bhattacharyya] at h

def povmReadout :
    Registration povmArena.{u} (type_of% @born_bhattacharyya_ge.{u}) where
  actual := povmActual
  bridge := Iff.rfl
  variation := ⟨@born_bhattacharyya_ge.{u}, povmZero, povmZero_breaks⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity povmArena.Law povmActual povmZero
    povmZero_breaks
  dependence := by
    intro _
    refine ⟨⟨ULift.{u} (Fin 2), inferInstance⟩, liftedZ, deterministicPOVM, ?_⟩
    intro he
    have h := congrFun (congrFun he (1 : Qubit)) (⟨0⟩ : ULift.{u} (Fin 2))
    change bornMass liftedZ.{u} (1 : Qubit) ⟨0⟩ = bornMass deterministicPOVM.{u} 1 ⟨0⟩ at h
    norm_num [bornMass, liftedZ, zPOVM, deterministicPOVM, Matrix.trace, Matrix.single_apply,
      Matrix.one_apply, Fin.sum_univ_two] at h

set_option linter.style.longLine false in
def povmAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@born_bhattacharyya_ge.{u}) (Realization povmSignature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.PetzFeedbackAffinity.born_bhattacharyya_ge.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity.povmReadout
  realizationSource := none
  generated := false
  arena := .source ⟨povmArena⟩
  objectArena := .source ⟨povmArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source povmArena ⟨povmReadout⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize povmSignature
    (fun _ p E => @bornMass (Fin 2) p.1 inferInstance inferInstance p.2 E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Recovery.NoncommutingQubit.PetzFeedbackAffinity
