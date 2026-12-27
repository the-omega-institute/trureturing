import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
import Reg.Support.UniverseSingleReadout

/-! Observations of a moment and of the value of a finite sum of monomials. The rejected families
have the value zero and are refuted at the constant function one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
open Omega (IntRatio FiniteRatio)
open Omega.Harmonic.PiFreeHaar

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private abbrev zeroRatio : IntRatio := IntRatio.ofInt Omega.Int.zero

/-- The constant one as a finite sum of monomials. -/
private abbrev constantOne : MonomialSum :=
  .cons FiniteRatio.one ⟨Omega.Nat.zero, Omega.Nat.zero, Omega.Nat.zero, Omega.Nat.zero⟩ .nil

/-- The denominator of the ratio is one. -/
private def isWhole (r : IntRatio) : Bool :=
  IntRatio.rec false (fun _ d => Omega.Nat.rec true (fun _ _ => false) d) r

private theorem moments_differ (h : haarMonomial Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero
    Omega.Nat.zero = haarMonomial Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero
      Omega.Nat.zero.succ) : False :=
  Bool.false_ne_true (congrArg isWhole h).symm

namespace Step

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Omega.Nat, Σ _ : Omega.Nat, Omega.Nat)
    (fun _ => Omega.Nat) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => haarMonomial p.1 p.2.1 p.2.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroRatio) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Omega.And
      (IntRatio.Equivalent
        (haarMonomial Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero)
        (IntRatio.ofInt Omega.Int.one))
      (∀ a b c d : Omega.Nat,
        Omega.And (IntRatio.Lt (IntRatio.ofInt Omega.Int.zero) (R.readout () ⟨a, b, c⟩ d))
          (Omega.And
            (IntRatio.Equivalent (haarMonomial a.succ b c d)
              ((haarMonomial a b c d).mul (haarStep a (sum4 a b c d))))
            (Omega.And
              (IntRatio.Equivalent (haarMonomial a b.succ c d)
                ((haarMonomial a b c d).mul (haarStep b (sum4 a b c d))))
              (Omega.And
                (IntRatio.Equivalent (haarMonomial a b c.succ d)
                  ((haarMonomial a b c d).mul (haarStep c (sum4 a b c d))))
                (IntRatio.Equivalent (haarMonomial a b c d.succ)
                  ((haarMonomial a b c d).mul (haarStep d (sum4 a b c d))))))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h.right Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero Omega.Nat.zero).left.right
    Omega.rfl

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨Omega.Nat.zero, Omega.Nat.zero, Omega.Nat.zero⟩, Omega.Nat.zero, Omega.Nat.zero.succ,
    moments_differ⟩

def family : Registration arena (type_of% @haar_moment_step) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haar_moment_step, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haar_moment_step) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.Step.haar_moment_step
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.Step.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => haarMonomial p.1 p.2.1 p.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["arg", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Step

namespace DirectionSum

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Omega.Nat, Σ _ : Omega.Nat, Omega.Nat)
    (fun _ => Omega.Nat) (fun _ => IntRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => haarMonomial p.1 p.2.1 p.2.2 x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => zeroRatio) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ a b c d : Omega.Nat,
    IntRatio.Equivalent
      ((((haarMonomial a.succ b c d).add (haarMonomial a b.succ c d)).add
        (haarMonomial a b c.succ d)).add (haarMonomial a b c d.succ))
      (R.readout () ⟨a, b, c⟩ d)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let o := Omega.Nat.zero
  exact Bool.false_ne_true (congrArg isZero (nativeEq
    (IntRatio.Equivalent.trans (IntRatio.Equivalent.symm haar_moment_step.left)
      (IntRatio.Equivalent.trans (IntRatio.Equivalent.symm (haar_moment_direction_sum o o o o))
        (h o o o o)))))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨Omega.Nat.zero, Omega.Nat.zero, Omega.Nat.zero⟩, Omega.Nat.zero, Omega.Nat.zero.succ,
    moments_differ⟩

def family : Registration arena (type_of% @haar_moment_direction_sum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haar_moment_direction_sum, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haar_moment_direction_sum) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.DirectionSum.haar_moment_direction_sum
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.DirectionSum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => haarMonomial p.1 p.2.1 p.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DirectionSum

namespace Expectation

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => MonomialSum) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ _ x => x.expectation)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Omega.And
      (∀ (p : MonomialSum) (n : Omega.Nat),
        FiniteRatio.Equivalent (p.mulNormSqPow n).expectation (R.readout () () p))
      (∀ (p q : MonomialSum) (m n : Omega.Nat),
        (∀ e, FiniteRatio.Equivalent (MonomialSum.coefficient e (p.mulNormSqPow m))
          (MonomialSum.coefficient e (q.mulNormSqPow n))) →
          FiniteRatio.Equivalent p.expectation q.expectation)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg isZero (nativeEq (h.left constantOne Omega.Nat.zero)))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), constantOne, .nil, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : FiniteRatio => isZero q.num) h)

def family : Registration arena (type_of% @haar_expectation_norm_invariant) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@haar_expectation_norm_invariant, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@haar_expectation_norm_invariant) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.Expectation.haar_expectation_norm_invariant
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw.Expectation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x.expectation)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Expectation

end Reg.D5.S3.Quantum.AURICOmega.HaarMoments.StepLaw
