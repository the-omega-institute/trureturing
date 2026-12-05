import D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the loop word, the target horizontal gate,
and the signed throat label in the native reversal criterion. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames

open _root_.D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts
open _root_.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Quaternion

set_option autoImplicit false

noncomputable section

private theorem one_ne_neg_one : (1 : U) ≠ -1 := by
  intro h
  have e := congrArg (fun q : U => q.val.re) h
  change (1 : ℝ) = -1 at e
  norm_num at e

namespace Normalize

private abbrev Params := Σ _ : U, Σ _ : U, Σ _ : U, U

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => U) (fun _ => U)

private def actual : Realization signature :=
  realize signature (fun _ p q => loopWord p.1 p.2.1 p.2.2.1 p.2.2.2 q) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x y u v : U),
    (∀ q : U, R.readout () ⟨x, y, u, v⟩ q = q) ↔
      Commute (x * y) u ∧ ∃ s : Bool,
        (B 1 x ∘ A x y ∘ Binv 1 x = A 1 (x * y)) ∧
        x * v * x⁻¹ = liftSign s u⁻¹ ∧
        B 1 x ∘ B u v ∘ Binv 1 x = B u (liftSign s u⁻¹)

private theorem erased_fails : ¬ arena.Law rejected := by
  intro law
  have rhs := (normalize_loop 1 1 1 1).mp
    ((loop_iff false 1 1 1 1).mpr (by simp [liftSign]))
  exact one_ne_neg_one ((law 1 1 1 1).mpr rhs (-1))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have identity (q : U) : loopWord 1 1 1 1 q = q :=
    (loop_iff false 1 1 1 1).mpr (by simp [liftSign]) q
  refine ⟨⟨1, 1, 1, 1⟩, 1, -1, ?_⟩
  dsimp only [actual, realize]
  rw [identity 1, identity (-1)]
  exact one_ne_neg_one

def source : Registration arena (type_of% @normalize_loop) where
  actual := actual
  bridge := by
    dsimp only [arena, actual, realize]
    exact Iff.rfl
  variation := by
    refine ⟨?_, rejected, erased_fails⟩
    dsimp only [arena, actual, realize]
    exact normalize_loop
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalize_loop) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.normalize_loop.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.Normalize.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => loopWord p.1 p.2.1 p.2.2.1 p.2.2.2 q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Normalize

private abbrev horizontalSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature U (fun _ => U) (fun _ => U → U)

private def horizontalActual : Realization horizontalSignature :=
  realize horizontalSignature (fun _ u v => B u v) (fun e => nomatch e)

private def horizontalRejected : Realization horizontalSignature :=
  realize horizontalSignature (fun _ _ _ _ => -1) (fun e => nomatch e)

private theorem horizontal_dependence : ObservationalDependence horizontalSignature horizontalActual := by
  intro _
  refine ⟨1, 1, -1, ?_⟩
  intro h
  change B 1 1 = B 1 (-1) at h
  exact one_ne_neg_one (by simpa [B] using congrFun h (1 : U))

namespace Even

private abbrev arena : Arena where
  signature := horizontalSignature
  Law R := ∀ (a b h u h' u' : U) (s t : Bool),
    (B a b ∘ A 1 h ∘ Binv a b = A 1 h' ∧
      B a b ∘ B u (liftSign s u⁻¹) ∘ Binv a b = R.readout () u' (liftSign t u'⁻¹)) ↔
    (b = a ∨ b = -a) ∧ h' = a * h * a⁻¹ ∧
      SameClass u' (a * u * a⁻¹) ∧ t = s

private theorem erased_fails : ¬ arena.Law horizontalRejected := by
  intro law
  have eq := ((law 1 1 1 1 1 1 false false).mpr
    (by simp [SameClass])).2
  apply one_ne_neg_one
  simpa [horizontalRejected, realize, B, Binv, liftSign] using congrFun eq (1 : U)

def source : Registration arena (type_of% @normal_even_iff) where
  actual := horizontalActual
  bridge := Iff.rfl
  variation := ⟨normal_even_iff, horizontalRejected, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law horizontalActual
      horizontalRejected erased_fails
  dependence := horizontal_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normal_even_iff) (Realization horizontalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.normal_even_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.Even.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize horizontalSignature (fun _ u v => B u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Even

namespace Odd

private abbrev arena : Arena where
  signature := horizontalSignature
  Law R := ∀ (a b h u h' u' : U) (s t : Bool) (_ : Commute h u),
    (A a b ∘ A 1 h ∘ Ainv a b = A 1 h' ∧
      A a b ∘ B u (liftSign s u⁻¹) ∘ Ainv a b = R.readout () u' (liftSign t u'⁻¹)) ↔
    (b * h⁻¹ = a ∨ b * h⁻¹ = -a) ∧ h' = a * h * a⁻¹ ∧
      SameClass u' (a * u⁻¹ * a⁻¹) ∧ t = s

private theorem erased_fails : ¬ arena.Law horizontalRejected := by
  intro law
  have eq := ((law 1 1 1 1 1 1 false false (Commute.refl 1)).mpr
    (by simp [SameClass])).2
  apply one_ne_neg_one
  simpa [horizontalRejected, realize, A, Ainv, B, liftSign] using congrFun eq (1 : U)

def source : Registration arena (type_of% @normal_odd_iff) where
  actual := horizontalActual
  bridge := Iff.rfl
  variation := ⟨normal_odd_iff, horizontalRejected, erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law horizontalActual
      horizontalRejected erased_fails
  dependence := horizontal_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normal_odd_iff) (Realization horizontalSignature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.normal_odd_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.Odd.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize horizontalSignature (fun _ u v => B u v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Odd

namespace Reversal

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Label) (fun _ => U)

private def actual : Realization signature :=
  realize signature (fun _ _ h => unit h) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (h u : Label) (_ : Commute (unit h) (unit u)),
    (∃ k : Label, unit k * unit h * (unit k)⁻¹ = -R.readout () () h ∧
      SameClass (unit k * unit u * (unit k)⁻¹) (unit u)) ↔ h = 1 ∨ h = 2 ∨ h = 3

private theorem unit_zero : unit 0 = 1 := by
  apply Subtype.ext
  change realify (native 0) = 1
  rw [show native 0 = 1 by decide +kernel]
  ext <;> simp [realify]

private theorem erased_fails : ¬ arena.Law rejected := by
  intro law
  have axial := (law 0 0 (Commute.refl _)).mp
    ⟨0, by simp [rejected, realize, unit_zero], Or.inl (by simp [unit_zero])⟩
  exact (by decide : ¬ ((0 : Label) = 1 ∨ (0 : Label) = 2 ∨ (0 : Label) = 3)) axial

def source : Registration arena (type_of% @native_reversal_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_reversal_iff, rejected, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro h
    change unit 0 = unit 1 at h
    have e := congrArg (fun q : U => q.val.re) h
    rw [unit_zero] at e
    change (1 : ℝ) = ((native 1).re : ℝ) at e
    rw [show (native 1).re = 0 by decide +kernel, Rat.cast_zero] at e
    exact one_ne_zero e

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_reversal_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.native_reversal_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames.Reversal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ h => unit h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reversal

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
