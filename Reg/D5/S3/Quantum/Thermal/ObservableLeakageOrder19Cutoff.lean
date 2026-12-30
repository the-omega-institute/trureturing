import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for the order-19 finite-jet cutoff in dimension four. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

namespace ZetaCutoff

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {e2 e3 e4 : ℝ} {a : ℕ → ℂ},
    SatisfiesCH4 e2 e3 e4 a →
    zetaCoeff a 1 = 0 → zetaCoeff a 2 = 0 → zetaCoeff a 3 = 0 →
    ∀ m : ℕ, R.readout () () (zetaCoeff a m) 0

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @zetaCoeff_all_zero_of_three_five_seven

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := by
  intro h
  have hch : SatisfiesCH4 0 0 0 (fun _ => 0) := ⟨rfl, fun _ _ => by simp⟩
  have hz : ∀ m, zetaCoeff (fun _ => 0) m = 0 := fun m => by unfold zetaCoeff; simp
  exact h hch (hz 1) (hz 2) (hz 3) 0

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@zetaCoeff_all_zero_of_three_five_seven, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zetaCoeff_all_zero_of_three_five_seven) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.zetaCoeff_all_zero_of_three_five_seven.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.ZetaCutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZetaCutoff

namespace DiagCutoff

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ (lam p q : Fin 4 → ℝ),
    diagGapMoment lam p q 1 = 0 → diagGapMoment lam p q 2 = 0 →
    diagGapMoment lam p q 3 = 0 → diagGapMoment lam p q 4 = 0 →
    diagGapMoment lam p q 5 = 0 → diagGapMoment lam p q 6 = 0 →
    ∀ k : ℕ, 1 ≤ k → R.readout () () (diagGapMoment lam p q k) 0

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @diagGapMoment_all_zero_of_first_six

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := by
  intro h
  have hd : ∀ k, diagGapMoment (fun _ => 0) (fun _ => 0) (fun _ => 0) k = 0 := fun k => by
    unfold diagGapMoment; simp
  exact h (fun _ => 0) (fun _ => 0) (fun _ => 0) (hd 1) (hd 2) (hd 3) (hd 4) (hd 5) (hd 6) 1 le_rfl

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@diagGapMoment_all_zero_of_first_six, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@diagGapMoment_all_zero_of_first_six) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.diagGapMoment_all_zero_of_first_six.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.DiagCutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DiagCutoff

namespace Order19Cutoff

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {e2 e3 e4 : ℝ} {a : ℕ → ℂ},
    SatisfiesCH4 e2 e3 e4 a → ∀ (lam p q : Fin 4 → ℝ),
    (∀ N : ℕ, 1 ≤ N → N ≤ 9 → leakageOddCoeff a lam p q N = 0) →
    ∀ N : ℕ, R.readout () () (leakageOddCoeff a lam p q N) 0

private abbrev arena : Arena := ⟨scalarSignature, observedLaw⟩

private def statement : Prop := type_of% @order19_finite_jet_cutoff

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := by
  intro h
  have hch : SatisfiesCH4 0 0 0 (fun _ => 0) := ⟨rfl, fun _ _ => by simp⟩
  have h0 : ∀ N, leakageOddCoeff (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) N = 0 :=
    fun N => by unfold leakageOddCoeff zetaCoeff; simp
  exact h hch (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun N _ _ => h0 N) 0

def family : Registration arena statement where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@order19_finite_jet_cutoff, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order19_finite_jet_cutoff) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.order19_finite_jet_cutoff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff.Order19Cutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Order19Cutoff

end Reg.D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
