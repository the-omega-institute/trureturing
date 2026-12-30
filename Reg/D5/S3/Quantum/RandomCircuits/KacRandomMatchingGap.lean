import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

/-! Source-bound four-slot registrations for the random-matching spectral gap and block clipping. -/

set_option autoImplicit false

noncomputable section

universe u v w

open LeanInformationAudit Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def actualLe : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependenceEq : ObservationalDependence scalarSignature actualEq := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num [actualEq, realize] at h0

private theorem dependenceLe : ObservationalDependence scalarSignature actualLe := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h0
  exact (not_le_of_gt zero_lt_one) h1

namespace GapIdentity

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : ℕ}, 2 ≤ d →
    R.readout () ()
      ((3 / 4 : ℝ) * alonPuderGap 2 d + (1 / 4 : ℝ) * alonPuderGap (d - 2) d)
      (1 / 4 + 1 / ((d : ℝ) * ((d : ℝ) - 1) ^ 2))

private theorem rejectedLaw : ¬ arena.Law rejectedFalse := fun h => h (d := 2) le_rfl

def family : Registration arena (type_of% @alonPuder_matching_gap_identity) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@alonPuder_matching_gap_identity, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@alonPuder_matching_gap_identity) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.alonPuder_matching_gap_identity.__information_unit
  realizationName := `Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.GapIdentity.family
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
    owner := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GapIdentity

namespace UniformGap

private abbrev matSubSignature : Signature.{v + 1, v, 0, v, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type v) (fun ι => Matrix ι ι ℂ) (fun ι => Matrix ι ι ℂ → Matrix ι ι ℂ)

private def actualSub : Realization matSubSignature.{v} :=
  realize matSubSignature (fun _ _ A B => A - B) (fun e => nomatch e)

private def rejectedNegOne : Realization matSubSignature.{v} :=
  realize matSubSignature (fun _ _ _ _ => Matrix.of fun _ _ => (-1 : ℂ)) (fun e => nomatch e)

private theorem dependenceSub : ObservationalDependence matSubSignature.{v} actualSub := by
  intro _
  refine ⟨ULift.{v} Unit, (0 : Matrix (ULift.{v} Unit) (ULift.{v} Unit) ℂ),
    (1 : Matrix (ULift.{v} Unit) (ULift.{v} Unit) ℂ), ?_⟩
  intro h
  have h0 := congrFun h (0 : Matrix (ULift.{v} Unit) (ULift.{v} Unit) ℂ)
  simp only [actualSub, realize, sub_zero] at h0
  have hent := congrFun (congrFun h0 ⟨()⟩) ⟨()⟩
  simp at hent

private def observedLaw (R : Realization matSubSignature.{v}) : Prop :=
  ∀ {α : Type u} {ι : Type v} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (P : Finset α → Matrix ι ι ℂ),
    (∀ B : Finset α, (P B)ᴴ = P B ∧ P B * P B = P B) →
    (∀ A B : Finset α, Disjoint A B → P A * P B = P B * P A) →
    (∀ T : Finset α, ∀ k : ℕ, 4 ≤ T.card → Even T.card →
      (k = 2 ∨ k = T.card - 2) →
      ((((1 - alonPuderGap k T.card : ℝ) : ℂ) • (1 - P T) + P T) - subsetAvg P k T).PosSemidef) →
    ∀ S : Finset α, 2 ≤ S.card → Even S.card →
      (R.readout () ι
        (((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S)
        (matchingAvg P S)).PosSemidef

private abbrev arena : Arena := ⟨matSubSignature.{v}, observedLaw.{u, v}⟩

private def statement : Prop := type_of% @random_matching_uniform_spectral_gap.{u, v}

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejectedNegOne := by
  intro h
  let P : Finset (ULift.{u} Bool) → Matrix (ULift.{v} Unit) (ULift.{v} Unit) ℂ := fun _ => 1
  have hProj : ∀ B, (P B)ᴴ = P B ∧ P B * P B = P B := fun _ => ⟨by simp [P], by simp [P]⟩
  have hComm : ∀ A B, Disjoint A B → P A * P B = P B * P A := fun _ _ _ => rfl
  have hAP : ∀ T : Finset (ULift.{u} Bool), ∀ k : ℕ, 4 ≤ T.card → Even T.card →
      (k = 2 ∨ k = T.card - 2) →
      ((((1 - alonPuderGap k T.card : ℝ) : ℂ) • (1 - P T) + P T) - subsetAvg P k T).PosSemidef := by
    intro T _ h4
    have hle : T.card ≤ 2 := by
      calc T.card ≤ (Finset.univ : Finset (ULift.{u} Bool)).card := Finset.card_le_univ T
        _ = 2 := by simp
    omega
  let S : Finset (ULift.{u} Bool) := {⟨false⟩, ⟨true⟩}
  have hScard : S.card = 2 := by
    rw [Finset.card_pair]; intro heq; exact Bool.false_ne_true (congrArg ULift.down heq)
  have hneg : Matrix.PosSemidef (Matrix.of (fun _ _ : ULift.{v} Unit => (-1 : ℂ))) :=
    h P hProj hComm hAP S (by omega) ⟨1, by omega⟩
  have h0 := hneg.diag_nonneg (i := ⟨()⟩)
  have hre := (Complex.le_def.mp h0).1
  norm_num [Matrix.of_apply] at hre

def family : Registration arena.{u, v} statement.{u, v} where
  actual := actualSub
  bridge := Iff.rfl
  variation := ⟨@random_matching_uniform_spectral_gap.{u, v}, rejectedNegOne, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actualSub rejectedNegOne rejectedLaw
  dependence := dependenceSub

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@random_matching_uniform_spectral_gap.{u, v}) (Realization matSubSignature.{v}) Unit Unit where
  unitName := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.random_matching_uniform_spectral_gap.__information_unit
  realizationName := `Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.UniformGap.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matSubSignature (fun _ _ A B => A - B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformGap

namespace FiberExcess

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {A : Type u} {W : Type v} {Γ : Type w}
    [Fintype A] [Fintype W] [Fintype Γ] [DecidableEq Γ]
    (r : A → W → ℝ), (∀ α w, 0 ≤ r α w) →
    ∀ (f : A × W → Γ), (∀ α₁ α₂ w, f (α₁, w) = f (α₂, w) → α₁ = α₂) →
    ∀ {c : ℝ}, 0 ≤ c →
    let q : A → ℝ := fun α => ∑ w : W, r α w
    let p : Γ → ℝ := fun a => ∑ x ∈ Finset.univ.filter (fun x : A × W => f x = a), r x.1 x.2
    R.readout () ()
      (∑ a : Γ, max (p a - (Fintype.card W : ℝ) * c) 0)
      (∑ α : A, max (q α - c) 0)

private abbrev arena : Arena := ⟨scalarSignature, observedLaw.{u, v, w}⟩

private def statement : Prop := type_of% @fiber_excess_le_marginal_excess.{u, v, w}

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse := by
  intro h
  exact h (A := ULift.{u} Unit) (W := ULift.{v} Unit) (Γ := ULift.{w} Unit)
    (fun _ _ => 0) (fun _ _ => le_rfl)
    (fun _ => ⟨()⟩) (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ _ => rfl)
    (c := 0) le_rfl

def family : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@fiber_excess_le_marginal_excess.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fiber_excess_le_marginal_excess.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.fiber_excess_le_marginal_excess.__information_unit
  realizationName := `Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.FiberExcess.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiberExcess

namespace BlockClipping

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {Γ : Type u} [Fintype Γ]
    {ι : Γ → Type v} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (σ : ∀ a : Γ, Matrix (ι a) (ι a) ℂ), (∀ a, (σ a).PosSemidef) →
    (∑ a : Γ, (σ a).trace.re) = 1 →
    ∀ {cap : ℝ}, 0 ≤ cap →
    (∀ a : Γ, (clippedBlock (σ a) cap).PosSemidef ∧ (σ a - clippedBlock (σ a) cap).PosSemidef) ∧
    (∑ a : Γ, (σ a - clippedBlock (σ a) cap).trace.re) =
      ∑ a : Γ, max ((σ a).trace.re - cap) 0 ∧
    R.readout () ()
      (∑ a : Γ, (clippedBlock (σ a) cap * clippedBlock (σ a) cap).trace.re)
      cap

private abbrev arena : Arena := ⟨scalarSignature, observedLaw.{u, v}⟩

private def statement : Prop := type_of% @subnormalized_block_clipping.{u, v}

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejectedFalse := by
  intro h
  have h1 := h (Γ := ULift.{u} Unit) (ι := fun _ => ULift.{v} Unit)
    (fun _ => 1) (fun _ => Matrix.PosSemidef.one)
    (by simp [Matrix.trace, Matrix.diag]) (cap := 1) zero_le_one
  exact h1.2.2

def family : Registration arena.{u, v} statement.{u, v} where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@subnormalized_block_clipping.{u, v}, rejectedFalse, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subnormalized_block_clipping.{u, v}) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.subnormalized_block_clipping.__information_unit
  realizationName := `Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap.BlockClipping.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BlockClipping

end Reg.D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
