import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout

/-! Source-bound four-slot registrations for support-completed rotated Petz channels and
cosine expansion. -/

set_option autoImplicit false

noncomputable section

universe u v w z

open LeanInformationAudit Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel
open _root_.D5.S3.Quantum.Information.PartialTraceMutualInformation
open _root_.D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open _root_.D5.S3.Quantum.Recovery.CanonicalEntanglementFidelity
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.ComplexPosPower
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

open private channelOutput_posSemidef
  from D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

namespace Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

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

private def unitDensity : DensityState (ULift.{u} Unit) :=
  ⟨1, zero_le_one, by
    change Matrix.trace (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 1
    simp⟩

private abbrev unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ :=
  fun _ _ => (1 : ℂ)

private lemma unitKrausNorm :
    (∑ _a : ULift.{w} Unit,
      (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ)ᴴ *
      (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ)) =
      (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) := by
  ext ⟨⟨⟩⟩ ⟨⟨⟩⟩
  simp [unitMatrix, Matrix.mul_apply]

namespace ZeroKraus

set_option linter.checkUnivs false in
private abbrev rectSignature : Signature.{max (u + 1) (v + 1), max u v, 0, max u v, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ _ : Type u, Type v) (fun p => Matrix p.1 p.2 ℂ) (fun p => Matrix p.1 p.2 ℂ → Prop)

private def actualRectEq : Realization rectSignature.{u, v} :=
  realize rectSignature (fun _ _ A B => A = B) (fun e => nomatch e)

private def rejectedRectFalse : Realization rectSignature.{u, v} :=
  realize rectSignature (fun _ _ _ _ => False) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := rectSignature.{u, v}
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (M : Matrix d d ℂ) (hM : M.PosSemidef) (a : s),
    R.readout () ⟨d, n⟩ (rotatedPetzKraus K M hM 0 a)
      (cfc Real.sqrt M * (K a)ᴴ * spectralInverseSqrt (channelOutput K M))

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedRectFalse :=
  fun h => h (fun _ : ULift.{w} Unit => (0 : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) Matrix.PosSemidef.zero ⟨()⟩

private theorem dependenceRect : ObservationalDependence rectSignature.{u, v} actualRectEq := by
  intro _
  refine ⟨⟨ULift.{u} Unit, ULift.{v} Unit⟩,
    (0 : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℂ),
    (fun _ _ => (1 : ℂ)), ?_⟩
  intro h
  have h0 : (0 : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℂ) = 0 := rfl
  have h1 : ((fun _ _ => (1 : ℂ)) : Matrix (ULift.{u} Unit) (ULift.{v} Unit) ℂ) = 0 :=
    Eq.mp (congrFun h 0) h0
  have hent := congrFun (congrFun h1 ⟨()⟩) ⟨()⟩
  simp at hent

def family : Registration arena.{u, v, w} (type_of% @rotatedPetzKraus_zero.{u, v, w}) where
  actual := actualRectEq
  bridge := Iff.rfl
  variation := ⟨@rotatedPetzKraus_zero.{u, v, w}, rejectedRectFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actualRectEq rejectedRectFalse rejectedLaw
  dependence := dependenceRect

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotatedPetzKraus_zero.{u, v, w}) (Realization rectSignature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.rotatedPetzKraus_zero.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.ZeroKraus.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rectSignature (fun _ _ A B => A = B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ZeroKraus

namespace CompletedChannel

private abbrev matSignature : Signature.{u + 1, u, 0, u, 0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Type u) (fun d => Matrix d d ℂ) (fun d => Matrix d d ℂ → Prop)

private def actualMatEq : Realization matSignature.{u} :=
  realize matSignature (fun _ _ A B => A = B) (fun e => nomatch e)

private def rejectedMatFalse : Realization matSignature.{u} :=
  realize matSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private def observedLaw (R : Realization matSignature.{u}) : Prop :=
  ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ),
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let P := spectralSupport τ
    ∃ recovery : QuantumChannel n d, ∀ X : Matrix n n ℂ,
      R.readout () d
        (CStarMatrix.ofMatrix.symm
          (recovery.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)))
        ((∑ a : s, rotatedPetzKraus K M hM t a * X * (rotatedPetzKraus K M hM t a)ᴴ) +
          Matrix.trace ((1 - P) * X) • M)

private abbrev arena : Arena := ⟨matSignature.{u}, observedLaw.{u, v, w}⟩

private def statement : Prop := type_of% @exists_rotatedPetzChannel.{u, v, w}

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedMatFalse := by
  intro h
  obtain ⟨_, hr⟩ := h (fun _ : ULift.{w} Unit => (0 : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitDensity.{u} 0
  exact hr 0

private theorem dependenceMat : ObservationalDependence matSignature.{u} actualMatEq := by
  intro _
  refine ⟨ULift.{u} Unit, (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ), 1, ?_⟩
  intro h
  have h0 : (0 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 0 := rfl
  have h1 : (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) = 0 := Eq.mp (congrFun h 0) h0
  have hent := congrFun (congrFun h1 ⟨()⟩) ⟨()⟩
  simp at hent

def family : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actualMatEq
  bridge := Iff.rfl
  variation := ⟨@exists_rotatedPetzChannel.{u, v, w}, rejectedMatFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actualMatEq rejectedMatFalse rejectedLaw
  dependence := dependenceMat

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_rotatedPetzChannel.{u, v, w}) (Realization matSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.exists_rotatedPetzChannel.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.CompletedChannel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matSignature (fun _ _ A B => A = B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompletedChannel

namespace KrausFidelitySum

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} [Fintype d] [DecidableEq d] {ι : Type v} [Fintype ι]
    (M : Matrix d d ℂ) (_hM : M.PosSemidef)
    (ch : QuantumChannel d d) (L : ι → Matrix d d ℂ),
    (∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (ch.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ a : ι, L a * X * (L a)ᴴ) →
    R.readout () () (fidelity M ch)
      (∑ a : ι, Complex.normSq (Matrix.trace (M * L a)))

private theorem rejectedLaw : ¬ arena.{u, v}.Law rejectedFalse := by
  intro h
  let L : ULift.{v} Unit → Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ := fun _ => 1
  have hnorm : (∑ a : ULift.{v} Unit, (L a)ᴴ * L a) = 1 := by
    ext ⟨⟨⟩⟩ ⟨⟨⟩⟩; simp [L]
  obtain ⟨ch, hch⟩ := finite_kraus_quantum_channel L hnorm
  exact h (1 : Matrix (ULift.{u} Unit) (ULift.{u} Unit) ℂ) Matrix.PosSemidef.one ch L hch

def family : Registration arena.{u, v} (type_of% @fidelity_eq_sum_normSq_trace.{u, v}) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@fidelity_eq_sum_normSq_trace.{u, v}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fidelity_eq_sum_normSq_trace.{u, v}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.fidelity_eq_sum_normSq_trace.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.KrausFidelitySum.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KrausFidelitySum

namespace RotatedFidelitySum

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ)
    (noise : QuantumChannel d n),
    (∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ) →
    ∀ (rec : QuantumChannel n d),
    (∀ Y : Matrix n n ℂ,
      let M := CStarMatrix.ofMatrix.symm σ.1
      let hM := density_posSemidef σ
      CStarMatrix.ofMatrix.symm (rec.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
        (∑ a : s, rotatedPetzKraus K M hM t a * Y * (rotatedPetzKraus K M hM t a)ᴴ) +
          Matrix.trace ((1 - spectralSupport (channelOutput K M)) * Y) • M) →
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let hτ := channelOutput_posSemidef K hM
    R.readout () () (fidelity M (rec.comp noise))
      (∑ a : s, ∑ b : s, Complex.normSq
        (Matrix.trace (posPower M hM (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b)))

private abbrev arena : Arena := ⟨scalarSignature, observedLaw.{u, v, w}⟩

private def statement : Prop := type_of% @rotatedPetz_fidelity_eq_sum.{u, v, w}

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse := by
  intro h
  let u1 := ULift.{u} Unit
  let u2 := ULift.{v} Unit
  let u3 := ULift.{w} Unit
  let K : u3 → Matrix u2 u1 ℂ := fun _ => unitMatrix
  obtain ⟨noise, hnoise⟩ := finite_kraus_quantum_channel K unitKrausNorm
  obtain ⟨rec, hrec⟩ := exists_rotatedPetzChannel K unitDensity.{u} 0
  exact h K unitDensity.{u} 0 noise hnoise rec hrec

def family : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@rotatedPetz_fidelity_eq_sum.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotatedPetz_fidelity_eq_sum.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.rotatedPetz_fidelity_eq_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.RotatedFidelitySum.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RotatedFidelitySum

namespace CosineSum

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ),
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let hτ := channelOutput_posSemidef K hM
    let ft := ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower M hM (1 + rotExp t) * (K a)ᴴ * posPower τ hτ (-rotExp t) * K b))
    R.readout () () ft
      (∑ i : {i : d // 0 < hM.1.eigenvalues i},
       ∑ j : {j : d // 0 < hM.1.eigenvalues j},
       ∑ μ : {μ : n // 0 < hτ.1.eigenvalues μ},
       ∑ ν : {ν : n // 0 < hτ.1.eigenvalues ν},
         ((hM.1.eigenvalues i.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues μ.1) ^ (-(1 / 2 : ℝ)) *
          (hM.1.eigenvalues j.1) ^ (3 / 2 : ℝ) * (hτ.1.eigenvalues ν.1) ^ (-(1 / 2 : ℝ)) *
          Complex.normSq (∑ b : s,
            (star (fun x => hτ.1.eigenvectorBasis μ.1 x) ⬝ᵥ
              (K b *ᵥ (fun x => hM.1.eigenvectorBasis i.1 x))) *
            star (star (fun x => hτ.1.eigenvectorBasis ν.1 x) ⬝ᵥ
              (K b *ᵥ (fun x => hM.1.eigenvectorBasis j.1 x))))) *
         Real.cos (t * ((Real.log (hM.1.eigenvalues i.1) - Real.log (hM.1.eigenvalues j.1) +
           Real.log (hτ.1.eigenvalues ν.1) - Real.log (hτ.1.eigenvalues μ.1)) / 2)))

private abbrev arena : Arena := ⟨scalarSignature, observedLaw.{u, v, w}⟩

private def statement : Prop := type_of% @rotatedPetz_fidelity_eq_cosine_sum.{u, v, w}

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => h (fun _ : ULift.{w} Unit => (0 : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitDensity.{u} 0

def family : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@rotatedPetz_fidelity_eq_cosine_sum.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotatedPetz_fidelity_eq_cosine_sum.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.rotatedPetz_fidelity_eq_cosine_sum.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.CosineSum.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CosineSum

namespace OrdinaryDominance

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (t : ℝ),
    let M := CStarMatrix.ofMatrix.symm σ.1
    let hM := density_posSemidef σ
    let τ := channelOutput K M
    let hτ := channelOutput_posSemidef K hM
    let ft := fun u : ℝ => ∑ a : s, ∑ b : s, Complex.normSq
      (Matrix.trace (posPower M hM (1 + rotExp u) * (K a)ᴴ * posPower τ hτ (-rotExp u) * K b))
    R.readout () () (ft t) (ft 0)

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => h (fun _ : ULift.{w} Unit => (0 : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitDensity.{u} 0

def family : Registration arena.{u, v, w}
    (type_of% @rotatedPetz_fidelity_le_ordinary.{u, v, w}) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@rotatedPetz_fidelity_le_ordinary.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rotatedPetz_fidelity_le_ordinary.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.rotatedPetz_fidelity_le_ordinary.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel.OrdinaryDominance.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryDominance

end Reg.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
