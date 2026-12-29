import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
import Reg.Support.SingleDependentReadout

/-! Source-bound four-slot registrations for canonical twirled-Petz recovery and
QEC threshold equality. -/

set_option autoImplicit false

noncomputable section

universe r u v w

open Filter LeanInformationAudit Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel
open _root_.D5.S3.Quantum.Recovery.SpectralTransposeRecovery
open _root_.D5.S3.Quantum.Recovery.CanonicalEntanglementFidelity
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.RotatedPetzChannel
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalWeightMoments
open _root_.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold

namespace Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private abbrev filterSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Filter ℝ)

private def actualEq : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x = y) (fun e => nomatch e)

private def actualLe : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejectedFalse : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private def actualNhds : Realization filterSignature :=
  realize filterSignature (fun _ _ x => 𝓝 x) (fun e => nomatch e)

private def rejectedBot : Realization filterSignature :=
  realize filterSignature (fun _ _ _ => (⊥ : Filter ℝ)) (fun e => nomatch e)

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

private theorem dependenceNhds : ObservationalDependence filterSignature actualNhds := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro h
  change 𝓝 (0 : ℝ) = 𝓝 (1 : ℝ) at h
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id)
      (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 1) by rw [h]; exact tendsto_id)
  exact zero_ne_one h01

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

namespace TwirledChannel

private def observedLaw (R : Realization scalarSignature) : Prop :=
  ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (noise : QuantumChannel d n),
    (∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ) →
    ∃ twirled : QuantumChannel n d,
      (∀ (X : Matrix n n ℂ) (i j : d),
        CStarMatrix.ofMatrix.symm (twirled.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) i j =
          ∫ t : ℝ, (beta0 t : ℂ) * rotatedPetzAction K σ t X i j) ∧
      R.readout () ()
        (fidelity (CStarMatrix.ofMatrix.symm σ.1) (twirled.comp noise))
        (twirledFidelity K σ) ∧
      (∀ petz : QuantumChannel n d,
        (∀ Y : Matrix n n ℂ,
          let M := CStarMatrix.ofMatrix.symm σ.1
          let S := cfc Real.sqrt M
          let τ := channelOutput K M
          let W := spectralInverseSqrt τ
          let P := spectralSupport τ
          CStarMatrix.ofMatrix.symm (petz.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
            (∑ a : s, (S * (K a)ᴴ * W) * Y * (S * (K a)ᴴ * W)ᴴ) +
              Matrix.trace ((1 - P) * Y) • M) →
        1 - fidelity (CStarMatrix.ofMatrix.symm σ.1) (petz.comp noise) ≤
          1 - fidelity (CStarMatrix.ofMatrix.symm σ.1) (twirled.comp noise) ∧
        1 - fidelity (CStarMatrix.ofMatrix.symm σ.1) (twirled.comp noise) ≤
          (4 / 3 : ℝ) * (1 - fidelity (CStarMatrix.ofMatrix.symm σ.1) (petz.comp noise)))

private abbrev arena : Arena := ⟨scalarSignature, observedLaw.{u, v, w}⟩

private def statement : Prop := type_of% @exists_canonicalTwirledPetzChannel.{u, v, w}

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse := by
  intro h
  let u1 := ULift.{u} Unit
  let u2 := ULift.{v} Unit
  let u3 := ULift.{w} Unit
  let K : u3 → Matrix u2 u1 ℂ := fun _ => unitMatrix
  obtain ⟨noise, hnoise⟩ := finite_kraus_quantum_channel K unitKrausNorm
  obtain ⟨_, _, hf, _⟩ := h K unitDensity.{u} noise hnoise
  exact hf

def family : Registration arena.{u, v, w} statement.{u, v, w} where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@exists_canonicalTwirledPetzChannel.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_canonicalTwirledPetzChannel.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.exists_canonicalTwirledPetzChannel.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.TwirledChannel.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TwirledChannel

namespace OrdinaryPetzBridge

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ) (σ : DensityState d) (noise : QuantumChannel d n),
    (∀ X : Matrix d d ℂ,
      CStarMatrix.ofMatrix.symm (noise.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ b : s, K b * X * (K b)ᴴ) →
    ∀ (petz : QuantumChannel n d),
    (∀ Y : Matrix n n ℂ,
      let M := CStarMatrix.ofMatrix.symm σ.1
      let S := cfc Real.sqrt M
      let τ := channelOutput K M
      let W := spectralInverseSqrt τ
      let P := spectralSupport τ
      CStarMatrix.ofMatrix.symm (petz.toCompletelyPositiveMap (CStarMatrix.ofMatrix Y)) =
        (∑ a : s, (S * (K a)ᴴ * W) * Y * (S * (K a)ᴴ * W)ᴴ) +
          Matrix.trace ((1 - P) * Y) • M) →
    R.readout () ()
      (fidelity (CStarMatrix.ofMatrix.symm σ.1) (petz.comp noise))
      (rotatedFidelity K σ 0)

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse := by
  intro h
  let u1 := ULift.{u} Unit
  let u2 := ULift.{v} Unit
  let u3 := ULift.{w} Unit
  let K : u3 → Matrix u2 u1 ℂ := fun _ => unitMatrix
  obtain ⟨noise, hnoise⟩ := finite_kraus_quantum_channel K unitKrausNorm
  obtain ⟨petz, hpetz⟩ := exists_rotatedPetzChannel K unitDensity.{u} 0
  refine h K unitDensity.{u} noise hnoise petz fun Y => ?_
  simpa only [rotatedPetzKraus_zero] using hpetz Y

def family : Registration arena.{u, v, w}
    (type_of% @ordinaryPetz_fidelity_eq_rotatedFidelity_zero.{u, v, w}) where
  actual := actualEq
  bridge := Iff.rfl
  variation :=
    ⟨@ordinaryPetz_fidelity_eq_rotatedFidelity_zero.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordinaryPetz_fidelity_eq_rotatedFidelity_zero.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.ordinaryPetz_fidelity_eq_rotatedFidelity_zero.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.OrdinaryPetzBridge.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryPetzBridge

namespace FourThirdsBound

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {d : Type u} {n : Type v} {s : Type w}
    [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] [Fintype s]
    (K : s → Matrix n d ℂ), (∑ a : s, (K a)ᴴ * K a) = 1 →
    ∀ (σ : DensityState d),
    1 - rotatedFidelity K σ 0 ≤ 1 - twirledFidelity K σ ∧
      R.readout () () (1 - twirledFidelity K σ)
        ((4 / 3 : ℝ) * (1 - rotatedFidelity K σ 0))

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => (h (fun _ : ULift.{w} Unit => (unitMatrix : Matrix (ULift.{v} Unit) (ULift.{u} Unit) ℂ))
    unitKrausNorm unitDensity.{u}).2

def family : Registration arena.{u, v, w}
    (type_of% @canonical_twirledPetz_infidelity_bounds.{u, v, w}) where
  actual := actualLe
  bridge := Iff.rfl
  variation := ⟨@canonical_twirledPetz_infidelity_bounds.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualLe rejectedFalse rejectedLaw
  dependence := dependenceLe

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonical_twirledPetz_infidelity_bounds.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.canonical_twirledPetz_infidelity_bounds.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.FourThirdsBound.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FourThirdsBound

namespace ThresholdEquivalence

private def observedLaw (R : Realization filterSignature) : Prop :=
  ∀ {ι : Type r} (l : Filter ι)
    (d : ι → Type u) (n : ι → Type v) (s : ι → Type w)
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)]
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (s k)]
    (K : ∀ k, s k → Matrix (n k) (d k) ℂ),
    (∀ k, (∑ a : s k, (K k a)ᴴ * K k a) = 1) →
    ∀ (σ : ∀ k, DensityState (d k)),
    (Tendsto (fun k => twirledFidelity (K k) (σ k)) l (R.readout () () (1 : ℝ)) ↔
      Tendsto (fun k => rotatedFidelity (K k) (σ k) 0) l (𝓝 1)) ∧
    (∀ t : ℝ, Tendsto (fun k => rotatedFidelity (K k) (σ k) t) l (𝓝 1) ↔
      Tendsto (fun k => rotatedFidelity (K k) (σ k) 0) l (𝓝 1))

private abbrev arena : Arena := ⟨filterSignature, observedLaw.{r, u, v, w}⟩

private def statement : Prop := type_of% @kim_twirled_petz_threshold_equivalence.{r, u, v, w}

private theorem rejectedLaw : ¬ arena.{r, u, v, w}.Law rejectedBot := by
  intro h
  let u1 := ULift.{u} Unit
  let u2 := ULift.{v} Unit
  let u3 := ULift.{w} Unit
  let K : u3 → Matrix u2 u1 ℂ := fun _ => unitMatrix
  have hiff := (h (⊤ : Filter (ULift.{r} Unit))
    (fun _ => u1) (fun _ => u2) (fun _ => u3)
    (fun _ => K) (fun _ => unitKrausNorm) (fun _ => unitDensity.{u})).1
  obtain ⟨noise, hnoise⟩ := finite_kraus_quantum_channel K unitKrausNorm
  obtain ⟨petz, hpetz⟩ := exists_rotatedPetzChannel K unitDensity.{u} 0
  have hcomp_id : ∀ X : Matrix u1 u1 ℂ,
      CStarMatrix.ofMatrix.symm
        ((petz.comp noise).toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) =
        ∑ _a : ULift.{u} Unit, (1 : Matrix u1 u1 ℂ) * X * (1 : Matrix u1 u1 ℂ)ᴴ := by
    intro X
    have htr := (petz.comp noise).trace_preserving (CStarMatrix.ofMatrix X)
    change Matrix.trace (CStarMatrix.ofMatrix.symm
      ((petz.comp noise).toCompletelyPositiveMap (CStarMatrix.ofMatrix X))) =
      Matrix.trace X at htr
    ext ⟨⟨⟩⟩ ⟨⟨⟩⟩
    simpa [Matrix.trace, Matrix.diag] using htr
  have hfid1 : rotatedFidelity K unitDensity.{u} 0 = 1 := by
    have h1 := rotatedPetz_fidelity_eq_sum K unitDensity.{u} 0 noise hnoise petz hpetz
    have h2 := fidelity_eq_sum_normSq_trace (1 : Matrix u1 u1 ℂ) Matrix.PosSemidef.one
      (petz.comp noise) (fun _ : ULift.{u} Unit => (1 : Matrix u1 u1 ℂ)) hcomp_id
    change fidelity (1 : Matrix u1 u1 ℂ) (petz.comp noise) =
      rotatedFidelity K unitDensity.{u} 0 at h1
    rw [← h1, h2]
    simp [Matrix.trace, Matrix.diag]
  have hrhs : Tendsto (fun _ : ULift.{r} Unit => rotatedFidelity K unitDensity.{u} 0)
      (⊤ : Filter (ULift.{r} Unit)) (𝓝 1) := by
    rw [hfid1]; exact tendsto_const_nhds
  have hlhs : Tendsto (fun _ : ULift.{r} Unit => twirledFidelity K unitDensity.{u})
      (⊤ : Filter (ULift.{r} Unit)) ⊥ := hiff.mpr hrhs
  have hempty : (∅ : Set (ULift.{r} Unit)) ∈ (⊤ : Filter (ULift.{r} Unit)) :=
    hlhs (Filter.mem_bot : (∅ : Set ℝ) ∈ (⊥ : Filter ℝ))
  have huniv : (∅ : Set (ULift.{r} Unit)) = Set.univ := Filter.mem_top.mp hempty
  have hmem : (ULift.up () : ULift.{r} Unit) ∈ (∅ : Set (ULift.{r} Unit)) :=
    huniv.symm ▸ Set.mem_univ (ULift.up ())
  exact hmem

def family : Registration arena.{r, u, v, w} statement.{r, u, v, w} where
  actual := actualNhds
  bridge := Iff.rfl
  variation :=
    ⟨@kim_twirled_petz_threshold_equivalence.{r, u, v, w}, rejectedBot, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualNhds rejectedBot rejectedLaw
  dependence := dependenceNhds

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kim_twirled_petz_threshold_equivalence.{r, u, v, w}) (Realization filterSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.kim_twirled_petz_threshold_equivalence.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.ThresholdEquivalence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize filterSignature (fun _ _ x => 𝓝 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThresholdEquivalence

namespace RegionAndThreshold

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ (d : ℝ → ℕ → Type u) (n : ℝ → ℕ → Type v) (s : ℝ → ℕ → Type w)
    [∀ p k, Fintype (d p k)] [∀ p k, DecidableEq (d p k)]
    [∀ p k, Fintype (n p k)] [∀ p k, DecidableEq (n p k)]
    [∀ p k, Fintype (s p k)]
    (K : ∀ p k, s p k → Matrix (n p k) (d p k) ℂ),
    (∀ p k, (∑ a : s p k, (K p k a)ᴴ * K p k a) = 1) →
    ∀ (σ : ∀ p k, DensityState (d p k)),
    ({p : ℝ | Tendsto (fun k => twirledFidelity (K p k) (σ p k)) atTop (𝓝 1)} =
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)}) ∧
    R.readout () ()
      (sSup {p : ℝ | Tendsto (fun k => twirledFidelity (K p k) (σ p k)) atTop (𝓝 1)})
      (sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)}) ∧
    (∀ t : ℝ,
      {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) t) atTop (𝓝 1)} =
        {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)} ∧
      sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) t) atTop (𝓝 1)} =
        sSup {p : ℝ | Tendsto (fun k => rotatedFidelity (K p k) (σ p k) 0) atTop (𝓝 1)})

private theorem rejectedLaw : ¬ arena.{u, v, w}.Law rejectedFalse :=
  fun h => (h (fun _ _ => ULift.{u} Unit) (fun _ _ => ULift.{v} Unit) (fun _ _ => ULift.{w} Unit)
    (fun _ _ _ => unitMatrix) (fun _ _ => unitKrausNorm)
    (fun _ _ => unitDensity.{u})).2.1

def family : Registration arena.{u, v, w}
    (type_of% @kim_recoverable_region_and_threshold_eq.{u, v, w}) where
  actual := actualEq
  bridge := Iff.rfl
  variation := ⟨@kim_recoverable_region_and_threshold_eq.{u, v, w}, rejectedFalse, rejectedLaw⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actualEq rejectedFalse rejectedLaw
  dependence := dependenceEq

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@kim_recoverable_region_and_threshold_eq.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.kim_recoverable_region_and_threshold_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold.RegionAndThreshold.family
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
    owner := `D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RegionAndThreshold

end Reg.D5.S3.Quantum.Recovery.TwirledThreshold.CanonicalTwirledPetzThreshold
