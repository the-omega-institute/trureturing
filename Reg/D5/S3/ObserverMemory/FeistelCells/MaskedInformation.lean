import D5.S3.ObserverMemory.FeistelCells.MaskedInformation
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Reg.Support.UniverseSingleReadout

/-! Observations of the law of a random variable, of the masked play, of the weights of the samples
and of the reading that determines the conditional law of a private word, for the ring cell with
masks. -/

namespace Reg.D5.S3.ObserverMemory.FeistelCells.MaskedInformation

open _root_.D5.S3.Divergence.ChainRule
open _root_.D5.S3.Entropy.ConditionalEntropy
open _root_.D5.S3.Entropy.Forgetting.CapacityMonotone
open _root_.D5.S3.Entropy.MaxEntropy
open _root_.D5.S3.Entropy.MutualInformation
open _root_.D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open _root_.D5.S3.ObserverMemory.FeistelCells.ReadingTime
open _root_.D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
open _root_.D5.S3.ObserverMemory.FeistelCells.MaskedInformation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

universe u v

/-- A law has positive mass at the value of a point of positive weight. -/
private theorem pushforward_ne_zero {X Y : Type*} [Fintype X] (f : X → Y) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (x : X) (hx : 0 < p x) : pushforward f p (f x) ≠ 0 := by
  classical
  refine (lt_of_lt_of_le hx ?_).ne'
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun x' => if f x' = f x then p x' else 0)
    (fun i _ => by split_ifs <;> simp [hp i]) (Finset.mem_univ x)
  simp only [ite_true] at h
  unfold pushforward
  convert h

/-- On one axis there are no blocks `10`, so every public step carries one bit. -/
private theorem blocks_one (n : Bits 1) : blocks n = 0 := by
  refine (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun k hk => ?_)
  have h := hk.2
  rw [Subsingleton.elim (k + 1) k, hk.1] at h
  exact absurd h (by decide)

/-- A sample for one axis and one mask. -/
private def sample : Sample PUnit.{u + 1} 1 1 := ((PUnit.unit, 0), 0)

/-! ### The law of a random variable -/

-- The two universes of the sample space and the values occur only together in its parameters.
set_option linter.checkUnivs false in
private abbrev lawSignature := signature
  (Σ Ω : Type u, Σ β : Type v, Σ _ : Fintype Ω, Σ _ : Ω → ℝ, Ω → β) (fun p => p.2.1) (fun _ => ℝ)

private def lawActual : Realization lawSignature.{u, v} :=
  realize lawSignature (fun _ p b => @pushforward p.1 p.2.1 p.2.2.1 p.2.2.2.2 p.2.2.2.1 b)
    (fun e => nomatch e)

private def lawRejected : Realization lawSignature.{u, v} :=
  realize lawSignature (fun _ _ _ => 0) (fun e => nomatch e)

-- The two universes of the sample space and the values occur only together in its parameters.
set_option linter.checkUnivs false in
private abbrev lawArena : Arena where
  signature := lawSignature.{u, v}
  Law R := ∀ {Ω : Type u} {β : Type v} [inst : Fintype Ω] [Fintype β] (P : Ω → ℝ) (X : Ω → β)
    (φ : β → ℝ), ∑ b, R.readout () ⟨Ω, β, inst, P, X⟩ b * φ b = ∑ ω, P ω * φ (X ω)

private theorem law_rejected : ¬ lawArena.{u, v}.Law lawRejected := by
  intro h
  have h1 := h (Ω := PUnit.{u + 1}) (β := PUnit.{v + 1}) (fun _ => 1) (fun _ => PUnit.unit)
    (fun _ => 1)
  change ∑ _b : PUnit.{v + 1}, (0 : ℝ) * 1 = ∑ _ω : PUnit.{u + 1}, (1 : ℝ) * 1 at h1
  simp at h1

private theorem law_dependence : ObservationalDependence lawSignature.{u, v} lawActual := by
  classical
  intro i
  cases i
  refine ⟨⟨PUnit.{u + 1}, ULift.{v} Bool, inferInstance, fun _ => 1, fun _ => ⟨true⟩⟩, ⟨true⟩,
    ⟨false⟩, fun h => ?_⟩
  change pushforward (fun _ : PUnit.{u + 1} => (⟨true⟩ : ULift.{v} Bool)) (fun _ => 1) ⟨true⟩ =
    pushforward (fun _ : PUnit.{u + 1} => (⟨true⟩ : ULift.{v} Bool)) (fun _ => 1) ⟨false⟩ at h
  unfold pushforward at h
  simp at h

def lawSource : Registration lawArena.{u, v} (type_of% @pushforward_mul_sum.{u, v}) where
  actual := lawActual
  bridge := Iff.rfl
  variation := ⟨pushforward_mul_sum, lawRejected, law_rejected⟩
  sensitivity := sensitivity lawArena.Law lawActual lawRejected law_rejected
  dependence := law_dependence

def lawAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pushforward_mul_sum.{u, v}) (Realization lawSignature.{u, v}) Unit Unit where
  unitName := .str ``pushforward_mul_sum "audit"
  realizationName := ``lawSource
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena ⟨lawSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize lawSignature lawActual.readout lawActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.MaskedInformation
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body",
        "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The masked play -/

private abbrev playSignature := signature (Σ d : ℕ, Σ _ : List (Bits d) → Bits d, Σ _ : State d, ℕ)
  (fun p => ℕ → Word p.1) (fun p => List (Bits p.1) × State p.1)

private def playActual : Realization playSignature :=
  realize playSignature (fun _ p Δ => maskedPlay p.2.1 Δ p.2.2.1 p.2.2.2) (fun e => nomatch e)

private def playRejected : Realization playSignature :=
  realize playSignature (fun _ p _ => ([], p.2.2.1)) (fun e => nomatch e)

private abbrev playArena : Arena where
  signature := playSignature
  Law R := ∀ {d : ℕ} {𝒜 : Type u} {T : ℕ},
    (∀ (σ : List (Bits d) → Bits d) (s : State d) (t : ℕ),
      R.readout () ⟨d, σ, s, t⟩ (fun _ _ => 0) = play gates turn σ s t) ∧
    ∀ (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T),
      position σ (t + 2) ω = position σ t ω + gates (privateWord (t + 1) ω) (position σ (t + 1) ω) +
        flux σ (t + 1) ω

private theorem play_rejected : ¬ playArena.{u}.Law playRejected := by
  intro h
  have h1 := congrArg (fun q => q.1.length)
    ((h (d := 1) (𝒜 := PUnit.{u + 1}) (T := 0)).1 (fun _ => 0) 0 0)
  exact absurd h1 (by decide)

private theorem play_dependence : ObservationalDependence playSignature playActual := by
  intro i
  cases i
  refine ⟨⟨1, fun _ => 0, 0, 1⟩, fun _ _ => 0, fun _ _ => 1, fun h => ?_⟩
  exact absurd (congrFun (congrArg (fun q => q.2.2.2) h) 0) (by decide)

def playSource : Registration playArena.{u} (type_of% @masked_process.{u}) where
  actual := playActual
  bridge := Iff.rfl
  variation := ⟨masked_process, playRejected, play_rejected⟩
  sensitivity := sensitivity playArena.Law playActual playRejected play_rejected
  dependence := play_dependence

def playAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@masked_process.{u}) (Realization playSignature) Unit Unit where
  unitName := .str ``masked_process "audit"
  realizationName := ``playSource
  realizationSource := none
  generated := false
  arena := .source ⟨playArena⟩
  objectArena := .source ⟨playArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source playArena ⟨playSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize playSignature playActual.readout playActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.MaskedInformation
    definition := none
    coordinates := #[0, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The weights of the samples -/

private abbrev massSignature := signature
  (Σ d : ℕ, Σ 𝒜 : Type u, Σ _ : ℕ, 𝒜 × State d → ℝ) (fun p => Sample p.2.1 p.1 p.2.2.1)
  (fun _ => ℝ)

private def massActual : Realization massSignature.{u} :=
  realize massSignature (fun _ p ω => mass p.2.2.2 p.2.2.1 ω) (fun e => nomatch e)

private def massRejected : Realization massSignature.{u} :=
  realize massSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev massArena : Arena where
  signature := massSignature.{u}
  Law R := ∀ {d : ℕ} {𝒜 : Type u} {𝒢 : Type v} {T : ℕ} [NeZero d] [Fintype 𝒜]
    (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d),
    ∑ ω : Sample 𝒜 d T, R.readout () ⟨d, 𝒜, T, μ⟩ ω = ∑ x, μ x ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ T →
      (∀ x (u : Word d), pushforward (fun ω => (publicPast g σ t ω, privateWord t ω)) (mass μ T)
        (x, u) = pushforward (publicPast g σ t) (mass μ T) x / 4 ^ d) ∧
      ∀ ω : Sample 𝒜 d T, pushforward (publicPast g σ t) (mass μ T) (publicPast g σ t ω) ≠ 0 →
        conditional (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T))
            (publicPast g σ t ω) =
          (fun v => (readingCount (position σ t ω)
            (v - (position σ (t - 1) ω + flux σ t ω)) : ℝ) / 4 ^ d) ∧
        shannonEntropy (conditional
            (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T))
            (publicPast g σ t ω)) = stepBits (position σ t ω) * Real.log 2

private theorem mass_rejected : ¬ massArena.{u, v}.Law massRejected := by
  intro h
  have h1 := (h (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1}) (T := 0) (fun _ => 1)
    (fun _ => PUnit.unit) (fun _ _ => 0)).1
  change ∑ _ω : Sample PUnit.{u + 1} 1 0, (0 : ℝ) = ∑ _x : PUnit.{u + 1} × State 1, (1 : ℝ) at h1
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at h1
  exact absurd h1.symm (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private theorem mass_dependence : ObservationalDependence massSignature.{u} massActual := by
  intro i
  cases i
  refine ⟨⟨1, ULift.{u} Bool, 0, fun x => if x.1.down then 1 else 0⟩,
    ((⟨true⟩, 0), fun j => j.elim0), ((⟨false⟩, 0), fun j => j.elim0), fun h => ?_⟩
  change mass (fun x : ULift.{u} Bool × State 1 => if x.1.down then (1 : ℝ) else 0) 0
      ((⟨true⟩, 0), fun j => j.elim0) =
    mass (fun x : ULift.{u} Bool × State 1 => if x.1.down then (1 : ℝ) else 0) 0
      ((⟨false⟩, 0), fun j => j.elim0) at h
  simp [mass] at h

def massSource : Registration massArena.{u, v} (type_of% @public_step_law.{u, v}) where
  actual := massActual
  bridge := Iff.rfl
  variation := ⟨public_step_law, massRejected, mass_rejected⟩
  sensitivity := sensitivity massArena.Law massActual massRejected mass_rejected
  dependence := mass_dependence

def massAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@public_step_law.{u, v}) (Realization massSignature.{u}) Unit Unit where
  unitName := .str ``public_step_law "audit"
  realizationName := ``massSource
  realizationSource := none
  generated := false
  arena := .source ⟨massArena⟩
  objectArena := .source ⟨massArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source massArena ⟨massSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature massActual.readout massActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.MaskedInformation
    definition := none
    coordinates := #[0, 1, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg", "arg", "body"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The reading in the conditional law of a private word -/

private abbrev readingSignature := signature ℕ (fun d => Word d) (fun d => Bits d → Bits d)

private def readingActual : Realization readingSignature :=
  realize readingSignature (fun _ _ u => gates u) (fun e => nomatch e)

private def readingRejected : Realization readingSignature :=
  realize readingSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev readingArena : Arena where
  signature := readingSignature
  Law R := ∀ {d : ℕ} {𝒜 : Type u} {𝒢 : Type v} {T : ℕ} [NeZero d] [Fintype 𝒜]
    (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d),
    (∀ t t' : ℕ, 1 ≤ t → t < t' → t' ≤ T + 1 → ∀ ω : Sample 𝒜 d T,
      pushforward (publicPast g σ t') (mass μ T) (publicPast g σ t' ω) ≠ 0 →
      conditional (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T))
          (publicPast g σ t' ω) =
        fun u => if R.readout () d u (position σ t ω) =
            gates (privateWord t ω) (position σ t ω) then
          (readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) : ℝ)⁻¹
        else 0) ∧
    ∀ ω : Sample 𝒜 d T,
      pushforward (publicPast g σ (T + 1)) (mass μ T) (publicPast g σ (T + 1) ω) ≠ 0 →
      conditional (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T))
          (publicPast g σ (T + 1) ω) =
        fun w => ∏ i : Fin T, if gates (w i) (position σ (i + 1) ω) =
            gates (privateWord (i + 1) ω) (position σ (i + 1) ω) then
          (readingCount (position σ (i + 1) ω)
            (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)⁻¹
        else 0

/-- With the reading `0` of every private word, the word `1` of the sample, whose reading is `1`,
would have the conditional weight `0`. -/
private theorem reading_rejected : ¬ readingArena.{u, v}.Law readingRejected := by
  intro h
  have hpos : pushforward (publicPast (fun _ : PUnit.{u + 1} => PUnit.unit.{v + 1})
      (fun _ _ => 0) 2) (mass (fun _ => 1) 1)
      (publicPast (fun _ => PUnit.unit) (fun _ _ => 0) 2 sample) ≠ 0 :=
    pushforward_ne_zero _ _ (fun _ => by unfold mass; positivity) _ (by unfold mass; positivity)
  have h1 := congrFun (((h (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1}) (T := 1)
    (fun _ => 1) (fun _ => PUnit.unit) (fun _ _ => 0)).1 1 2 le_rfl one_lt_two le_rfl sample
    hpos).symm.trans ((posterior_privateWords (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1})
    (T := 1) (fun _ => 1) (fun _ => PUnit.unit) (fun _ _ => 0)).1 1 2 le_rfl one_lt_two le_rfl
    sample hpos)) (privateWord 1 sample.{u})
  have hr : gates (privateWord 1 sample.{u}) (position (fun _ _ => 0) 1 sample.{u}) = 1 := by
    decide +kernel
  have hc : readingCount (position (fun _ _ => 0) 1 sample.{u}) 1 ≠ 0 := by
    rw [(reading_spectrum _).1]
    positivity
  rw [ite_eq_left rfl, hr] at h1
  change (if (0 : Bits 1) = 1 then (readingCount (position (fun _ _ => 0) 1 sample.{u}) 1 : ℝ)⁻¹
    else 0) = _ at h1
  rw [ite_eq_right (by decide)] at h1
  exact inv_ne_zero (Nat.cast_ne_zero.2 hc) h1.symm

private theorem reading_dependence : ObservationalDependence readingSignature readingActual := by
  intro i
  cases i
  refine ⟨1, (0 : Word 1), (1 : Word 1), fun h => ?_⟩
  exact absurd (congrFun (congrFun h (0 : Bits 1)) 0 : (0 : ZMod 2) = 1) (by decide)

def readingSource : Registration readingArena.{u, v}
    (type_of% @posterior_privateWords.{u, v}) where
  actual := readingActual
  bridge := Iff.rfl
  variation := ⟨posterior_privateWords, readingRejected, reading_rejected⟩
  sensitivity := sensitivity readingArena.Law readingActual readingRejected reading_rejected
  dependence := reading_dependence

def readingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@posterior_privateWords.{u, v}) (Realization readingSignature) Unit Unit where
  unitName := .str ``posterior_privateWords "audit"
  realizationName := ``readingSource
  realizationSource := none
  generated := false
  arena := .source ⟨readingArena⟩
  objectArena := .source ⟨readingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source readingArena ⟨readingSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readingSignature readingActual.readout readingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.MaskedInformation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "fn",
        "fn", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-! ### The weights in the information about a private word -/

private abbrev informationArena : Arena where
  signature := massSignature.{u}
  Law R := ∀ {d : ℕ} {𝒜 : Type u} {𝒢 : Type v} {T : ℕ} [NeZero d] [Fintype 𝒜] [Fintype 𝒢]
    (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d),
    (∀ t : ℕ, 1 ≤ t → t ≤ T →
      conditionalEntropy
          (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T)) =
        (∑ ω, R.readout () ⟨d, 𝒜, T, μ⟩ ω * stepBits (position σ t ω)) * Real.log 2) ∧
    ((∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 →
      (∀ t t' : ℕ, 1 ≤ t → t < t' → t' ≤ T + 1 →
        mutualInformation
            (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T)) =
          (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2) ∧
      mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) =
        ∑ t ∈ Finset.Icc 1 T, (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2)

private theorem information_rejected : ¬ informationArena.{u, v}.Law massRejected := by
  intro h
  have h1 := (h (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1}) (T := 1) (fun _ => 1)
    (fun _ => PUnit.unit) (fun _ _ => 0)).1 1 le_rfl le_rfl
  rw [(information_privateWords (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1}) (T := 1)
    (fun _ => 1) (fun _ => PUnit.unit) (fun _ _ => 0)).1 1 le_rfl le_rfl] at h1
  have hs : ∀ n : Bits 1, stepBits n = 1 := fun n => by simp [stepBits, blocks_one]
  simp only [hs, mul_one] at h1
  rw [(public_step_law (d := 1) (𝒜 := PUnit.{u + 1}) (𝒢 := PUnit.{v + 1}) (T := 1) (fun _ => 1)
    (fun _ => PUnit.unit) (fun _ _ => 0)).1] at h1
  change (∑ _x : PUnit.{u + 1} × State 1, (1 : ℝ)) * Real.log 2 =
    (∑ _ω : Sample PUnit.{u + 1} 1 1, (0 : ℝ)) * Real.log 2 at h1
  simp only [Finset.sum_const_zero, zero_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h1
  exact (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Real.log_pos one_lt_two).ne') h1

def informationSource : Registration informationArena.{u, v}
    (type_of% @information_privateWords.{u, v}) where
  actual := massActual
  bridge := Iff.rfl
  variation := ⟨information_privateWords, massRejected, information_rejected⟩
  sensitivity := sensitivity informationArena.Law massActual massRejected information_rejected
  dependence := mass_dependence

def informationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@information_privateWords.{u, v}) (Realization massSignature.{u}) Unit Unit where
  unitName := .str ``information_privateWords "audit"
  realizationName := ``informationSource
  realizationSource := none
  generated := false
  arena := .source ⟨informationArena⟩
  objectArena := .source ⟨informationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source informationArena ⟨informationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature massActual.readout massActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.FeistelCells.MaskedInformation
    definition := none
    coordinates := #[0, 1, 3, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "arg", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.ObserverMemory.FeistelCells.MaskedInformation
