import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The finite-gap remainder expansion and its integrated quadratic coefficient. -/

set_option autoImplicit false

open LeanInformationAudit
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection (smoothFactor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev positiveSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => List ℝ)
    (fun _ => ℕ → ℝ → ℝ)

private def positiveReadout : Realization positiveSignature :=
  realize positiveSignature (fun _ _ rates => positiveRemainder rates) (fun e => nomatch e)

private def negativeReadout : Realization positiveSignature :=
  realize positiveSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private def positiveArena : Arena where
  signature := positiveSignature
  Law R := ∀ (rates : List ℝ), (∀ rate ∈ rates, 0 ≤ rate) →
    ∀ (s : ℝ), 0 ≤ s → ∀ order : ℕ, 0 ≤ R.readout () () rates order s

private theorem negativeReadoutRejected : ¬ positiveArena.Law negativeReadout := by
  intro h
  have bad := h [] (by simp) 0 le_rfl 0
  change (0 : ℝ) ≤ -1 at bad
  norm_num at bad

private theorem positiveReadoutDependence :
    ObservationalDependence positiveSignature positiveReadout := by
  intro role
  cases role
  refine ⟨(), [], [1], fun h => ?_⟩
  have different := congrFun (congrFun h 1) 0
  change positiveRemainder [] 1 0 = positiveRemainder [1] 1 0 at different
  norm_num [positiveRemainder, reciprocalProduct] at different

def positiveFamily : Registration positiveArena (type_of% @positiveRemainder_nonneg) where
  actual := positiveReadout
  bridge := Iff.rfl
  variation := ⟨@positiveRemainder_nonneg, negativeReadout, negativeReadoutRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity positiveArena.Law
    positiveReadout negativeReadout negativeReadoutRejected
  dependence := positiveReadoutDependence

def positiveAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@positiveRemainder_nonneg) (Realization positiveSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.positiveAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.positiveFamily
  realizationSource := none
  generated := false
  arena := .source ⟨positiveArena⟩
  objectArena := .source ⟨positiveArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source positiveArena ⟨positiveFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize positiveSignature positiveReadout.readout positiveReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rateListSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℝ → List ℝ)

private def rateListReadout : Realization rateListSignature :=
  realize rateListSignature (fun _ _ m => depthRates m) (fun e => nomatch e)

private def negativeRateList : Realization rateListSignature :=
  realize rateListSignature (fun _ _ _ _ => [-1]) (fun e => nomatch e)

private def rateListArena : Arena where
  signature := rateListSignature
  Law R := ∀ (m : ℕ) {a : ℝ}, 0 < a →
    ∀ rate ∈ R.readout () () m a, 0 ≤ rate

private theorem negativeRateListRejected : ¬ rateListArena.Law negativeRateList := by
  intro h
  have bad := h 0 (a := 1) one_pos (-1) (by change (-1 : ℝ) ∈ [-1]; simp)
  norm_num at bad

private theorem rateListDependence : ObservationalDependence rateListSignature rateListReadout := by
  intro role
  cases role
  refine ⟨(), 0, 1, fun h => ?_⟩
  have sameLength := congrArg List.length (congrFun h 1)
  change (depthRates 0 1).length = (depthRates 1 1).length at sameLength
  norm_num [depthRates] at sameLength

def rateListFamily : Registration rateListArena (type_of% @depthRates_nonneg) where
  actual := rateListReadout
  bridge := Iff.rfl
  variation := ⟨@depthRates_nonneg, negativeRateList, negativeRateListRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity rateListArena.Law
    rateListReadout negativeRateList negativeRateListRejected
  dependence := rateListDependence

def rateListAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRates_nonneg) (Realization rateListSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.rateListAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.rateListFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rateListArena⟩
  objectArena := .source ⟨rateListArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rateListArena ⟨rateListFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rateListSignature rateListReadout.readout rateListReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev remainderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ → ℝ)

private def actual : Realization remainderSignature :=
  realize remainderSignature (fun _ _ m => depthRemainder m) (fun e => nomatch e)

private def zeroRemainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private def expansionArena : Arena where
  signature := remainderSignature
  Law A := ∀ m : ℕ,
    let R := A.readout () () m
    ∀ (order : ℕ) {a : ℝ}, 0 < a → ∀ {s : ℝ}, 0 ≤ s →
    smoothFactor m a s =
      (∑ j ∈ Finset.range order, (-s) ^ j * R j a 0) +
        (-s) ^ order * R order a s

private theorem remainder_zero (m : ℕ) {a : ℝ} (ha : 0 < a) :
    smoothFactor m a 0 = depthRemainder m 0 a 0 := by
  simpa using depth_remainder_expansion m 0 ha (s := 0) le_rfl

private theorem zero_rejected : ¬ expansionArena.Law zeroRemainder := by
  intro h
  have hz := h 0 0 (a := 1) (by norm_num) (s := 0) le_rfl
  change smoothFactor 0 1 0 =
    (∑ j ∈ Finset.range 0, (-0 : ℝ) ^ j * 0) + (-0 : ℝ) ^ 0 * 0 at hz
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_zero, zero_add] at hz
  change ((1 + 0 : ℝ)⁻¹) ^ 2 * ((1 + 0 : ℝ)⁻¹) ^ 0 = 0 at hz
  norm_num at hz

private theorem actual_dependence : ObservationalDependence remainderSignature actual := by
  intro r
  cases r
  refine ⟨(), 0, 1, fun h => ?_⟩
  change depthRemainder 0 = depthRemainder 1 at h
  have he := congrFun (congrFun (congrFun h 0) 2) 0
  rw [← remainder_zero 0 (by norm_num : 0 < (2 : ℝ)),
    ← remainder_zero 1 (by norm_num : 0 < (2 : ℝ))] at he
  change ((1 + 0 : ℝ)⁻¹) ^ 2 * ((2 + 0 : ℝ)⁻¹) ^ 0 =
    ((1 + 0 : ℝ)⁻¹) ^ 2 * ((2 + 0 : ℝ)⁻¹) ^ 1 at he
  norm_num at he

def expansionFamily : Registration expansionArena (type_of% @depth_remainder_expansion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depth_remainder_expansion, zeroRemainder, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity expansionArena.Law
    actual zeroRemainder zero_rejected
  dependence := actual_dependence

def expansionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depth_remainder_expansion) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.expansionAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.expansionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨expansionArena⟩
  objectArena := .source ⟨expansionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source expansionArena ⟨expansionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open Filter MeasureTheory Set
open scoped Topology
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
  (profile profile_moment)

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ m => depthRemainderMass m) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private theorem mass_at_zero_order (m : ℕ) :
    depthRemainderMass m 0 1 = (4 / Real.pi) *
      ((Real.pi / 2) * ((Nat.centralBinom (m + 1) : ℝ) / 4 ^ (m + 1))) := by
  unfold depthRemainderMass
  congr 1
  rw [← profile_moment (m + 1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have he := depth_remainder_expansion m 0 (by norm_num : 0 < (1 : ℝ))
    (s := u ^ 2) (sq_nonneg u)
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add] at he
  rw [← he]
  change (1 + u ^ 2)⁻¹ ^ 2 * (1 + u ^ 2)⁻¹ ^ m = (1 + u ^ 2)⁻¹ ^ (m + 1 + 1)
  rw [← pow_add, Nat.add_comm 2 m]

private theorem mass_dependence : ObservationalDependence massSignature mass := by
  intro r
  cases r
  refine ⟨(), 0, 1, fun h => ?_⟩
  change depthRemainderMass 0 = depthRemainderMass 1 at h
  have he := congrFun (congrFun h 0) 1
  rw [mass_at_zero_order, mass_at_zero_order] at he
  norm_num [Nat.centralBinom] at he
  field_simp [Real.pi_pos.ne'] at he
  norm_num [Nat.choose] at he

private def boundArena : Arena where
  signature := massSignature
  Law A := ∀ m : ℕ,
    let J := A.readout () () m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ (p : Fin (n + 1) → ℝ),
    0 ≤ depthQuadraticDefect m a p ∧
      depthQuadraticDefect m a p ≤ J (n + 2) a * (∑ i, (p i) ^ 2)

private theorem negative_bound_rejected : ¬ boundArena.Law negativeMass := by
  intro h
  have hb := h 0 0 (a := 1) (by norm_num) (fun _ => 1)
  change 0 ≤ depthQuadraticDefect 0 1 (fun _ : Fin 1 => 1) ∧
    depthQuadraticDefect 0 1 (fun _ : Fin 1 => 1) ≤ (-1) * ∑ _ : Fin 1, (1 : ℝ) ^ 2 at hb
  simp at hb
  linarith [hb.1, hb.2]

def boundFamily : Registration boundArena (type_of% @finite_gap_quadratic_bound) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@finite_gap_quadratic_bound, negativeMass, negative_bound_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundArena.Law
    mass negativeMass negative_bound_rejected
  dependence := mass_dependence

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gap_quadratic_bound) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.boundAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private def limitArena : Arena where
  signature := massSignature
  Law A := ∀ m : ℕ,
    let J := A.readout () () m
    ∀ {α : Type u} {l : Filter α} [l.IsCountablyGenerated]
      (n : ℕ) (p : α → Fin (n + 1) → ℝ),
      (∀ i, Tendsto (fun e => p e i) l (𝓝 0)) →
      (∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2) →
      ∀ (a : α → ℝ) {a₀ : ℝ}, Tendsto a l (𝓝 a₀) → 0 < a₀ →
      Tendsto (fun e => depthQuadraticDefect m (a e) (p e) / (∑ i, (p e i) ^ 2))
        l (𝓝 (J (n + 2) a₀))

private theorem negative_limit_rejected : ¬ limitArena.{u}.Law negativeMass := by
  intro h
  let base : Filter ℝ := 𝓝[>] 0
  let l : Filter (ULift.{u} ℝ) := Filter.map ULift.up base
  have : l.NeBot := inferInstanceAs ((Filter.map ULift.up base).NeBot)
  have : l.IsCountablyGenerated :=
    inferInstanceAs ((Filter.map ULift.up base).IsCountablyGenerated)
  let p (e : ULift.{u} ℝ) (_ : Fin 1) := e.down
  let a (_ : ULift.{u} ℝ) : ℝ := 1
  have hp (i : Fin 1) : Tendsto (fun e => p e i) l (𝓝 0) := by
    change Tendsto (fun e : ULift.{u} ℝ => e.down) (Filter.map ULift.up base) (𝓝 0)
    exact tendsto_map' (tendsto_id.mono_left inf_le_left)
  have hS : ∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2 := by
    change ∀ᶠ e in Filter.map ULift.up base, 0 < ∑ i, (p e i) ^ 2
    change ∀ᶠ e : ℝ in base, 0 < ∑ i : Fin 1, (p (ULift.up e) i) ^ 2
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with e he
    have he0 : 0 < e := he
    simpa [p] using (by positivity : 0 < e ^ 2)
  have ha : Tendsto a l (𝓝 1) := tendsto_const_nhds
  have htrue := finite_gap_quadratic_limit 0 (l := l) 0 p hp hS a ha (by norm_num)
  have hbad := h 0 (l := l) 0 p hp hS a ha (by norm_num)
  change Tendsto _ l (𝓝 (-1 : ℝ)) at hbad
  have he := tendsto_nhds_unique htrue hbad
  change depthRemainderMass 0 2 1 = -1 at he
  have hb := finite_gap_quadratic_bound 0 0 (a := 1) (by norm_num) (fun _ => 1)
  change 0 ≤ depthQuadraticDefect 0 1 (fun _ : Fin 1 => 1) ∧
    depthQuadraticDefect 0 1 (fun _ : Fin 1 => 1) ≤
      depthRemainderMass 0 2 1 * ∑ _ : Fin 1, (1 : ℝ) ^ 2 at hb
  rw [he] at hb
  simp at hb
  linarith [hb.1, hb.2]

def limitFamily : Registration limitArena.{u} (type_of% @finite_gap_quadratic_limit.{u}) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@finite_gap_quadratic_limit.{u}, negativeMass, negative_limit_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity limitArena.{u}.Law
    mass negativeMass negative_limit_rejected
  dependence := mass_dependence

def limitAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gap_quadratic_limit.{u}) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.limitAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.limitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitArena.{u}⟩
  objectArena := .source ⟨limitArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitArena.{u} ⟨limitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature mass.readout mass.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def spectralRemainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ s => s) (fun e => nomatch e)

private def negativeRemainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ _ => -1) (fun e => nomatch e)

private def unitRemainder : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ _ => 1) (fun e => nomatch e)

private def differenceArena : Arena where
  signature := remainderSignature
  Law A := ∀ (m order : ℕ) {a : ℝ}, 0 < a → ∀ {s : ℝ}, 0 ≤ s →
    A.readout () () m order a 0 - A.readout () () m order a s =
      s * A.readout () () m (order + 1) a s

private theorem spectral_remainder_rejected : ¬ differenceArena.Law spectralRemainder := by
  intro h
  have he := h 0 0 (a := 1) (by norm_num) (s := 1) (by norm_num)
  change (0 : ℝ) - 1 = 1 * 1 at he
  norm_num at he

def differenceFamily : Registration differenceArena (type_of% @depthRemainder_difference) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depthRemainder_difference, spectralRemainder, spectral_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity differenceArena.Law
    actual spectralRemainder spectral_remainder_rejected
  dependence := actual_dependence

def differenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainder_difference) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.differenceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.differenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨differenceArena⟩
  objectArena := .source ⟨differenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source differenceArena ⟨differenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def majorantArena : Arena where
  signature := remainderSignature
  Law A := ∀ (m order : ℕ) {a : ℝ}, 0 < a → ∀ {s : ℝ}, 0 < s →
    0 ≤ A.readout () () m (order + 1) a s ∧
      A.readout () () m (order + 1) a s ≤
        (A.readout () () m (order + 1) a 0 + A.readout () () m order a 0) / (1 + s)

private theorem negative_remainder_rejected : ¬ majorantArena.Law negativeRemainder := by
  intro h
  have he := (h 0 0 (a := 1) (by norm_num) (s := 1) (by norm_num)).1
  change 0 ≤ (-1 : ℝ) at he
  norm_num at he

def majorantFamily : Registration majorantArena (type_of% @depthRemainder_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depthRemainder_bound, negativeRemainder, negative_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity majorantArena.Law
    actual negativeRemainder negative_remainder_rejected
  dependence := actual_dependence

def majorantAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthRemainder_bound) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.majorantAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.majorantFamily
  realizationSource := none
  generated := false
  arena := .source ⟨majorantArena⟩
  objectArena := .source ⟨majorantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source majorantArena ⟨majorantFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def integrableArena : Arena where
  signature := remainderSignature
  Law A := ∀ (m order : ℕ) {a : ℝ}, 0 < a →
    IntegrableOn (fun u : ℝ => A.readout () () m (order + 1) a (u ^ 2)) (Ioi 0)

private theorem unit_remainder_rejected : ¬ integrableArena.Law unitRemainder := by
  intro h
  have he : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) :=
    h 0 0 (a := 1) (by norm_num)
  rw [IntegrableOn, integrable_const_iff, isFiniteMeasure_restrict] at he
  simpa [Real.volume_Ioi] using he

def integrableFamily : Registration integrableArena (type_of% @integrable_depthRemainder) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@integrable_depthRemainder, unitRemainder, unit_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity integrableArena.Law
    actual unitRemainder unit_remainder_rejected
  dependence := actual_dependence

def integrableAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integrable_depthRemainder) (Realization remainderSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.integrableAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.integrableFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integrableArena⟩
  objectArena := .source ⟨integrableArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integrableArena ⟨integrableFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize remainderSignature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "fn", "arg", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError (gapDefect)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor)

private abbrev gapSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin n → ℝ) (fun _ => ℝ → ℝ)

private def actualGap : Realization gapSignature :=
  realize gapSignature (fun _ _ p => gapDefect p) (fun e => nomatch e)

private def negativeGap : Realization gapSignature :=
  realize gapSignature (fun _ _ _ _ => -1) (fun e => nomatch e)

private def gapArena : Arena where
  signature := gapSignature
  Law A := ∀ {L : ℕ} (p : Fin L → ℝ) {u : ℝ}, 0 < u →
    let h := ∑ i, (p i) ^ 2 / u ^ 2
    h / (1 + h) ≤ A.readout () L p u

private theorem negative_gap_rejected : ¬ gapArena.Law negativeGap := by
  intro h
  have he := h (L := 1) (fun _ => 0) (u := 1) (by norm_num)
  change (∑ _ : Fin 1, (0 : ℝ) ^ 2 / 1 ^ 2) /
    (1 + ∑ _ : Fin 1, (0 : ℝ) ^ 2 / 1 ^ 2) ≤ (-1 : ℝ) at he
  norm_num at he

def gapFamily : Registration gapArena (type_of% @gapDefect_ge_normalized_mass) where
  actual := actualGap
  bridge := Iff.rfl
  variation := ⟨@gapDefect_ge_normalized_mass, negativeGap, negative_gap_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gapArena.Law
    actualGap negativeGap negative_gap_rejected
  dependence := by
    intro _
    refine ⟨(1 : ℕ), (fun _ : Fin 1 => (0 : ℝ)), (fun _ : Fin 1 => (1 : ℝ)), fun h => ?_⟩
    have he := congrFun h 1
    change gapDefect (fun _ : Fin 1 => 0) 1 = gapDefect (fun _ : Fin 1 => 1) 1 at he
    norm_num [gapDefect, nodeFactor] at he

def gapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gapDefect_ge_normalized_mass) (Realization gapSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.gapAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨gapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize gapSignature actualGap.readout actualGap.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
