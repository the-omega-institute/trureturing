import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion
import Reg.Support.SingleDependentReadout

/-! Source readout of the normalized signed interval integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection
  (primeTail prime_integrable)

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion

private def window (a b : ℝ) : ℝ := ∫ x in a..b, primeTail x / Real.sqrt x

private theorem window_not_zero_everywhere {a : ℝ} (ha : 1 ≤ a) :
    ¬ ∀ x : ℝ, 1 < x → window a x = 0 := by
  intro h
  have hcont : ContinuousOn (fun x : ℝ => primeTail x / Real.sqrt x) (Ici 1) :=
    prime_integrable.continuousOn_Ici_primitive_Ioi.div Real.continuous_sqrt.continuousOn
      (fun _ hx => (Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)).ne')
  have htail (x : ℝ) (hx : 1 < x) : primeTail x = 0 := by
    have hi : IntervalIntegrable (fun t : ℝ => primeTail t / Real.sqrt t) volume a x :=
      (hcont.mono (fun _ ht => le_trans (le_min ha hx.le) ht.1)).intervalIntegrable
    have hc := hcont.continuousAt (Ici_mem_nhds hx)
    have hd : HasDerivAt (window a) (primeTail x / Real.sqrt x) x :=
      intervalIntegral.integral_hasDerivAt_right hi
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          (hcont.aestronglyMeasurable (μ := volume) measurableSet_Ici) (Ici_mem_nhds hx)) hc
    have hlocal : window a =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (lt_mem_nhds hx).mono fun t ht => h t ht
    have hz := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hlocal
    exact (div_eq_zero_iff.mp (hd.deriv.symm.trans hz.deriv)).resolve_right
      (Real.sqrt_pos.mpr (by linarith)).ne'
  let u : ℝ := 4 / 3
  let v : ℝ := 3 / 2
  have huv : u ≤ v := by norm_num [u, v]
  have hsub : (∫ t in u..v, (Chebyshev.theta t - t) / t ^ 2) = 0 := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (prime_integrable.mono_set
      (Ioi_subset_Ioi (show 1 ≤ u by norm_num [u]))) huv]
    change primeTail u - primeTail v = 0
    rw [htail u (by norm_num [u]), htail v (by norm_num [v]), sub_self]
  have hneg : (∫ t in u..v, (Chebyshev.theta t - t) / t ^ 2) = -Real.log (v / u) := by
    rw [← integral_inv_of_pos (show 0 < u by norm_num [u]) (show 0 < v by norm_num [v]),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    have hzero := Chebyshev.theta_eq_zero_of_lt_two (ht.2.trans_lt (show v < 2 by norm_num [v]))
    have ht0 : t ≠ 0 := (show 0 < u by norm_num [u]).trans_le ht.1 |>.ne'
    change (Chebyshev.theta t - t) / t ^ 2 = -t⁻¹
    rw [hzero]
    field_simp
    ring
  have hpos : 0 < Real.log (v / u) := Real.log_pos (by norm_num [u, v])
  linarith

abbrev slopeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def slopeReadout (_ _ : Unit) (T : ℝ) : ℝ :=
  (∫ x in (5040 : ℝ)..Real.exp T, primeTail x / Real.sqrt x) / T

def slopeActual : Realization slopeSignature :=
  realize slopeSignature slopeReadout (fun e => nomatch e)

abbrev slopeArena : Arena where
  signature := slopeSignature
  Law V :=
    RiemannHypothesis ↔ Tendsto (fun T : ℝ => V.readout () () T) atTop (𝓝 (-2 : ℝ))

private theorem slope_depends : ObservationalDependence slopeSignature slopeActual := by
  intro i
  cases i
  by_contra! h
  apply window_not_zero_everywhere (a := 5040) (by norm_num)
  intro x hx
  have hlo : 0 < Real.log x := Real.log_pos hx
  have h0 : slopeReadout () () 0 = 0 := by simp [slopeReadout]
  have he : slopeReadout () () (Real.log x) = 0 := (h () (Real.log x) 0).trans h0
  change window 5040 (Real.exp (Real.log x)) / Real.log x = 0 at he
  rw [Real.exp_log (zero_lt_one.trans hx)] at he
  exact (div_eq_zero_iff.mp he).resolve_right hlo.ne'

/-- Swap the target slope and the zero slope according to the original limit test. -/
private noncomputable def alternateSlope : ℝ := by
  classical
  exact if Tendsto (fun T => slopeReadout () () T) atTop (𝓝 (-2 : ℝ)) then 0 else -2

private def slopeAlternate : Realization slopeSignature :=
  realize slopeSignature (fun _ _ _ => alternateSlope) (fun e => nomatch e)

private theorem slope_alternate_fails : ¬ slopeArena.Law slopeAlternate := by
  classical
  intro h
  change (RiemannHypothesis ↔ Tendsto (fun _ : ℝ => alternateSlope) atTop (𝓝 (-2 : ℝ))) at h
  rw [tendsto_const_nhds_iff] at h
  by_cases hl : Tendsto (fun T => slopeReadout () () T) atTop (𝓝 (-2 : ℝ))
  · have hn := h.mp (rh_iff_signedPrimePrimitive_slope_from_5040.mpr hl)
    norm_num [alternateSlope, hl] at hn
  · apply hl
    exact rh_iff_signedPrimePrimitive_slope_from_5040.mp
      (h.mpr (by simp [alternateSlope, hl]))

def slopeFamily :
    Registration slopeArena (type_of% @rh_iff_signedPrimePrimitive_slope_from_5040) where
  actual := slopeActual
  bridge := Iff.rfl
  variation := ⟨rh_iff_signedPrimePrimitive_slope_from_5040, slopeAlternate, slope_alternate_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    slopeArena.Law slopeActual slopeAlternate slope_alternate_fails
  dependence := slope_depends

def slopeAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@rh_iff_signedPrimePrimitive_slope_from_5040) (Realization slopeSignature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion.rh_iff_signedPrimePrimitive_slope_from_5040.__information_unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion.slopeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨slopeArena⟩
  objectArena := .source ⟨slopeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slopeArena ⟨slopeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slopeSignature slopeReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "fn", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev growthArena : Arena where
  signature := slopeSignature
  Law V :=
    ∀ {β : ℝ}, 1 / 2 ≤ β → β < 1 → HasExponentBound β (V.readout () ()) →
      ∀ {ρ : ℂ}, riemannZeta ρ = 0 → ρ.re ≤ β

def growthReadout (_ _ : Unit) (T : ℝ) : ℝ := signedPrimePrimitive T

def growthActual : Realization slopeSignature :=
  realize slopeSignature growthReadout (fun e => nomatch e)

private theorem growth_depends : ObservationalDependence slopeSignature growthActual := by
  intro i
  cases i
  by_contra! h
  apply window_not_zero_everywhere (a := 2) (by norm_num)
  intro x hx
  have h0 : growthReadout () () (Real.log 2) = 0 := by
    simp [growthReadout, signedPrimePrimitive, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have he := (h () (Real.log x) (Real.log 2)).trans h0
  change window 2 (Real.exp (Real.log x)) = 0 at he
  rwa [Real.exp_log (zero_lt_one.trans hx)] at he

private theorem upper_of_rh (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    ρ.re ≤ 1 / 2 := by
  by_cases ht : ∃ n : ℕ, ρ = -2 * (n + 1)
  · obtain ⟨n, rfl⟩ := ht
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    linarith
  · exact (hRH ρ hρ ht (fun he => riemannZeta_one_ne_zero (he ▸ hρ))).le

theorem growth_rejection_implies_not_rh (V : Realization slopeSignature)
    (hbad : ¬ growthArena.Law V) : ¬ RiemannHypothesis := by
  intro hRH
  apply hbad
  intro β hβ _ _ ρ hρ
  exact (upper_of_rh hRH hρ).trans hβ

def growthFamilyOfRejection (bad : Realization slopeSignature) (hbad : ¬ growthArena.Law bad) :
    Registration growthArena (type_of% @zeta_zero_re_le_of_signedPrimePrimitive_exponent) where
  actual := growthActual
  bridge := Iff.rfl
  variation := ⟨@zeta_zero_re_le_of_signedPrimePrimitive_exponent, bad, hbad⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    growthArena.Law growthActual bad hbad
  dependence := growth_depends

abbrev growthTwoSignature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev growthTwoArena : Arena where
  signature := growthTwoSignature
  Law V :=
    ∀ {β : ℝ}, 1 / 2 ≤ β → β < 1 → HasExponentBound β (V.readout 0 ()) →
      ∀ {ρ : ℂ}, riemannZeta ρ = 0 → ρ.re ≤ V.readout 1 () β

def growthTwoActual : Realization growthTwoSignature :=
  realize growthTwoSignature
    (fun i _ x => if i = 0 then signedPrimePrimitive x else x)
    (fun e => nomatch e)

def growthTwoAlternate : Realization growthTwoSignature :=
  realize growthTwoSignature (fun i _ _ => if i = 0 then 0 else -3) (fun e => nomatch e)

private theorem growth_two_alternate_fails : ¬ growthTwoArena.Law growthTwoAlternate := by
  intro h
  have hbound : HasExponentBound (1 / 2) (growthTwoAlternate.readout 0 ()) := by
    intro ε _
    exact ⟨0, le_rfl, Filter.Eventually.of_forall (fun _ => by
      simp [growthTwoAlternate, realize])⟩
  have hzero : riemannZeta (-2 : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have hle := h (β := 1 / 2) (by norm_num) (by norm_num) hbound hzero
  norm_num [growthTwoAlternate, realize] at hle

private theorem growth_two_actual_law : growthTwoArena.Law growthTwoActual := by
  intro β hβ hβ1 hg ρ hρ
  change HasExponentBound β signedPrimePrimitive at hg
  have h := zeta_zero_re_le_of_signedPrimePrimitive_exponent hβ hβ1 hg hρ
  simpa [growthTwoActual, realize] using h

private theorem growth_two_depends : ObservationalDependence growthTwoSignature growthTwoActual := by
  intro i
  fin_cases i
  · obtain ⟨p, x, y, hxy⟩ := growth_depends ()
    exact ⟨p, x, y, by
      simpa [growthTwoActual, growthActual, growthReadout, realize] using hxy⟩
  · exact ⟨(), 0, 1, by norm_num [growthTwoActual, realize]⟩

theorem growth_two_sensitivity_implies_not_rh
    (hs : Sensitivity growthTwoArena growthTwoActual) : ¬ RiemannHypothesis := by
  obtain ⟨bad, hfixed, _, hbad⟩ := hs.1 0
  intro hRH
  apply hbad
  intro β hβ _ _ ρ hρ
  change ρ.re ≤ bad.readout 1 () β
  rw [← hfixed 1 (by decide)]
  simpa [growthTwoActual, realize] using (upper_of_rh hRH hρ).trans hβ

def growthTwoFamilyOfSensitivity (hs : Sensitivity growthTwoArena growthTwoActual) :
    Registration growthTwoArena (type_of% @zeta_zero_re_le_of_signedPrimePrimitive_exponent) where
  actual := growthTwoActual
  bridge := by simp [growthTwoActual, realize]
  variation := ⟨growth_two_actual_law, growthTwoAlternate, growth_two_alternate_fails⟩
  sensitivity := hs
  dependence := growth_two_depends

def growthPrimitiveSelection : Contract.SourceSelection where
  owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion
  definition := none
  coordinates := #[]
  readouts := #[{
    path := #["body", "body", "body", "domain", "arg"]
    stateBinder := 0
    functionOperand := true
    stateOperand := none
    booleanPredicate := false }]

def growthTwoSelection : Contract.SourceSelection where
  owner := growthPrimitiveSelection.owner
  definition := none
  coordinates := #[]
  readouts := growthPrimitiveSelection.readouts.push {
    path := #["body", "body", "body", "body", "body", "body", "arg"]
    stateBinder := 0
    functionOperand := false
    stateOperand := none
    booleanPredicate := false }

open Lean in
run_cmd do
  let env ← getEnv
  let some growth := env.find? ``zeta_zero_re_le_of_signedPrimePrimitive_exponent |
    throwError "growth theorem unavailable"
  let some slope := env.find? ``rh_iff_signedPrimePrimitive_slope_from_5040 |
    throwError "slope theorem unavailable"
  let .forallE _ _ (.forallE _ _ (.forallE _ _ (.forallE _ growthPremise
    (.forallE _ _ (.forallE _ _ growthConclusion _) _) _) _) _) _ := growth.type |
      throwError "unexpected growth theorem telescope"
  unless growthPremise.isAppOfArity ``HasExponentBound 2 &&
      growthPremise.appArg!.isConstOf ``signedPrimePrimitive &&
      growthConclusion.isAppOfArity ``LE.le 4 &&
      growthConclusion.appArg!.isBVar && growthConclusion.appArg!.bvarIdx! == 5 do
    throwError "unexpected growth readouts"
  let rhs := slope.type.appArg!
  unless rhs.isAppOfArity ``Filter.Tendsto 5 do
    throwError "expected the original Tendsto application"
  let .lam name _ body _ := rhs.getAppArgs[2]! | throwError "expected original T lambda"
  unless body.isAppOfArity ``HDiv.hDiv 6 && body.appArg! == .bvar 0 do
    throwError "expected normalized signed window in lambda body"
  logInfo m!"compiled slope readout: arg/fn/fn/arg/body under {name}; head {body.getAppFn}"
  logInfo "compiled growth readouts: body/body/body/domain/arg and +    body/body/body/body/body/body/arg"

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SignedPrimePrimitiveCriterion
