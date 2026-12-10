import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.FiniteGateOrbit.Covering
import Reg.Support.SingleDependentReadout

/-! Observations of chronological endpoints, reachable states, signed support and hulls. -/

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteGateOrbit
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

namespace Reg.D5.S3.Geometry.FiniteGateOrbit.Covering

private abbrev observation (State Output : Type) :=
  signature Unit (fun _ => State) (fun _ => Output)

private theorem margin_changes : margin 0 ≠ margin 4 := by
  intro h
  change margin (0 : Fin 7) = margin (4 : Fin 7) at h
  rw [exact_margins, exact_margins] at h
  norm_num at h

private theorem hull_changes : hull 3 ≠ hull 4 := by
  intro h
  have h₄ := (wrapping_thresholds 4).1.2 (by decide)
  have h₃ : (0 : Space) ∈ hull 3 := h ▸ h₄
  have := (wrapping_thresholds 3).1.1 h₃
  omega

private abbrev wordSignature := observation (List Gate) (Space)

private def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ _ n => endpoint n) (fun e => nomatch e)

private def wordRejected : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev wordArena : Arena where
  signature := wordSignature
  Law R := ∀ (L : ℕ) (v : Space),
    v ∈ orbit L ↔ ∃ w : List Gate, w.length ≤ L ∧ R.readout () () w = v

private theorem word_rejected : ¬ wordArena.Law wordRejected := by
  intro h
  obtain ⟨w, _, hw⟩ := (h 0 north).1 (by simp [orbit])
  have hz := congrArg (fun v : Space => v 2) hw
  norm_num [wordRejected, realize, north, point] at hz

def wordFamily : Registration wordArena (type_of% mem_orbit_iff) where
  actual := wordActual
  bridge := Iff.rfl
  variation := ⟨mem_orbit_iff, wordRejected, word_rejected⟩
  sensitivity := sensitivity wordArena.Law wordActual wordRejected word_rejected
  dependence := by
    intro _
    exact ⟨(), [], [.H], by
      change endpoint [] ≠ endpoint [.H]
      intro he
      have hz := congrArg (fun v : Space => v 2) he
      change (1 : ℝ) = 0 at hz
      norm_num at hz⟩

def wordRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    mem_orbit_iff (Realization wordSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.mem_orbit_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.wordFamily
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨wordFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ n => endpoint n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev angularSignature := observation (ℕ) (ℝ)

private def angularActual : Realization angularSignature :=
  realize angularSignature (fun _ _ n => margin n) (fun e => nomatch e)

private def angularRejected : Realization angularSignature :=
  realize angularSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev angularArena : Arena where
  signature := angularSignature
  Law R := ∀ n : ℕ, coveringRadius n = Real.arccos (R.readout () () n)

private theorem angular_rejected : ¬ angularArena.Law angularRejected := by
  intro h
  have h₁ := h 4
  have h₂ := coveringRadius_eq 4
  rw [show margin 4 = 0 from exact_margins 4, Real.arccos_zero] at h₂
  change coveringRadius 4 = Real.arccos (-1) at h₁
  rw [Real.arccos_neg_one, h₂] at h₁
  linarith [Real.pi_pos]

def angularFamily : Registration angularArena (type_of% coveringRadius_eq) where
  actual := angularActual
  bridge := Iff.rfl
  variation := ⟨coveringRadius_eq, angularRejected, angular_rejected⟩
  sensitivity := sensitivity angularArena.Law angularActual angularRejected angular_rejected
  dependence := by
    intro _
    exact ⟨(), 0, 4, margin_changes⟩

def angularRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    coveringRadius_eq (Realization angularSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.coveringRadius_eq.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.angularFamily
  realizationSource := none
  generated := false
  arena := .source ⟨angularArena⟩
  objectArena := .source ⟨angularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source angularArena ⟨angularFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angularSignature (fun _ _ n => margin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev ballSignature := observation (ℕ) (ℝ)

private def ballActual : Realization ballSignature :=
  realize ballSignature (fun _ _ n => margin n) (fun e => nomatch e)

private def ballRejected : Realization ballSignature :=
  realize ballSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev ballArena : Arena where
  signature := ballSignature
  Law R := ∀ (n : ℕ) (r : ℝ), 0 ≤ r →
    (Metric.closedBall (0 : Space) r ⊆ hull n ↔ r ≤ R.readout () () n)

private theorem ball_rejected : ¬ ballArena.Law ballRejected := by
  intro h
  have h₀ : margin 4 = 0 := exact_margins 4
  have hs := (closedBall_subset_hull 4 0 le_rfl).2 (by rw [h₀])
  have hbad := (h 4 0 le_rfl).1 hs
  change (0 : ℝ) ≤ -1 at hbad
  norm_num at hbad

def ballFamily : Registration ballArena (type_of% closedBall_subset_hull) where
  actual := ballActual
  bridge := Iff.rfl
  variation := ⟨closedBall_subset_hull, ballRejected, ball_rejected⟩
  sensitivity := sensitivity ballArena.Law ballActual ballRejected ball_rejected
  dependence := by
    intro _
    exact ⟨(), 0, 4, margin_changes⟩

def ballRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    closedBall_subset_hull (Realization ballSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.closedBall_subset_hull.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.ballFamily
  realizationSource := none
  generated := false
  arena := .source ⟨ballArena⟩
  objectArena := .source ⟨ballArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ballArena ⟨ballFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ballSignature (fun _ _ n => margin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev marginSignature := observation (Fin 7) (ℝ)

private def marginActual : Realization marginSignature :=
  realize marginSignature (fun _ _ n => margin n) (fun e => nomatch e)

private def marginRejected : Realization marginSignature :=
  realize marginSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev marginArena : Arena where
  signature := marginSignature
  Law R := ∀ n : Fin 7, R.readout () () n =
    ![-1, -1 / Real.sqrt 2, -1 / Real.sqrt (5-2*d), -1 / Real.sqrt (5+2*d),
      0, 1 / Real.sqrt 7, 1 / Real.sqrt (5-2*d)] n

private theorem margin_rejected : ¬ marginArena.Law marginRejected := by
  intro h
  have he := h 0
  norm_num [marginRejected, realize] at he

def marginFamily : Registration marginArena (type_of% exact_margins) where
  actual := marginActual
  bridge := Iff.rfl
  variation := ⟨exact_margins, marginRejected, margin_rejected⟩
  sensitivity := sensitivity marginArena.Law marginActual marginRejected margin_rejected
  dependence := by
    intro _
    exact ⟨(), 0, 4, margin_changes⟩

def marginRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    exact_margins (Realization marginSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.exact_margins.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.marginFamily
  realizationSource := none
  generated := false
  arena := .source ⟨marginArena⟩
  objectArena := .source ⟨marginArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source marginArena ⟨marginFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize marginSignature (fun _ _ n => margin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev hullSignature := observation (ℕ) (Set Space)

private def hullActual : Realization hullSignature :=
  realize hullSignature (fun _ _ n => hull n) (fun e => nomatch e)

private def hullRejected : Realization hullSignature :=
  realize hullSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev hullArena : Arena where
  signature := hullSignature
  Law R := ∀ n : ℕ, ((0 : Space) ∈ R.readout () () n ↔ 4 ≤ n) ∧
    ((0 : Space) ∈ interior (hull n) ↔ 5 ≤ n)

private theorem hull_rejected : ¬ hullArena.Law hullRejected := by
  intro h
  have he := (h 4).1.2 (by decide)
  exact (Set.notMem_empty 0) he

def hullFamily : Registration hullArena (type_of% wrapping_thresholds) where
  actual := hullActual
  bridge := Iff.rfl
  variation := ⟨wrapping_thresholds, hullRejected, hull_rejected⟩
  sensitivity := sensitivity hullArena.Law hullActual hullRejected hull_rejected
  dependence := by
    intro _
    exact ⟨(), 3, 4, hull_changes⟩

def hullRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    wrapping_thresholds (Realization hullSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.wrapping_thresholds.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.hullFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hullArena⟩
  objectArena := .source ⟨hullArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hullArena ⟨hullFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hullSignature (fun _ _ n => hull n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev scale : ℝ := Real.sqrt (5 - 2*d)

private theorem scale_pos : 0 < scale := by
  have hd : d < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact Real.sqrt_pos.2 (by linarith)

private def witness : Space := scale⁻¹ • point (-1) (-b) (-1)

private theorem witness_mem : scale • witness ∈ plateauDirections 2 := by
  rw [witness, smul_smul, mul_inv_cancel₀ scale_pos.ne', one_smul]
  exact List.mem_cons_self

private abbrev directionsSignature := signature (Fin 3) (fun _ => Space) (fun _ => ℝ)

private def directionsActual : Realization directionsSignature :=
  realize directionsSignature (fun _ n u => height (6 + n) u) (fun e => nomatch e)

private def directionsRejected : Realization directionsSignature :=
  realize directionsSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev directionsArena : Arena where
  signature := directionsSignature
  Law R := ∀ (n : Fin 3) (u : Space),
    (‖u‖ = 1 ∧ R.readout () n u = 1 / scale) ↔ scale • u ∈ plateauDirections n

private theorem directions_rejected : ¬ directionsArena.Law directionsRejected := by
  intro h
  have he : (0 : ℝ) = 1 / scale := ((h 2 witness).2 witness_mem).2
  exact (one_div_pos.mpr scale_pos).ne' he.symm

def directionsFamily : Registration directionsArena (type_of% plateau_minimizers) where
  actual := directionsActual
  bridge := Iff.rfl
  variation := ⟨plateau_minimizers, directionsRejected, directions_rejected⟩
  sensitivity := sensitivity directionsArena.Law directionsActual directionsRejected directions_rejected
  dependence := by
    intro _
    refine ⟨2, witness, 0, ?_⟩
    change height 8 witness ≠ height 8 0
    have hw := ((plateau_minimizers 2 witness).2 witness_mem).2
    change height 8 witness = 1 / scale at hw
    have hzero : height 8 0 = 0 := by
      unfold height
      rw [show inner ℝ (0 : Space) = (fun _ => 0) from funext fun u => inner_zero_left u]
      exact Finset.sup'_const _ _
    rw [hw, hzero]
    exact (one_div_pos.mpr scale_pos).ne'

def directionsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    plateau_minimizers (Realization directionsSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.plateau_minimizers.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.directionsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨directionsArena⟩
  objectArena := .source ⟨directionsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source directionsArena ⟨directionsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize directionsSignature (fun _ n u => height (6 + n) u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev plateauArena : Arena where
  signature := angularSignature
  Law R := ∀ (n : ℕ), 6 ≤ n → n ≤ 8 → R.readout () () n = 1 / scale

private theorem plateau_rejected : ¬ plateauArena.Law angularRejected := by
  intro h
  have he : (-1 : ℝ) = 1 / scale := h 6 (by decide) (by decide)
  linarith only [he, one_div_pos.mpr scale_pos]

def plateauFamily : Registration plateauArena (type_of% margin_plateau) where
  actual := angularActual
  bridge := Iff.rfl
  variation := ⟨margin_plateau, angularRejected, plateau_rejected⟩
  sensitivity := sensitivity plateauArena.Law angularActual angularRejected plateau_rejected
  dependence := fun _ => ⟨(), 0, 4, margin_changes⟩

def plateauRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    margin_plateau (Realization angularSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.margin_plateau.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.plateauFamily
  realizationSource := none
  generated := false
  arena := .source ⟨plateauArena⟩
  objectArena := .source ⟨plateauArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source plateauArena ⟨plateauFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angularSignature (fun _ _ n => margin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev strictArena : Arena where
  signature := angularSignature
  Law R := ∀ (n : ℕ), 9 ≤ n → 1 / scale < R.readout () () n

private theorem strict_rejected : ¬ strictArena.Law angularRejected := by
  intro h
  have he : 1 / scale < (-1 : ℝ) := h 9 (by decide)
  linarith only [he, one_div_pos.mpr scale_pos]

def strictFamily : Registration strictArena (type_of% margin_strict) where
  actual := angularActual
  bridge := Iff.rfl
  variation := ⟨margin_strict, angularRejected, strict_rejected⟩
  sensitivity := sensitivity strictArena.Law angularActual angularRejected strict_rejected
  dependence := fun _ => ⟨(), 0, 4, margin_changes⟩

def strictRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    margin_strict (Realization angularSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.margin_strict.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.strictFamily
  realizationSource := none
  generated := false
  arena := .source ⟨strictArena⟩
  objectArena := .source ⟨strictArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source strictArena ⟨strictFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize angularSignature (fun _ _ n => margin n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.FiniteGateOrbit.Covering
