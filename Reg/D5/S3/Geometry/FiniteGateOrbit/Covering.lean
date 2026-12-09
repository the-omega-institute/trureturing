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

private theorem orbit_changes : orbit 0 ≠ orbit 1 := by
  intro he
  have h := congrArg Finset.card he
  change (orbit (0 : Fin 7)).card = (orbit (1 : Fin 7)).card at h
  rw [orbit_count, orbit_count] at h
  norm_num at h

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
      norm_num [endpoint, act, north, point] at hz⟩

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

private abbrev arrivalsSignature := observation (Fin 7) (Finset Space)

private def arrivalsActual : Realization arrivalsSignature :=
  realize arrivalsSignature (fun _ _ n => orbit n) (fun e => nomatch e)

private def arrivalsRejected : Realization arrivalsSignature :=
  realize arrivalsSignature (fun _ _ _ => ∅) (fun e => nomatch e)

open Classical in
private abbrev arrivalsArena : Arena where
  signature := arrivalsSignature
  Law R := ∀ n : Fin 7,
    frontier n = (arrivals n).toFinset ∧ R.readout () () n = (cumulative n).toFinset

private theorem arrivals_rejected : ¬ arrivalsArena.Law arrivalsRejected := by
  intro h
  have he := (h 0).2
  have hcard := congrArg Finset.card he
  norm_num [arrivalsRejected, realize, cumulative, arrivals] at hcard
  simp at hcard

def arrivalsFamily : Registration arrivalsArena (type_of% first_arrivals) where
  actual := arrivalsActual
  bridge := Iff.rfl
  variation := ⟨first_arrivals, arrivalsRejected, arrivals_rejected⟩
  sensitivity := sensitivity arrivalsArena.Law arrivalsActual arrivalsRejected arrivals_rejected
  dependence := by
    intro _
    exact ⟨(), 0, 1, orbit_changes⟩

def arrivalsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    first_arrivals (Realization arrivalsSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.first_arrivals.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.arrivalsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arrivalsArena⟩
  objectArena := .source ⟨arrivalsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arrivalsArena ⟨arrivalsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize arrivalsSignature (fun _ _ n => orbit n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countSignature := observation (Fin 7) (Finset Space)

private def countActual : Realization countSignature :=
  realize countSignature (fun _ _ n => orbit n) (fun e => nomatch e)

private def countRejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev countArena : Arena where
  signature := countSignature
  Law R := ∀ n : Fin 7, (R.readout () () n).card = (![1, 2, 3, 5, 8, 13, 19] : Fin 7 → ℕ) n

private theorem count_rejected : ¬ countArena.Law countRejected := by
  intro h
  have he := h 0
  norm_num [countRejected, realize] at he
  simp at he

def countFamily : Registration countArena (type_of% orbit_count) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨orbit_count, countRejected, count_rejected⟩
  sensitivity := sensitivity countArena.Law countActual countRejected count_rejected
  dependence := by
    intro _
    exact ⟨(), 0, 1, orbit_changes⟩

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    orbit_count (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Geometry.FiniteGateOrbit.orbit_count.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGateOrbit.Covering.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ n => orbit n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGateOrbit.Covering
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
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

end Reg.D5.S3.Geometry.FiniteGateOrbit.Covering
