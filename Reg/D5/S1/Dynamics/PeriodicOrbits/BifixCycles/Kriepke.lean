import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke

/-! Dependent-family registrations for the two Kriepke counting theorems. -/

namespace Reg.D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke
open _root_.D5.S1.Dynamics.PeriodicOrbits.OrbitCounting
open _root_.D5.S1.Descent.FiniteSelfMapConjugacy (cycleLengthMultiplicity)

noncomputable section

abbrev signature : Signature where
  Params := ℕ
  State m := Fin m → ZMod 2
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ m := Fin m → ZMod 2
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, fun _ => 0, fun _ => 1, ?_⟩
  intro h
  have he : (0 : ZMod 2) = 1 := congrFun h (0 : Fin 2)
  exact zero_ne_one he

private theorem reference_two_bifix : BifixFree (reference 2) := by
  intro l hl hlt
  have he : l = 1 := by omega
  subst l
  refine ⟨0, ?_⟩
  change reference 2 (0 : Fin 2) ≠ reference 2 (1 : Fin 2)
  decide

private theorem reference_update_one : update (n := 1) (reference 2) = id := by
  funext x s
  have hn : ¬ ∀ r : Fin 2, x (s + 1 + (r.val : ZMod 1)) = reference 2 r := by
    intro h
    have h := (h (0 : Fin 2)).symm.trans
      ((congrArg x (Subsingleton.elim _ _)).trans (h (1 : Fin 2)))
    exact (by decide : reference 2 (0 : Fin 2) ≠ reference 2 (1 : Fin 2)) h
  unfold update
  simp [hn]

private theorem zero_word_fixed_one : fixedCount (update (n := 1) (fun _ : Fin 2 => 0)) 1 ≠
    fixedCount (update (n := 1) (reference 2)) 1 := by
  classical
  have hbad : ∃ x : ZMod 1 → ZMod 2, update (fun _ : Fin 2 => 0) x ≠ x := by
    refine ⟨fun _ => 0, ?_⟩
    intro h
    have he : (1 : ZMod 2) = 0 := by
      have he := congrFun h 0
      unfold update at he
      simp at he
    exact one_ne_zero he
  obtain ⟨x, hx⟩ := hbad
  rw [reference_update_one]
  have hlt : (Finset.univ.filter (fun y : ZMod 1 → ZMod 2 =>
      update (fun _ : Fin 2 => 0) y = y)).card < Fintype.card (ZMod 1 → ZMod 2) :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, Finset.mem_univ _, hx⟩)
  have hleft : fixedCount (update (n := 1) (fun _ : Fin 2 => 0)) 1 =
      (Finset.univ.filter (fun y : ZMod 1 → ZMod 2 =>
        update (fun _ : Fin 2 => 0) y = y)).card := by
    unfold fixedCount
    congr 1
    ext y
    simp
  rw [hleft]
  simpa [fixedCount] using hlt.ne

abbrev fixedArena : Arena where
  signature := signature
  Law R := ∀ {m n : ℕ} [NeZero n] (w v : Fin m → ZMod 2),
    2 ≤ m → BifixFree w → BifixFree v → ∀ t : ℕ,
      fixedCount (update (n := n) (R.readout () m w)) t = fixedCount (update (n := n) v) t

abbrev cycleArena : Arena where
  signature := signature
  Law R := ∀ {m n : ℕ} [NeZero n] (w : Fin m → ZMod 2),
    2 ≤ m → BifixFree w → ∀ d : ℕ, 0 < d →
      Fintype.card (Orbits (update (n := n) (R.readout () m w)) d) =
        Fintype.card (Orbits (update (n := n) (reference m)) d)

private theorem fixed_rejected : ¬ fixedArena.Law rejected := by
  intro h
  exact zero_word_fixed_one (h (n := 1) (reference 2) (reference 2) le_rfl
    reference_two_bifix reference_two_bifix 1)

private theorem orbit_card_one {X : Type} [Fintype X] (f : X → X) :
    Fintype.card (Orbits f 1) = fixedCount f 1 := by
  rw [← multiplicity_eq_orbit_card f (n := 1) (by decide)]
  symm
  simpa using fixed_count_divisor_sum f (n := 1) (by decide)

private theorem cycle_rejected : ¬ cycleArena.Law rejected := by
  intro h
  have he := h (n := 1) (reference 2) le_rfl reference_two_bifix 1 (by decide)
  change Fintype.card (Orbits (update (n := 1) (fun _ : Fin 2 => 0)) 1) =
    Fintype.card (Orbits (update (n := 1) (reference 2)) 1) at he
  rw [orbit_card_one, orbit_card_one] at he
  exact zero_word_fixed_one he

def fixedFamily : Registration fixedArena (type_of% @fixed_count_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_count_eq, rejected, fixed_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, fixed_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def cycleFamily : Registration cycleArena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, cycle_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, cycle_rejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def fixedRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fixed_count_eq) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.fixed_count_eq.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.fixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fixedArena⟩
  objectArena := .source ⟨fixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fixedArena ⟨fixedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cycleRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.result.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke.cycleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cycleArena⟩
  objectArena := .source ⟨cycleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cycleArena ⟨cycleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "fn", "arg", "arg", "fn", "arg", "arg"],
        stateBinder := 3, functionOperand := false,
        stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body",
          "fn", "arg", "arg", "fn", "arg", "arg"],
        stateBinder := 3, functionOperand := false,
        stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Dynamics.PeriodicOrbits.BifixCycles.Kriepke
