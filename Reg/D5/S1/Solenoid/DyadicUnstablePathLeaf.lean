import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Solenoid.DyadicUnstablePathLeaf

/-! The original full two-point telescope observes the actual inverse-doubling map.
The typed family bridge does not claim a raw source-selection certificate. -/

noncomputable section

namespace Reg.D5.S1.Solenoid.DyadicUnstablePathLeaf

open _root_.D5.S1.Solenoid
open _root_.D5.S1.Solenoid.DyadicSolenoid
open _root_.D5.S3.ConceptDynamics.InformationEscape
open Filter Topology

abbrev signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => DyadicSolenoid
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => DyadicSolenoid
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ x => sigma x) (fun a => Empty.elim a)

def arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀ x y : DyadicSolenoid, Joined x y ↔
    Tendsto (fun n : ℕ => ((r.readout () ())^[n]) y - ((r.readout () ())^[n]) x)
      atTop (nhds 0)

abbrev sourceScope := type_of% (@dyadic_unstable_path_leaf)

private theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

private theorem flow_one_nonzero : realFlow (1 : ℝ) ≠ 0 := by
  intro h
  obtain ⟨t, _, hu⟩ := (dyadic_path_orbit_classification 0 0).mp (Joined.refl 0)
  have h0 : (0 : ℝ) = t := hu 0 (by simp)
  have h1 : (1 : ℝ) = t := hu 1 (by simpa only [add_zero] using h.symm)
  have : (1 : ℝ) = 0 := h1.trans h0.symm
  norm_num at this

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ x => x) (fun a => Empty.elim a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hj : Joined (0 : DyadicSolenoid) (realFlow (1 : ℝ)) := by
    simpa only [map_zero] using
      (PathConnectedSpace.joined (0 : ℝ) 1).map dyadic_time_separation.2.2.1
  have ht := (h 0 (realFlow (1 : ℝ))).mp hj
  change Tendsto (fun n : ℕ => (id^[n]) (realFlow (1 : ℝ)) - (id^[n]) 0)
    atTop (nhds 0) at ht
  simp only [Function.iterate_id, id_eq, sub_zero] at ht
  exact flow_one_nonzero (tendsto_nhds_unique tendsto_const_nhds ht)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@dyadic_unstable_path_leaf), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact False.elim (hji (@Subsingleton.elim Unit _ j i))
    · intro i
      exact Empty.elim i
  dependence := by
    intro i
    refine ⟨(), thirdPoint, (0 : DyadicSolenoid), ?_⟩
    change sigma thirdPoint ≠ sigma 0
    intro he
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := dyadic_time_separation
    apply hn
    ext j
    have hc : thirdPoint.1 (j + 1) = 0 :=
      congrArg (fun z : DyadicSolenoid => z.1 j) he
    calc
      thirdPoint.1 j = 2 • thirdPoint.1 (j + 1) := (thirdPoint.2 j).symm
      _ = 0 := by rw [hc, smul_zero]

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@dyadic_unstable_path_leaf) (DependentFamily.Realization signature) Type Unit where
  unitName := `D5.S1.Solenoid.DyadicSolenoid.dyadic_unstable_path_leaf.__information_unit
  realizationName := `Reg.D5.S1.Solenoid.DyadicUnstablePathLeaf.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature (fun _ _ x => sigma x)
    (fun a => Empty.elim a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := some DyadicSolenoid
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms familyRegistration

end Reg.D5.S1.Solenoid.DyadicUnstablePathLeaf
