import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits
import Reg.Support.DependentFamily

/-! Observe the incidence relation in the offset set. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.FixedTraces

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : Type, Type
  State p := p.1 → p.2 → Prop
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → p.2 → Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => fun _ _ => False) (fun e => nomatch e)

open Classical in
def arena : Arena where
  signature := signature
  Law O := ∀ {G P B : Type} [Group G] [Fintype G] [Fintype P] [Fintype B]
    [MulAction G P] [MulAction G B] (R : P → B → Prop)
    (_a : ∀ (g : G) x b, R x b → R (g • x) (g • b)),
    (∀ y b (h k : G), R (h • y) (k • b) ↔ k⁻¹ * h ∈ offsets G (O.readout () ⟨P,B⟩ R) y b) ∧
    (Fintype.card G = 7 → Fintype.card P = 56 → Fintype.card B = 56 →
      regular R → regular (flip R) →
      trace R (fixed G P) (fixed G B) → trace (flip R) (fixed G B) (fixed G P) →
      (fixed G P).card = 7 → (fixed G B).card = 7 →
      partitioned G R ∧ partitioned G (flip R) ∧ weights G R)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law (G := Unit) (P := Unit) (B := Unit) (fun _ _ => True)
    (by intros; trivial)).1 () () 1 1
  have bad := h.mp trivial
  change (1 : Unit)⁻¹ * 1 ∈ offsets Unit (fun (_ _ : Unit) => False) () () at bad
  simp [offsets] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨Unit,Unit⟩, (fun _ _ => False), (fun _ _ => True), ?_⟩
  intro h
  exact False.elim ((congrFun (congrFun h ()) ()).mpr trivial)

def source_registration : Registration arena (type_of% (@exterior_orbits)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exterior_orbits, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exterior_orbits) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits
    definition := none
    coordinates := #[1,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","fn","arg",
        "body","body","body","body","arg","fn","arg","fn","fn","arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorOrbits
