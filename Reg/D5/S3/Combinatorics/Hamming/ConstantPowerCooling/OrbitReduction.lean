import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction
import Reg.Support.DependentFamily

/-! Observe the exponent in the power chart. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.FixedTraces

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Fin 7
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 7
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open Classical in
def arena : Arena where
  signature := signature
  Law O := ∀ {G : Type} [Group G] [Fintype G] (_ng : Fintype.card G = 7)
    (g : G) (_hg : g ≠ 1),
    ∃ φ : Fin 7 ≃ G, (∀ i, φ i = g ^ (O.readout () () i).val) ∧ (∀ i j, φ (i + j) = φ i * φ j) ∧
    ∀ {P B : Type} [Fintype P] [Fintype B] [MulAction G P] [MulAction G B]
      (R : P → B → Prop), Fintype.card P = 56 → Fintype.card B = 56 →
      regular R → regular (flip R) →
      (∀ (h : G) x b, R x b → R (h • x) (h • b)) →
      (∃ y : P, y ∉ fixed G P) → (∃ b : B, b ∉ fixed G B) → (fixed G P).Nonempty →
      trace R (fixed G P) (fixed G B) ∧ trace (flip R) (fixed G B) (fixed G P) ∧
      (fixed G P).card = 7 ∧ (fixed G B).card = 7 ∧
      partitioned G R ∧ partitioned G (flip R) ∧
      (∃ b : P → B, ∀ x ∈ fixed G P, b x ∈ moving G R x) ∧
      (∃ y : B → P, ∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) ∧
      (∀ x ∈ fixed G P, ∀ f ∈ fixed G B, ∀ b ∈ moving G R x, ∀ y ∈ moving G (flip R) f,
        (shifts φ R y b).card + (if R x f then 1 else 0) = 2) ∧
      ∀ y : B → P, (∀ f ∈ fixed G B, y f ∈ moving G (flip R) f) → counts φ R y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨φ,h,_⟩ := law (G := Multiplicative (Fin 7)) (by decide)
    (Multiplicative.ofAdd 1) (by decide)
  have e : (0 : Fin 7) = 1 := φ.injective ((h 0).trans (h 1).symm)
  exact (by decide : (0 : Fin 7) ≠ 1) e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(),0,1,(by decide : (0 : Fin 7) ≠ 1)⟩

def source_registration : Registration arena (type_of% (@orbit_reduction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orbit_reduction, rejected, rejected_law⟩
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
    (@orbit_reduction) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","body",
        "fn","arg","body","arg","arg","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitReduction
