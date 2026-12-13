import D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source registration attempt for Yaqubi–Mirzavaziri Problem 6.4. -/

open D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Equiv (Perm)

namespace Reg.D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1

set_option autoImplicit false

noncomputable section

abbrev Parameters := Σ n : ℕ, Σ _ : SimpleGraph (Fin n), Finset (Fin n)

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters (fun _ => ℕ) (fun _ => ℕ)

def readMarkedCount (_ : Unit) (p : Parameters) (k : ℕ) : ℕ :=
  graphicalRStirling p.2.1 p.2.2 k

def actual : Realization signature :=
  realize signature readMarkedCount (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun i p k => (readMarkedCount i p k).succ) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (_hr : 1 ≤ R.card),
    (∀ k, R.card ≤ k → k ≤ n → r.readout () ⟨n, G, R⟩ k = graphicalStirling G k) ↔
      ¬ ∃ c : Perm (Fin n), c.IsCycle ∧ Supported G c ∧ c.support.card ≤ n - R.card + 1 ∧
        ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support

abbrev sourceStatement := type_of% (@problem_6_4)

private theorem bridge : sourceStatement ↔ arena.Law actual := Iff.rfl

private abbrev marks : Finset (Fin 2) := {0}

private theorem noForbiddenCycle (G : SimpleGraph (Fin 2)) :
    ¬ ∃ c : Perm (Fin 2), c.IsCycle ∧ Supported G c ∧ c.support.card ≤ 2 - marks.card + 1 ∧
      ∃ x ∈ marks, ∃ y ∈ marks, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support := by
  rintro ⟨_, _, _, _, x, hx, y, hy, hne, _, _⟩
  have hx0 : x = 0 := Finset.mem_singleton.mp hx
  have hy0 : y = 0 := Finset.mem_singleton.mp hy
  exact hne (hx0.trans hy0.symm)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  let G : SimpleGraph (Fin 2) := ⊥
  have hr : 1 ≤ marks.card := by simp [marks]
  have hk : marks.card ≤ 2 := by simp [marks]
  have hactual := (problem_6_4 G marks hr).mpr (noForbiddenCycle G) 2 hk (Nat.le_refl 2)
  have hshifted := (h G marks hr).mpr (noForbiddenCycle G) 2 hk (Nat.le_refl 2)
  change (graphicalRStirling G marks 2).succ = graphicalStirling G 2 at hshifted
  rw [← hactual] at hshifted
  exact Nat.succ_ne_self _ hshifted

open scoped Classical in
private theorem edgelessCount {n : ℕ} (k : ℕ) :
    graphicalStirling (⊥ : SimpleGraph (Fin n)) k = if n = k then 1 else 0 := by
  have hidentity : (1 : Perm (Fin n)).partition.parts.card = n := by
    simp [Perm.parts_partition]
  have hfilter :
      (Finset.univ.filter fun p : Perm (Fin n) =>
        Supported (⊥ : SimpleGraph (Fin n)) p ∧ p.partition.parts.card = k) =
        ({1} : Finset (Perm (Fin n))).filter (fun _ => n = k) := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsupported, hcycles⟩
      have hp : p = 1 := Equiv.ext fun v => by
        change p v = v
        by_contra hv
        exact (SimpleGraph.bot_adj _ _).mp (hsupported v hv)
      exact ⟨hp, by simpa only [hp, hidentity] using hcycles⟩
    · rintro ⟨rfl, hcycles⟩
      exact ⟨fun _ hv => (hv rfl).elim, hidentity.trans hcycles⟩
  change (Finset.univ.filter fun p : Perm (Fin n) =>
      Supported (⊥ : SimpleGraph (Fin n)) p ∧ p.partition.parts.card = k).card = _
  rw [hfilter]
  by_cases h : n = k <;> simp [h]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  let G : SimpleGraph (Fin 2) := ⊥
  refine ⟨⟨2, G, marks⟩, 1, 2, ?_⟩
  change graphicalRStirling G marks 1 ≠ graphicalRStirling G marks 2
  have hr : 1 ≤ marks.card := by simp [marks]
  have hcounts := (problem_6_4 G marks hr).mpr (noForbiddenCycle G)
  rw [hcounts 1 (by simp [marks]) (by decide), hcounts 2 (by simp [marks]) (Nat.le_refl 2)]
  simp [G, edgelessCount]

def family : Registration arena sourceStatement where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@problem_6_4), rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@problem_6_4) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature readMarkedCount (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      -- The left clause of Iff, then the left operand of Eq under its three binders.
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1
