
import D5.S3.Combinatorics.Turnpike.PrunedTriangleLP
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
open Omega.Turnpike
open scoped BigOperators

namespace Reg.D5.S3.Combinatorics.Turnpike.PrunedTriangleLP
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private def y : Fin 1 → ℝ := fun _ => 0
private def μ : Fin 1 → ℕ := fun _ => 3
private def τ : Triangle 3 := ⟨(0, 1, 2), by decide⟩
private def r : Relation y μ := ⟨(0, 0, 0), by norm_num [y, μ]⟩
private def a : Fin 1 → Relation y μ := fun _ => r
private def P : Assignment 3 1 := fun _ _ => 1

private theorem eq_r (s : Relation y μ) : s = r :=
  Subtype.ext (Subsingleton.elim _ _)

private theorem weight_eval (c : ℝ) (s : Relation y μ) :
    (by classical exact weightedAtoms a (fun _ => c) s) = c := by
  classical
  unfold weightedAtoms
  rw [Fintype.sum_eq_single (0 : Fin 1)
    (fun i h => (h (Subsingleton.elim _ _)).elim)]
  simp [a, atom, eq_r s]

private theorem mass_eval (c : ℝ) :
    (by classical exact ∑ s, weightedAtoms a (fun _ => c) s) = c := by
  classical
  rw [Fintype.sum_eq_single r (fun s h => (h (eq_r s)).elim)]
  exact weight_eval c r

private theorem allowed : ProductAllowed μ τ r.1 := by
  classical
  have hle : Finset.univ.filter (· ≤ (0 : Fin 1)) = {0} := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  have hlt : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  norm_num [ProductAllowed, RankAllowed, first, second, outer, μ, τ, r, hle, hlt, Nat.choose]

private theorem mass_nonneg (s : Relation y μ) :
    (0 : ℝ) ≤ (by classical exact weightedAtoms a (fun _ => 1) s) := by
  rw [weight_eval]
  exact zero_le_one

private theorem marginals (u : Fin 3) (q : Fin 1) :
    (by classical exact ∑ s, if coordinate u s.1 = q then
        weightedAtoms a (fun _ => 1) s else 0) = P (edge τ u) q := by
  classical
  rw [Fintype.sum_eq_single r (fun s h => (h (eq_r s)).elim)]
  have hq : coordinate u r.1 = q := Subsingleton.elim _ _
  simp [hq, weight_eval, P]

private theorem changed :
    ¬ (by classical exact PrunedBlock P τ (weightedAtoms a (fun _ => 0))) := by
  classical
  intro h
  have mass := h.1.2.1
  rw [mass_eval] at mass
  exact zero_ne_one mass


private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Fin k → ℝ) (fun k => Fin k → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law f := ∀ {n d k : ℕ} {y : Fin d → ℝ} {μ : Fin d → ℕ}
    [DecidableEq (Relation y μ)] (P : Assignment n d) (τ : Triangle n)
    (a : Fin k → Relation y μ) (z : Fin k → ℝ)
    (_hnonneg : ∀ r, 0 ≤ weightedAtoms a z r)
    (_htotal : ∑ r, weightedAtoms a z r = 1)
    (_hmarginal : ∀ u q, (∑ r, if coordinate u r.1 = q then weightedAtoms a z r else 0) =
      P (edge τ u) q)
    (_hmask : ∀ s, z s ≠ 0 → ProductAllowed μ τ (a s).1),
    PrunedBlock P τ (weightedAtoms a (f.readout () k z))

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro h
  exact changed (h P τ a (fun _ => 1) mass_nonneg (mass_eval 1) marginals
    (fun _ _ => allowed))

def family : Registration arena (type_of% @prunedBlock_weightedAtoms) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prunedBlock_weightedAtoms, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
    intro h
    exact zero_ne_one (congrFun h 0)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prunedBlock_weightedAtoms) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Turnpike.PrunedTriangleLP.unit
  realizationName := `Reg.D5.S3.Combinatorics.Turnpike.PrunedTriangleLP.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Turnpike.PrunedTriangleLP
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end
end Reg.D5.S3.Combinatorics.Turnpike.PrunedTriangleLP
