import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.MetricSparsification.SeparatedRepresentatives
import Reg.Support.DependentFamily
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.MetricSparsification
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.MetricSparsification.SeparatedRepresentatives
noncomputable section
universe u v

structure Parameters where
  X : Type u
  metric : MetricSpace X
  I : Type v
  finiteI : Finite I
  R : ℝ
  N : ℕ
  L : I → Finset X

def signature : Signature where
  Params := Parameters.{u,v}
  State p := p.X × p.X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p q => @dist p.X p.metric.toPseudoMetricSpace.toDist q.1 q.2)
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law obs := ∀ p : Parameters,
    letI := p.metric
    letI := p.finiteI
    0 ≤ p.R → 1 ≤ p.N →
    (∀ x : p.X, (Metric.closedBall x p.R).Finite ∧
      (Metric.closedBall x p.R).ncard ≤ p.N) →
    Pairwise (fun i j => Disjoint (p.L i) (p.L j)) →
    (∀ i, 4 * p.N ≤ (p.L i).card) →
    ∃ y : p.I → p.X, (∀ i, y i ∈ p.L i) ∧
      ∀ i j, i ≠ j → p.R < obs.readout () p (y i, y j)

example : arena.Law actual := by
  intro p
  letI := p.metric
  letI := p.finiteI
  intro hR hN hb hd hs
  exact exists_separated_representatives p.R hR p.N hN hb p.L hd hs

private def testLists (b : Bool) : Finset ℤ :=
  if b then {4, 5, 6, 7} else {0, 1, 2, 3}

example : ∃ y : Bool → ℤ, (∀ b, y b ∈ testLists b) ∧
    ∀ i j, i ≠ j → (0 : ℝ) < dist (y i) (y j) := by
  apply exists_separated_representatives 0 (by norm_num) 1 (by norm_num)
  · intro x
    simp only [Metric.closedBall_zero]
    exact ⟨Set.finite_singleton x, by simp⟩
  · intro i j hij
    cases i <;> cases j <;> norm_num [testLists] at *
  · intro i
    cases i <;> norm_num [testLists]

example : ¬ ∃ y : Fin 5 → ℤ, (∀ i, y i ∈ ({0, 1, 2, 3} : Finset ℤ)) ∧
    ∀ i j, i ≠ j → (0 : ℝ) < dist (y i) (y j) := by
  rintro ⟨y, hm, hs⟩
  have hinj : Function.Injective y := by
    intro i j he
    by_contra hij
    have hh := hs i j hij
    simp [he] at hh
  have hc := Finset.card_le_card_of_injOn y
    (show Set.MapsTo y (Finset.univ : Finset (Fin 5)) ({0, 1, 2, 3} : Finset ℤ) from
      fun i _ => hm i) (hinj.injOn)
  norm_num at hc

end
end Reg.D5.S3.Geometry.MetricSparsification.SeparatedRepresentatives
