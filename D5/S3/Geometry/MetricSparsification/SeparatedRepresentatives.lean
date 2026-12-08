/- GID: D5/S3/Geometry/MetricSparsification/SeparatedRepresentatives
   generality: G
   mirror-B: D5/B/S3/Geometry/MetricSparsification/SeparatedRepresentatives
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Pi]
   utility: none
   digest: Uniform closed-ball bounds give strictly separated representatives of disjoint finite lists. -/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith

/-! The finite counting argument of Guo–Li–Zhang–Zhu,
arXiv:2611.18311v1, Lemma 2.8. The metric and the points are the actual
ambient ones; no countability or global finiteness of the space is required. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace D5.S3.Geometry.MetricSparsification
variable {X I : Type*} [MetricSpace X] [DecidableEq I]

private def choices (L : I → Finset X) (R : ℝ) (s : Finset I) :
    Finset (∀ i ∈ s, X) := by
  classical
  exact (s.pi L).filter fun f => ∀ i hi j hj, i ≠ j → R < dist (f i hi) (f j hj)

private theorem mem_choices {L : I → Finset X} {R : ℝ} {s : Finset I}
    {f : ∀ i ∈ s, X} : f ∈ choices L R s ↔
      (∀ i hi, f i hi ∈ L i) ∧
      (∀ i hi j hj, i ≠ j → R < dist (f i hi) (f j hj)) := by
  classical
  simp [choices, mem_pi]

private theorem fiber_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (i : I) (z : X) :
    ((choices L R s).filter fun f => ∃ hi : i ∈ s, f i hi = z).card ≤
      (choices L R (s.erase i)).card := by
  classical
  apply card_le_card_of_injOn (fun f j hj => f j (mem_of_mem_erase hj))
  · intro f hf
    have h := (mem_choices.mp (mem_filter.mp hf).1)
    exact mem_choices.mpr ⟨fun j hj => h.1 j _, fun j hj k hk => h.2 j _ k _⟩
  · intro f hf g hg he
    obtain ⟨hi, hfi⟩ := (mem_filter.mp hf).2
    obtain ⟨_, hgi⟩ := (mem_filter.mp hg).2
    funext j hj
    by_cases hji : j = i
    · subst j
      exact hfi.trans hgi.symm
    · exact congrFun (congrFun he j) (mem_erase.mpr ⟨hji, hj⟩)

private theorem conflict_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (hd : Pairwise fun i j => Disjoint (L i) (L j)) (y : X) (N : ℕ)
    (hb : (Metric.closedBall y R).Finite) (hc : (Metric.closedBall y R).ncard ≤ N) :
    (s.sigma fun i => (L i).filter fun z => dist z y ≤ R).card ≤ N := by
  classical
  apply le_trans (card_le_card_of_injOn (fun p : Sigma (fun _ : I => X) => p.2) ?_ ?_)
    (show hb.toFinset.card ≤ N by simpa [← Set.ncard_eq_toFinset_card] using hc)
  · intro p hp
    exact hb.mem_toFinset.mpr (mem_filter.mp (mem_sigma.mp hp).2).2
  · intro p hp q hq he
    have hpL := (mem_filter.mp (mem_sigma.mp hp).2).1
    have hqL := (mem_filter.mp (mem_sigma.mp hq).2).1
    have hi : p.1 = q.1 := by
      by_contra hn
      exact (disjoint_left.mp (hd hn)) hpL (he ▸ hqL)
    cases p
    cases q
    simp_all

private theorem bad_bound (L : I → Finset X) (R : ℝ) (s : Finset I)
    (hd : Pairwise fun i j => Disjoint (L i) (L j)) (N : ℕ) (hN : 0 < N)
    (ih : ∀ i ∈ s, 2 * N * (choices L R (s.erase i)).card ≤ (choices L R s).card)
    (y : X) (hb : (Metric.closedBall y R).Finite)
    (hc : (Metric.closedBall y R).ncard ≤ N) :
    2 * ((choices L R s).filter fun f => ∃ i hi, dist (f i hi) y ≤ R).card ≤
      (choices L R s).card := by
  classical
  let C := s.sigma fun i => (L i).filter fun z => dist z y ≤ R
  let F (p : Sigma (fun _ : I => X)) :=
    (choices L R s).filter fun f => ∃ hi : p.1 ∈ s, f p.1 hi = p.2
  have hsub : ((choices L R s).filter fun f => ∃ i hi, dist (f i hi) y ≤ R) ⊆
      C.biUnion F := by
    intro f hf
    obtain ⟨hgood, i, hi, hdist⟩ := mem_filter.mp hf
    apply mem_biUnion.mpr
    refine ⟨⟨i, f i hi⟩, ?_, ?_⟩
    · exact mem_sigma.mpr ⟨hi, mem_filter.mpr ⟨(mem_choices.mp hgood).1 i hi, hdist⟩⟩
    · exact mem_filter.mpr ⟨hgood, hi, rfl⟩
  have hsum : 2 * N * (∑ p ∈ C, (F p).card) ≤ C.card * (choices L R s).card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ C, (choices L R s).card := by
        apply sum_le_sum
        intro p hp
        exact (Nat.mul_le_mul_left _ (fiber_bound L R s p.1 p.2)).trans
          (ih p.1 (mem_sigma.mp hp).1)
      _ = _ := by simp
  have hconf : C.card ≤ N := conflict_bound L R s hd y N hb hc
  have hbad := (card_le_card hsub).trans card_biUnion_le
  have hmul := Nat.mul_le_mul_left (2 * N) hbad
  have hcap := Nat.mul_le_mul_right (choices L R s).card hconf
  nlinarith

end D5.S3.Geometry.MetricSparsification
