/- GID: D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift
   generality: I
   mirror-B: D5/B/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.claim; result=D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.result; claim=D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift.claim
   digest: The literal graph-facet lift excludes a causal single-arc law. -/

import D5.S0.FiniteGeometry.Polytopes.BaumelerTselentisWolfSourceDigraphPolytope
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity

/-! The weak-versus-definite causal correlation question in §6 of Baumeler, Tselentis,
and Wolf, *Graphical Tests of Causality*, arXiv:2511.22552v1, DOI 10.1016/j.jlamp.2026.101133.
A binary conditional law is specified by its probability of output zero and the
complementary probability of output one. Each ordered arc is a public sender–receiver label. -/

namespace D5.S0.FiniteGeometry.Polytopes.BaumelerTselentisWolfCorrelationLift

open Finset
open BaumelerTselentisWolfSourceDigraphPolytope (kefalopodaPolytope)

abbrev Arc (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

abbrev Behavior (n : ℕ) := Bool → Arc n → ℝ

/-- The probability box for the two input-indexed vectors. -/
def ProbabilityBox {n : ℕ} (p : Behavior n) : Prop :=
  ∀ x e, p x e ∈ Set.Icc 0 1

/-- Definition 7, Eq. (37), with a shared probability for each first party. -/
def causal (n : ℕ) : Set (Behavior n) :=
  {p | ProbabilityBox p ∧
    ∃ (weight : Fin n → ℝ) (k : Arc n → ℝ) (l : Behavior n),
      (∀ r, 0 ≤ weight r) ∧ (∑ r, weight r) = 1 ∧
      (∀ e, k e ∈ Set.Icc 0 1) ∧ ProbabilityBox l ∧
      ∀ x e, p x e = weight e.val.2 * k e + (1 - weight e.val.2) * l x e}

/-- A supporting graph inequality with a nonempty tight face of codimension one. -/
def IsGraphFacet {n : ℕ} (w : Arc n → ℝ) (c : ℝ) : Prop :=
  w ≠ 0 ∧
    (∀ y ∈ kefalopodaPolytope n, ∑ e, w e * y e ≤ c) ∧
    let tight := {y ∈ kefalopodaPolytope n | ∑ e, w e * y e = c}
    tight.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ tight).direction + 1 = Fintype.card (Arc n)

/-- Definition 14 in both editions, including the lower-coordinate graph facets. -/
def literallyWeak (n : ℕ) : Set (Behavior n) :=
  {p | ProbabilityBox p ∧
    ∀ (w : Arc n → ℝ) (c : ℝ), IsGraphFacet w c →
      ∀ (φ : Arc n → ℝ), (∀ e, φ e = -1 ∨ φ e = 1) →
        ∑ e, φ e * w e * (p false e - p true e) ≤ c}

/-- The equality asked in Section 6 with the displayed definition of the lift. -/
def claim : Prop :=
  ∀ n : ℕ, 2 ≤ n → causal n = literallyWeak n

private theorem zero_mem_graph (n : ℕ) (hn : 2 ≤ n) :
    (0 : Arc n → ℝ) ∈ kefalopodaPolytope n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun _ => le_rfl, fun _ _ => zero_le_one, fun f hf => ?_⟩
  simp only [Pi.zero_apply, sum_const_zero]
  linarith

private theorem unit_mem_graph {n : ℕ} (hn : 2 ≤ n) (j : Arc n) :
    Pi.single (M := fun _ => ℝ) j (1 : ℝ) ∈ kefalopodaPolytope n := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_cases h : e = j <;> simp [h]
  · intro _ e
    by_cases h : e = j <;> simp [h]
  · intro f hf
    rw [sum_eq_single j.val.2]
    · have hb : Pi.single (M := fun _ => ℝ) j (1 : ℝ) ⟨(f j.val.2, j.val.2), hf j.val.2⟩ ≤ 1 := by
        by_cases h : (⟨(f j.val.2, j.val.2), hf j.val.2⟩ : Arc n) = j <;>
          simp [h]
      linarith
    · intro i _ hi
      apply Pi.single_eq_of_ne
      intro he
      exact hi (congrArg (fun e : Arc n => e.val.2) he)
    · simp

private theorem lower_facet {n : ℕ} (hn : 2 ≤ n) (j : Arc n) :
    IsGraphFacet (Pi.single (M := fun _ => ℝ) j (-1 : ℝ)) 0 := by
  classical
  have heval (y : Arc n → ℝ) : ∑ e, Pi.single (M := fun _ => ℝ) j (-1 : ℝ) e * y e = -y j := by
    rw [sum_eq_single j]
    · simp
    · intro e _ he
      simp [Pi.single_eq_of_ne he]
    · simp
  have hnormal : Pi.single (M := fun _ => ℝ) j (-1 : ℝ) ≠ 0 := by
    intro h
    have hj := congrFun h j
    norm_num at hj
  refine ⟨hnormal, fun y hy => by rw [heval]; exact neg_nonpos.mpr (hy.1 j), ?_⟩
  let tight := {y ∈ kefalopodaPolytope n | ∑ e, Pi.single (M := fun _ => ℝ) j (-1 : ℝ) e * y e = 0}
  change tight.Nonempty ∧ Module.finrank ℝ (affineSpan ℝ tight).direction + 1 = _
  have hzero : 0 ∈ tight := ⟨zero_mem_graph n hn, by simp⟩
  refine ⟨⟨0, hzero⟩, ?_⟩
  let ev : (Arc n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  have hker : (affineSpan ℝ tight).direction = ev.ker := by
    apply le_antisymm
    · rw [← Submodule.toAffineSubspace_direction ev.ker]
      apply AffineSubspace.direction_le
      apply affineSpan_le.mpr
      rintro y ⟨_, hy⟩
      change y j = 0
      rw [heval, neg_eq_zero] at hy
      exact hy
    · intro y hy
      have hyj : y j = 0 := hy
      have hsum : ∑ i, Pi.single (M := fun _ => ℝ) i (y i) = y := by
        ext e
        simp
      rw [← hsum]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i = j
      · subst i
        simp [hyj]
      · have hu : Pi.single (M := fun _ => ℝ) i (1 : ℝ) ∈ tight :=
          ⟨unit_mem_graph hn i, by rw [heval, Pi.single_eq_of_ne (Ne.symm hi), neg_zero]⟩
        have hd : Pi.single (M := fun _ => ℝ) i (1 : ℝ) ∈ (affineSpan ℝ tight).direction :=
          by
            have hd := AffineSubspace.vsub_mem_direction
              (subset_affineSpan ℝ tight hu) (subset_affineSpan ℝ tight hzero)
            simpa using hd
        have hs : y i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) = Pi.single (M := fun _ => ℝ) i (y i) := by
          ext e
          by_cases he : e = i <;> simp [he]
        rw [← hs]
        exact Submodule.smul_mem _ _ hd
  have hrange : ev.range = ⊤ := LinearMap.range_eq_top.mpr (fun a => ⟨Pi.single (M := fun _ => ℝ) j a, by simp [ev]⟩)
  have hdim := ev.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hdim
  rw [hker, Nat.add_comm]
  exact hdim

private theorem single_arc_separates {n : ℕ} (hn : 2 ≤ n) (j : Arc n) :
    ∃ p ∈ causal n, p ∉ literallyWeak n := by
  classical
  let p : Behavior n := fun x e => if x = false ∧ e = j then 1 else 0
  have hp : ProbabilityBox p := by
    intro x e
    by_cases h : x = false ∧ e = j <;> simp [p, h]
  refine ⟨p, ⟨hp, Pi.single (M := fun _ => ℝ) j.val.1 1, 0, p, ?_, by simp, by simp, hp, ?_⟩, ?_⟩
  · intro r
    by_cases h : r = j.val.1 <;> simp [h]
  · intro x e
    by_cases h : x = false ∧ e = j
    · rw [h.2]
      simp [Pi.single_eq_of_ne (Ne.symm j.property)]
    · simp [p, h]
  · intro h
    have bad := h.2 (Pi.single (M := fun _ => ℝ) j (-1 : ℝ)) 0 (lower_facet hn j)
      (fun _ => -1) (fun _ => Or.inl rfl)
    rw [sum_eq_single j] at bad
    · norm_num [p] at bad
    · intro e _ he
      simp [Pi.single_eq_of_ne he]
    · simp

theorem result : ¬ claim := by
  intro h
  let j : Arc 2 := ⟨(0, 1), by decide⟩
  obtain ⟨p, hp, hn⟩ := single_arc_separates (n := 2) le_rfl j
  exact hn (h 2 le_rfl ▸ hp)
