/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/WagnerPlanarMap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/StructuralDecomposition/WagnerPlanarMap
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/StructuralDecomposition/WagnerPlanarMap.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

/-!
# Combinatorial Planar Maps for 3-Connected Wagner-Planar Graphs

Proves that every finite `3`-vertex-connected Wagner-planar simple graph admits a combinatorial
planar map (`SimpleGraph.PlanarMap`), by strong induction on vertex count using Tutte's
contractible edge lemma (`exists_contractEdge_isVertexConnected_three`), cyclic neighbor
separation (`cyclic_separate_or_obstruction`), and planar map leaf/chord insertion.

## Main declarations

* `SimpleGraph.PlanarMap.exists_faceCycle_enum`: every face of a `2`-connected planar map is a
  simple cycle of length at least `3`.
* `SimpleGraph.IsWagnerPlanar.exists_planarMap_of_isVertexConnected_three`: every finite
  `3`-vertex-connected Wagner-planar graph admits a combinatorial `PlanarMap`.
-/

@[expose] public section

namespace SimpleGraph

open Equiv

/-! ### 1. Iterated Chord Insertion Along a Face Arc -/

section AddChordsAlongArc

variable {V : Type*}

end AddChordsAlongArc

/-! ### 2. Simple-Cycle Enumeration of Faces in `2`-Connected Planar Maps -/

section FaceCycleEnum

variable {V : Type*}

/-- Every face of a `2`-vertex-connected finite combinatorial planar map is a simple cycle of
length `m ≥ 3`. -/
theorem PlanarMap.exists_faceCycle_enum [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart) :
    ∃ (m : ℕ), 3 ≤ m ∧ (M.facePerm ^ m) d₀ = d₀ ∧
      (∀ i j : ℕ, i < m → j < m →
        (M.facePerm ^ i) d₀ = (M.facePerm ^ j) d₀ → i = j) ∧
      Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d₀).fst) ∧
      (∀ i : Fin m, G.Adj ((M.facePerm ^ i.1) d₀).fst
        ((M.facePerm ^ ((i.1 + 1) % m)) d₀).fst) ∧
      (∀ d : G.Dart, M.SameFace d₀ d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d₀ = d) := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite V
  let m := Function.minimalPeriod M.facePerm d₀
  have hper_pt : d₀ ∈ Function.periodicPts M.facePerm :=
    M.facePerm.injective.mem_periodicPts d₀
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hper : (M.facePerm ^ m) d₀ = d₀ := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hinj_dart : ∀ i j : ℕ, i < m → j < m →
      (M.facePerm ^ i) d₀ = (M.facePerm ^ j) d₀ → i = j := by
    intro i j hi hj heq
    have hmem : ∀ a b : ℕ, a < b → b < m →
        (M.facePerm ^ a) d₀ = (M.facePerm ^ b) d₀ → False := by
      intro a b hab hbm hEq
      have hba : (M.facePerm ^ (b - a)) d₀ = d₀ := by
        apply (M.facePerm ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
        exact hEq.symm
      have hper_ba : Function.IsPeriodicPt M.facePerm (b - a) d₀ := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
      have hle : m ≤ b - a := hper_ba.minimalPeriod_le (by omega)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hmem i j hlt hj heq).elim
    · rfl
    · exact (hmem j i hgt hi heq.symm).elim
  have hne1 : m ≠ 1 := by
    intro hm1
    have h1 : M.facePerm d₀ = d₀ := by simpa [hm1] using hper
    have hfst : d₀.snd = d₀.fst := by
      rw [← M.facePerm_fst d₀, h1]
    exact d₀.adj.ne' hfst
  have hne2 : m ≠ 2 := by
    intro hm2
    have h2per : M.facePerm (M.facePerm d₀) = d₀ := by
      simpa [hm2, pow_two, Perm.mul_apply] using hper
    have hsymm : M.facePerm d₀ = d₀.symm := by
      apply Dart.ext; apply Prod.ext
      · exact M.facePerm_fst d₀
      · change (M.facePerm d₀).snd = d₀.fst
        rw [← M.facePerm_fst (M.facePerm d₀), h2per]
    have hrot_fix : M.rot d₀.symm = d₀.symm := by
      have hf : M.facePerm d₀ = M.rot d₀.symm := by
        rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
      rw [← hf, hsymm]
    classical
    have hdeg := h2.two_le_degree_of_two d₀.snd
    have hcard_pos : 0 < ((G.neighborFinset d₀.snd).erase d₀.fst).card := by
      have hmem : d₀.fst ∈ G.neighborFinset d₀.snd :=
        (G.mem_neighborFinset d₀.snd d₀.fst).mpr d₀.adj.symm
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    let e : G.Dart := ⟨(d₀.snd, w), hw.2⟩
    have hsc : M.rot.SameCycle d₀.symm e := M.sameCycle_of_fst_eq d₀.symm e rfl
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hfix_pow : ∀ n : ℕ, (M.rot ^ n) d₀.symm = d₀.symm := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hrot_fix]
    rw [hfix_pow k] at hk
    exact hw.1 (congrArg (fun d : G.Dart ↦ d.snd) hk).symm
  have hm3 : 3 ≤ m := by omega
  have hc_inj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.1) d₀).fst) := by
    intro i j hfst
    have hsc : M.SameFace ((M.facePerm ^ i.1) d₀) ((M.facePerm ^ j.1) d₀) :=
      (M.sameFace_symm ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩).trans
        ⟨(j.1 : ℤ), by rw [zpow_natCast]⟩
    have hEq := M.eq_of_sameFace_of_fst_eq h2 hsc hfst
    exact Fin.ext (hinj_dart i.1 j.1 i.2 j.2 hEq)
  have hc_adj : ∀ i : Fin m,
      G.Adj ((M.facePerm ^ i.1) d₀).fst ((M.facePerm ^ ((i.1 + 1) % m)) d₀).fst := by
    intro i
    have hstep : ((M.facePerm ^ i.1) d₀).snd = ((M.facePerm ^ (i.1 + 1)) d₀).fst := by
      rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
    by_cases hlt : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, ← hstep]
      exact ((M.facePerm ^ i.1) d₀).adj
    · have hm_eq : i.1 + 1 = m := by omega
      have h0 : ((M.facePerm ^ ((i.1 + 1) % m)) d₀).fst =
          ((M.facePerm ^ (i.1 + 1)) d₀).fst := by
        rw [hm_eq, Nat.mod_self, pow_zero, Perm.one_apply, hper]
      rw [h0, ← hstep]
      exact ((M.facePerm ^ i.1) d₀).adj
  have hsame : ∀ d : G.Dart,
      M.SameFace d₀ d ↔ ∃ i : Fin m, (M.facePerm ^ i.1) d₀ = d := by
    intro d
    constructor
    · intro hsc
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      refine ⟨⟨n % m, Nat.mod_lt n hm_pos⟩, ?_⟩
      have hmod : ∀ q r : ℕ, (M.facePerm ^ (m * q + r)) d₀ = (M.facePerm ^ r) d₀ := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show m * (q + 1) + r = m + (m * q + r) by ring, pow_add, Perm.mul_apply, ih]
          rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
      have hdiv := hmod (n / m) (n % m)
      rw [Nat.div_add_mod] at hdiv
      exact hdiv.symm
    · rintro ⟨i, rfl⟩
      exact ⟨(i.1 : ℤ), by rw [zpow_natCast]⟩
  exact ⟨m, hm3, hper, hinj_dart, hc_inj, hc_adj, hsame⟩

end FaceCycleEnum

/-! ### 3. Planar Maps for `3`-Connected Wagner-Planar Graphs -/

section WagnerThreeConnected

variable {V W : Type*}

end WagnerThreeConnected

end SimpleGraph
