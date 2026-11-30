/- GID: D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.claim; result=D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.result; claim=D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.claim
   digest: Paths refute the printed lower bound for the Perron coordinate mean. -/

/- admission_basis: open-problem-resolution, Dudarov et al., On the image of graph distance
   matrices, §2.3, unnumbered question after Theorem 11 (#36585).
   The printed denominator is n. The neighboring theorems use sqrt(n).
   The Perron construction uses Matrix.perron_root_eq_positive_eigenvalue
   and Matrix.eigenvalue_abs_le_perron_root.
-/

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.Real.Sqrt
import D5.S3.Combinatorics.Graph.PerronFrobenius.MCMCSupplier.LinearAlgebra.Matrix.PerronFrobenius.Dominance

/-! The literal printed normalization in Dudarov et al., §2.3. -/

set_option autoImplicit false

noncomputable section

open Matrix Filter
open scoped BigOperators ENNReal Topology

namespace D5.S3.Combinatorics.SpectralGraph.PerronDiameter.PrintedNormalization

/-- The native shortest-path distance matrix. -/
def distanceMatrix {V : Type} (G : SimpleGraph V) : Matrix V V ℝ :=
  fun i j => (G.dist i j : ℝ)

/-- Nonnegative Euclidean unit eigenvector at the actual spectral radius. -/
def IsUnitPerron {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℝ) (v : V → ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, 0 ≤ v i) ∧ (∑ i, v i ^ 2) = 1 ∧
    distanceMatrix G *ᵥ v = r • v ∧
    spectralRadius ℂ ((distanceMatrix G).map (algebraMap ℝ ℂ)) = ENNReal.ofReal r

private theorem distance_irreducible {V : Type} [Nontrivial V]
    {G : SimpleGraph V} (hc : G.Connected) : (distanceMatrix G).IsIrreducible := by
  have hpos : ∀ i j : V, i ≠ j → 0 < distanceMatrix G i j := by
    intro i j hij
    exact Nat.cast_pos.mpr (hc.pos_dist_of_ne hij)
  refine ⟨fun i j => by unfold distanceMatrix; positivity, ?_⟩
  let : Quiver V := Matrix.toQuiver (distanceMatrix G)
  have hsc : Quiver.IsStronglyConnected V := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact ⟨Quiver.Path.nil⟩
    · exact ⟨Quiver.Hom.toPath (PLift.up (hpos i j hij) : i ⟶ j)⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne V
  exact hsc.isSStronglyConnected_of_hom (i₀ := i) (j₀ := j) (PLift.up (hpos i j hij))

/-- In particular, each path of at least two vertices has a strictly positive unit Perron vector. -/
private theorem exists_unit_perron {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hc : G.Connected) :
    ∃ r v, IsUnitPerron G r v ∧ (∀ i, 0 < v i) := by
  classical
  have hirr := distance_irreducible hc
  obtain ⟨r, w, hr, hw, he, hroot⟩ := Matrix.perron_root_eq_positive_eigenvalue hirr hirr.nonneg
  let c := Real.sqrt (∑ i, w i ^ 2)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (Finset.sum_pos (fun i _ => sq_pos_of_pos (hw i)) Finset.univ_nonempty)
  have hcsq : c ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let v : V → ℝ := c⁻¹ • w
  have hv : ∀ i, 0 < v i := fun i => mul_pos (inv_pos.mpr hcpos) (hw i)
  have hunit : ∑ i, v i ^ 2 = 1 := by
    calc
      _ = c⁻¹ ^ 2 * ∑ i, w i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [v, Pi.smul_apply, smul_eq_mul, mul_pow]
      _ = 1 := by rw [← hcsq]; field_simp
  have hEig : distanceMatrix G *ᵥ v = r • v := by
    dsimp only [v]
    rw [Matrix.mulVec_smul, he, smul_comm]
  let z : V → ℂ := fun i => (v i : ℂ)
  have zn : z ≠ 0 := by
    intro hz
    obtain ⟨i⟩ := (inferInstance : Nonempty V)
    have hzero : (v i : ℂ) = 0 := congrFun hz i
    exact (hv i).ne' (by exact_mod_cast hzero)
  have ze : (distanceMatrix G).map (algebraMap ℝ ℂ) *ᵥ z = (r : ℂ) • z := by
    ext i
    have hh : (distanceMatrix G *ᵥ v) i = r * v i := by simpa using congrFun hEig i
    simpa [z, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] using
      congrArg (fun a : ℝ => (a : ℂ)) hh
  have hm := Matrix.mem_spectrum_of_eigenvalue zn ze
  refine ⟨r, v, ⟨hr.le, fun i => (hv i).le, hunit, hEig, ?_⟩, hv⟩
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    have hb := Matrix.eigenvalue_abs_le_perron_root hirr hirr.nonneg hμ
    rw [hroot] at hb
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hb
  · have hl : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
      simp [Complex.nnnorm_real, Real.nnnorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
    rw [← hl]
    exact le_iSup_of_le (r : ℂ) (le_iSup_of_le hm le_rfl)

private theorem path_walk_index_le {n : ℕ} {i j : Fin n}
    (w : (SimpleGraph.pathGraph n).Walk i j) : j.val ≤ i.val + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hadj := SimpleGraph.pathGraph_adj.mp h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem path_diam_lower (n : ℕ) : n + 1 ≤ (SimpleGraph.pathGraph (n + 2)).diam := by
  let G := SimpleGraph.pathGraph (n + 2)
  have hc : G.Connected := SimpleGraph.connected_pathGraph_add_one (n + 1)
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (0 : Fin (n + 2)) (Fin.last (n + 1))
  have hlen := path_walk_index_le w
  have hdist : n + 1 ≤ G.dist 0 (Fin.last (n + 1)) := by
    simpa [hw] using hlen
  exact hdist.trans (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc))

/-- Cauchy–Schwarz bounds the printed coordinate mean by the reciprocal square root of order. -/
private theorem sum_le_sqrt_card {V : Type} [Fintype V] (v : V → ℝ)
    (hunit : ∑ i, v i ^ 2 = 1) :
    ∑ i, v i ≤ Real.sqrt (Fintype.card V : ℝ) := by
  simpa [hunit] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (fun _ => (1 : ℝ))

/-- The printed display for all graphs of positive diameter. -/
def claim : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → 1 ≤ G.diam → ∀ (r : ℝ) (v : V → ℝ), IsUnitPerron G r v →
        (1 + f G.diam) / Real.sqrt 2 ≤ (∑ i, v i) / (Fintype.card V : ℝ)

/-- No real-valued diameter correction tending to zero satisfies the printed bound. -/
theorem result : ¬ claim := by
  rintro ⟨f, hf, hbound⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).1 (-1 / 2) (by norm_num))
  let n := max N 16
  let G := SimpleGraph.pathGraph (n + 2)
  have hc : G.Connected := SimpleGraph.connected_pathGraph_add_one (n + 1)
  have hdiam : n + 1 ≤ G.diam := path_diam_lower n
  have hn : N ≤ n := le_max_left _ _
  have hsize : 16 ≤ n := le_max_right _ _
  have hd : 1 ≤ G.diam := by omega
  have hfdiam := hN G.diam (by omega)
  obtain ⟨r, v, hp, _⟩ := exists_unit_perron hc
  have hsum := sum_le_sqrt_card v hp.2.2.1
  have hnreal : (16 : ℝ) ≤ (Fintype.card (Fin (n + 2)) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 16 ≤ n + 2 by omega)
  have hcardpos : (0 : ℝ) < (Fintype.card (Fin (n + 2)) : ℝ) := by linarith
  have h4 : (4 : ℝ) ≤ Real.sqrt (Fintype.card (Fin (n + 2)) : ℝ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq := Real.sq_sqrt hcardpos.le
  have hprod := mul_nonneg (Real.sqrt_nonneg (Fintype.card (Fin (n + 2)) : ℝ)) (sub_nonneg.mpr h4)
  have hupper : (∑ i, v i) / (Fintype.card (Fin (n + 2)) : ℝ) ≤ 1 / 4 := by
    apply (div_le_iff₀ hcardpos).2
    nlinarith [hsum, hprod, hsq]
  have hclaimed := (hbound (Fin (n + 2)) G hc hd r v hp).trans hupper
  have hstrict : (1 / 4 : ℝ) < (1 + f G.diam) / Real.sqrt 2 := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).2
    have hroot : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  exact (not_lt_of_ge hclaimed) hstrict

#print axioms result

end D5.S3.Combinatorics.SpectralGraph.PerronDiameter.PrintedNormalization
