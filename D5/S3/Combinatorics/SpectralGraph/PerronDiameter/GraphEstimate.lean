/- GID: D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate
   mirror-E: none(waiver:noncomputational-theorem)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Diam]
   utility: none
   digest: Diameter improvement for sums of nonnegative unit graph distance eigenvectors. -/

/- admission_basis: escape-witness. The positive-diameter proof uses the sum of the products
   of the lower and upper coordinate gaps from CoordinateBounds. The squared graph estimate
   specializes that argument and supplies the square-root-normalized estimate. -/

import D5.S3.Combinatorics.SpectralGraph.PerronDiameter.CoordinateBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A diameter bound for graph distance Perron vectors

Dudarov et al., *On the image of graph distance matrices*, §2.3.
The estimate here uses the square-root normalization of Theorems 10 and 11.
The unnumbered question following those theorems displays division by the vertex count.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate

open Filter
open scoped BigOperators Topology

/-- The explicit diameter improvement, with the singleton value at zero. -/
noncomputable def diameterImprovement (d : ℕ) : ℝ :=
  if d = 0 then Real.sqrt 2 - 1 else Real.sqrt (1 + 1 / (d : ℝ)) - 1

private theorem diameterImprovement_pos (d : ℕ) : 0 < diameterImprovement d := by
  by_cases hd : d = 0
  · simpa [diameterImprovement, hd, sub_pos] using Real.one_lt_sqrt_two
  · have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    rw [diameterImprovement, ite_eq_right hd, sub_pos]
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (one_div_pos.mpr hdR))

private theorem tendsto_diameterImprovement :
    Tendsto diameterImprovement atTop (𝓝 0) := by
  have hinv : Tendsto (fun d : ℕ => 1 / (d : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrad : Tendsto (fun d : ℕ => 1 + 1 / (d : ℝ)) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [add_zero] using hone.add hinv
  have hroot : Tendsto (fun d : ℕ => Real.sqrt (1 + 1 / (d : ℝ))) atTop
      (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.continuousAt.tendsto.comp hrad
  have h : Tendsto (fun d : ℕ => Real.sqrt (1 + 1 / (d : ℝ)) - 1) atTop (𝓝 0) := by
    simpa only [Real.sqrt_one, sub_self] using hroot.sub_const 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  simp [diameterImprovement, Nat.ne_of_gt (Nat.succ_le_iff.mp hd)]

variable {V : Type*}

/-- Shortest-path distances supply the metric inequalities for a connected graph. -/
private theorem distance_bounds [Finite V] (G : SimpleGraph V) (hconn : G.Connected) :
    (∀ i, (G.dist i i : ℝ) = 0) ∧
    (∀ i j, (G.dist i j : ℝ) = G.dist j i) ∧
    (∀ i j k, (G.dist i k : ℝ) ≤ (G.dist i j : ℝ) + G.dist j k) ∧
    (∀ i j, i ≠ j → (1 : ℝ) ≤ G.dist i j) ∧
    (∀ i j, (G.dist i j : ℝ) ≤ G.diam) := by
  let : Nonempty V := hconn.nonempty
  have hfinite := G.connected_iff_ediam_ne_top.mp hconn
  refine ⟨fun i => by simp, fun i j => by rw [G.dist_comm], ?_, ?_, ?_⟩
  · intro i j k
    exact_mod_cast (hconn.dist_triangle (u := i) (v := j) (w := k))
  · intro i j hij
    exact_mod_cast (hconn.pos_dist_of_ne hij : 1 ≤ G.dist i j)
  · intro i j
    exact_mod_cast (G.dist_le_diam hfinite : G.dist i j ≤ G.diam)

private theorem normalized_bound_of_squared_bound {d n : ℕ} {S : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hS : 0 ≤ S)
    (hbound : ((d : ℝ) + 1) * n + d - 1 ≤ 2 * d * S ^ 2) :
    (1 + diameterImprovement d) / Real.sqrt 2 ≤ S / Real.sqrt n := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrad : (0 : ℝ) ≤ 1 + 1 / d := by positivity
  have hbase : (1 + 1 / (d : ℝ)) * n ≤ 2 * S ^ 2 := by
    calc
      (1 + 1 / (d : ℝ)) * n = (((d : ℝ) + 1) * n) / d := by
        field_simp
      _ ≤ 2 * S ^ 2 := (div_le_iff₀ hdR).2 (by nlinarith only [hbound, hd_one])
  rw [diameterImprovement, ite_eq_right hd.ne', ← add_sub_assoc, add_sub_cancel_left,
    ← Real.sqrt_div hrad]
  apply (Real.sqrt_le_left (div_nonneg hS (Real.sqrt_nonneg _))).2
  rw [div_pow, Real.sq_sqrt hnR.le]
  apply (le_div_iff₀ hnR).2
  linarith only [hbase]

variable [Fintype V]

/-- On a connected graph of diameter zero the estimate is an equality. -/
private theorem normalized_eq_of_diam_zero (G : SimpleGraph V) (hconn : G.Connected)
    (hd : G.diam = 0) (v : V → ℝ) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_unit : ∑ i, v i ^ 2 = 1) :
    (1 + diameterImprovement G.diam) / Real.sqrt 2 =
      (∑ i, v i) / Real.sqrt (Fintype.card V) := by
  classical
  let : Nonempty V := hconn.nonempty
  let : Subsingleton V :=
    (G.diam_eq_zero.mp hd).resolve_left (G.connected_iff_ediam_ne_top.mp hconn)
  let : Unique V := uniqueOfSubsingleton (Classical.choice ‹Nonempty V›)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hv_unit ⊢
  have hv_one : v default = 1 := by
    rw [← Real.sqrt_sq (hv_nonneg default), hv_unit, Real.sqrt_one]
  rw [hd, diameterImprovement, ite_eq_left rfl, ← add_sub_assoc, add_sub_cancel_left, hv_one,
    Fintype.card_unique]
  simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]

/-- The strengthened diameter estimate for a nonnegative unit distance eigenvector. -/
theorem distance_eigenvector_sq_sum_lower_bound (G : SimpleGraph V) (hconn : G.Connected)
    (hd : 0 < G.diam) (v : V → ℝ) (lam : ℝ) (hv_nonneg : ∀ i, 0 ≤ v i)
    (hv_unit : ∑ i, v i ^ 2 = 1)
    (heigen : ∀ i, (∑ j, (G.dist i j : ℝ) * v j) = lam * v i) :
    ((G.diam : ℝ) + 1) * (Fintype.card V : ℝ) + G.diam - 1 ≤
      2 * (G.diam : ℝ) * (∑ i, v i) ^ 2 := by
  let : Nontrivial V := G.nontrivial_of_diam_ne_zero hd.ne'
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨hdiag, hsymm, htriangle, hone, hdiam⟩ := distance_bounds G hconn
  exact CoordinateBounds.sq_sum_lower_bound (fun i j => (G.dist i j : ℝ))
    G.diam v lam hcard hdiag hsymm htriangle
    (fun i j hij => ⟨hone i j hij, hdiam i j⟩) hv_nonneg hv_unit heigen

/-- One positive correction tending to zero gives a square-root-normalized lower bound
for all nonnegative unit distance eigenvectors of finite connected graphs, with equality
at diameter zero. -/
theorem distance_eigenvector_positive_vanishing_correction :
    (∀ d, 0 < diameterImprovement d) ∧ Tendsto diameterImprovement atTop (𝓝 0) ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (_hconn : G.Connected)
      (v : V → ℝ) (lam : ℝ) (_hv_nonneg : ∀ i, 0 ≤ v i) (_hv_unit : ∑ i, v i ^ 2 = 1)
      (_heigen : ∀ i, (∑ j, (G.dist i j : ℝ) * v j) = lam * v i),
      let S := ∑ i, v i
      let lower := (1 + diameterImprovement G.diam) / Real.sqrt 2
      let normalized := S / Real.sqrt (Fintype.card V)
      lower ≤ normalized ∧ (G.diam = 0 → lower = normalized) := by
  refine ⟨diameterImprovement_pos, tendsto_diameterImprovement, ?_⟩
  intro V _ G hconn v lam hv_nonneg hv_unit heigen
  dsimp only
  by_cases hd : G.diam = 0
  · have heq := normalized_eq_of_diam_zero G hconn hd v hv_nonneg hv_unit
    exact ⟨heq.le, fun _ => heq⟩
  · let : Nonempty V := hconn.nonempty
    have hd_pos := Nat.pos_of_ne_zero hd
    exact ⟨normalized_bound_of_squared_bound hd_pos Fintype.card_pos
      (Finset.sum_nonneg fun i _ => hv_nonneg i)
      (distance_eigenvector_sq_sum_lower_bound G hconn hd_pos v lam hv_nonneg hv_unit heigen),
      fun h => (hd h).elim⟩

#print axioms distance_eigenvector_sq_sum_lower_bound
#print axioms distance_eigenvector_positive_vanishing_correction

end D5.S3.Combinatorics.SpectralGraph.PerronDiameter.GraphEstimate
