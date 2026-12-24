/- GID: D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp quadratic coefficient of six-adjacency excess. -/

module

public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.UpperBound
public import D5.S3.Combinatorics.Graph.Distances.SixAdjacency.GraphPacking
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sharp quadratic coefficient of six-adjacency excess

admission_basis: escape-witness. The limit consumes `E6_lower` at a depth
chosen for the desired accuracy. Its graph witness retains the transverse
blocks of `depthPackingOn`. `keptOldPacking_finite_bound` counts those blocks,
and `adim_excess_lower_bound` uses the tight apex pairs to force them into
every join generator. The deficit in the quadratic coefficient tends to zero
with depth, while the linear loss is controlled by increasing the budget.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

namespace D5.S3.Combinatorics.Graph.Distances.SixAdjacency

open BlockGraph Packing

/-- The natural excess, read from the two finite adjacency dimensions. -/
noncomputable def excessSix {V : Type} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  (adim (joinOne H) 6).toNat - (adim H 6).toNat

/-- Excesses of finite positive-order graphs with a feasible one-vertex join
and base dimension at most the budget. -/
def excessValuesSix (s : ℕ) : Set ℝ :=
  {x | ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (eq : DecidableEq V)
      (H : SimpleGraph V) (adj : DecidableRel H.Adj),
    letI := eq
    letI := adj
    (∃ T, Generator (joinOne H) 6 T) ∧ adim H 6 ≤ (s : ℕ∞) ∧
      x = (excessSix H : ℝ)}

/-- Extremal six-adjacency-dimension excess under a base-dimension budget. -/
noncomputable def E6 (s : ℕ) : ℝ := sSup (excessValuesSix s)

private theorem excessValuesSix_upper (s : ℕ) {x : ℝ} (hx : x ∈ excessValuesSix s) :
    x ≤ (s : ℝ) ^ 2 / 12 + 10 * s + 6 := by
  obtain ⟨V, finite, _, eq, H, adj, feasible, budget, rfl⟩ := hx
  let := finite
  let := eq
  let := adj
  obtain ⟨a, b, ha, hb, hsize⟩ := adim_join_six_size H feasible
  have has : a ≤ s := ENat.natCast_le_natCast.mp (ha ▸ budget)
  have hsub : b - a ≤ a.choose 2 / 6 + 10 * a + 6 := by omega
  have hsubR : ((b - a : ℕ) : ℝ) ≤ ((a.choose 2 / 6 : ℕ) : ℝ) + 10 * a + 6 := by
    exact_mod_cast hsub
  have hdiv : ((a.choose 2 / 6 : ℕ) : ℝ) * 6 ≤ (a.choose 2 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a.choose 2) 6
  rw [Nat.cast_choose_two] at hdiv
  have hasR : (a : ℝ) ≤ s := by exact_mod_cast has
  have hsq : (a : ℝ)^2 ≤ (s : ℝ) ^ 2 := by gcongr
  unfold excessSix
  rw [ha, hb, ENat.toNat_natCast, ENat.toNat_natCast]
  nlinarith [show 0 ≤ (a : ℝ) by positivity]

private theorem excessValuesSix_nonempty {s : ℕ} (hs : 9 ≤ s) :
    (excessValuesSix s).Nonempty := by
  classical
  let P := depthPackingOn (Old (Fin 1)) 0
  let : Fintype P.Index := P.finite
  have hc : 9 * Fintype.card (Fin 1) ≤ s := by simpa using hs
  obtain ⟨H, adj, feasible, budget, _⟩ :=
    packed_graph_for_budget P.blocks P.card_blocks (oldPacking_for_depth (Fin 1) 0) hc
  let := adj
  exact ⟨(excessSix H : ℝ), _, inferInstance, inferInstance, _, H, adj,
    feasible, budget, rfl⟩

theorem E6_upper {s : ℕ} (hs : 9 ≤ s) :
    E6 s ≤ (s : ℝ) ^ 2 / 12 + 10 * s + 6 :=
  csSup_le (excessValuesSix_nonempty hs) (fun _ hx => excessValuesSix_upper s hx)

private theorem choose_two_budget_lower {s n : ℕ} (hn : n ≤ s) (hs : s ≤ n + 8) :
    ((n.choose 2 : ℕ) : ℝ) ≥ ((s : ℝ) ^ 2 - 17 * s) / 2 := by
  have hnR : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hsR : (s : ℝ) ≤ n + 8 := by exact_mod_cast hs
  have hgap : ((s : ℝ) - n) * ((s : ℝ) + n) ≤ 8 * (2 * (s : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  rw [Nat.cast_choose_two]
  nlinarith

theorem E6_lower (d : ℕ) {s : ℕ} (hs : 9 ≤ s) :
    (1 / 12 - 1 / (12 * (4 : ℝ)^d)) * (s : ℝ) ^ 2 - (6 + 2 * (d : ℝ)) * s ≤ E6 s := by
  classical
  let m := s / 9
  let n := 9 * m
  have hm : 0 < m := Nat.div_pos hs (by decide)
  have hn : n ≤ s := Nat.mul_div_le s 9
  have hns : s ≤ n + 8 := by
    have hmod := Nat.mod_lt s (by decide : 0 < 9)
    have hsum := Nat.mod_add_div s 9
    dsimp [n, m]
    omega
  let ι := Fin m
  let P := depthPackingOn (Old ι) d
  let : Fintype P.Index := P.finite
  let kept := restrictBlocks P.blocks
  let β := ↥(transverseBlocks P.blocks)
  let : Nonempty (Vertex ι β) := ⟨Sum.inl (⟨0, hm⟩, (0, 0))⟩
  have hcard (b : β) : (kept b).card = 4 := P.card_blocks b
  have htrans := restrictBlocks_transversal P.blocks
  have hpack := restrictBlocks_packing P.blocks (oldPacking_for_depth ι d)
  let H := base kept
  have hgen : ∃ T, Generator (joinOne H) 6 T :=
    ⟨Finset.univ, join_univ_generator kept hcard htrans hpack⟩
  have hncard : 9 * Fintype.card ι = n := by simp [ι, n]
  have hbudget : adim H 6 ≤ (s : ℕ∞) := by
    have h := base_adim_le kept hcard htrans hpack
    rw [hncard] at h
    exact h.trans (ENat.natCast_le_natCast.mpr hn)
  have hplus := adim_excess_lower_bound kept hcard htrans hpack
  change adim H 6 + ((Fintype.card β + 1 : ℕ) : ℕ∞) ≤ adim (joinOne H) 6 at hplus
  have hkept : (transverseBlocks P.blocks).card ≤ excessSix H := by
    obtain ⟨a, b, ha, hb, _⟩ := adim_join_six_size H hgen
    rw [ha, hb, ← Nat.cast_add, ENat.natCast_le_natCast] at hplus
    have hβ : Fintype.card β = (transverseBlocks P.blocks).card := Fintype.card_coe _
    unfold excessSix
    rw [ha, hb, ENat.toNat_natCast, ENat.toNat_natCast]
    omega
  have hmem : (excessSix H : ℝ) ∈ excessValuesSix s :=
    ⟨_, inferInstance, inferInstance, _, H, inferInstance, hgen, hbudget, rfl⟩
  have hsup : (excessSix H : ℝ) ≤ E6 s :=
    le_csSup ⟨_, fun _ hx => excessValuesSix_upper s hx⟩ hmem
  have hkeptR : ((transverseBlocks P.blocks).card : ℝ) ≤ E6 s :=
    (show ((transverseBlocks P.blocks).card : ℝ) ≤ (excessSix H : ℝ) by
      exact_mod_cast hkept).trans hsup
  have hpacking := keptOldPacking_finite_bound ι d
  change (((9 * Fintype.card ι).choose 2 : ℕ) : ℚ) ≤
    6 * ((transverseBlocks P.blocks).card : ℚ) + 216 * (Fintype.card ι : ℚ) +
      7 * (d : ℚ) * (9 * (Fintype.card ι : ℚ)) +
      (9 * (Fintype.card ι : ℚ))^2 / (2 * (4 : ℚ)^d) at hpacking
  have hmcard : Fintype.card ι = m := by simp [ι]
  rw [hncard, hmcard] at hpacking
  have hpackingR := Rat.cast_le (K := ℝ).mpr hpacking
  push_cast at hpackingR
  have hnR : (n : ℝ) = 9 * (m : ℝ) := by simp [n]
  rw [← hnR] at hpackingR
  have hnle : (n : ℝ) ≤ s := by exact_mod_cast hn
  have hsq : (n : ℝ)^2 ≤ (s : ℝ) ^ 2 := by gcongr
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * (4 : ℝ)^d)
  have hlinear := mul_le_mul_of_nonneg_left hnle (by positivity : 0 ≤ 24 + 7 * (d : ℝ))
  have hchoose := choose_two_budget_lower hn hns
  have hnormalize :
      (1 / 12 - 1 / (12 * (4 : ℝ)^d)) * (s : ℝ) ^ 2 =
      (s : ℝ) ^ 2 / 12 - ((s : ℝ) ^ 2 / (2 * (4 : ℝ)^d)) / 6 := by
    field_simp
    ring
  rw [hnormalize]
  nlinarith only [hpackingR, hnR, hchoose, hdiv, hlinear, hkeptR,
    mul_nonneg (by positivity : 0 ≤ (d : ℝ)) (by positivity : 0 ≤ (s : ℝ)),
    show 0 ≤ (s : ℝ) by positivity]

private theorem tendsto_packing_deficit :
    Tendsto (fun d : ℕ => (1 : ℝ) / (12 * 4^d)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun d : ℕ => (4 : ℝ)^d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hinv := tendsto_inv_atTop_zero.comp hpow
  convert hinv.const_mul (1 / 12 : ℝ) using 1
  · ext d
    change (1 : ℝ) / (12 * 4^d) = (1 / 12) * (4^d)⁻¹
    field_simp
  · simp

theorem tendsto_E6_div_sq :
    Tendsto (fun s : ℕ => E6 s / (s : ℝ) ^ 2) atTop (𝓝 (1 / 12 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    let δ : ℝ := (1 / 12 - l) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨d, hd⟩ := eventually_atTop.1 ((tendsto_order.1 tendsto_packing_deficit).2 δ hδ)
    have hdepth : (1 : ℝ) / (12 * 4^d) < δ := hd d le_rfl
    obtain ⟨N, hN⟩ := exists_nat_gt ((6 + 2 * (d : ℝ)) / δ)
    refine eventually_atTop.2 ⟨max 9 N, fun s hs => ?_⟩
    have h9 : 9 ≤ s := (le_max_left _ _).trans hs
    have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hNs : (N : ℝ) ≤ s := by exact_mod_cast (le_max_right 9 N).trans hs
    have hlinear : 6 + 2 * (d : ℝ) < δ * s := by
      have h := (div_lt_iff₀ hδ).mp (hN.trans_le hNs)
      simpa [mul_comm] using h
    apply (lt_div_iff₀ (sq_pos_of_pos hspos)).2
    refine lt_of_lt_of_le ?_ (E6_lower d h9)
    have hquad := mul_lt_mul_of_pos_right hdepth (sq_pos_of_pos hspos)
    have hlin := mul_lt_mul_of_pos_right hlinear hspos
    dsimp [δ] at hquad hlin
    nlinarith only [hquad, hlin]
  · intro u hu
    have hgap : 0 < u - (1 / 12 : ℝ) := sub_pos.mpr hu
    obtain ⟨N, hN⟩ := exists_nat_gt (16 / (u - (1 / 12 : ℝ)))
    refine eventually_atTop.2 ⟨max 9 N, fun s hs => ?_⟩
    have h9 : 9 ≤ s := (le_max_left _ _).trans hs
    have hsone : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hspos : 0 < (s : ℝ) := by linarith
    have hNs : (N : ℝ) ≤ s := by exact_mod_cast (le_max_right 9 N).trans hs
    have hlinear : 16 < (u - 1 / 12) * (s : ℝ) := by
      have h := (div_lt_iff₀ hgap).mp (hN.trans_le hNs)
      simpa [mul_comm] using h
    apply (div_lt_iff₀ (sq_pos_of_pos hspos)).2
    refine lt_of_le_of_lt (E6_upper h9) ?_
    have hquad := mul_lt_mul_of_pos_right hlinear hspos
    nlinarith only [hsone, hquad]

end D5.S3.Combinatorics.Graph.Distances.SixAdjacency
