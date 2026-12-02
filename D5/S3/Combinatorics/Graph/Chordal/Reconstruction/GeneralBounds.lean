/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/GeneralBounds
   generality: G
   mirror-B: none(waiver:covered-by-chordal-banach-exact-strata-and-phase-reversal-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shared general reconstruction bounds for clique and path-power consumers. -/

import D5.S3.Combinatorics.Graph.Chordal.GroupCliqueMetricStrata
import D5.S3.Combinatorics.Graph.Chordal.FiniteHilbertJung
import D5.S3.Combinatorics.Graph.Chordal.L1Geometry.L1Jung
import D5.S3.Combinatorics.Graph.Chordal.ChordalFanLower
import D5.S3.Combinatorics.Graph.Chordal.PairRetention
import D5.S3.Combinatorics.Graph.Chordal.PathPowerRadius
import D5.S3.Combinatorics.Graph.Chordal.HilbertGeometry.HilbertSimplexRadius
import D5.S3.Combinatorics.Graph.Chordal.L1Geometry.L1BalancedRadius

/-! These implementation lemmas are shared by the frozen reconstruction strata and
the general Hilbert and quaternion consumers. The frozen declarations retain their
original names, statements and owners. -/

namespace SimpleGraph
open scoped Pointwise
open GroupCliqueMetricStrata

section Group
variable {V H : Type*} [Group H] [PseudoMetricSpace H]
  [IsIsometricSMul H H] [IsIsometricSMul Hᵐᵒᵖ H] {G : SimpleGraph V}

private theorem clique_five_group_gain_bound [Finite V] (hG : G.IsChordal)
    (hclique : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ 5)
    (g : V → V → H) {ε : ℝ} (hε : 0 ≤ ε)
    (hrev : ∀ x y, G.Adj x y → g y x = (g x y)⁻¹)
    (htri : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      Dist.dist (g x y * g y z) (g x z) ≤ ε) :
    ∃ φ : V → H, ∀ x y, G.Adj x y → Dist.dist (g x y) ((φ x)⁻¹ * φ y) ≤ 3 * ε := by
  obtain ⟨φ, hφ⟩ := GroupCliqueStrata.exists_potential_clique_le_five hG hclique
    (defectBall_normal hε) g hrev (fun x y z hxy hyz hxz => by
      change Dist.dist (g x y * g y z * (g x z)⁻¹) 1 ≤ ε
      simpa using (show Dist.dist (g x y * g y z * (g x z)⁻¹) (g x z * (g x z)⁻¹) ≤ ε by
        rw [dist_mul_right]
        exact htri x y z hxy hyz hxz))
  refine ⟨φ, fun x y h => ?_⟩
  have he := defectBall_word_bound (hφ x y h)
  rw [residual_distance] at he
  exact_mod_cast he
end Group

open MeasureTheory

section L1
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : SimpleGraph V}

private theorem l1_jung_gain_bound [Finite V] (hG : G.IsChordal)
    (m : ℕ) (hm : 1 ≤ m)
    (hclique : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ 2 * m + 2)
    (g : V → V → Lp ℝ 1 μ) (ε : ℝ) (hε : 0 ≤ ε) (hrev : ∀ i j, g j i = -g i j)
    (htri : ∀ i j l, G.Adj i j → G.Adj j l → G.Adj i l →
      ‖g i j + g j l - g i l‖ ≤ ε) :
    ∃ φ : V → Lp ℝ 1 μ, ∀ u v, G.Adj u v →
      ‖g u v - (φ v - φ u)‖ ≤ (2 * (m : ℝ) - 1) * ε := by
  let q : ℝ := 1 - 1 / (2 * (m : ℝ))
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 2 * (m : ℝ) := by linarith
  have hq : 0 ≤ q := by
    dsimp [q]
    rw [sub_nonneg, div_le_iff₀ hpos]
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    have hh := one_div_pos.mpr hpos
    linarith
  obtain ⟨p, hp⟩ := hG.exists_gain_potential_of_finite_center (2 * m + 1) q hq hq1
    (fun s x D hD hs hd => ChordalL1.exists_center_finset_odd m hm s x hD hs hd)
    hclique g ε hε hrev htri
  have he : q / (1 - q) = 2 * (m : ℝ) - 1 := by
    dsimp [q]
    field_simp
    ring
  exact ⟨p, fun a b hab => he ▸ hp a b hab⟩
end L1

private theorem l1_clique_four_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [Nontrivial (Lp ℝ 1 μ)] (C : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
      G.IsChordal → (∀ s : Finset (Fin (n + 1)), G.IsClique (s : Set (Fin (n + 1))) →
        s.card ≤ 4) → ∀ g : Fin (n + 1) → Fin (n + 1) → Lp ℝ 1 μ,
      (∀ a b, g b a = -g a b) →
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c →
        ‖g a b + g b c - g a c‖ ≤ 1) →
      ∃ p : Fin (n + 1) → Lp ℝ 1 μ, ∀ a b, G.Adj a b →
        ‖g a b - (p b - p a)‖ ≤ C) ↔ 1 ≤ C := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨n, G, g, hG, hc, hr, ht, ho⟩ :=
      exists_chordal_clique_three_normed_gain_obstruction (Lp ℝ 1 μ) C hlt
    obtain ⟨p, hp⟩ := h n G hG (fun s hs => (hc s hs).trans (by omega)) g hr (fun a b c _ _ _ => ht a b c)
    obtain ⟨a, b, hab, he⟩ := ho p
    exact (not_lt_of_ge (hp a b hab)) he
  · intro hC n G hG hc g hr ht
    obtain ⟨p, hp⟩ := l1_jung_gain_bound hG 1 (by decide) hc g 1 (by norm_num) hr ht
    exact ⟨p, fun a b hab => (by norm_num at hp; exact hp a b hab : ‖g a b - (p b - p a)‖ ≤ 1).trans hC⟩
end SimpleGraph

namespace SimpleGraph.BanachPathPower

private theorem uniform_doubled_radius_bound {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) {C r : ℝ} (hC : 0 ≤ C)
    (hfit : ∀ n, PairRetention.Upper (pathPower n k) E C)
    (x : Fin k → E) (hd : ∀ a b, ‖x a - x b‖ ≤ 1)
    (hr : ∀ y : E, ∃ a, r ≤ ‖(2 : ℝ) • x a - y‖) :
    r ≤ C := by
  by_contra! hlt
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / (r - C))
  have hC' : 0 ≤ 2 * C / (r - C) := by positivity
  have hMR : 0 < (M : ℝ) := hC'.trans_lt hM
  have hMp : 0 < M := by exact_mod_cast hMR
  let a₀ : Fin k := ⟨0, hk⟩
  let u : Fin k → E := fun a => x a - x a₀
  have hu (a b : Fin k) : ‖u a - u b‖ ≤ 1 := by
    dsimp [u]
    rw [show x a - x a₀ - (x b - x a₀) = x a - x b by abel]
    exact hd a b
  obtain ⟨g, hg, ht, hball⟩ := exists_gain_for_doubled_radius hk hMp u 1
    (fun a => hd a a₀) hu
  obtain ⟨p, hp⟩ := hfit _ g hg ht
  obtain ⟨y, hy⟩ := hball p C hC hp
  obtain ⟨a, ha⟩ := hr (y + (2 : ℝ) • x a₀)
  have he : (2 : ℝ) • x a - (y + (2 : ℝ) • x a₀) = (2 : ℝ) • u a - y := by
    dsimp [u]
    rw [smul_sub]
    abel
  rw [he] at ha
  have hsmall : 2 * C / (M : ℝ) < r - C := by
    apply (div_lt_iff₀ hMR).2
    simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hlt)).1 hM
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfrac : ((k - 1 : ℕ) : ℝ) / k ≤ 1 := by
    exact (div_le_one hkR).2 (by exact_mod_cast Nat.sub_le k 1)
  have herr : 2 * C / (M : ℝ) * ((k - 1 : ℕ) : ℝ) / k ≤ 2 * C / M := by
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) hfrac
  linarith [ha.trans (hy a)]

private theorem uniform_hilbert_lower_bound {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 ≤ C)
    (hfit : ∀ n, PairRetention.Upper (pathPower n k) (EuclideanSpace ℝ (Fin k)) C) :
    Real.sqrt (2 - 2 / (k : ℝ)) ≤ C := by
  obtain ⟨x, hd, hr⟩ := FiniteHilbertJung.exists_diameter_one_simplex k hk
  exact uniform_doubled_radius_bound hk hC hfit x hd hr

private theorem even_l1_pathPower_bound (m : ℕ) (hm : 0 < m) (C : ℝ) :
    (0 ≤ C ∧ ∀ n, PairRetention.Upper (pathPower n (2 * m))
      (PiLp 1 (fun _ : ChordalL1.BalancedCutCoordinate m => ℝ)) C) ↔
      2 - 2 / (2 * (m : ℝ)) ≤ C := by
  have hk : 0 < 2 * m := by omega
  constructor
  · rintro ⟨hC, hfit⟩
    obtain ⟨x, hd, hr⟩ := ChordalL1.exists_balanced_l1_family m hm
    exact uniform_doubled_radius_bound hk hC hfit x hd hr
  · intro hC
    have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    have hbound : (0 : ℝ) ≤ 2 - 2 / (2 * (m : ℝ)) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m)).2
        (show (2 : ℝ) ≤ 2 * (2 * (m : ℝ)) by linarith)
      linarith
    refine ⟨hbound.trans hC, fun n g hr ht => ?_⟩
    obtain ⟨p, hp⟩ := pathPower_banach_upper_bound n (2 * m) hk g 1 zero_le_one hr ht
    refine ⟨p, fun u v huv => (hp u v huv).trans ?_⟩
    simpa [Nat.cast_mul] using hC
end SimpleGraph.BanachPathPower
