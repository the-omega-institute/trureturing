/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/BanachFiniteHeightStrictSubFour
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Strict finite-height Banach reconstruction bounds and weighted periodic bands. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.BreadthFirstSites
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPredecessors
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.SingleCohort
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.PeriodicBandRealization
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.PeriodicBandAsymptotics
import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeL1Separator

/-! # Strict finite-height Banach reconstruction -/

compile_only_with_mathlib

namespace SimpleGraph

open ChordalResidualExtension (Skew Triangle holonomy)
open FiniteHeightBanach (exists_connected_cohort_potential)

variable {V I E : Type*} [Finite V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : SimpleGraph V} {T : SimpleGraph I} {K : I → Set V}

private theorem clique_tree_cohort_potential (hG : G.IsChordal) (hK : IsCliqueTree T G K)
    (r : I) {h : ℕ} (hh : ∀ b, T.dist r b ≤ h)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x : ℝ, x ≤ 2 * ((3 / 2 : ℝ) ^ h - 1) →
      x ≤ 3 * ((3 : ℝ) ^ ((h : ℝ) / 3) - 1) → x ≤ B) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 - 1 / (1 + 2 * B) := by
  classical
  have hdepth (i : I) : (RootedAncestors.ofTree hK.isTree r).depth i ≤ h := by
    change (CliqueTreeGroupSeparator.route hK.isTree r i).length ≤ h
    rw [CliqueTreeL1Separator.path_length hK.isTree (CliqueTreeGroupSeparator.route_path ..)]
    exact hh i
  have hcomp (c : G.ConnectedComponent) :
      ∃ u : c → E, ∀ x y, c.toSimpleGraph.Adj x y →
        ‖g x.val y.val + u x - u y‖ ≤ 4 - 1 / (1 + 2 * B) := by
    letI := Fintype.ofFinite c
    obtain ⟨o, F, w, H⟩ := FiniteHeight.exists_cohort_weights hK r c.connected_toSimpleGraph hdepth
    apply exists_connected_cohort_potential (hG.induce c.supp) c.connected_toSimpleGraph o
      (fun x => FiniteHeight.birthBag hK r x.val) (fun x y => g x.val y.val)
      (fun x y => hg x.val y.val) (fun x y z h => ht x.val y.val z.val h)
      w H.valid (fun x => (F x : ℝ)) B hB
    · exact fun x => ⟨by positivity, hb _ (H.three_halves x) (H.cube_root_three x)⟩
    · intro x hx
      exact_mod_cast H.base x hx
    · exact fun x y hx hy hxy => ⟨H.same_pred x y hx hy hxy, H.same_weights x y hx hy hxy⟩
    · exact fun _ _ hx hy => H.selected hx hy
  choose u hu using hcomp
  let p (x : V) := u (G.connectedComponentMk x) ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  have p_eq (x : V) (c : G.ConnectedComponent) (hx : G.connectedComponentMk x = c) :
      p x = u c ⟨x, hx⟩ := by subst c; rfl
  refine ⟨p, fun x y hxy => ?_⟩
  have hy := ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm
  rw [p_eq y _ hy]
  exact hu (G.connectedComponentMk x) ⟨x, rfl⟩ ⟨y, hy⟩ hxy

/-- The universal height bound obtained from the cohort count with base three halves. -/
theorem banach_finite_height_le_sub_four_three_halves (hG : G.IsChordal)
    (hK : IsCliqueTree T G K) (r : I) {h : ℕ} (hh : ∀ b, T.dist r b ≤ h)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤
      4 - 1 / (4 * (3 / 2 : ℝ) ^ h - 3) := by
  let B := 2 * ((3 / 2 : ℝ) ^ h - 1)
  have hB : 0 ≤ B := by
    dsimp [B]
    have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    linarith
  have he : 1 + 2 * B = 4 * (3 / 2 : ℝ) ^ h - 3 := by dsimp [B]; ring
  rw [← he]
  exact clique_tree_cohort_potential hG hK r hh g hg ht B hB (fun _ ha _ => ha)

/-- The universal height bound obtained from the cohort count with base the cube root of three. -/
theorem banach_finite_height_le_sub_four_cube_root_three (hG : G.IsChordal)
    (hK : IsCliqueTree T G K) (r : I) {h : ℕ} (hh : ∀ b, T.dist r b ≤ h)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤
      4 - 1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5) := by
  let B := 3 * ((3 : ℝ) ^ ((h : ℝ) / 3) - 1)
  have hB : 0 ≤ B := by
    dsimp [B]
    have : (1 : ℝ) ≤ (3 : ℝ) ^ ((h : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have he : 1 + 2 * B = 6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5 := by dsimp [B]; ring
  rw [← he]
  exact clique_tree_cohort_potential hG hK r hh g hg ht B hB (fun _ _ hb => hb)

/-- The larger of the two uniform gaps gives one strictly sub-four cap. -/
theorem banach_finite_height_strict_lt_four (hG : G.IsChordal)
    (hK : IsCliqueTree T G K) (r : I) {h : ℕ} (hh : ∀ b, T.dist r b ≤ h)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    let a := 1 / (4 * (3 / 2 : ℝ) ^ h - 3)
    let b := 1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)
    4 - max a b < 4 ∧
      ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 - max a b := by
  dsimp only
  constructor
  · have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    have ha : 0 < 1 / (4 * (3 / 2 : ℝ) ^ h - 3) := one_div_pos.mpr (by linarith)
    linarith [ha.trans_le (le_max_left _ (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)))]
  · rcases le_total (1 / (4 * (3 / 2 : ℝ) ^ h - 3))
        (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)) with ha | hb
    · rw [max_eq_right ha]
      exact banach_finite_height_le_sub_four_cube_root_three hG hK r hh g hg ht
    · rw [max_eq_left hb]
      exact banach_finite_height_le_sub_four_three_halves hG hK r hh g hg ht

/-- A separator contained in one earlier birth cohort permits cap two at any height. -/
theorem banach_single_cohort_retention_le_two (hK : IsCliqueTree T G K) (r : I)
    (hcohort : ∀ b x y, x ∈ K b → y ∈ K b → FiniteHeight.birthBag hK r x ≠ b →
      FiniteHeight.birthBag hK r y ≠ b → FiniteHeight.birthBag hK r x = FiniteHeight.birthBag hK r y)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 2 :=
  FiniteHeight.single_cohort_potential hK r hcohort g hg ht

open FiniteHeightBanach (weightedPeriodicBandRatio)

/-- A finite unit-curl obstruction at height at most `h`. -/
def BanachHeightObstruction (h : ℕ) (θ : ℝ) (finiteTarget : Bool := false) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsChordal ∧
    (∃ (I : Type) (T : SimpleGraph I) (K : I → Set V) (r : I),
      IsCliqueTree T G K ∧ ∀ i, T.dist r i ≤ h) ∧
    ∃ (E : Type) (N : NormedAddCommGroup E) (S : @NormedSpace ℝ E _ N.toSeminormedAddCommGroup),
      letI := N
      letI := S
      ∃ (_ : CompleteSpace E) (g : V → V → E),
        (finiteTarget = true → FiniteDimensional ℝ E) ∧ Skew g ∧
        (∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1) ∧
        ∀ u : V → E, ∃ i j, G.Adj i j ∧ θ < ‖g i j + u i - u j‖

/-- The universal height coefficient, with zero included for graphs without edges. -/
noncomputable def banachFiniteHeightCoefficient (h : ℕ) : ℝ :=
  sSup {θ | θ = 0 ∨ BanachHeightObstruction h θ}

private theorem heightObstruction_le {h : ℕ} {θ : ℝ} (H : BanachHeightObstruction h θ) :
    θ ≤ 4 - max (1 / (4 * (3 / 2 : ℝ) ^ h - 3)) (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)) := by
  obtain ⟨V, fin, G, hG, ⟨I, T, K, r, hK, hh⟩, E, N, S, H⟩ := H
  letI := fin
  letI := N
  letI := S
  obtain ⟨_, g, _, hg, ht, hobs⟩ := H
  obtain ⟨_, u, hu⟩ := banach_finite_height_strict_lt_four hG hK r hh g hg ht
  obtain ⟨i, j, hij, hg⟩ := hobs u
  exact (hg.trans_le (hu i j hij)).le

private theorem heightCoefficientBound_nonneg (h : ℕ) :
    0 ≤ 4 - max (1 / (4 * (3 / 2 : ℝ) ^ h - 3))
      (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)) := by
  have h₁ : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have h₂ : (1 : ℝ) ≤ (3 : ℝ) ^ ((h : ℝ) / 3) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have ha : (4 : ℝ) * (3 / 2 : ℝ) ^ h - 3 ≥ 1 := by linarith
  have hb : (6 : ℝ) * (3 : ℝ) ^ ((h : ℝ) / 3) - 5 ≥ 1 := by linarith
  have ha' := (div_le_one (by linarith : 0 < (4 : ℝ) * (3 / 2 : ℝ) ^ h - 3)).mpr ha
  have hb' := (div_le_one (by linarith : 0 < (6 : ℝ) * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)).mpr hb
  linarith [(max_le ha' hb')]

private theorem heightCoefficient_upper (h : ℕ) :
    ∀ θ ∈ {θ | θ = 0 ∨ BanachHeightObstruction h θ},
      θ ≤ 4 - max (1 / (4 * (3 / 2 : ℝ) ^ h - 3))
        (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)) := by
  intro θ hθ
  rcases hθ with rfl | hθ
  · exact heightCoefficientBound_nonneg h
  · exact heightObstruction_le hθ

/-- The universal Banach coefficient obeys both strict finite-height estimates. -/
theorem banach_finite_height_coefficient_le (h : ℕ) :
    banachFiniteHeightCoefficient h ≤ 4 - max (1 / (4 * (3 / 2 : ℝ) ^ h - 3))
      (1 / (6 * (3 : ℝ) ^ ((h : ℝ) / 3) - 5)) :=
  csSup_le ⟨0, Or.inl rfl⟩ (heightCoefficient_upper h)

/-- Every strict threshold below the weighted periodic-band trace has a finite witness. -/
theorem banach_finite_height_periodic_band_ge_dwt {w q h : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q)
    (hh : w * (q + 1) ≤ h) {θ : ℝ} (hθ : θ < weightedPeriodicBandRatio w q) :
    BanachHeightObstruction h θ true := by
  obtain ⟨V, fin, G, hG, _, ⟨I, _, T, K, r, hK, hh⟩, E, N, S, H⟩ :=
    FiniteHeightBanach.exists_height_weighted_periodic_band hw hq hh hθ
  letI := N
  letI := S
  obtain ⟨complete, dimensional, g, hg, ht, hobs⟩ := H
  refine ⟨V, fin, G, hG, ⟨I, T, K, r, hK, hh⟩, E, N, S, complete, g, fun _ => dimensional, hg, ?_, ?_⟩
  · intro i j k h
    exact ht i j k h.1 h.2.1 h.2.2
  · intro u
    obtain ⟨i, j, hij, hg⟩ := hobs u
    refine ⟨i, j, hij, ?_⟩
    rwa [show g i j + u i - u j = g i j - (u j - u i) by abel]

/-- The trace ratios bound the supremum of the finite-height reconstruction errors. -/
theorem weighted_periodic_band_ratio_le_banach_coefficient {w q h : ℕ}
    (hw : 1 ≤ w) (hq : 1 ≤ q) (hh : w * (q + 1) ≤ h) :
    weightedPeriodicBandRatio w q ≤ banachFiniteHeightCoefficient h := by
  apply le_of_forall_lt
  intro θ hθ
  obtain ⟨a, ha, hb⟩ := exists_between hθ
  obtain ⟨V, fin, G, hG, htree, E, N, S, complete, g, hDim, hg, ht, hobs⟩ :=
    banach_finite_height_periodic_band_ge_dwt hw hq hh hb
  have H : BanachHeightObstruction h a :=
    ⟨V, fin, G, hG, htree, E, N, S, complete, g, (fun _ => hDim rfl), hg, ht, hobs⟩
  exact ha.trans_le (le_csSup ⟨_, heightCoefficient_upper h⟩ (Or.inr H))

/-- The explicit finite-height gap from the integer width near the optimum. -/
theorem banach_finite_height_gap_le_two_sqrt_two {h : ℕ} (hh : 8 ≤ h) :
    let w := ⌊Real.sqrt (2 * (h : ℝ))⌋₊
    4 - banachFiniteHeightCoefficient h ≤
      2 / (w : ℝ) + ((w : ℝ) + 5) / ((h : ℝ) - (w : ℝ) + 1) := by
  let w := ⌊Real.sqrt (2 * (h : ℝ))⌋₊
  let q := h / w - 1
  obtain ⟨hw, hq, hheight, hgap⟩ := FiniteHeightBanach.weighted_periodic_band_floor_gap hh
  exact (sub_le_sub_left (weighted_periodic_band_ratio_le_banach_coefficient
    (show 1 ≤ w from hw) (show 1 ≤ q from hq) hheight) 4).trans hgap

/-- The normalized Banach gap has eventual upper bounds arbitrarily close to twice square root two. -/
theorem banach_finite_height_gap_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H, Real.sqrt (h : ℝ) * (4 - banachFiniteHeightCoefficient h) <
      2 * Real.sqrt 2 + ε := by

  obtain ⟨H, he⟩ := FiniteHeightBanach.weighted_periodic_band_gap_eventually_lt ε hε
  refine ⟨H, fun h hh => ?_⟩
  obtain ⟨w, q, hw, hq, hheight, hqgap⟩ := he h hh
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (weighted_periodic_band_ratio_le_banach_coefficient hw hq hheight) 4)
    (Real.sqrt_nonneg _)).trans_lt hqgap

/-- The optimal normalized gap within the weighted periodic-band family tends to `2√2`. -/
theorem weighted_periodic_band_asymptotic_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ h ≥ H,
      (∀ w q : ℕ, 0 < w → 0 < q → w * (q + 1) ≤ h →
        2 * Real.sqrt 2 - ε < Real.sqrt (h : ℝ) * (4 - weightedPeriodicBandRatio w q)) ∧
      ∃ w q : ℕ, 0 < w ∧ 0 < q ∧ w * (q + 1) ≤ h ∧
        Real.sqrt (h : ℝ) * (4 - weightedPeriodicBandRatio w q) < 2 * Real.sqrt 2 + ε := by
  obtain ⟨H₁, h₁⟩ := FiniteHeightBanach.weighted_periodic_band_gap_eventually_gt ε hε
  obtain ⟨H₂, h₂⟩ := FiniteHeightBanach.weighted_periodic_band_gap_eventually_lt ε hε
  refine ⟨max H₁ H₂, fun h hh =>
    ⟨h₁ h ((le_max_left _ _).trans hh), h₂ h ((le_max_right _ _).trans hh)⟩⟩

end SimpleGraph
