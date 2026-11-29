/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/UniversalLpHullAndProjectionGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Convex-hull radii for chordal reconstruction. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.Perturbation
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import Mathlib.Analysis.Convex.Combination
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.BasicRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SuperquadraticRadius
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SubquadraticCloud
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.ProjectionGap
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.L1Projection

/-! # Hull centers in breadth-first chordal reconstruction -/

namespace SimpleGraph

open ChordalResidualExtension (Skew Triangle holonomy)
open CliqueBoundedBanach (predecessors)
open FiniteHeightBanach (weighted_bound)

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def hullSite {G : SimpleGraph V} {o : V}
    (g : V → V → E)
    (a : (k : ℕ) → Component G o (k + 1) → V)
    (x : V) (k : ℕ) (hx : G.dist o x = k + 1) (p : V) : E :=
  let C := componentOf G o (k + 1) x hx.ge
  (anchorGain (fun x y => Multiplicative.ofAdd (g x y)) a k C).toAdd +
    (g (a k C) p + g p x)

private theorem connected_hull_potential [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal)
    (hc : G.Connected) (o : V)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1)
    (r : ℝ) (hr : 1 / 2 ≤ r)
    (hcenter : ∀ s : Finset E, s.Nonempty → (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set E), ∀ y ∈ s, ‖y - c‖ ≤ 2 * r) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 * r := by
  classical
  let P := bfsPred G o
  have memP {p x : V} : p ∈ P x ↔ G.Adj p x ∧ G.dist o p + 1 = G.dist o x := by
    simp [P, bfsPred, predecessors]
  have inShadow {p x : V} {k : ℕ} (hx : G.dist o x = k + 1) (hp : p ∈ P x) :
      p ∈ Shadow G o (componentOf G o (k + 1) x hx.ge) :=
    mem_shadow_of_adj (by have := (memP.mp hp).2; omega) hx.ge (memP.mp hp).1
  have near {k : ℕ} {C : Component G o (k + 1)} {p q : V}
      (hp : p ∈ Shadow G o C) (hq : q ∈ Shadow G o C) : p = q ∨ G.Adj p q :=
    (eq_or_ne p q).imp_right (shadow_clique hG hc C hp hq)
  choose anchor hAnchor using
    (fun (k : ℕ) (C : Component G o (k + 2)) => exists_shadow_anchor hG hc C)
  let a : (k : ℕ) → Component G o (k + 1) → V
    | 0, _ => o
    | k + 1, C => anchor k C
  have anchorNear {k : ℕ} {C : Component G o (k + 1)} {p : V}
      (hp : p ∈ Shadow G o C) : a k C = p ∨ G.Adj (a k C) p := by
    cases k with
    | zero => exact Or.inl (hc.dist_eq_zero_iff.mp hp.1)
    | succ k => exact Or.inr ((hAnchor k C).2 p hp)
  have tri {x y z : V} (hxy : x = y ∨ G.Adj x y) (hyz : y = z ∨ G.Adj y z)
      (hxz : x = z ∨ G.Adj x z) : ‖g x y + g y z - g x z‖ ≤ 1 := by
    rcases hxy with rfl | hxy
    · simp [hg.diagonal]
    rcases hyz with rfl | hyz
    · simp [hg.diagonal]
    rcases hxz with rfl | hxz
    · simp [hg.diagonal, hg x y]
    exact ht x y z ⟨hxy, hyz, hxz⟩
  let S := hullSite g a
  have siteDiameter {x p q : V} {k : ℕ} (hx : G.dist o x = k + 1)
      (hp : p ∈ P x) (hq : q ∈ P x) : ‖S x k hx p - S x k hx q‖ ≤ 2 := by
    let C := componentOf G o (k + 1) x hx.ge
    let t := a k C
    have h₁ := tri (anchorNear (inShadow hx hp)) (near (inShadow hx hp) (inShadow hx hq))
      (anchorNear (inShadow hx hq))
    have h₂ := tri (near (inShadow hx hp) (inShadow hx hq))
      (Or.inr (memP.mp hq).1) (Or.inr (memP.mp hp).1)
    change ‖g t p + g p q - g t q‖ ≤ 1 at h₁
    have he : S x k hx p - S x k hx q =
        (g t p + g p q - g t q) - (g p q + g q x - g p x) := by
      dsimp [S, hullSite, C, t]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  have centers (x : V) (k : ℕ) (hx : G.dist o x = k + 1) :
      ∃ c ∈ convexHull ℝ (Set.range fun p : P x => S x k hx p),
        ∀ p ∈ P x, ‖c - S x k hx p‖ ≤ 2 * r := by
    let T := (P x).image (S x k hx)
    have hrange : (T : Set E) = Set.range (fun p : P x => S x k hx p) := by
      ext z
      simp [T, Set.range, Finset.mem_image]
    obtain ⟨p, hp, hpdist⟩ := exists_predecessor hx
    have hp' : p ∈ P x := memP.mpr ⟨hp, by omega⟩
    obtain ⟨c, hch, hfit⟩ := hcenter T ⟨_, Finset.mem_image_of_mem _ hp'⟩ (by
      intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact siteDiameter hx hp hq)
    refine ⟨c, hrange ▸ hch, fun p hp => ?_⟩
    rw [norm_sub_rev]
    exact hfit _ (Finset.mem_image_of_mem _ hp)
  choose c hcHull hcFit using centers
  let atLevel (x : V) : (n : ℕ) → G.dist o x = n → E
    | 0, _ => 0
    | k + 1, hx => c x k hx
  let u (x : V) := atLevel x (G.dist o x) rfl
  have eval (x : V) (n : ℕ) (hx : G.dist o x = n) : u x = atLevel x n hx := by
    subst n
    rfl
  have evalSucc {x : V} {k : ℕ} (hx : G.dist o x = k + 1) : u x = c x k hx :=
    eval x _ hx
  have siteFit {x p : V} {k : ℕ} (hx : G.dist o x = k + 1) (hp : p ∈ P x) :
      ‖u x - S x k hx p‖ ≤ 2 * r := by
    rw [evalSucc hx]
    exact hcFit x k hx p hp
  have rootFit (x y : V) (hxy : G.Adj x y) (hx : G.dist o x = 0) :
      ‖g x y + u x - u y‖ ≤ 2 * r := by
    have he := hc.dist_eq_zero_iff.mp hx
    subst x
    have hy := dist_eq_one_iff_adj.mpr hxy
    have hp : o ∈ P y := memP.mpr ⟨hxy, by simpa using hy.symm⟩
    have hfit := siteFit (k := 0) hy hp
    rw [eval o 0 (by simp)]
    change ‖g o y + 0 - u y‖ ≤ 2 * r
    rw [add_zero, norm_sub_rev]
    simpa [S, hullSite, a, anchorGain, hg.diagonal] using hfit
  have reverse (x y : V) :
      ‖g y x + u y - u x‖ = ‖g x y + u x - u y‖ := by
    rw [hg x y, show -g x y + u y - u x = -(g x y + u x - u y) by abel, norm_neg]
  have link {x y : V} {k : ℕ} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 2)
      (hxy : G.Adj x y) :
      ∃ p ∈ P x, S y (k + 1) hy x = S x k hx p + g x y := by
    let C := componentOf G o (k + 2) y hy.ge
    let D := parent G o C
    let p := a (k + 1) C
    have hxs : x ∈ Shadow G o C := mem_shadow_of_adj hx hy.ge hxy
    have hD : D = componentOf G o (k + 1) x hx.ge := shadow_parent hxs
    have hps : p ∈ Shadow G o D := (hAnchor k C).1
    have hpx : G.Adj p x := (hAnchor k C).2 x hxs
    refine ⟨p, memP.mpr ⟨hpx, by have := hps.1; omega⟩, ?_⟩
    change (anchorGain (fun v z => Multiplicative.ofAdd (g v z)) a (k + 1) C).toAdd +
        (g p x + g x y) = _
    rw [show S x k hx p =
      (anchorGain (fun v z => Multiplicative.ofAdd (g v z)) a k D).toAdd +
        (g (a k D) p + g p x) by simp only [S, hullSite, hD]]
    change _ + g (a k D) p + (g p x + g x y) = _
    abel
  have linkFit {x y : V} (hy : 2 ≤ G.dist o y) (hp : x ∈ P y) :
      ‖u x + g x y - u y‖ ≤ 4 * r := by
    obtain ⟨k, hx, hy'⟩ : ∃ k : ℕ, G.dist o x = k + 1 ∧ G.dist o y = k + 2 :=
      ⟨G.dist o x - 1, by have := (memP.mp hp).2; omega, by have := (memP.mp hp).2; omega⟩
    obtain ⟨p, hpp, hlink⟩ := link hx hy' (memP.mp hp).1
    have hxFit := siteFit hx hpp
    have hyFit := siteFit hy' hp
    have he : u x + g x y - u y = (u x - S x k hx p) - (u y - S y (k + 1) hy' x) := by
      rw [hlink]
      abel
    rw [he]
    exact (norm_sub_le (u x - S x k hx p) (u y - S y (k + 1) hy' x)).trans (by linarith)
  have within {x y : V} {k : ℕ} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 1)
      (hxy : G.Adj x y) : ‖g x y + u x - u y‖ ≤ 1 + 2 * r := by
    have nested : P x ⊆ P y ∨ P y ⊆ P x := by
      by_contra h
      obtain ⟨p, hp, hpy⟩ := Finset.not_subset.mp (fun hs => h (Or.inl hs))
      obtain ⟨q, hq, hqx⟩ := Finset.not_subset.mp (fun hs => h (Or.inr hs))
      have hC := componentOf_adj hx.ge hy.ge hxy
      have hpS := inShadow hx hp
      have hqS := hC.symm ▸ inShadow hy hq
      have hpq := shadow_clique hG hc _ hpS hqS (fun e => hpy (e.symm ▸ hq))
      have hpy' : p ≠ y := fun e => by have := (memP.mp hp).2; rw [e] at this; omega
      have hqx' : q ≠ x := fun e => by have := (memP.mp hq).2; rw [e] at this; omega
      rcases four_cycle_diagonal hG (memP.mp hp).1 hxy (memP.mp hq).1.symm
        hpq.symm hpy' hqx'.symm with h | h
      · exact hpy (memP.mpr ⟨h, by have := (memP.mp hp).2; omega⟩)
      · exact hqx (memP.mpr ⟨h.symm, by have := (memP.mp hq).2; omega⟩)
    have siteCompare {x y : V} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 1)
        (hxy : G.Adj x y) {p : V} (hp : p ∈ P x) (hp' : p ∈ P y) :
        ‖g x y + S x k hx p - S y k hy p‖ ≤ 1 := by
      have he : g x y + S x k hx p - S y k hy p = g p x + g x y - g p y := by
        dsimp [S, hullSite]
        rw [componentOf_adj hx.ge hy.ge hxy]
        abel
      rw [he]
      exact tri (Or.inr (memP.mp hp).1) (Or.inr hxy) (Or.inr (memP.mp hp').1)
    have oriented {x y : V} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 1)
        (hxy : G.Adj x y) (hsub : P x ⊆ P y) : ‖g x y + u x - u y‖ ≤ 1 + 2 * r := by
      have hHull := hcHull x k hx
      rw [convexHull_range_eq_exists_affineCombination] at hHull
      obtain ⟨t, w, hw, hs, hcomb⟩ := hHull
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at hcomb
      have he : g x y + u x = ∑ p ∈ t, w p • (g x y + S x k hx p) := by
        rw [evalSucc hx, ← hcomb]
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hs, one_smul]
      rw [he]
      apply weighted_bound hw hs
      intro p _
      have hb := siteCompare hx hy hxy p.property (hsub p.property)
      have h₂ := siteFit hy (hsub p.property)
      have he' : g x y + S x k hx p - u y =
          (g x y + S x k hx p - S y k hy p) - (u y - S y k hy p) := by abel
      rw [he']
      exact (norm_sub_le _ _).trans (by linarith)
    rcases nested with h | h
    · exact oriented hx hy hxy h
    · rw [← reverse x y]
      exact oriented hy hx hxy.symm h
  have forward (x y : V) (hxy : G.Adj x y) (hle : G.dist o x ≤ G.dist o y) :
      ‖g x y + u x - u y‖ ≤ 4 * r := by
    by_cases hx : G.dist o x = 0
    · exact (rootFit x y hxy hx).trans (by linarith)
    by_cases hd : G.dist o x = G.dist o y
    · obtain ⟨k, hk⟩ : ∃ k, G.dist o x = k + 1 := ⟨G.dist o x - 1, by omega⟩
      exact (within hk (hd.symm.trans hk) hxy).trans (by linarith)
    have hadj := hxy.diff_dist_adj (u := o)
    have hp := memP.mpr (show G.Adj x y ∧ G.dist o x + 1 = G.dist o y from ⟨hxy, by omega⟩)
    simpa only [add_comm (u x)] using linkFit (show 2 ≤ G.dist o y by omega) hp
  refine ⟨u, fun x y hxy => ?_⟩
  rcases le_total (G.dist o x) (G.dist o y) with h | h
  · exact forward x y hxy h
  · rw [← reverse x y]
    exact forward y x hxy.symm h

/-- Diameter-two predecessor clouds with hull radius at most `2 * r` give a
reconstruction cap of `4 * r` on a finite chordal graph. -/
theorem chordal_reconstruction_le_four_mul_hull_radius [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1)
    (r : ℝ) (hr : 1 / 2 ≤ r)
    (hcenter : ∀ s : Finset E, s.Nonempty → (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set E), ∀ y ∈ s, ‖y - c‖ ≤ 2 * r) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 * r := by
  classical
  have hcomp (C : G.ConnectedComponent) :
      ∃ u : C → E, ∀ x y, C.toSimpleGraph.Adj x y →
        ‖g x.val y.val + u x - u y‖ ≤ 4 * r := by
    letI := Fintype.ofFinite C
    letI := C.connected_toSimpleGraph.nonempty
    exact connected_hull_potential (hG.induce C.supp) C.connected_toSimpleGraph
      (Classical.choice inferInstance) (fun x y => g x.val y.val)
      (fun x y => hg x.val y.val) (fun x y z h => ht x.val y.val z.val h) r hr hcenter
  choose u hu using hcomp
  let potential (x : V) := u (G.connectedComponentMk x) ⟨x, rfl⟩
  have potential_eq (x : V) (C : G.ConnectedComponent) (hx : G.connectedComponentMk x = C) :
      potential x = u C ⟨x, hx⟩ := by subst C; rfl
  refine ⟨potential, fun x y hxy => ?_⟩
  have hy := ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm
  rw [potential_eq y _ hy]
  exact hu (G.connectedComponentMk x) ⟨x, rfl⟩ ⟨y, hy⟩ hxy

open LpHullGap (CoordinateSpace exists_lp_hull_center_le_two)

/-- For powers between one and two, the finite-dimensional hull center bound
gives the chordal cap `2 * (2 * d / (d + 1)) ^ (1 / p)`. -/
theorem lp_chordal_reconstruction_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (g : V → V → CoordinateSpace p d) (hg : ∀ x y, g y x = -g x y)
    (ht : ∀ x y z, Triangle G x y z → ‖g x y + g y z - g x z‖ ≤ 1) :
    ∃ u : V → CoordinateSpace p d, ∀ x y, G.Adj x y →
      ‖g x y + u x - u y‖ ≤ 2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  have hp' : 0 < p := by linarith
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  let a := 2 * (d : ℝ) / (d + 1)
  have ha : 1 ≤ a := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < d + 1)).2
    linarith
  let r := a ^ (1 / p) / 2
  have hr : 1 / 2 ≤ r := by
    exact div_le_div_of_nonneg_right (Real.one_le_rpow ha (by positivity)) (by norm_num)
  have hcenter : ∀ s : Finset (CoordinateSpace p d), s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)), ∀ y ∈ s, ‖y - c‖ ≤ 2 * r := by
    intro s hs hdiam
    obtain ⟨c, hc, hfit⟩ := exists_lp_hull_center_le_two hp hp₂ s hs hdiam
    refine ⟨c, hc, fun y hy => ?_⟩
    have he : 2 * r = a ^ (1 / p) := by dsimp [r]; ring
    rw [he]
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp').mp
    rw [← Real.rpow_mul (by linarith : 0 ≤ a), one_div_mul_cancel hp'.ne', Real.rpow_one]
    have h' := hfit y hy
    calc
      ‖y - c‖ ^ p ≤ 2 ^ (1 - p) * (↑d / (↑d + 1)) * (2 : ℝ) ^ p := h'
      _ = a := by
        rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show 1 - p + p = 1 by ring, Real.rpow_one]
        dsimp [a]
        ring
  obtain ⟨u, hu⟩ := chordal_reconstruction_le_four_mul_hull_radius hG g hg ht r hr hcenter
  exact ⟨u, fun x y hxy => (hu x y hxy).trans_eq (by dsimp [r, a]; ring)⟩

/-- When the augmented sign matrix cannot be orthogonal, the subquadratic
diameter bound yields a strictly smaller chordal reconstruction cap. -/
theorem lp_chordal_reconstruction_strict_lt_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {d : ℕ} (hd : 6 ≤ d + 1) (hmod : ¬ 4 ∣ d + 1) {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (g : V → V → CoordinateSpace p d)
    (hg : ∀ x y, g y x = -g x y)
    (ht : ∀ x y z, Triangle G x y z → ‖g x y + g y z - g x z‖ ≤ 1) :
    let r := ((2 : ℝ) ^ (1 - p) * (1 - 1 / ((d : ℝ) + 1) -
      (p - 1) * (2 - p) / (280 * ((d : ℝ) + 1) ^ 2))) ^ (1 / p)
    ∃ u : V → CoordinateSpace p d,
      (∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 * r) ∧
      4 * r < 2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le⟩
  let m : ℝ := (d : ℝ) + 1
  let a := 1 - 1 / m
  let b := a - (p - 1) * (2 - p) / (280 * m ^ 2)
  let B := (2 : ℝ) ^ (1 - p) * b
  let r := B ^ (1 / p)
  have hm : 6 ≤ m := by
    change (6 : ℝ) ≤ (d : ℝ) + 1
    exact_mod_cast hd
  have hm₀ : 0 < m := by linarith
  have hp₀ : 0 < p := by linarith
  have hab : b < a := by
    dsimp [b]
    have : 0 < (p - 1) * (2 - p) / (280 * m ^ 2) := by positivity
    linarith
  have hb : 1 / 2 ≤ b := by
    have h₁ : 1 / m ≤ 1 / 6 := (div_le_iff₀ hm₀).2 (by linarith)
    have h₂ : (p - 1) * (2 - p) / (280 * m ^ 2) ≤ 1 / 280 := by
      apply (div_le_iff₀ (by positivity : 0 < 280 * m ^ 2)).2
      nlinarith [sq_nonneg (p - 3 / 2), sq_nonneg (m - 1)]
    dsimp [b, a]
    linarith
  have ha : 0 < a := by linarith
  have hB : 0 < B := mul_pos (by positivity) (by linarith)
  have hscale : (2 * r) ^ p = 2 * b := by
    dsimp [r, B]
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hB.le,
      one_div_mul_cancel hp₀.ne', Real.rpow_one]
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show p + (1 - p) = 1 by ring, Real.rpow_one]
  have hr : 1 / 2 ≤ r := by
    have hnorm : 1 ≤ 2 * r := by
      apply (Real.rpow_le_rpow_iff zero_le_one (by positivity) hp₀).mp
      rw [Real.one_rpow, hscale]
      linarith
    linarith
  have hcenter : ∀ s : Finset (CoordinateSpace p d), s.Nonempty →
      (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 2) →
      ∃ c ∈ convexHull ℝ (s : Set (CoordinateSpace p d)), ∀ y ∈ s, ‖y - c‖ ≤ 2 * r := by
    intro s hs hdiam
    obtain ⟨c, hc, hfit⟩ := LpHullGap.lp_hull_radius_saving_lt_two hd hmod hp hp₂ s hs hdiam
    refine ⟨c, hc, fun y hy => ?_⟩
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp₀).mp
    calc
      ‖y - c‖ ^ p ≤ B * (2 : ℝ) ^ p := hfit y hy
      _ = (2 * r) ^ p := by
        rw [hscale]
        dsimp [B]
        rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show 1 - p + p = 1 by ring, Real.rpow_one]
  obtain ⟨u, hu⟩ := chordal_reconstruction_le_four_mul_hull_radius hG g hg ht r hr hcenter
  refine ⟨u, ?_, ?_⟩
  · exact hu
  change 4 * r < 2 * (2 * (d : ℝ) / m) ^ (1 / p)
  have hda : 2 * (d : ℝ) / m = 2 * a := by
    dsimp [m, a]
    field_simp
    ring
  rw [hda]
  have hcap : 2 * r < (2 * a) ^ (1 / p) := by
    apply (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hp₀).mp
    rw [hscale, ← Real.rpow_mul (by positivity : 0 ≤ 2 * a),
      one_div_mul_cancel hp₀.ne', Real.rpow_one]
    linarith
  linarith

/-- In dimension at least 23, chordal reconstruction lies strictly below the
absolute projection constant throughout the closed interval of exponents. -/
theorem lp_chordal_strictly_below_absProjConst [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) {d : ℕ} (hd : 23 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (g : V → V → CoordinateSpace p d) (hg : ∀ x y, g y x = -g x y)
    (ht : ∀ x y z, Triangle G x y z → ‖g x y + g y z - g x z‖ ≤ 1) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
    let cap := 2 * (2 * (d : ℝ) / (d + 1)) ^ (1 / p)
    ∃ u : V → CoordinateSpace p d,
      (∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ cap) ∧
      cap < LpHullGap.absProjConst (CoordinateSpace p d) := by
  obtain ⟨u, hu⟩ := lp_chordal_reconstruction_le hG (by omega : 1 ≤ d) hp hp₂ g hg ht
  exact ⟨u, hu, LpHullGap.chordal_cap_lt_absProjConst hd hp hp₂⟩

end SimpleGraph
