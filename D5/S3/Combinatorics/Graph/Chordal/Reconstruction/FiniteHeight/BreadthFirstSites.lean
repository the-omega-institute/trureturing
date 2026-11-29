/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/BreadthFirstSites
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The norm estimates for weighted breadth-first sites. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.Perturbation
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import Mathlib.Algebra.Module.BigOperators

/-! # Weighted breadth-first sites in a real normed space -/

compile_only_with_mathlib

namespace SimpleGraph.FiniteHeightBanach

open ChordalResidualExtension (Skew Triangle holonomy)
open CliqueBoundedBanach (predecessors)
open scoped BigOperators

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def weightedSites {G : SimpleGraph V} {o : V}
    (g : V → V → E)
    (a : (k : ℕ) → Component G o (k + 1) → V)
    (x : V) (k : ℕ) (hx : G.dist o x = k + 1) (p : V) : E :=
  let C := componentOf G o (k + 1) x hx.ge
  (anchorGain (fun x y => Multiplicative.ofAdd (g x y)) a k C).toAdd +
    (g (a k C) p + g p x)

/-- Cohort weights on the BFS predecessors give a uniform improvement of the cap four. -/
theorem exists_connected_cohort_potential {G : SimpleGraph V} (hG : G.IsChordal)
    (hc : G.Connected) (o : V) {I : Type*} (birth : V → I)
    (g : V → V → E) (hg : Skew g) (ht : ∀ x y z, Triangle G x y z → ‖holonomy g x y z‖ ≤ 1)
    (w : V → V → ℝ) (hw : ValidPredecessorWeights G o w)
    (F : V → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ v, 0 ≤ F v ∧ F v ≤ B)
    (hfirst : ∀ v, G.dist o v ≤ 1 → F v = 0)
    (hsame : ∀ x y, x ≠ o → y ≠ o → birth x = birth y →
      bfsPred G o x = bfsPred G o y ∧ w x = w y)
    (hselected : ∀ x y, x ∈ bfsPred G o y → 2 ≤ G.dist o y →
      ∃ p ∈ bfsPred G o y, birth p = birth x ∧ F y * w y p = 1 + F x) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 4 - 1 / (1 + 2 * B) := by
  classical
  let P := bfsPred G o
  have memP {p x : V} : p ∈ P x ↔ G.Adj p x ∧ G.dist o p + 1 = G.dist o x := by
    simp [P, bfsPred, predecessors]
  have nonroot {x : V} {k : ℕ} (hx : G.dist o x = k + 1) : x ≠ o := by
    intro he
    simp [he] at hx
  have inShadow {p x : V} {k : ℕ} (hx : G.dist o x = k + 1) (hp : p ∈ P x) :
      p ∈ Shadow G o (componentOf G o (k + 1) x hx.ge) :=
    mem_shadow_of_adj (by have := (memP.mp hp).2; omega) hx.ge (memP.mp hp).1
  have sumOne {x : V} {k : ℕ} (hx : G.dist o x = k + 1) :
      ∑ p ∈ P x, w x p = 1 := hw.2.2 x (nonroot hx)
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
  let S := weightedSites g a
  let atLevel (x : V) : (d : ℕ) → G.dist o x = d → E
    | 0, _ => 0
    | k + 1, hx => ∑ p ∈ P x, w x p • S x k hx p
  let u (x : V) := atLevel x (G.dist o x) rfl
  have eval (x : V) (d : ℕ) (hx : G.dist o x = d) : u x = atLevel x d hx := by
    subst d
    rfl
  have evalSucc {x : V} {k : ℕ} (hx : G.dist o x = k + 1) :
      u x = ∑ p ∈ P x, w x p • S x k hx p := eval x _ hx
  have firstPred {x : V} (hx : G.dist o x = 1) : P x = {o} := by
    ext p
    rw [memP, Finset.mem_singleton]
    constructor
    · intro h
      exact (hc.dist_eq_zero_iff.mp (show G.dist o p = 0 by omega)).symm
    · rintro rfl
      exact ⟨dist_eq_one_iff_adj.mp hx, by simpa using hx.symm⟩
  have firstFit {x : V} (hx : G.dist o x = 1) : u x = g o x := by
    have hw' := sumOne hx
    rw [firstPred hx, Finset.sum_singleton] at hw'
    rw [evalSucc hx, firstPred hx, Finset.sum_singleton, hw', one_smul]
    simp [S, weightedSites, a, anchorGain, hg.diagonal]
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
      dsimp [S, weightedSites, C, t]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
  have siteFit {x p : V} {k : ℕ} (hx : G.dist o x = k + 1) (hp : p ∈ P x) :
      ‖u x - S x k hx p‖ ≤ 2 := by
    rw [evalSucc hx]
    exact weighted_bound (fun p _ => hw.1 x p) (sumOne hx) (fun q hq => siteDiameter hx hq hp)
  have rootFit (x y : V) (hxy : G.Adj x y) (hx : G.dist o x = 0) :
      G.dist o y = 1 ∧ ‖g x y + u x - u y‖ = 0 := by
    have he := hc.dist_eq_zero_iff.mp hx
    subst x
    have hy := dist_eq_one_iff_adj.mpr hxy
    refine ⟨hy, ?_⟩
    rw [eval o 0 (by simp), firstFit hy]
    simp [atLevel]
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
        (g (a k D) p + g p x) by simp only [S, weightedSites, hD]]
    change _ + g (a k D) p + (g p x + g x y) = _
    abel
  have linkFit {x y : V} (hy : 2 ≤ G.dist o y) (hp : x ∈ P y) :
      ‖u x + g x y - u y‖ ≤ 4 := by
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
  have verticalSite {y p : V} (hy : 2 ≤ G.dist o y) (hp : p ∈ P y) :
      ‖u p + g p y - u y‖ ≤ 4 := linkFit hy hp
  have neighborAve {y : V} (hy : 2 ≤ G.dist o y) :
      ‖(∑ p ∈ P y, w y p • (u p + g p y)) - u y‖ ≤ 2 := by
    obtain ⟨k, hy'⟩ : ∃ k : ℕ, G.dist o y = k + 2 := ⟨G.dist o y - 2, by omega⟩
    have he : (∑ p ∈ P y, w y p • (u p + g p y)) - u y =
        ∑ p ∈ P y, w y p • ((u p + g p y) - S y (k + 1) hy' p) := by
      rw [evalSucc hy']
      simp only [smul_sub, Finset.sum_sub_distrib]
    rw [he]
    have h := norm_weighted_sum_le (s := P y) (w := w y)
      (f := fun p => u p + g p y - S y (k + 1) hy' p) (b := fun _ => 2) (fun p _ => hw.1 y p) (fun p hp => by
      have hx : G.dist o p = k + 1 := by have := (memP.mp hp).2; omega
      obtain ⟨t, ht, hlink⟩ := link hx hy' (memP.mp hp).1
      rw [hlink, add_sub_add_right_eq_sub]
      exact siteFit hx ht)
    simpa only [← Finset.sum_mul, sumOne hy', one_mul] using h
  have within {x y : V} {k : ℕ} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 1)
      (hxy : G.Adj x y) : ‖g x y + u x - u y‖ ≤ 3 := by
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
        dsimp [S, weightedSites]
        rw [componentOf_adj hx.ge hy.ge hxy]
        abel
      rw [he]
      exact tri (Or.inr (memP.mp hp).1) (Or.inr hxy) (Or.inr (memP.mp hp').1)
    have oriented {x y : V} (hx : G.dist o x = k + 1) (hy : G.dist o y = k + 1)
        (hxy : G.Adj x y) (hsub : P x ⊆ P y) : ‖g x y + u x - u y‖ ≤ 3 := by
      have he : g x y + u x = ∑ p ∈ P x, w x p • (g x y + S x k hx p) := by
        rw [evalSucc hx]
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sumOne hx, one_smul]
      rw [he]
      apply weighted_bound (fun p _ => hw.1 x p) (sumOne hx)
      intro p hp
      have hb := siteCompare hx hy hxy hp (hsub hp)
      have h₂ := siteFit hy (hsub hp)
      have he' : g x y + S x k hx p - u y =
          (g x y + S x k hx p - S y k hy p) - (u y - S y k hy p) := by abel
      rw [he']
      exact (norm_sub_le _ _).trans (by linarith)
    rcases nested with h | h
    · exact oriented hx hy hxy h
    · rw [← reverse x y]
      exact oriented hy hx hxy.symm h
  have horizontal (x y : V) (hxy : G.Adj x y) (he : G.dist o x = G.dist o y) :
      ‖g x y + u x - u y‖ ≤ 3 := by
    cases hx : G.dist o x with
    | zero =>
      have := (rootFit x y hxy hx).1
      omega
    | succ k => exact within hx (he.symm.trans hx) hxy
  have sameCohort {x y : V} (hxy : G.Adj x y) (he : G.dist o x = G.dist o y)
      (hx0 : x ≠ o) (hy0 : y ≠ o) (hbirth : birth x = birth y) :
      ‖g x y + u x - u y‖ ≤ 1 := by
    have ⟨hP, hw'⟩ := hsame x y hx0 hy0 hbirth
    change P x = P y at hP
    obtain ⟨k,hx⟩ : ∃ k : ℕ, G.dist o x = k + 1 := by
      cases hx : G.dist o x with
      | zero => exact (hx0 (hc.dist_eq_zero_iff.mp hx).symm).elim
      | succ k => exact ⟨k,rfl⟩
    have hy := he.symm.trans hx
    have hex : g x y + u x - u y =
        ∑ p ∈ P x, w x p • (g x y + S x k hx p - S y k hy p) := by
      rw [evalSucc hx, evalSucc hy, ← hP, ← hw']
      simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, sumOne hx, one_smul]
    rw [hex]
    have h := norm_weighted_sum_le (s := P x) (w := w x)
      (f := fun p => g x y + S x k hx p - S y k hy p) (b := fun _ => 1) (fun p _ => hw.1 x p) (fun p hp => by
      have hp' : p ∈ P y := hP ▸ hp
      have he' : g x y + S x k hx p - S y k hy p = g p x + g x y - g p y := by
        dsimp [S, weightedSites]
        rw [componentOf_adj hx.ge hy.ge hxy]
        abel
      rw [he']
      exact tri (Or.inr (memP.mp hp).1) (Or.inr hxy) (Or.inr (memP.mp hp').1))
    simpa only [mul_one, sumOne hx] using h
  have vertical (x y : V) (hxy : G.Adj x y) (hd : G.dist o x + 1 = G.dist o y)
      (hy : 2 ≤ G.dist o y) : ‖g x y + u x - u y‖ ≤ 4 := by
    simpa only [add_comm (u x)] using verticalSite hy (memP.mpr ⟨hxy, hd⟩)
  have base (x y : V) (hxy : G.Adj x y) : ‖g x y + u x - u y‖ ≤ 4 := by
    have forward (x y : V) (hxy : G.Adj x y) (hle : G.dist o x ≤ G.dist o y) :
        ‖g x y + u x - u y‖ ≤ 4 := by
      by_cases hd : G.dist o x = G.dist o y
      · exact (horizontal x y hxy hd).trans (by norm_num)
      by_cases hx : G.dist o x = 0
      · rw [(rootFit x y hxy hx).2]
        norm_num
      have := hxy.diff_dist_adj (u := o)
      exact vertical x y hxy (by omega) (by omega)
    rcases le_total (G.dist o x) (G.dist o y) with h | h
    · exact forward x y hxy h
    · rw [← reverse x y]
      exact forward y x hxy.symm h
  apply exists_perturbed_potential hg u P w F B hB hF hfirst (fun x p _ => hw.1 x p)
    (fun x hx => hw.2.2 x (fun he => by simp [he] at hx)) rootFit horizontal base (fun _ => neighborAve)
  intro x y hxy hd hy
  have hx := memP.mpr ⟨hxy, hd⟩
  have hpieces (p : V) (hp : p ∈ P y) :
      ‖g x y + u x - (u p + g p y)‖ ≤ 4 ∧
      (birth p = birth x → ‖g x y + u x - (u p + g p y)‖ ≤ 2) := by
    obtain ⟨k, hy'⟩ : ∃ k : ℕ, G.dist o y = k + 1 :=
      ⟨G.dist o y - 1, by omega⟩
    have he : G.dist o x = G.dist o p := by have := (memP.mp hp).2; omega
    have hnear := near (inShadow hy' hx) (inShadow hy' hp)
    have hc₁ := tri hnear (Or.inr (memP.mp hp).1) (Or.inr hxy)
    have he' : g x y + u x - (u p + g p y) =
        (g x p + u x - u p) - (g x p + g p y - g x y) := by abel
    rw [he']
    rcases hnear with h | h
    · subst p
      simp [hg.diagonal]
    have hsum := norm_sub_le (g x p + u x - u p) (g x p + g p y - g x y)
    refine ⟨hsum.trans (by linarith [horizontal x p h he]), fun hb => ?_⟩
    have hx0 : x ≠ o := fun he => by subst x; simp at hd; omega
    have hp0 : p ≠ o := fun hp0 => by
      have := (memP.mp hp).2
      simp [hp0] at this
      omega
    exact hsum.trans (by linarith [sameCohort h he hx0 hp0 hb.symm])
  obtain ⟨p, hp, hb, hw⟩ := hselected x y hx hy
  exact ⟨fun p hp => (hpieces p hp).1, p, hp, (hpieces p hp).2 hb, hw⟩

end SimpleGraph.FiniteHeightBanach
