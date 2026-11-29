/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedDualFlow
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Supported dual flows and residual-cap bounds. -/

import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Tactic.Ring

/-! # Pairing dual flows with gain residuals -/

open scoped BigOperators

namespace SimpleGraph.PinnedFlow

open ChordalResidualExtension (Skew residual)

variable {V X : Type*} [Fintype V] [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] ℝ

def Supported (G : SimpleGraph V) (φ : V → V → Dual X) : Prop :=
  ∀ i j, ¬ G.Adj i j → φ i j = 0

noncomputable def divergence (φ : V → V → Dual X) (i : V) : Dual X :=
  ∑ j, φ i j

noncomputable def mass (φ : V → V → Dual X) : ℝ :=
  (∑ i, ∑ j, ‖φ i j‖) / 2

noncomputable def pairing (φ : V → V → Dual X) (g : V → V → X) : ℝ :=
  (∑ i, ∑ j, φ i j (g i j)) / 2

theorem mass_nonneg (φ : V → V → Dual X) : 0 ≤ mass φ := by
  unfold mass
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)

theorem sum_divergence (φ : V → V → Dual X) (hφ : Skew φ) :
    ∑ i, divergence φ i = 0 := by
  unfold divergence
  have he : (∑ i, ∑ j, φ i j) = -(∑ i, ∑ j, φ i j) := by
    calc
      _ = ∑ i, ∑ j, φ j i := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => hφ i j
  have ht : (2 : ℝ) • (∑ i, ∑ j, φ i j) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact he.symm
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem pairing_residual (φ : V → V → Dual X) (hφ : Skew φ)
    (g : V → V → X) (u : V → X) :
    pairing φ (residual g u) = pairing φ g + ∑ i, divergence φ i (u i) := by
  unfold pairing ChordalResidualExtension.residual divergence
  simp only [sub_sub_eq_add_sub, map_sub, map_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ContinuousLinearMap.sum_apply]
  have he : (∑ i, ∑ j, φ i j (u j)) = -(∑ i, ∑ j, φ i j (u i)) := by
    calc
      _ = ∑ i, ∑ j, φ j i (u i) := Finset.sum_comm
      _ = _ := by
        have hp : ∀ i j, φ j i (u i) = -(φ i j (u i)) := by
          intro i j
          rw [hφ i j, ContinuousLinearMap.neg_apply]
        simp only [hp, Finset.sum_neg_distrib]
  rw [he]
  ring

theorem pairing_le_mass_mul {G : SimpleGraph V} {φ : V → V → Dual X}
    (hs : Supported G φ) {g : V → V → X} {R : ℝ}
    (hg : ∀ i j, G.Adj i j → ‖g i j‖ ≤ R) :
    pairing φ g ≤ mass φ * R := by
  have h (i j : V) : φ i j (g i j) ≤ ‖φ i j‖ * R := by
    by_cases hij : G.Adj i j
    · exact (le_abs_self _).trans ((φ i j).le_opNorm (g i j) |>.trans
        (mul_le_mul_of_nonneg_left (hg i j hij) (norm_nonneg _)))
    · simp [hs i j hij]
  unfold pairing mass
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [← Finset.sum_mul] at hsum
  linarith

/-- When the flow is supported off the pinned clique, each unit of its mass
contributes to at most one pinned divergence. -/
theorem pinned_divergence_mass {S : Finset V} {φ : V → V → Dual X}
    (hφ : Skew φ) (hS : ∀ i ∈ S, ∀ j ∈ S, φ i j = 0) :
    ∑ i ∈ S, ‖divergence φ i‖ ≤ mass φ := by
  classical
  let F := Finset.univ \ S
  have hSF : Disjoint S F := Finset.disjoint_sdiff
  have hU : S ∪ F = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  have hr (i : V) (hi : i ∈ S) : divergence φ i = ∑ j ∈ F, φ i j := by
    unfold divergence
    rw [← hU, Finset.sum_union hSF, Finset.sum_eq_zero (hS i hi), zero_add]
  have he : ∑ i ∈ F, ∑ j ∈ S, ‖φ i j‖ = ∑ i ∈ S, ∑ j ∈ F, ‖φ i j‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hφ i j, norm_neg]
  have hz : ∑ i ∈ S, ∑ j ∈ S, ‖φ i j‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [hS i hi j hj, norm_zero]
  have hm : 2 * mass φ = 2 * (∑ i ∈ S, ∑ j ∈ F, ‖φ i j‖) +
      ∑ i ∈ F, ∑ j ∈ F, ‖φ i j‖ := by
    unfold mass
    have split (i : V) : ∑ j, ‖φ i j‖ =
        (∑ j ∈ S, ‖φ i j‖) + ∑ j ∈ F, ‖φ i j‖ := by
      rw [← hU, Finset.sum_union hSF]
    simp_rw [split]
    rw [← hU, Finset.sum_union hSF, Finset.sum_add_distrib,
      Finset.sum_add_distrib, he, hz]
    ring
  have hp : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, ‖φ i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle : ∑ i ∈ S, ‖divergence φ i‖ ≤ ∑ i ∈ S, ∑ j ∈ F, ‖φ i j‖ := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hr i hi]
    exact norm_sum_le _ _
  linarith

theorem pinned_divergence_sum_mass {A B : Type*} [Fintype A] [Fintype B]
    {φ : (A ⊕ B) → (A ⊕ B) → Dual X} (hφ : Skew φ)
    (hS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0) :
    ∑ a, ‖divergence φ (Sum.inl a)‖ ≤ mass φ := by
  classical
  let e : A ↪ A ⊕ B := ⟨Sum.inl, Sum.inl_injective⟩
  have h := pinned_divergence_mass (S := Finset.univ.map e) hφ ?_
  · simpa [e] using h
  · intro i hi j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hj
    exact hS a b

section Oriented

variable [DecidableEq V] {K : Type*} [Fintype K]

noncomputable def elementary (s t : V) (f : Dual X) (i j : V) : Dual X :=
  (if i = s then if j = t then f else 0 else 0) -
  (if i = t then if j = s then f else 0 else 0)

theorem elementary_skew (s t : V) (f : Dual X) : Skew (elementary s t f) := by
  intro i j
  unfold elementary
  split_ifs <;> abel

theorem elementary_divergence (s t : V) (f : Dual X) (i : V) :
    divergence (elementary s t f) i =
      (if i = s then f else 0) - (if i = t then f else 0) := by
  unfold divergence elementary
  rw [Finset.sum_sub_distrib]
  by_cases hs : i = s <;> by_cases ht : i = t <;> simp [hs, ht]

theorem elementary_pairing (s t : V) (f : Dual X) (g : V → V → X) (hg : Skew g) :
    pairing (elementary s t f) g = f (g s t) := by
  have he (i j : V) : elementary s t f i j (g i j) =
      (if i = s then if j = t then f (g i j) else 0 else 0) -
      (if i = t then if j = s then f (g i j) else 0 else 0) := by
    unfold elementary
    split_ifs <;> simp
  simp_rw [pairing, he, Finset.sum_sub_distrib,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hg s t, map_neg]
  ring

theorem elementary_mass_le (s t : V) (f : Dual X) : mass (elementary s t f) ≤ ‖f‖ := by
  let plus (i j : V) : Dual X := if i = s then if j = t then f else 0 else 0
  let minus (i j : V) : Dual X := if i = t then if j = s then f else 0 else 0
  have h (i j : V) : ‖elementary s t f i j‖ ≤ ‖plus i j‖ + ‖minus i j‖ :=
    norm_sub_le _ _
  have hplus : ∑ i, ∑ j, ‖plus i j‖ = ‖f‖ := by
    simp [plus, apply_ite, Finset.sum_ite_irrel]
  have hminus : ∑ i, ∑ j, ‖minus i j‖ = ‖f‖ := by
    simp [minus, apply_ite, Finset.sum_ite_irrel]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_add_distrib, hplus, hminus] at hh
  unfold mass
  linarith

/-- Allow multiple directed occurrences of one edge, while counting its final
skew flow once in the mass and pairing. -/
noncomputable def ofOccurrences (s t : K → V) (f : K → Dual X) (i j : V) : Dual X :=
  ∑ k, elementary (s k) (t k) (f k) i j

theorem ofOccurrences_skew (s t : K → V) (f : K → Dual X) :
    Skew (ofOccurrences s t f) := by
  intro i j
  unfold ofOccurrences
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => elementary_skew (s k) (t k) (f k) i j

theorem ofOccurrences_divergence (s t : K → V) (f : K → Dual X) (v : V) :
    divergence (ofOccurrences s t f) v =
      ∑ k, ((if v = s k then f k else 0) - (if v = t k then f k else 0)) := by
  unfold divergence ofOccurrences
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => elementary_divergence (s k) (t k) (f k) v

theorem ofOccurrences_pairing (s t : K → V) (f : K → Dual X)
    (g : V → V → X) (hg : Skew g) :
    pairing (ofOccurrences s t f) g = ∑ k, f k (g (s k) (t k)) := by
  rw [← Finset.sum_congr rfl (fun k _ => elementary_pairing (s k) (t k) (f k) g hg)]
  simp only [pairing, ofOccurrences, ContinuousLinearMap.sum_apply, div_eq_mul_inv,
    Finset.sum_mul]
  calc
    _ = ∑ i : V, ∑ k : K, ∑ j : V,
        elementary (s k) (t k) (f k) i j (g i j) * (2 : ℝ)⁻¹ := by
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_comm (f := fun j k =>
          elementary (s k) (t k) (f k) i j (g i j) * (2 : ℝ)⁻¹)
    _ = _ := Finset.sum_comm

theorem ofOccurrences_mass_le (s t : K → V) (f : K → Dual X) :
    mass (ofOccurrences s t f) ≤ ∑ k, ‖f k‖ := by
  calc
    _ ≤ (∑ i, ∑ j, ∑ k, ‖elementary (s k) (t k) (f k) i j‖) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ k, mass (elementary (s k) (t k) (f k)) := by
      simp only [mass, div_eq_mul_inv, Finset.sum_mul]
      calc
        _ = ∑ i : V, ∑ k : K, ∑ j : V,
            ‖elementary (s k) (t k) (f k) i j‖ * (2 : ℝ)⁻¹ := by
          exact Finset.sum_congr rfl fun i _ =>
            Finset.sum_comm (f := fun j k =>
              ‖elementary (s k) (t k) (f k) i j‖ * (2 : ℝ)⁻¹)
        _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun k _ => elementary_mass_le _ _ _

theorem ofOccurrences_supported {G : SimpleGraph V} (s t : K → V) (f : K → Dual X)
    (h : ∀ k, f k ≠ 0 → G.Adj (s k) (t k)) :
    Supported G (ofOccurrences s t f) := by
  intro i j hij
  unfold ofOccurrences
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hz : f k = 0
  · simp [elementary, hz]
  · unfold elementary
    split_ifs with hi hj hi' hj'
    all_goals first | rfl | contradiction | simp_all [h k hz, (h k hz).symm]

end Oriented

section Reindex

variable {W : Type*} [Fintype W]

theorem divergence_reindex (e : W ≃ V) (φ : V → V → Dual X) (w : W) :
    divergence (fun i j => φ (e i) (e j)) w = divergence φ (e w) :=
  e.sum_comp (φ (e w))

theorem mass_reindex (e : W ≃ V) (φ : V → V → Dual X) :
    mass (fun i j => φ (e i) (e j)) = mass φ := by
  unfold mass
  congr 1
  calc
    _ = ∑ i : W, ∑ j : V, ‖φ (e i) j‖ := by
      exact Finset.sum_congr rfl (fun i _ => e.sum_comp (fun j => ‖φ (e i) j‖))
    _ = _ := e.sum_comp (fun i => ∑ j : V, ‖φ i j‖)

theorem pairing_reindex (e : W ≃ V) (φ : V → V → Dual X) (g : V → V → X) :
    pairing (fun i j => φ (e i) (e j)) (fun i j => g (e i) (e j)) = pairing φ g := by
  unfold pairing
  congr 1
  calc
    _ = ∑ i : W, ∑ j : V, φ (e i) j (g (e i) j) := by
      exact Finset.sum_congr rfl (fun i _ => e.sum_comp (fun j => φ (e i) j (g (e i) j)))
    _ = _ := e.sum_comp (fun i => ∑ j : V, φ i j (g i j))

end Reindex

section Orient

noncomputable def skewCompletion (f : V → V → Dual X) (i j : V) : Dual X :=
  f i j - f j i

theorem skewCompletion_skew (f : V → V → Dual X) : Skew (skewCompletion f) := by
  intro i j
  exact (neg_sub _ _).symm

theorem skewCompletion_mass_le (f : V → V → Dual X) :
    mass (skewCompletion f) ≤ ∑ i, ∑ j, ‖f i j‖ := by
  have h : (∑ i, ∑ j, ‖skewCompletion f i j‖) ≤
      ∑ i, ∑ j, (‖f i j‖ + ‖f j i‖) :=
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => norm_sub_le _ _
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => ‖f j i‖)] at h
  unfold mass
  linarith

theorem skewCompletion_pairing (f : V → V → Dual X) (g : V → V → X) (hg : Skew g) :
    pairing (skewCompletion f) g = ∑ i, ∑ j, f i j (g i j) := by
  have h : (∑ i, ∑ j, f j i (g i j)) = -(∑ i, ∑ j, f i j (g i j)) := by
    calc
      _ = ∑ i, ∑ j, f i j (g j i) := Finset.sum_comm
      _ = _ := by
        have he : ∀ i j, f i j (g j i) = -(f i j (g i j)) :=
          fun i j => by rw [hg i j, map_neg]
        simp only [he, Finset.sum_neg_distrib]
  simp only [pairing, skewCompletion, ContinuousLinearMap.sub_apply,
    Finset.sum_sub_distrib, h]
  ring

theorem mass_pos_of_pairing_pos {f : V → V → Dual X} {g : V → V → X}
    (h : 0 < pairing f g) : 0 < mass f := by
  by_contra! hM
  have hz : mass f = 0 := le_antisymm hM (mass_nonneg f)
  have hsum : ∑ i, ∑ j, ‖f i j‖ = 0 := by unfold mass at hz; linarith
  have hrow (i : V) : ∑ j, ‖f i j‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp hsum i (Finset.mem_univ _)
  have hzero (i j : V) : f i j = 0 := by
    apply norm_eq_zero.mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp
      (hrow i) j (Finset.mem_univ _)
  simp [pairing, hzero] at h

end Orient

end SimpleGraph.PinnedFlow
