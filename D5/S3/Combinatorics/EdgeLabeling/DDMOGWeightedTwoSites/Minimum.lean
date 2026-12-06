/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight
   digest: The two-site weighted ornament minimum is eight arcs at every order at least eight. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions

/-! The two-site case of the sparsest ornament question for order at least eight.
The attainment uses the same eight internal arcs at every order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

private def arcs : Finset (Fin 8 × Fin 8) :=
  {(0, 3), (1, 7), (2, 0), (2, 3), (3, 7), (5, 1), (5, 2), (7, 5)}

private def core : Digraph (Fin 8) := ⟨fun u v => (u, v) ∈ arcs⟩

private def label {k : ℕ} (i : Fin k) : ℤ := (i.val : ℤ) + 3

private def baseLabel (i : Fin 2) : ℤ := (i.val : ℤ) + 1

private def values : Fin 8 → ℤ := ![-1, -2, -1, -2, 0, 1, 0, 2]

private theorem core_oriented : Std.Asymm core.Adj := by
  refine ⟨?_⟩
  change ∀ u v : Fin 8, (u, v) ∈ arcs → (v, u) ∈ arcs → False
  decide +kernel

private theorem core_weight (i : Fin 8) : weight core label i = values i := by
  fin_cases i <;> norm_num [weight, core, arcs, label, values, Fin.sum_univ_succ]

private def extendedArcs {k : ℕ} (e : Fin 8 ↪ Fin k) : Finset (Fin k × Fin k) :=
  arcs.map (e.prodMap e)

private def extend {k : ℕ} (e : Fin 8 ↪ Fin k) : Digraph (Fin k) :=
  ⟨fun u v => (u, v) ∈ extendedArcs e⟩

private theorem adj_extend {k : ℕ} (e : Fin 8 ↪ Fin k) (u v : Fin k) :
    (extend e).Adj u v ↔ ∃ i j, core.Adj i j ∧ e i = u ∧ e j = v := by
  change (u, v) ∈ arcs.map (e.prodMap e) ↔ _
  simp only [mem_map, Prod.exists, Function.Embedding.coe_prodMap, Prod.map_apply,
    Prod.mk.injEq, core]

private theorem adj_on_image {k : ℕ} (e : Fin 8 ↪ Fin k) (i j : Fin 8) :
    (extend e).Adj (e i) (e j) ↔ core.Adj i j := by
  rw [adj_extend]
  simp [e.injective.eq_iff]

private theorem extend_oriented {k : ℕ} (e : Fin 8 ↪ Fin k) : Std.Asymm (extend e).Adj := by
  refine ⟨fun u v huv hvu => ?_⟩
  obtain ⟨i, j, hij, rfl, rfl⟩ := (adj_extend e u v).mp huv
  exact core_oriented.asymm i j hij ((adj_on_image e j i).mp hvu)

private theorem extended_count {k : ℕ} (e : Fin 8 ↪ Fin k) : edgeCount (extend e) = 8 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  have hs : univ.filter (fun p => (extend e).Adj p.1 p.2) = extendedArcs e := by
    ext p
    simp [extend]
  rw [hs, extendedArcs, card_map]
  decide +kernel

private theorem extended_weight {k : ℕ} (hk : 8 ≤ k) (i : Fin 8) :
    weight (extend (Fin.castLEEmb hk)) label (Fin.castLEEmb hk i) = values i := by
  classical
  let e := Fin.castLEEmb hk
  change weight (extend e) label (e i) = _
  rw [← core_weight]
  have restrict (g : Fin k → ℤ) (hg : ∀ v ∉ Set.range e, g v = 0) :
      (∑ v, g v) = ∑ j, g (e j) := by
    rw [← sum_map]
    exact (sum_subset (subset_univ _) fun v _ hv => hg v (by simpa using hv)).symm
  have hin (v : Fin k) (hv : v ∉ Set.range e) : ¬ (extend e).Adj v (e i) := by
    intro ha
    obtain ⟨j, _, _, hj, _⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  have hout (v : Fin k) (hv : v ∉ Set.range e) : ¬ (extend e).Adj (e i) v := by
    intro ha
    obtain ⟨_, j, _, _, hj⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  simp only [weight, Set.mem_ofPred_eq]
  rw [restrict _ (fun v hv => ite_eq_right (hin v hv)),
    restrict _ (fun v hv => ite_eq_right (hout v hv))]
  simp only [adj_on_image]
  rfl

private theorem isolated_weight {k : ℕ} (e : Fin 8 ↪ Fin k) {v : Fin k}
    (hv : v ∉ Set.range e) : weight (extend e) label v = 0 := by
  classical
  have hin (u : Fin k) : ¬ (extend e).Adj u v := by
    intro ha
    obtain ⟨_, j, _, _, hj⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨j, hj⟩
  have hout (u : Fin k) : ¬ (extend e).Adj v u := by
    intro ha
    obtain ⟨i, _, _, hi, _⟩ := (adj_extend e _ _).mp ha
    exact hv ⟨i, hi⟩
  simp [weight, hin, hout]

private theorem label_bijOn (k : ℕ) :
    Set.BijOn (label : Fin k → ℤ) Set.univ (Set.Icc 3 (2 + (k : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    have := x.isLt
    simp only [Set.mem_Icc, label]
    omega
  · intro x _ y _ he
    apply Fin.ext
    simp only [label] at he
    omega
  · intro y hy
    simp only [Set.mem_Icc] at hy
    refine ⟨⟨(y - 3).toNat, by omega⟩, Set.mem_univ _, ?_⟩
    simp only [label]
    omega

open Classical in
private theorem extended_attaches (k : ℕ) (hk : 8 ≤ k) :
    UnshiftedAttachment 2 ⊥ baseLabel (extend (Fin.castLEEmb hk)) label := by
  let e := Fin.castLEEmb hk
  let w := weight (extend e) label
  have hg : IsDDMLabeling ⊥ baseLabel := edgeless_ddm 2
  have hw (i : Fin 8) : w (e i) = values i := extended_weight hk i
  have hzero (v : Fin k) (hv : v ∉ Set.range e) : w v = 0 := isolated_weight e hv
  have fibres (c : ℤ) (hc : c ≠ 0) :
      (univ.filter (fun i => values i = c)).map e = univ.filter (fun v => w v = c) := by
    ext v
    simp only [mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hw i).trans hi
    · intro hv
      by_cases he : v ∈ Set.range e
      · obtain ⟨i, rfl⟩ := he
        exact ⟨i, (hw i).symm.trans hv, rfl⟩
      · exact False.elim (hc (hv.symm.trans (hzero v he)))
  have hfit (v : Fin k) : w v = 0 ∨ ∃ u, |w v| = baseLabel u := by
    by_cases he : v ∈ Set.range e
    · obtain ⟨i, rfl⟩ := he
      rw [hw]
      exact (show ∀ i : Fin 8, values i = 0 ∨ ∃ u, |values i| = baseLabel u by
        decide +kernel) i
    · exact Or.inl (hzero v he)
  have hbal (v : Fin 2) :
      (∑ i with w i = baseLabel v, label i) = ∑ i with w i = -baseLabel v, label i := by
    have hne : baseLabel v ≠ 0 := by unfold baseLabel; omega
    rw [← fibres _ hne, ← fibres _ (neg_ne_zero.mpr hne), sum_map, sum_map]
    change (∑ i with values i = baseLabel v, label i) =
      ∑ i with values i = -baseLabel v, label i
    exact (show ∀ v : Fin 2, (∑ i with values i = baseLabel v, label i) =
      ∑ i with values i = -baseLabel v, label i from by decide +kernel) v
  have hset : (univ.image fun v => |w v|).erase 0 = {1, 2} := by
    ext a
    simp only [mem_erase, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, v, rfl⟩
      obtain hz | ⟨u, hu⟩ := hfit v
      · simp [hz] at ha
      · rw [hu]
        fin_cases u <;> decide +kernel
    · rintro (rfl | rfl)
      · exact ⟨by decide, e 5, by rw [hw]; decide +kernel⟩
      · exact ⟨by decide, e 7, by rw [hw]; decide +kernel⟩
  refine (unshiftedAttachment_iff hg).mpr
    ⟨?_, asymm_def.mpr (by simp), extend_oriented e, hfit, ?_, ?_⟩
  · simpa using label_bijOn k
  · intro v
    simpa only [sum_filter] using hbal v
  · change ((univ.image fun v => |w v|).erase 0).card = 2
    rw [hset, card_pair (by decide)]

/-- For every ornament order of at least eight, the universal eight-arc lower
bound is attained on the edgeless base with labels one and two. -/
theorem twoSites_minimum_eight (k : ℕ) (hk : 8 ≤ k) :
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ), IsDDMLabeling G g → Fintype.card W = k →
      UnshiftedAttachment 2 G g H h → 8 ≤ edgeCount H) ∧
    (∃ (g : Fin 2 → ℤ) (H : Digraph (Fin k)) (h : Fin k → ℤ),
      IsDDMLabeling ⊥ g ∧ UnshiftedAttachment 2 ⊥ g H h ∧ edgeCount H = 8) := by
  refine ⟨fun G g H h hg _ ha => CycleObstructions.eight_le_edgeCount G g H h hg ha, ?_⟩
  exact ⟨baseLabel, extend (Fin.castLEEmb hk), label, edgeless_ddm 2, extended_attaches k hk,
    extended_count _⟩

#print axioms twoSites_minimum_eight

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.Minimum
