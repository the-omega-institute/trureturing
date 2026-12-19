/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Neighboring capacities determine the retained edges of adjacent-block polytopes. -/

import D5.S3.Combinatorics.Geometry.AlternatingAdjacentSumGorenstein
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The retained halfspaces of real polytopes with adjacent block-sum bounds. -/

set_option autoImplicit false

open Set
open scoped BigOperators Pointwise

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

/-- The cyclic order with its wraparound edge included for cycles and omitted for paths. -/
structure Shape (m : ℕ) where
  cyclic : Bool
  two_le : 2 ≤ m
  three_le : cyclic = true → 3 ≤ m

variable {m a : ℕ}

def next (e : Fin m) : Fin m := finRotate m e
def prev (e : Fin m) : Fin m := (finRotate m).symm e

def Shape.Active (g : Shape m) (e : Fin m) : Prop :=
  g.cyclic = true ∨ e.val + 1 < m

def Retained (g : Shape m) (b : Fin m → ℝ) (e : Fin m) : Prop :=
  g.Active e ∧ (g.Active (prev e) → g.Active (next e) → b e < b (prev e) + b (next e))

def edgeCoords (a : ℕ) (e : Fin m) : Finset (Fin (m * a)) :=
  (({e, next e} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin a))).map
    finProdFinEquiv.toEmbedding

def edgeSum {R : Type*} [AddCommMonoid R] (x : Fin (m * a) → R) (e : Fin m) : R :=
  ∑ i ∈ edgeCoords a e, x i

def polytope (g : Shape m) (b : Fin m → ℝ) (a : ℕ) : Set (Fin (m * a) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ e, g.Active e → edgeSum x e ≤ b e}

@[simp] private theorem next_prev (e : Fin m) : next (prev e) = e :=
  (finRotate m).apply_symm_apply e

@[simp] private theorem prev_next (e : Fin m) : prev (next e) = e :=
  (finRotate m).symm_apply_apply e

private theorem next_val (g : Shape m) (e : Fin m) :
    (next e).val = if e.val + 1 < m then e.val + 1 else 0 := by
  have := e.neZero
  unfold next
  rw [finRotate_apply, Fin.add_def, Fin.val_one', Nat.mod_eq_of_lt (show 1 < m from g.two_le)]
  change (e.val + 1) % m = _
  have := e.isLt
  by_cases h : e.val + 1 < m
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h, show e.val + 1 = m by omega, Nat.mod_self]

private theorem next_ne (g : Shape m) (e : Fin m) : next e ≠ e := by
  intro h
  have he := e.isLt
  have hh := congrArg Fin.val h
  rw [next_val g] at hh
  have := g.two_le
  split_ifs at hh <;> omega

private theorem next_next_ne (g : Shape m) {e : Fin m}
    (he : g.Active e) (hn : g.Active (next e)) : next (next e) ≠ e := by
  intro h
  have hh := congrArg Fin.val h
  change (next (next e)).val = e.val at hh
  have h₁ := next_val g e
  have h₂ := next_val g (next e)
  have hj := e.isLt
  have hm := g.two_le
  have hsize : g.cyclic = true → 3 ≤ m := g.three_le
  have hactive₁ : g.cyclic = true ∨ e.val + 1 < m := he
  have hactive₂ : g.cyclic = true ∨ (next e).val + 1 < m := hn
  by_cases hfirst : e.val + 1 < m
  · rw [ite_eq_left hfirst] at h₁
    by_cases hsecond : (next e).val + 1 < m
    · rw [ite_eq_left hsecond] at h₂
      omega
    · rw [ite_eq_right hsecond] at h₂
      have hcycle := hactive₂.resolve_right hsecond
      have := hsize hcycle
      omega
  · rw [ite_eq_right hfirst] at h₁
    rw [ite_eq_left (show (next e).val + 1 < m by omega)] at h₂
    have hcycle := hactive₁.resolve_right hfirst
    have := hsize hcycle
    omega

private theorem prev_ne (g : Shape m) (e : Fin m) : prev e ≠ e := by
  intro h
  exact next_ne g e (by simpa only [next_prev] using (congrArg (next (m := m)) h).symm)

private theorem incident (g : Shape m) (v : Fin m) :
    g.Active v ∨ g.Active (prev v) := by
  by_cases hv : g.Active v
  · exact Or.inl hv
  · right
    have hlast : v.val + 1 = m := by
      have := v.isLt
      unfold Shape.Active at hv
      omega
    right
    have hprev := next_val g (prev v)
    rw [next_prev] at hprev
    have := g.two_le
    split_ifs at hprev <;> omega

private theorem edgeSum_blocks {R : Type*} [AddCommMonoid R]
    (g : Shape m) (x : Fin (m * a) → R) (e : Fin m) :
    edgeSum x e = (∑ k : Fin a, x (finProdFinEquiv (e, k))) +
      ∑ k : Fin a, x (finProdFinEquiv (next e, k)) := by
  classical
  unfold edgeSum edgeCoords
  rw [Finset.sum_map, Finset.sum_product, Finset.sum_pair (Ne.symm (next_ne g e))]
  rfl

theorem edgeCoords_card (g : Shape m) (a : ℕ) (e : Fin m) :
    (edgeCoords a e).card = 2 * a := by
  classical
  rw [edgeCoords, Finset.card_map, Finset.card_product, Finset.card_pair (Ne.symm (next_ne g e))]
  simp

theorem edgeSum_const (g : Shape m) {R : Type*} [AddCommMonoid R]
    (a : ℕ) (r : R) (e : Fin m) :
    edgeSum (fun _ : Fin (m * a) => r) e = (2 * a : ℕ) • r := by
  simp [edgeSum, edgeCoords_card g]

private theorem deleted_neighbors_retained (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m} (he : g.Active e)
    (hd : ¬ Retained g b e) :
    Retained g b (prev e) ∧ Retained g b (next e) ∧ b (prev e) + b (next e) ≤ b e := by
  classical
  have h : ¬ (g.Active (prev e) → g.Active (next e) →
      b e < b (prev e) + b (next e)) := fun h => hd ⟨he, h⟩
  push Not at h
  obtain ⟨hl, hr, hsum⟩ := h
  refine ⟨⟨hl, ?_⟩, ⟨hr, ?_⟩, hsum⟩
  · intro hf _
    have := hb (prev (prev e)) hf
    have := hb (next e) hr
    rw [next_prev]
    linarith
  · intro _ hf
    have := hb (next (next e)) hf
    have := hb (prev e) hl
    rw [prev_next]
    linarith

private theorem retained_incident (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (v : Fin m) :
    Retained g b v ∨ Retained g b (prev v) := by
  classical
  rcases incident g v with h | h
  · by_cases hv : Retained g b v
    · exact Or.inl hv
    · exact Or.inr (deleted_neighbors_retained g hb h hv).1
  · by_cases hv : Retained g b (prev v)
    · exact Or.inr hv
    · exact Or.inl (by simpa only [next_prev] using (deleted_neighbors_retained g hb h hv).2.1)

private theorem edgeSum_le_neighbors (g : Shape m) (x : Fin (m * a) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (e : Fin m) :
    edgeSum x e ≤ edgeSum x (prev e) + edgeSum x (next e) := by
  simp only [edgeSum_blocks g, next_prev]
  have hl : 0 ≤ ∑ k : Fin a, x (finProdFinEquiv (prev e, k)) :=
    Finset.sum_nonneg (fun k _ => hx _)
  have hr : 0 ≤ ∑ k : Fin a, x (finProdFinEquiv (next (next e), k)) :=
    Finset.sum_nonneg (fun k _ => hx _)
  linarith

theorem mem_polytope_iff_retained (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (x : Fin (m * a) → ℝ) :
    x ∈ polytope g b a ↔ (∀ i, 0 ≤ x i) ∧
      ∀ e, Retained g b e → edgeSum x e ≤ b e := by
  classical
  constructor
  · intro hx
    exact ⟨hx.1, fun e he => hx.2 e he.1⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun e he => ?_⟩
    by_cases hd : Retained g b e
    · exact h e hd
    · obtain ⟨hl, hr, hsum⟩ := deleted_neighbors_retained g hb he hd
      exact (edgeSum_le_neighbors g x hx e).trans ((add_le_add (h _ hl) (h _ hr)).trans hsum)

private theorem exists_small (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, g.Active e → δ ≤ b e := by
  classical
  let caps : Fin m → ℝ := fun e => if g.Active e then b e else 1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := g.two_le; omega⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne caps, ?_, fun e he => ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro e _
    by_cases he : g.Active e
    · simpa [caps, he] using hb e he
    · simp [caps, he]
  · exact (Finset.inf'_le caps (Finset.mem_univ e)).trans (by simp [caps, he])

private theorem edge_heights (g : Shape m) (ha : 0 < a) (h : Fin m → ℝ) (e : Fin m) :
    edgeSum (fun i : Fin (m * a) => h (finProdFinEquiv.symm i).1 / a) e =
      h e + h (next e) := by
  have haR : (a : ℝ) ≠ 0 := by positivity
  simp only [edgeSum_blocks g, Equiv.symm_apply_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem strict_edge_point (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m} (he : Retained g b e) :
    ∃ x : Fin (m * a) → ℝ, (∀ i, 0 < x i) ∧ edgeSum x e = b e ∧
      ∀ f, g.Active f → f ≠ e → edgeSum x f < b f := by
  classical
  let L := if g.Active (prev e) then b (prev e) else b e + 1
  let R := if g.Active (next e) then b (next e) else b e + 1
  have hepos := hb e he.1
  have hL : 0 < L := by
    dsimp [L]
    split_ifs with h
    · exact hb _ h
    · linarith
  have hR : 0 < R := by
    dsimp [R]
    split_ifs with h
    · exact hb _ h
    · linarith
  have hLR : b e < L + R := by
    by_cases hl : g.Active (prev e) <;> by_cases hr : g.Active (next e)
    · simpa [L, R, hl, hr] using he.2 hl hr
    · simp [L, R, hl, hr]
      linarith [hb _ hl]
    · simp [L, R, hl, hr]
      linarith [hb _ hr]
    · simp [L, R, hl, hr]
      linarith
  have hab : max 0 (b e - R) < min (b e) L := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hepos, hL⟩, by constructor <;> linarith⟩
  let s := (max 0 (b e - R) + min (b e) L) / 2
  let t := b e - s
  have hslo : max 0 (b e - R) < s := by dsimp [s]; linarith
  have hshi : s < min (b e) L := by dsimp [s]; linarith
  have hs₀ : 0 < s := (le_max_left _ _).trans_lt hslo
  have hsL : s < L := hshi.trans_le (min_le_right _ _)
  have ht₀ : 0 < t := sub_pos.mpr (hshi.trans_le (min_le_left _ _))
  have htR : t < R := by
    have := (le_max_right 0 (b e - R)).trans_lt hslo
    dsimp [t]
    linarith
  obtain ⟨δ, hδ, hδle⟩ := exists_small g hb
  let ε := min δ (min (L - s) (R - t)) / 3
  have hε : 0 < ε := by
    apply div_pos
    · simp [lt_min_iff, hδ, hsL, htR]
    · norm_num
  have hεδ : ε ≤ δ / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεL : ε ≤ (L - s) / 3 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hεR : ε ≤ (R - t) / 3 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  let heights : Fin m → ℝ := fun f => if f = e then s else if f = next e then t else ε
  refine ⟨fun i => heights (finProdFinEquiv.symm i).1 / a, ?_, ?_, ?_⟩
  · intro i
    apply div_pos
    · dsimp [heights]
      split_ifs <;> assumption
    · positivity
  · rw [edge_heights g ha]
    simp [heights, next_ne g e, t]
  · intro f hf hfe
    rw [edge_heights g ha]
    by_cases hfl : f = prev e
    · subst f
      have hne : prev e ≠ next e := by
        intro h
        apply next_next_ne g hf (by simpa only [next_prev] using he.1)
        rw [next_prev]
        exact h.symm
      simp only [heights, hfe, hne, ite_false, next_prev, ite_true]
      have hcap : L = b (prev e) := ite_eq_left hf
      linarith
    by_cases hfr : f = next e
    · subst f
      simp only [heights, next_ne g e, ite_false, ite_true, next_next_ne g he.1 hf,
        next_ne g (next e)]
      have hcap : R = b (next e) := ite_eq_left hf
      linarith
    have hn₁ : next f ≠ e := fun h =>
      hfl (by simpa only [prev_next] using congrArg (prev (m := m)) h)
    have hn₂ : next f ≠ next e := fun h => hfe ((finRotate m).injective h)
    simp only [heights, hfe, hfr, hn₁, hn₂, ite_false]
    linarith [hδle f hf]

/-- An active edge belongs to the irredundant list exactly when it admits a
positive point tight there and strict at every other original edge. -/
theorem retained_iff_strict_edge_point (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m} (he : g.Active e) :
    Retained g b e ↔ ∃ x : Fin (m * a) → ℝ, (∀ i, 0 < x i) ∧ edgeSum x e = b e ∧
      ∀ f, g.Active f → f ≠ e → edgeSum x f < b f := by
  refine ⟨strict_edge_point g ha hb, ?_⟩
  rintro ⟨x, hx, hxe, hxf⟩
  by_contra hd
  obtain ⟨hl, hr, hsum⟩ := deleted_neighbors_retained g hb he hd
  have := hxf (prev e) hl.1 (prev_ne g e)
  have := hxf (next e) hr.1 (next_ne g e)
  have := edgeSum_le_neighbors g x (fun i => (hx i).le) e
  linarith

private theorem edgeSum_mul (x : Fin (m * a) → ℝ) (t : ℝ) (e : Fin m) :
    edgeSum (fun i => t * x i) e = t * edgeSum x e := by
  simp [edgeSum, Finset.mul_sum]

private theorem zero_of_retained (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (x : Fin (m * a) → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ e, Retained g b e → edgeSum x e ≤ 0) : x = 0 := by
  classical
  ext i
  let v := (finProdFinEquiv.symm i).1
  let k := (finProdFinEquiv.symm i).2
  have hi : finProdFinEquiv (v, k) = i := by
    simpa only [v, k, Prod.eta] using finProdFinEquiv.apply_symm_apply i
  have bound (e : Fin m) (he : Retained g b e)
      (h : v ∈ ({e, next e} : Finset (Fin m))) : x i ≤ 0 := by
    have hmem : i ∈ edgeCoords a e := by
      unfold edgeCoords
      apply Finset.mem_map.mpr
      exact ⟨(v, k), Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, hi⟩
    exact (Finset.single_le_sum (fun j _ => hx j) hmem).trans (hs e he)
  apply le_antisymm _ (hx i)
  rcases retained_incident g hb v with h | h
  · exact bound v h (by simp)
  · exact bound (prev v) h (by simp)

theorem mem_scaled_iff (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 ≤ t)
    (x : Fin (m * a) → ℝ) :
    x ∈ t • polytope g b a ↔ (∀ i, 0 ≤ x i) ∧
      ∀ e, Retained g b e → edgeSum x e ≤ t * b e := by
  rcases ht.eq_or_lt with rfl | ht
  · have hzero : (0 : Fin (m * a) → ℝ) ∈ polytope g b a :=
      ⟨fun _ => le_rfl, fun e he => by simpa [edgeSum] using (hb e he).le⟩
    rw [Set.zero_smul_set ⟨0, hzero⟩]
    constructor
    · rintro (rfl : x = 0)
      simp [edgeSum]
    · rintro ⟨hx, hs⟩
      exact zero_of_retained g hb x hx (by simpa using hs)
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy₀, hy₁⟩ := (mem_polytope_iff_retained g hb y).mp hy
    refine ⟨fun i => mul_nonneg ht.le (hy₀ i), fun e he => ?_⟩
    change edgeSum (fun i => t * y i) e ≤ t * b e
    rw [edgeSum_mul]
    exact mul_le_mul_of_nonneg_left (hy₁ e he) ht.le
  · rintro ⟨hx, hs⟩
    refine ⟨fun i => t⁻¹ * x i, (mem_polytope_iff_retained g hb _).mpr ?_, ?_⟩
    · refine ⟨fun i => mul_nonneg (inv_nonneg.mpr ht.le) (hx i), fun e he => ?_⟩
      rw [edgeSum_mul, ← div_eq_inv_mul, div_le_iff₀ ht, mul_comm]
      exact hs e he
    · ext i
      change t * (t⁻¹ * x i) = x i
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private noncomputable def edgeForm (e : Fin m) :
    (Fin (m * a) → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ edgeCoords a e, ContinuousLinearMap.proj i

private theorem edgeForm_apply (e : Fin m) (x : Fin (m * a) → ℝ) :
    edgeForm e x = edgeSum x e := by
  simp [edgeForm, edgeSum]

private theorem edgeForm_surjective (g : Shape m) (ha : 0 < a) (e : Fin m) :
    Function.Surjective (edgeForm (a := a) e) := by
  intro r
  have hcard : (2 * a : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ => r / (2 * a), ?_⟩
  rw [edgeForm_apply, edgeSum_const g, nsmul_eq_mul]
  push_cast
  field_simp

theorem mem_interior_scaled_iff (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 < t) (x : Fin (m * a) → ℝ) :
    x ∈ interior (t • polytope g b a) ↔ (∀ i, 0 < x i) ∧
      ∀ e, Retained g b e → edgeSum x e < t * b e := by
  constructor
  · intro hx
    refine ⟨fun i => ?_, fun e he => ?_⟩
    · apply (AlternatingAdjacentSumGorenstein.interior_coordinate i x).mp
      exact interior_mono (fun y hy => ((mem_scaled_iff g hb ht.le y).mp hy).1 i) hx
    · have hsub : t • polytope g b a ⊆ edgeForm e ⁻¹' Iic (t * b e) := by
        intro y hy
        change edgeForm e y ≤ t * b e
        rw [edgeForm_apply]
        exact ((mem_scaled_iff g hb ht.le y).mp hy).2 e he
      have h := interior_mono hsub hx
      rw [(edgeForm e).interior_preimage (edgeForm_surjective g ha e), interior_Iic] at h
      change edgeForm e x < t * b e at h
      rwa [edgeForm_apply] at h
  · rintro ⟨hx, hs⟩
    apply mem_interior.mpr
    let U : Set (Fin (m * a) → ℝ) := {y | (∀ i, 0 < y i) ∧
      ∀ e, Retained g b e → edgeSum y e < t * b e}
    refine ⟨U, ?_, ?_, ⟨hx, hs⟩⟩
    · rintro y ⟨hy, hys⟩
      exact (mem_scaled_iff g hb ht.le y).mpr
        ⟨fun i => (hy i).le, fun e he => (hys e he).le⟩
    · dsimp [U]
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_apply i)).inter ?_
      refine isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ => ?_
      simpa only [edgeForm_apply] using isOpen_lt (edgeForm (a := a) e).continuous
        (continuous_const (y := t * b e))

/-- Deleting a single original edge preserves the polytope exactly for a discarded edge. -/
theorem edge_redundant_iff (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m} (he : g.Active e) :
    ({x : Fin (m * a) → ℝ | (∀ i, 0 ≤ x i) ∧
      ∀ f, g.Active f → f ≠ e → edgeSum x f ≤ b f} = polytope g b a) ↔
      ¬ Retained g b e := by
  classical
  constructor
  · intro hEq hret
    obtain ⟨x, hx, hxe, hxs⟩ := strict_edge_point g ha hb hret
    let U : Set (Fin (m * a) → ℝ) := {y | (∀ i, 0 < y i) ∧
      ∀ f, g.Active f → f ≠ e → edgeSum y f < b f}
    have hU : IsOpen U := by
      dsimp [U]
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine (isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (continuous_apply i)).inter ?_
      refine isOpen_iInter_of_finite fun f => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => ?_
      simpa only [edgeForm_apply] using isOpen_lt (edgeForm (a := a) f).continuous
        (continuous_const (y := b f))
    have hsub : U ⊆ polytope g b a := by
      rw [← hEq]
      rintro y ⟨hy₀, hy₁⟩
      exact ⟨fun i => (hy₀ i).le, fun f hf hfe => (hy₁ f hf hfe).le⟩
    have hxP : x ∈ interior (polytope g b a) := mem_interior.mpr ⟨U, hsub, hU, hx, hxs⟩
    have hx₁ : x ∈ interior ((1 : ℝ) • polytope g b a) := by simpa using hxP
    have hlt := ((mem_interior_scaled_iff g ha hb one_pos x).mp hx₁).2 e hret
    rw [one_mul, hxe] at hlt
    exact lt_irrefl _ hlt
  · intro hd
    apply Subset.antisymm
    · rintro x ⟨hx, hs⟩
      apply (mem_polytope_iff_retained g hb x).mpr
      exact ⟨hx, fun f hf => hs f hf.1 (fun hfe => hd (hfe ▸ hf))⟩
    · intro x hx
      exact ⟨hx.1, fun f hf _ => hx.2 f hf⟩

theorem exists_retained_minimum (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) :
    ∃ e, Retained g b e ∧ ∀ f, g.Active f → b e ≤ b f := by
  classical
  let E : Finset (Fin m) := Finset.univ.filter g.Active
  let first : Fin m := ⟨0, by have := g.two_le; omega⟩
  have hfirst : g.Active first := Or.inr (by have := g.two_le; exact this)
  have hE : E.Nonempty := ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst⟩⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hE b
  have he' : g.Active e := (Finset.mem_filter.mp he).2
  have hle (f) (hf : g.Active f) : b e ≤ b f := by
    rw [← hmin]
    exact Finset.inf'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  refine ⟨e, ?_, hle⟩
  by_contra hd
  obtain ⟨hl, hr, hsum⟩ := deleted_neighbors_retained g hb he' hd
  linarith [hle _ hl.1, hb _ hr.1]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
