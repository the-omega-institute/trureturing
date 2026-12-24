/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extreme points are sparse lifts of the vertices of the retained height region. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges
import Mathlib.Analysis.Convex.Extreme

/-! Vertex criteria for the coordinate and height descriptions of adjacent-block polytopes. -/

set_option autoImplicit false

open Set
open scoped BigOperators Pointwise

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m a : ℕ}

private theorem halfspaces_extreme {E I : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite I] (L : I → E →ₗ[ℝ] ℝ) (B : I → ℝ) (x : E) :
    x ∈ ({y | ∀ i, L i y ≤ B i} : Set E).extremePoints ℝ ↔
      (∀ i, L i x ≤ B i) ∧ ∀ d, (∀ i, L i x = B i → L i d = 0) → d = 0 := by
  classical
  constructor
  · intro hx
    refine ⟨hx.1, fun d hd => ?_⟩
    let δ (i : I) := if L i x = B i then 1 else (B i - L i x) / (|L i d| + 1)
    have hδ (i : I) : 0 < δ i := by
      by_cases hi : L i x = B i
      · simp [δ, hi]
      · simp only [δ, hi, ite_false]
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.1 i) hi)) (by positivity)
    have hsmall : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ δ i := by
      let _ := Fintype.ofFinite I
      rcases (Finset.univ : Finset I).eq_empty_or_nonempty with he | he
      · exact ⟨1, one_pos, fun i => False.elim (by simpa [he] using Finset.mem_univ i)⟩
      · exact ⟨_, (Finset.lt_inf'_iff he).mpr (fun i _ => hδ i),
          fun i => Finset.inf'_le δ (Finset.mem_univ i)⟩
    obtain ⟨ε, hε, hεδ⟩ := hsmall
    have hbound (i : I) : ε * |L i d| ≤ B i - L i x := by
      by_cases hi : L i x = B i
      · simp [hi, hd i hi]
      have hden : 0 < |L i d| + 1 := by positivity
      have h := (le_div_iff₀ hden).mp (by simpa [δ, hi] using hεδ i)
      linarith
    have hplus : x + ε • d ∈ ({y | ∀ i, L i y ≤ B i} : Set E) := by
      intro i
      rw [map_add, map_smul, smul_eq_mul]
      linarith [hbound i, mul_le_mul_of_nonneg_left (le_abs_self (L i d)) hε.le]
    have hminus : x - ε • d ∈ ({y | ∀ i, L i y ≤ B i} : Set E) := by
      intro i
      rw [map_sub, map_smul, smul_eq_mul]
      linarith [hbound i, mul_le_mul_of_nonneg_left (neg_abs_le (L i d)) hε.le]
    let _ := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
    have h := hx.2 hplus hminus (mem_openSegment_add_sub x (ε • d))
    exact (smul_eq_zero.mp (add_left_cancel (h.trans (add_zero x).symm))).resolve_left hε.ne'
  · rintro ⟨hx, hzero⟩
    refine ⟨hx, ?_⟩
    intro y hy z hz hseg
    obtain ⟨s, t, hs, ht, hst, hxyz⟩ := hseg
    apply sub_eq_zero.mp
    apply hzero
    intro i hi
    have hyi : L i y ≤ B i := hy i
    have hzi : L i z ≤ B i := hz i
    have hh := congrArg (L i) hxyz
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hi] at hh
    rw [map_sub, hi]
    by_contra hn
    have hlt : L i y < B i := lt_of_le_of_ne hyi (sub_ne_zero.mp hn)
    have h₁ := mul_lt_mul_of_pos_left hlt hs
    have h₂ := mul_le_mul_of_nonneg_left hzi ht.le
    have hsum : s * B i + t * B i = B i := by rw [← add_mul, hst, one_mul]
    linarith

/-- Sum of the coordinates in each block, as a linear map. -/
def blockSums (a : ℕ) : (Fin (m * a) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun v => ∑ k : Fin a, LinearMap.proj (finProdFinEquiv (v, k))

@[simp] theorem blockSums_apply (x : Fin (m * a) → ℝ) (v : Fin m) :
    blockSums a x v = ∑ k : Fin a, x (finProdFinEquiv (v, k)) := by
  simp [blockSums]

/-- Insert the height at a chosen coordinate of each block. -/
def placeHeights (slot : Fin m → Fin a) (h : Fin m → ℝ) (i : Fin (m * a)) : ℝ :=
  if (finProdFinEquiv.symm i).2 = slot (finProdFinEquiv.symm i).1
  then h (finProdFinEquiv.symm i).1 else 0

@[simp] theorem placeHeights_apply (slot : Fin m → Fin a) (h : Fin m → ℝ) (v : Fin m)
    (k : Fin a) :
    placeHeights slot h (finProdFinEquiv (v, k)) = if k = slot v then h v else 0 := by
  simp [placeHeights]

@[simp] theorem blockSums_placeHeights (slot : Fin m → Fin a) (h : Fin m → ℝ) :
    blockSums a (placeHeights slot h) = h := by
  ext v
  simp

private theorem eq_placeHeights {slot : Fin m → Fin a} {x : Fin (m * a) → ℝ}
    (hx : ∀ v k, k ≠ slot v → x (finProdFinEquiv (v, k)) = 0) :
    x = placeHeights slot (blockSums a x) := by
  funext i
  obtain ⟨⟨v, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [placeHeights_apply]
  split_ifs with hk
  · subst k
    rw [blockSums_apply, Finset.sum_eq_single (slot v)]
    · exact fun j _ hj => hx v j hj
    · simp
  · exact hx v k hk

/-- Height halfspaces indexed by the edges retained for the original capacities. -/
def heightRegion (g : Shape m) (b B : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {h | (∀ v, 0 ≤ h v) ∧ ∀ e, Retained g b e → h e + h (next e) ≤ B e}

/-- The only allowed direction at a height vertex is zero. Allowed directions vanish
at zero heights and have opposite values across tight retained edges. -/
theorem height_extreme_iff (g : Shape m) (b B : Fin m → ℝ) (h : Fin m → ℝ) :
    h ∈ (heightRegion g b B).extremePoints ℝ ↔ h ∈ heightRegion g b B ∧
      ∀ d : Fin m → ℝ, (∀ v, h v = 0 → d v = 0) →
        (∀ e, Retained g b e → h e + h (next e) = B e → d e + d (next e) = 0) → d = 0 := by
  classical
  let L : Fin m ⊕ {e // Retained g b e} → (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun v => -(LinearMap.proj v : (Fin m → ℝ) →ₗ[ℝ] ℝ))
      (fun e => (LinearMap.proj e.val : (Fin m → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (next e.val))
  let C : Fin m ⊕ {e // Retained g b e} → ℝ := Sum.elim (fun _ => 0) (fun e => B e.val)
  have hset : heightRegion g b B = {u | ∀ i, L i u ≤ C i} := by
    ext u
    simp [heightRegion, L, C, Sum.forall, Subtype.forall]
  rw [hset, halfspaces_extreme L C]
  simp only [mem_ofPred_eq, L, C, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.proj_apply, neg_eq_zero, Subtype.forall,
    and_congr_right_iff]
  intro _
  constructor
  · intro hx d hd he
    exact hx d ⟨hd, he⟩
  · rintro hx d ⟨hd, he⟩
    exact hx d hd he

private theorem coordinate_extreme_iff (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 ≤ t) (x : Fin (m * a) → ℝ) :
    x ∈ (t • polytope g b a).extremePoints ℝ ↔ x ∈ t • polytope g b a ∧
      ∀ d : Fin (m * a) → ℝ, (∀ i, x i = 0 → d i = 0) →
        (∀ e, Retained g b e → edgeSum x e = t * b e → edgeSum d e = 0) → d = 0 := by
  classical
  let L : Fin (m * a) ⊕ {e // Retained g b e} → (Fin (m * a) → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => -LinearMap.proj i) (fun e => (edgeForm e.val).toLinearMap)
  let C : Fin (m * a) ⊕ {e // Retained g b e} → ℝ := Sum.elim (fun _ => 0) (fun e => t * b e.val)
  have hset : t • polytope g b a = {u | ∀ i, L i u ≤ C i} := by
    ext u
    rw [mem_scaled_iff g hb ht]
    simp [L, C, Sum.forall, Subtype.forall, edgeForm_apply]
  rw [hset, halfspaces_extreme L C]
  simp only [mem_ofPred_eq, L, C, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply,
    LinearMap.proj_apply, ContinuousLinearMap.coe_coe, edgeForm_apply, neg_eq_zero,
    Subtype.forall, and_congr_right_iff]
  intro _
  constructor
  · intro hx d hd he
    exact hx d ⟨hd, he⟩
  · rintro hx d ⟨hd, he⟩
    exact hx d hd he

private theorem support_of_extreme (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 ≤ t) {x : Fin (m * a) → ℝ}
    (hx : x ∈ (t • polytope g b a).extremePoints ℝ) (v : Fin m) {k j : Fin a}
    (hk : x (finProdFinEquiv (v, k)) ≠ 0) (hj : x (finProdFinEquiv (v, j)) ≠ 0) :
    k = j := by
  by_contra hne
  let r : Fin m → ℝ := Pi.single v 1
  let d := placeHeights (fun _ => k) r - placeHeights (fun _ => j) r
  have hs : blockSums a d = 0 := by simp [d]
  have hd := ((coordinate_extreme_iff g hb ht x).mp hx).2 d
  have hd₀ : d = 0 := hd (by
    intro i hi
    obtain ⟨⟨w, l⟩, rfl⟩ := finProdFinEquiv.surjective i
    change placeHeights (fun _ => k) r _ - placeHeights (fun _ => j) r _ = 0
    simp only [placeHeights_apply]
    by_cases hw : w = v
    · subst w
      have hlk : l ≠ k := fun h => hk (by simpa only [h] using hi)
      have hlj : l ≠ j := fun h => hj (by simpa only [h] using hi)
      simp [hlk, hlj]
    · simp [r, Pi.single_eq_of_ne hw]) (by
    intro e _ _
    rw [edgeSum_blocks g, ← blockSums_apply, ← blockSums_apply, hs]
    simp)
  have h := congrFun hd₀ (finProdFinEquiv (v, k))
  change placeHeights (fun _ => k) r _ - placeHeights (fun _ => j) r _ = 0 at h
  simp [r, hne] at h

/-- All vertices, in every nonnegative dilation, are exactly the lifts of height
vertices obtained by choosing one coordinate in each block. -/
theorem extreme_scaled_iff (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 ≤ t) (x : Fin (m * a) → ℝ) :
    x ∈ (t • polytope g b a).extremePoints ℝ ↔
      ∃ slot : Fin m → Fin a, x = placeHeights slot (blockSums a x) ∧
        blockSums a x ∈ (heightRegion g b (fun e => t * b e)).extremePoints ℝ := by
  classical
  let h := blockSums a x
  constructor
  · intro hx
    obtain ⟨hxP, hxdir⟩ := (coordinate_extreme_iff g hb ht x).mp hx
    obtain ⟨hx₀, hxedge⟩ := (mem_scaled_iff g hb ht x).mp hxP
    have hs (v : Fin m) : ∃ k : Fin a, ∀ j, j ≠ k → x (finProdFinEquiv (v, j)) = 0 := by
      by_cases hnon : ∃ k : Fin a, x (finProdFinEquiv (v, k)) ≠ 0
      · obtain ⟨k, hk⟩ := hnon
        exact ⟨k, fun j hj => not_not.mp (fun hn => hj (support_of_extreme g hb ht hx v hn hk))⟩
      · exact ⟨⟨0, ha⟩, fun j _ => not_not.mp (fun hn => hnon ⟨j, hn⟩)⟩
    choose slot hslot using hs
    have hxslot : x = placeHeights slot h := eq_placeHeights hslot
    refine ⟨slot, hxslot, (height_extreme_iff g b _ h).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro v
      rw [show h = blockSums a x from rfl, blockSums_apply]
      exact Finset.sum_nonneg (fun k _ => hx₀ _)
    · intro e he
      simpa only [h, blockSums_apply, ← edgeSum_blocks g] using hxedge e he
    · intro d hd₀ hdedge
      have hz : placeHeights slot d = 0 := hxdir _ (by
        intro i hi
        obtain ⟨⟨v, k⟩, rfl⟩ := finProdFinEquiv.surjective i
        rw [hxslot, placeHeights_apply] at hi
        rw [placeHeights_apply]
        split_ifs at hi ⊢ with hk
        · exact hd₀ v hi
        · rfl) (by
        intro e he hxe
        rw [edgeSum_blocks g, ← blockSums_apply, ← blockSums_apply, blockSums_placeHeights]
        exact hdedge e he (by simpa only [h, blockSums_apply, ← edgeSum_blocks g] using hxe))
      simpa using congrArg (blockSums a) hz
  · rintro ⟨slot, hxslot, hh⟩
    obtain ⟨⟨hh₀, hhedge⟩, hhdir⟩ := (height_extreme_iff g b _ h).mp hh
    refine (coordinate_extreme_iff g hb ht x).mpr ⟨(mem_scaled_iff g hb ht x).mpr ⟨?_, ?_⟩, ?_⟩
    · intro i
      rw [hxslot]
      unfold placeHeights
      split_ifs
      · exact hh₀ _
      · exact le_rfl
    · intro e he
      simpa only [h, blockSums_apply, ← edgeSum_blocks g] using hhedge e he
    · intro d hd₀ hdedge
      have hdz v k (hk : k ≠ slot v) : d (finProdFinEquiv (v, k)) = 0 :=
        hd₀ _ (by rw [hxslot, placeHeights_apply, ite_eq_right hk])
      have hdslot : d = placeHeights slot (blockSums a d) := eq_placeHeights hdz
      have hz : blockSums a d = 0 := hhdir _ (by
        intro v hv
        rw [blockSums_apply, Finset.sum_eq_single (slot v)]
        · exact hd₀ (finProdFinEquiv (v, slot v))
            (by rw [hxslot, placeHeights_apply, ite_eq_left rfl]; exact hv)
        · exact fun k _ hk => hdz v k hk
        · simp) (by
        intro e he hxe
        simpa only [blockSums_apply, ← edgeSum_blocks g] using
          hdedge e he (by simpa only [h, blockSums_apply, ← edgeSum_blocks g] using hxe))
      rw [hdslot, hz]
      funext i
      simp [placeHeights]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
