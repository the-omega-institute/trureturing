/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/HilbertStarPotentials
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hilbert potentials on a clique star. -/

import D5.S3.Combinatorics.Graph.Chordal.FiniteHilbertJung
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest
import Mathlib.Tactic.Module

/-! # Hilbert reconstruction on clique trees of height one -/

open scoped BigOperators

namespace SimpleGraph.HilbertStar

open ChordalResidualExtension

noncomputable def radius : ℝ := Real.sqrt 2
noncomputable def edgeRadius : ℝ := Real.sqrt (1 + 2 * radius)
noncomputable def weight : ℝ := (1 + edgeRadius - radius)⁻¹
noncomputable def bound : ℝ := 2 - (2 - radius) * weight

private theorem radius_sq : radius ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem radius_nonneg : 0 ≤ radius := Real.sqrt_nonneg _
private theorem edgeRadius_sq : edgeRadius ^ 2 = 1 + 2 * radius :=
  Real.sq_sqrt (by linarith [radius_nonneg])
private theorem edgeRadius_nonneg : 0 ≤ edgeRadius := Real.sqrt_nonneg _
private theorem radius_le_edgeRadius : radius ≤ edgeRadius := by
  have hr : 1 ≤ radius := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h radius_nonneg (by decide : 2 ≠ 0)
    rw [radius_sq] at hs
    norm_num at hs
  have hsq : radius ^ 2 ≤ edgeRadius ^ 2 := by rw [radius_sq, edgeRadius_sq]; linarith
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) edgeRadius_nonneg hsq

private theorem weight_nonneg : 0 ≤ weight :=
  inv_nonneg.mpr (by linarith [radius_le_edgeRadius])

private theorem weight_le_one : weight ≤ 1 := by
  unfold weight
  exact inv_le_one_of_one_le₀ (by linarith [radius_le_edgeRadius])

private theorem bound_eq_spokes : weight * radius + (1 - weight) * 2 = bound := by
  unfold bound
  ring

private theorem bound_eq_fresh : weight * edgeRadius + (1 - weight) * 1 = bound := by
  have hd : 1 + edgeRadius - radius ≠ 0 := by linarith [radius_le_edgeRadius]
  have h := inv_mul_cancel₀ hd
  change weight * (1 + edgeRadius - radius) = 1 at h
  unfold bound
  linarith

theorem one_le_bound : 1 ≤ bound := by
  have hr : 1 ≤ radius := by nlinarith [radius_nonneg, radius_sq]
  rw [← bound_eq_spokes]
  nlinarith [mul_nonneg weight_nonneg (sub_nonneg.mpr hr), weight_le_one]

theorem bound_lt : bound < 1621 / 1000 := by
  have hr : radius < 141422 / 100000 := by
    by_contra! h
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 141422 / 100000) h 2
    rw [radius_sq] at hs
    norm_num at hs
  have hz : edgeRadius < 195665 / 100000 := by
    by_contra! h
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 195665 / 100000) h 2
    rw [edgeRadius_sq] at hs
    norm_num at hs
    linarith
  have hd : 0 < 1 + edgeRadius - radius := by linarith [radius_le_edgeRadius]
  have h : (379 / 1000 : ℝ) < (2 - radius) / (1 + edgeRadius - radius) := by
    apply (lt_div_iff₀ hd).2
    linarith
  unfold bound weight
  rw [← div_eq_mul_inv]
  linarith

section Clouds

variable {I V E : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Nonempty I] in
private theorem center_bound (x : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ i j, ‖x i - x j‖ ≤ 2) : FiniteHilbertJung.variance x w ≤ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg (x i - x j)) (hx i j) 2)
        (mul_nonneg (hw i) (hw j))
  rw [FiniteHilbertJung.pair_sq x w hs] at h
  have he : ∑ i, ∑ j, w i * w j * (2 : ℝ) ^ 2 = 4 := by
    simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hs, one_mul]
    norm_num
  linarith

omit [Nonempty I] in
private theorem center_displacement (x y : I → E) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (z a : E) {r : ℝ}
    (hy : ∀ i, ‖y i - z‖ ≤ r) (hxy : ∀ i, ‖x i + a - y i‖ ≤ 1) :
    FiniteHilbertJung.variance x w + ‖a + FiniteHilbertJung.center x w - z‖ ^ 2
      ≤ (r + 1) ^ 2 := by
  have he (i : I) : ‖x i - (z - a)‖ ≤ r + 1 := by
    rw [show x i - (z - a) = (x i + a - y i) + (y i - z) by abel]
    exact (norm_add_le _ _).trans (by linarith [hxy i, hy i])
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he i) 2) (hw i)
  rw [FiniteHilbertJung.weighted_sq x w hs, ← Finset.sum_mul, hs, one_mul] at h
  rwa [show a + FiniteHilbertJung.center x w - z =
    FiniteHilbertJung.center x w - (z - a) by abel]

private theorem norm_mix_le {a b : E} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖weight • a + (1 - weight) • b‖ ≤ weight * A + (1 - weight) * B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg weight_nonneg, abs_of_nonneg (sub_nonneg.mpr weight_le_one)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha weight_nonneg)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr weight_le_one))

/-- Jointly fit incoming sites and fresh edges by interpolating their enclosing
centers with the values at one common separator vertex. -/
theorem exists_cloud_potentials (x : V → I → E) (a : V → V → E) (ha : Skew a)
    (H : SimpleGraph V) (hx : ∀ v i j, ‖x v i - x v j‖ ≤ 2)
    (ht : ∀ v w, H.Adj v w → ∀ i, ‖x v i + a v w - x w i‖ ≤ 1) :
    ∃ p : V → E, (∀ v i, ‖x v i - p v‖ ≤ bound) ∧
      (∀ v w, H.Adj v w → ‖residual a p v w‖ ≤ bound) := by
  classical
  choose μ hμ hsum henclose _ using fun v => FiniteHilbertJung.exists_variance_center (x v)
  let c v := FiniteHilbertJung.center (x v) (μ v)
  let r v := Real.sqrt (FiniteHilbertJung.variance (x v) (μ v))
  have hV v : 0 ≤ FiniteHilbertJung.variance (x v) (μ v) :=
    (sq_nonneg _).trans (henclose v (Classical.arbitrary I))
  have hrsq v : (r v) ^ 2 = FiniteHilbertJung.variance (x v) (μ v) :=
    Real.sq_sqrt (hV v)
  have hr₀ v : 0 ≤ r v := Real.sqrt_nonneg _
  have hr v : r v ≤ radius := Real.sqrt_le_sqrt (center_bound _ _ (hμ v) (hsum v) (hx v))
  have hc v i : ‖x v i - c v‖ ≤ r v := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (hr₀ v)
    exact (henclose v i).trans_eq (hrsq v).symm
  have hone v w (hvw : H.Adj v w) :
      (r v) ^ 2 + ‖residual a c v w‖ ^ 2 ≤ (r w + 1) ^ 2 := by
    rw [hrsq v]
    have he : residual a c v w = a v w + c v - c w := by unfold ChordalResidualExtension.residual; abel
    rw [he]
    exact center_displacement _ _ _ (hμ v) (hsum v) _ _ (hc w) (ht v w hvw)
  have hedge v w (hvw : H.Adj v w) : ‖residual a c v w‖ ≤ edgeRadius := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) edgeRadius_nonneg
    rw [edgeRadius_sq]
    wlog h : r w ≤ r v generalizing v w
    · rw [residual_skew ha]
      rw [norm_neg]
      exact this w v hvw.symm (le_of_not_ge h)
    have hs := pow_le_pow_left₀ (hr₀ w) h 2
    nlinarith [hone v w hvw, hr w]
  let i₀ : I := Classical.arbitrary I
  let p v := weight • c v + (1 - weight) • x v i₀
  refine ⟨p, ?_, ?_⟩
  · intro v i
    rw [← bound_eq_spokes]
    have he : x v i - p v =
        weight • (x v i - c v) + (1 - weight) • (x v i - x v i₀) := by
      dsimp only [p]
      module
    rw [he]
    exact norm_mix_le ((hc v i).trans (hr v)) (hx v i i₀)
  · intro v w hvw
    rw [← bound_eq_fresh]
    have he : residual a p v w = weight • residual a c v w +
        (1 - weight) • (x v i₀ + a v w - x w i₀) := by
      unfold ChordalResidualExtension.residual
      dsimp only [p]
      module
    rw [he]
    exact norm_mix_le (hedge v w hvw) (ht v w hvw i₀)

end Clouds

section Star

variable {V I E : Type*} [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : SimpleGraph V}

private theorem pivot_bound (g : V → V → E) (hg : Skew g)
    (ht : ∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1)
    {B : Finset V} (hB : G.IsClique (B : Set V)) {z v w : V}
    (hz : z ∈ B) (hv : v ∈ B) (hw : w ∈ B) (hvw : G.Adj v w) :
    ‖residual g (g z) v w‖ ≤ 1 := by
  classical
  by_cases hzv : z = v
  · subst z
    simp [ChordalResidualExtension.residual, hg.diagonal]
  by_cases hzw : z = w
  · subst z
    simp [ChordalResidualExtension.residual, hg.diagonal, hg v w]
  have ho : residual g (g z) v w = holonomy g z v w := by
    unfold ChordalResidualExtension.residual holonomy
    abel
  rw [ho]
  exact ht _ _ _ ⟨hB hz hv hzv, hvw, hB hz hw hzw⟩

/-- On a rooted clique tree whose nonroot bags are direct children of the root,
unit triangle curls admit a potential with the uniform Hilbert error bound. -/
theorem exists_clique_star_potential (T : CliqueTree G I) (root : I)
    (hroot : T.parent root = none)
    (hleaf : ∀ i, i ≠ root → T.parent i = some root)
    (g : V → V → E) (hg : Skew g)
    (ht : ∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1) :
    ∃ p : V → E, ∀ v w, G.Adj v w → ‖residual g p v w‖ ≤ bound := by
  classical
  letI := Fintype.ofFinite V
  have htop {v : V} (hv : v ∈ T.bag root) : T.top v = root := by
    by_contra h
    obtain ⟨j, hj, _⟩ := T.mem_bag_parent hv (Ne.symm h)
    rw [hroot] at hj
    contradiction
  have hseparator {i : I} {v : V} (hv : v ∈ T.bag i) (hvi : T.top v ≠ i) :
      v ∈ T.bag root := by
    obtain ⟨j, hj, hvj⟩ := T.mem_bag_parent hv (Ne.symm hvi)
    have hi : i ≠ root := fun he => hvi (he ▸ htop (he ▸ hv))
    rw [hleaf i hi, Option.some.injEq] at hj
    exact hj.symm ▸ hvj
  let p₀ (v : V) : E :=
    if h : (T.bag root).Nonempty then g h.choose v else 0
  let f := residual g p₀
  have hf : Skew f := residual_skew hg p₀
  have hcurl i j k (h : Triangle G i j k) : ‖holonomy f i j k‖ ≤ 1 := by
    rw [residual_holonomy]
    exact ht _ _ _ h
  have hcore {v w : V} (hv : v ∈ T.bag root) (hw : w ∈ T.bag root)
      (hvw : G.Adj v w) : ‖f v w‖ ≤ 1 := by
    have hn : (T.bag root).Nonempty := ⟨v, hv⟩
    simpa only [f, ChordalResidualExtension.residual, p₀, dite_eq_left hn] using
      pivot_bound g hg ht (T.bag_isClique root) hn.choose_spec hv hw hvw
  let S (i : I) := T.bag i ∩ T.bag root
  have hlocal (i : I) (hi : i ≠ root) : ∃ p : V → E,
      (∀ v ∈ S i, p v = 0) ∧
      (∀ v ∈ T.bag i, ∀ w ∈ T.bag i, G.Adj v w → ‖residual f p v w‖ ≤ bound) := by
    by_cases hs : (S i).Nonempty
    · let B := {v // v ∈ T.bag i ∧ v ∉ S i}
      let old := ↥(S i)
      letI : Nonempty old := ⟨⟨hs.choose, hs.choose_spec⟩⟩
      let x (v : B) (o : old) := f o.val v.val
      let a (v w : B) := f v.val w.val
      have sep_mem (o : old) : o.val ∈ T.bag i ∧ o.val ∈ T.bag root :=
        Finset.mem_inter.mp o.property
      have sep_fresh (o : old) (v : B) : G.Adj o.val v.val :=
        T.bag_isClique i (sep_mem o).1 v.property.1
          (fun e => v.property.2 (e ▸ o.property))
      have hd v (o q : old) : ‖x v o - x v q‖ ≤ 2 := by
        by_cases he : o = q
        · subst q
          simp
        have hoq := T.bag_isClique i (sep_mem o).1 (sep_mem q).1
          (fun h => he (Subtype.ext h))
        have hh := hcurl o.val q.val v.val ⟨hoq, sep_fresh q v, sep_fresh o v⟩
        have hc := hcore (sep_mem o).2 (sep_mem q).2 hoq
        change ‖f o.val v.val - f q.val v.val‖ ≤ 2
        rw [show f o.val v.val - f q.val v.val =
          f o.val q.val - holonomy f o.val q.val v.val by unfold holonomy; abel]
        exact (norm_sub_le _ _).trans (by linarith)
      have hm (v w : B) (hvw : (G.induce {v | v ∈ T.bag i ∧ v ∉ S i}).Adj v w)
          (o : old) : ‖x v o + a v w - x w o‖ ≤ 1 :=
        hcurl o.val v.val w.val ⟨sep_fresh o v, hvw, sep_fresh o w⟩
      obtain ⟨q, hq, hqq⟩ := exists_cloud_potentials x a (fun v w => hf v.val w.val)
        (G.induce {v | v ∈ T.bag i ∧ v ∉ S i}) hd hm
      let p (v : V) := if h : v ∈ T.bag i ∧ v ∉ S i then q ⟨v, h⟩ else 0
      have hp₀ {v : V} (hv : v ∈ S i) : p v = 0 := by
        simp [p, hv]
      have hsp {v w : V} (hv : v ∈ S i) (hw : w ∈ T.bag i) (hnw : w ∉ S i) :
          ‖residual f p v w‖ ≤ bound := by
        simpa only [p, x, dite_eq_left (And.intro hw hnw), ChordalResidualExtension.residual, hp₀ hv, sub_zero] using
          hq ⟨w, hw, hnw⟩ ⟨v, hv⟩
      refine ⟨p, fun _ hv => hp₀ hv, fun v hv w hw hvw => ?_⟩
      by_cases hvs : v ∈ S i
      · by_cases hws : w ∈ S i
        · rw [ChordalResidualExtension.residual, hp₀ hvs, hp₀ hws, sub_self, sub_zero]
          exact (hcore (Finset.mem_inter.mp hvs).2 (Finset.mem_inter.mp hws).2 hvw).trans one_le_bound
        · exact hsp hvs hw hws
      · by_cases hws : w ∈ S i
        · rw [residual_skew hf p w v, norm_neg]
          exact hsp hws hv hvs
        · simpa only [p, a, ChordalResidualExtension.residual, dite_eq_left (And.intro hv hvs),
            dite_eq_left (And.intro hw hws)] using
            hqq ⟨v, hv, hvs⟩ ⟨w, hw, hws⟩ hvw
    · by_cases hb : (T.bag i).Nonempty
      · refine ⟨f hb.choose, fun v hv => (hs ⟨v, hv⟩).elim, ?_⟩
        intro v hv w hw hvw
        exact (pivot_bound f hf hcurl (T.bag_isClique i) hb.choose_spec hv hw hvw).trans one_le_bound
      · exact ⟨fun _ => 0, fun _ _ => rfl, fun v hv => (hb ⟨v, hv⟩).elim⟩
  choose p hp₀ hp using hlocal
  let q (v : V) := if h : T.top v = root then 0 else p (T.top v) h v
  have hqroot {v : V} (hv : v ∈ T.bag root) : q v = 0 := dif_pos (htop hv)
  have hqlocal {i : I} (hi : i ≠ root) {v : V} (hv : v ∈ T.bag i) : q v = p i hi v := by
    by_cases e : T.top v = i
    · simp only [q, e, dif_neg hi]
    · have hb := hseparator hv e
      rw [hqroot hb, hp₀ i hi v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
  refine ⟨fun v => p₀ v + q v, fun v w hvw => ?_⟩
  have he : residual g (fun v => p₀ v + q v) v w = residual f q v w := by
    change g v w - ((p₀ w + q w) - (p₀ v + q v)) =
      g v w - (p₀ w - p₀ v) - (q w - q v)
    abel
  rw [he]
  obtain ⟨i, hv, hw⟩ := T.exists_bag_of_adj hvw
  by_cases hi : i = root
  · subst i
    rw [ChordalResidualExtension.residual, hqroot hv, hqroot hw, sub_self, sub_zero]
    exact (hcore hv hw hvw).trans one_le_bound
  · simpa only [ChordalResidualExtension.residual, hqlocal hi hv, hqlocal hi hw] using hp i hi v hv w hw hvw

end Star

end SimpleGraph.HilbertStar
