/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/ThreeStability
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Near equality supplies six scalar inputs and a nearby signed directional assignment. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeAnchors
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.ThreeMoments

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace KLLChordalGap

open Finset
open scoped BigOperators

private abbrev Coordinates := Fin 3 → ℝ

private theorem unit_distance_le (x y : Coordinates) {r : ℝ} (hr : 0 ≤ r) (h : dist x y ≤ r) :
    Real.sqrt (dot (x-y) (x-y)) ≤ 2*r := by
  have hd (a : Fin 3) : |x a - y a| ≤ r := by
    simpa only [Real.dist_eq] using (dist_le_pi_dist x y a).trans h
  have hdot : dot (x-y) (x-y) ≤ 3*r^2 := by
    unfold dot
    simp only [Pi.sub_apply, ← pow_two]
    calc
      _ ≤ ∑ _ : Fin 3, r^2 := sum_le_sum fun j _ => by
        have he := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hd j)
        simpa only [sq_abs] using he
      _ = _ := by simp [nsmul_eq_mul]
  have hnorm : 0 ≤ dot (x-y) (x-y) := sum_nonneg fun _ _ => mul_self_nonneg _
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hnorm]
  nlinarith only [hdot, sq_nonneg r]

private theorem normalized_radii_moment {I : Type*} [Fintype I]
    (μ R : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ₁ : ∑ i, μ i ≤ 1)
    (hR : ∀ i, 0 ≤ R i) {S e : ℝ} (hS : 1 ≤ S)
    (hSdef : ∑ i, μ i * R i = S) (hR₂ : ∑ i, μ i * (R i)^2 = 3)
    (hSupper : S^2 ≤ 3) (he : 0 ≤ e) (hnear : 3 - S^2 ≤ e) :
    (∑ i, μ i * (R i - Real.sqrt 3)^2) ≤ 2 * e ∧
    (∑ i, (μ i * R i / S) * |R i - Real.sqrt 3|) ≤ Real.sqrt (6 * e) := by
  have hs3 : Real.sqrt (3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hSle : S ≤ Real.sqrt 3 := (sq_le_sq₀ (by positivity) hs0.le).mp (by rwa [hs3])
  have hvar := radial_variance_bound μ R hμ₁ hR₂ hs3
  rw [hSdef] at hvar
  have hvar' : (∑ i, μ i * (R i - Real.sqrt 3)^2) ≤ 2 * e := by
    have hgeom := mul_nonneg (sub_nonneg.mpr hSle) (by positivity : 0 ≤ S)
    nlinarith only [hnear, hs3, hgeom, hvar]
  refine ⟨hvar', ?_⟩
  have hSpos : 0 < S := by linarith
  have hC := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (μ i) * R i)
    (fun i => Real.sqrt (μ i) * |R i - Real.sqrt 3|)
  have hpt (i : I) : (Real.sqrt (μ i) * R i) * (Real.sqrt (μ i) * |R i - Real.sqrt 3|) =
      μ i * R i * |R i - Real.sqrt 3| := by
    linear_combination R i * |R i - Real.sqrt 3| * Real.sq_sqrt (hμ i)
  simp only [hpt, mul_pow, sq_abs] at hC
  simp_rw [Real.sq_sqrt (hμ _)] at hC
  rw [hR₂] at hC
  have hsum0 : 0 ≤ ∑ i, μ i * R i * |R i - Real.sqrt 3| :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hμ i) (hR i)) (abs_nonneg _)
  have hp := (sq_le_sq₀ hsum0 (Real.sqrt_nonneg _)).mp (by
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6*e)]
    nlinarith only [hC, hvar'])
  have hsum : (∑ i, (μ i * R i / S) * |R i - Real.sqrt 3|) =
      (∑ i, μ i * R i * |R i - Real.sqrt 3|) / S := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact (div_le_iff₀ hSpos).mpr (hp.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hS))

private theorem dot_scaled {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    dot (c • x) (c • x) = c^2 * dot x x := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem dot_zero_left {d : ℕ} (x : Fin d → ℝ) : dot 0 x = 0 := by
  simp [dot]

private theorem euclidean_tri (x y z : Coordinates) :
    Real.sqrt (dot (x-z) (x-z)) ≤
      Real.sqrt (dot (x-y) (x-y)) + Real.sqrt (dot (y-z) (y-z)) := by
  let f : Coordinates →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (WithLp.linearEquiv 2 ℝ Coordinates).symm.toLinearMap
  have hn (x : Coordinates) : Real.sqrt (dot x x) = ‖f x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (f x)), EuclideanSpace.real_norm_sq_eq]
    congr 1
    simp only [dot, pow_two]
    rfl
  simp only [hn, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

universe ι

set_option maxHeartbeats 600000 in

/-- At small spherical deficit, six actual trace inputs approximate an exact
icosahedral frame. The same frame approximates the distribution of dual
directions in weighted mean distance. -/
theorem dim_three_frame_transfer_data {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hclusters : ∀ {I : Type ι} [Fintype I] (u : I → Coordinates) (τ : I → ℝ),
      (∀ i, 0 ≤ τ i) → (∑ i, τ i = 1) → (∀ i, dot (u i) (u i) = 1) →
      (∀ i, ∑ j, τ j * (dot (u i) (u j)) ^ 2 ≤ 1 / 2) →
      ∀ (e : ℝ), e ≤ η / 18 →
      (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e →
      ∃ w : Fin 6 → Coordinates,
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ z : Coordinates, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) ∧
        (∑ i ∈ univ.filter (fun i => ∀ j, min (r / 4) (1 / 100) ≤ dist (u i) (w j) ∧
          min (r / 4) (1 / 100) ≤ dist (u i) (-w j)), τ i) ≤ 19 * e / η) :
    let t := min (r / 48) (1 / 48)
    let a := min (η * t / 19) (t^2 / 6)
    ∀ {I : Type ι} [Fintype I] (u : I → Coordinates) (μ R : I → ℝ)
      (S e : ℝ),
      (∀ i, 0 ≤ μ i) → (∑ i, μ i ≤ 1) → (∀ i, 0 ≤ R i) →
      (∀ i, dot (u i) (u i) = 1) →
      1 ≤ S → (∑ i, μ i * R i) = S → (∑ i, μ i * (R i)^2) = 3 →
      S^2 ≤ 3 → 0 ≤ e → 3 - S^2 ≤ e → e ≤ a →
      (∀ x : Coordinates, dot x x = 1 → (∑ i, μ i * (R i)^2 * (dot (u i) x)^2) = 1) →
      let τ := fun i => μ i * R i / S
      (∑ i, ∑ j, τ i * τ j * H4 3 (dot (u i) (u j))) ≤ e →
      (∑ i, ∑ j, τ i * τ j * kllQ 3 |dot (u i) (u j)|) ≤ e →
      ∃ (w : Fin 6 → Coordinates) (q : I → Coordinates) (idx : Fin 6 → I) (s : Fin 6 → ℝ),
        (∀ j, dot (w j) (w j) = 1) ∧
        (∀ i j, i ≠ j → |dot (w i) (w j)| = kllS 3) ∧
        (∀ z : Coordinates, (∑ j, dot z (w j) • w j) = (2 : ℝ) • z) ∧
        (∀ i, q i = 0 ∨ ∃ j, q i = w j ∨ q i = -w j) ∧
        (∑ i, τ i * Real.sqrt (dot (u i - q i) (u i - q i))) ≤ r ∧
        (∀ j, s j = 1 ∨ s j = -1) ∧
        (∀ j, 0 < μ (idx j)) ∧
        (∀ j, let Y := (s j * R (idx j) / Real.sqrt 3) • u (idx j)
          Real.sqrt (dot (w j - Y) (w j - Y)) ≤ r) := by
  classical
  let ρ := min (r / 4) (1 / 100)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρ₁ : ρ ≤ 1 / 100 := min_le_right _ _
  let t := min (r / 48) (1 / 48)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htr : t ≤ r / 48 := min_le_left _ _
  have ht₁ : t ≤ 1 / 48 := min_le_right _ _
  let a := min (η * t / 19) (t^2 / 6)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have ha₁ : a ≤ η * t / 19 := min_le_left _ _
  have ha₂ : a ≤ t ^ 2 / 6 := min_le_right _ _
  dsimp only
  intro I _ u μ R S e hμ hμ₁ hR hu hS hSdef hR₂ hSupper he hnear heA hparseval hH hQ
  let τ (i : I) := μ i * R i / S
  have hSpos : 0 < S := by linarith
  have hτ (i : I) : 0 ≤ τ i := div_nonneg (mul_nonneg (hμ i) (hR i)) hSpos.le
  have hτ₁ : ∑ i, τ i = 1 := by dsimp [τ]; rw [← sum_div, hSdef, div_self hSpos.ne']
  have he₂ : 6 * e ≤ t^2 := by linarith only [heA, ha₂]
  have hsmall : Real.sqrt (6 * e) ≤ t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) ht.le).mp
    rwa [Real.sq_sqrt (by positivity)]
  have hradius := (normalized_radii_moment μ R hμ hμ₁ hR hS hSdef hR₂ hSupper he hnear).2
  have hD' : Real.sqrt (3-S^2) / (2*S) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * S)).mpr
    have hx := Real.sqrt_le_sqrt hnear
    have hy : Real.sqrt e ≤ Real.sqrt (6*e) := Real.sqrt_le_sqrt (by linarith)
    exact (hx.trans (hy.trans hsmall)).trans (by
      have hh := mul_le_mul_of_nonneg_left hS ht.le
      linarith)
  have hD (x : Coordinates) (hx : dot x x = 1) :
      |(∑ i, τ i * (dot (u i) x)^2) - 1/3| ≤ t := by
    have hb := normalized_directional_moment_bound μ R (fun i => (dot (u i) x)^2) hμ hμ₁
      (fun i => ⟨sq_nonneg _, by
        have hh := (sq_le_sq₀ (abs_nonneg (dot (u i) x)) (zero_le_one : (0 : ℝ) ≤ 1)).mpr
          (dot_abs_le_one _ _ (hu i) hx)
        simpa only [sq_abs, one_pow] using hh⟩)
      hSpos (by norm_num) hSdef hR₂ (hparseval x hx) (by linarith)
    exact hb.trans hD'
  have hsecond (i : I) : (∑ j, τ j * (dot (u i) (u j))^2) ≤ 1/2 := by
    have hdot (j : I) : dot (u i) (u j) = dot (u j) (u i) := by simp [dot, mul_comm]
    simp only [hdot]
    have hh := (abs_le.mp (hD (u i) (hu i))).2
    linarith only [hh, ht₁]
  have hb : 19 * e / η ≤ t := by
    apply (div_le_iff₀ hη).mpr
    linarith only [heA, ha₁]
  have heη : e ≤ η/18 := by
    have haux := mul_le_mul_of_nonneg_right ht₁ hη.le
    nlinarith only [heA, ha₁, haux, hη]
  obtain ⟨w, hw, hoff, hframe, hmiss⟩ := hclusters u τ hτ hτ₁ hu hsecond e heη hQ
  let assigned (i : I) : Bool := decide (∃ j : Fin 6, dist (u i) (w j) < ρ ∨ dist (u i) (-w j) < ρ)
  have hchoose (i : I) (hi : assigned i = true) :
      ∃ j : Fin 6, ∃ o : Bool, dist (u i) (if o then w j else -w j) ≤ ρ := by
    have hh : ∃ j : Fin 6, dist (u i) (w j) < ρ ∨ dist (u i) (-w j) < ρ := of_decide_eq_true hi
    obtain ⟨j,hj | hj⟩ := hh
    · exact ⟨j,true,hj.le⟩
    · exact ⟨j,false,hj.le⟩
  have htotal (i : I) :
      ∃ j : Fin 6, ∃ o : Bool, assigned i = true →
        dist (u i) (if o then w j else -w j) ≤ ρ := by
    cases h : assigned i
    · exact ⟨0, false, by simp⟩
    · obtain ⟨j, o, ho⟩ := hchoose i h
      exact ⟨j, o, fun _ => ho⟩
  choose label orientation hassign using htotal
  have hbad : (∑ i, if assigned i then 0 else τ i) ≤ t := by
    have heq (i : I) : (if assigned i then 0 else τ i) =
        (if ∀ j, ρ ≤ dist (u i) (w j) ∧ ρ ≤ dist (u i) (-w j) then τ i else 0) := by
      unfold assigned
      by_cases hb : ∀ j, ρ ≤ dist (u i) (w j) ∧ ρ ≤ dist (u i) (-w j)
      · have hne : ¬ ∃ j, dist (u i) (w j) < ρ ∨ dist (u i) (-w j) < ρ := by
          simpa only [not_exists, not_or, not_lt]
        simp [hne, hb]
      · have hex : ∃ j, dist (u i) (w j) < ρ ∨ dist (u i) (-w j) < ρ := by
          by_contra! h
          exact hb h
        simp [hex, hb]
    simp_rw [heq, ← sum_filter]
    exact hmiss.trans hb
  have hloc (j : Fin 6) : 1/6 - (3*t) ≤ ∑ i, τ i * loc3 (dot (u i) (w j)) := by
    have hh := dim_three_localized_moment u τ (w j) hτ₁ hu (hw j) he hH (hD _ (hw j))
    have hsqrt : Real.sqrt ((8/35 : ℝ)*e) ≤ t :=
      (Real.sqrt_le_sqrt (by linarith : (8/35 : ℝ)*e ≤ 6*e)).trans hsmall
    have hbound := (abs_le.mp hh).1
    linarith only [hbound, hsqrt, ht]
  have hmass (j : Fin 6) : (1/16 : ℝ) ≤
      ∑ i, @ite ℝ (assigned i = true ∧ label i = j) (Classical.propDecidable _) (τ i) 0 := by
    have hm := dim_three_mass_lower u τ hu hτ hτ₁ w hw hoff label orientation assigned
      hρ.le hassign hbad hloc j
    have hx := (sq_le_sq₀ hρ.le (by norm_num : 0 ≤ (1/100 : ℝ))).mpr hρ₁
    nlinarith only [hm, hx, ht₁]
  let q (i : I) := if assigned i then (if orientation i then w (label i) else -w (label i)) else 0
  have hq (i : I) : q i = 0 ∨ ∃ j, q i = w j ∨ q i = -w j := by
    unfold q
    split_ifs with ha ho
    · exact Or.inr ⟨label i, Or.inl rfl⟩
    · exact Or.inr ⟨label i, Or.inr rfl⟩
    · exact Or.inl rfl
  have hqcost : (∑ i, τ i * Real.sqrt (dot (u i - q i) (u i - q i))) ≤ r := by
    have hpt (i : I) : τ i * Real.sqrt (dot (u i - q i) (u i - q i)) ≤
        τ i * (2*ρ) + (if assigned i then 0 else τ i) := by
      cases h : assigned i
      · simp only [q, h, Bool.false_eq_true, ite_false, sub_zero, hu, Real.sqrt_one, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (hτ i) (by positivity))
      · have hi := unit_distance_le (u i)
          (if orientation i then w (label i) else -w (label i)) hρ.le (hassign i h)
        simpa [q, h] using mul_le_mul_of_nonneg_left hi (hτ i)
    have hh := sum_le_sum (s := univ) (fun i _ => hpt i)
    simp only [sum_add_distrib, ← sum_mul, hτ₁, one_mul] at hh
    refine hh.trans ((add_le_add_right hbad _).trans ?_)
    linarith only [hρr, htr, hr]
  have hex (j : Fin 6) : ∃ i, assigned i = true ∧ label i = j ∧
      0 < τ i ∧ |R i - Real.sqrt 3| ≤ 16*t := by
    by_contra! h
    have hh (i : I) : (@ite ℝ (assigned i = true ∧ label i = j)
        (Classical.propDecidable _) (τ i) 0) * (16*t) ≤
        τ i * |R i - Real.sqrt 3| := by
      split_ifs with hi
      · by_cases hp : 0 < τ i
        · exact mul_le_mul_of_nonneg_left (h i hi.1 hi.2 hp).le (hτ i)
        · have hz := le_antisymm (le_of_not_gt hp) (hτ i)
          rw [hz, zero_mul, zero_mul]
      · simpa using mul_nonneg (hτ i) (abs_nonneg _)
    have hnot : ∃ i, assigned i = true ∧ label i = j ∧ 0 < τ i := by
      by_contra! hn
      have hs : (∑ i, @ite ℝ (assigned i = true ∧ label i = j)
          (Classical.propDecidable _) (τ i) 0) ≤ 0 := by
        apply sum_nonpos
        intro i _
        by_cases hi : assigned i = true ∧ label i = j
        · simp only [ite_eq_left hi]
          exact hn i hi.1 hi.2
        · simp [hi]
      linarith only [hmass j, hs]
    obtain ⟨i, ha, hj, hτpos⟩ := hnot
    have hs := sum_lt_sum (fun i _ => hh i) ⟨i, mem_univ _, by
      change (@ite ℝ (assigned i = true ∧ label i = j)
        (Classical.propDecidable _) (τ i) 0) * (16*t) < _
      rw [ite_eq_left ⟨ha,hj⟩]
      exact mul_lt_mul_of_pos_left (h i ha hj hτpos) hτpos⟩
    rw [← sum_mul] at hs
    have ht' := mul_le_mul_of_nonneg_right (hmass j) (by positivity : (0 : ℝ) ≤ 16*t)
    have hradτ : (∑ i, τ i * |R i - Real.sqrt 3|) ≤ t := hradius.trans hsmall
    have ht₀ : t ≤ (1/16 : ℝ) * (16*t) := by ring_nf; rfl
    exact (not_lt_of_ge hradτ) ((ht₀.trans ht').trans_lt hs)
  choose idx hidx hlabel hpositive hrad using hex
  let s (j : Fin 6) : ℝ := if orientation (idx j) then 1 else -1
  refine ⟨w, q, idx, s, hw, hoff, hframe, hq, hqcost, ?_, ?_, ?_⟩
  · intro j
    unfold s
    split_ifs <;> simp
  · intro j
    by_contra! h
    have hzero := le_antisymm h (hμ (idx j))
    have hp := hpositive j
    simp only [τ, hzero, zero_mul, zero_div, lt_self_iff_false] at hp
  · intro j
    let c := Real.sqrt (3 : ℝ)
    have hc : 0 < c := by positivity
    let Y := (s j * R (idx j) / c) • u (idx j)
    let z := s j • u (idx j)
    have hnear' : Real.sqrt (dot (w j - z) (w j - z)) ≤ 2*ρ := by
      apply unit_distance_le _ _ hρ.le
      have h := hassign (idx j) (hidx j)
      rw [hlabel] at h
      cases ho : orientation (idx j)
      · simp only [ho, Bool.false_eq_true, ite_false] at h
        have h' : dist (w j) (-u (idx j)) = dist (u (idx j)) (-w j) := by
          rw [dist_comm (w j), ← dist_neg_neg (u (idx j)), neg_neg]
        simpa [z, s, ho, h'] using h
      · simp only [ho, ite_true] at h
        simpa [z, s, ho, dist_comm] using h
    have hscale : z - Y = (s j * (1 - R (idx j)/c)) • u (idx j) := by
      unfold z Y
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hsv : |s j| = 1 := by unfold s; split_ifs <;> norm_num
    have hY : Real.sqrt (dot (z-Y) (z-Y)) ≤ 16*t := by
      rw [hscale, dot_scaled, hu, mul_one, Real.sqrt_sq_eq_abs, abs_mul, hsv, one_mul]
      rw [show 1 - R (idx j)/c = (c-R (idx j))/c by field_simp]
      rw [abs_div, abs_of_pos hc, abs_sub_comm]
      apply (div_le_iff₀ hc).mpr
      exact (hrad j).trans (le_mul_of_one_le_right (by positivity) (by
        dsimp [c]
        exact Real.le_sqrt_of_sq_le (by norm_num)))
    refine (euclidean_tri (w j) z Y).trans ((add_le_add hnear' hY).trans ?_)
    linarith only [hρr, htr, hr]

#print axioms dim_three_frame_transfer_data

end KLLChordalGap
