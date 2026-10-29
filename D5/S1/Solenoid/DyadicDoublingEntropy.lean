/- GID: D5/S1/Solenoid/DyadicDoublingEntropy
   generality: I
   mirror-B: D5/B/S1/Solenoid/DyadicDoublingEntropy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Doubling on the dyadic solenoid has cover entropy log two. -/

import D5.S1.Solenoid.DyadicTimeSeparation
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-! Classical natural-extension entropy on the existing product-subspace carrier.
The circle grid estimates and the cofinal family of coordinate entourages are
used together; a single coordinate does not induce the solenoid uniformity. -/

noncomputable section

open Set Filter Function Dynamics
open scoped Uniformity SetRel ENNReal

namespace D5.S1.Solenoid.DyadicSolenoid

private abbrev Circle := AddCircle (1 : ℝ)
private def doubleCircle (x : Circle) : Circle := 2 • x
private def closeCircle (r : ℝ) : SetRel Circle Circle := {p | dist p.1 p.2 < r}

private theorem double_iterate (n : ℕ) (x : Circle) :
    doubleCircle^[n] x = (2 ^ n : ℕ) • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', doubleCircle, ih, smul_smul, pow_succ']

private theorem half_of_two_torsion (x : Circle) (hx : x ≠ 0) (h : 2 • x = 0) :
    ‖x‖ = 1 / 2 := by
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (by norm_num : 0 < (2 : ℕ))).mp h
  have hm1 : m = 1 := by
    have hm0 : m ≠ 0 := by intro hz; subst m; simp at he; exact hx he.symm
    omega
  subst m
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_one] at he
  rw [← he, AddCircle.norm_half_period_eq]
  norm_num

private theorem torsion_separates (n : ℕ) (x : Circle) (hx : x ≠ 0)
    (h : (2 ^ n : ℕ) • x = 0) :
    ∃ k < n, ‖(2 ^ k : ℕ) • x‖ = 1 / 2 := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_smul] at h; exact (hx h).elim
  | succ n ih =>
    by_cases hd : 2 • x = 0
    · exact ⟨0, by omega, by simpa using half_of_two_torsion x hx hd⟩
    · have hh : (2 ^ n : ℕ) • (2 • x) = 0 := by
        simpa only [smul_smul, ← pow_succ] using h
      obtain ⟨k, hk, he⟩ := ih (2 • x) hd hh
      exact ⟨k + 1, by omega, by simpa only [pow_succ, mul_smul] using he⟩

private def torsionGrid (n : ℕ) : Finset Circle :=
  letI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
  Finset.univ.map ⟨ZMod.toAddCircle, ZMod.toAddCircle_injective (2 ^ n)⟩

private theorem torsionGrid_card (n : ℕ) : (torsionGrid n).card = 2 ^ n := by
  simp [torsionGrid, ZMod.card]

private theorem torsionGrid_killed (n : ℕ) (x : Circle) (hx : x ∈ torsionGrid n) :
    (2 ^ n : ℕ) • x = 0 := by
  haveI : NeZero (2 ^ n) := ⟨pow_ne_zero _ (by norm_num)⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
  change (2 ^ n : ℕ) • ZMod.toAddCircle j = 0
  rw [← map_nsmul]
  simp

private theorem torsionGrid_net (n : ℕ) :
    IsDynNetIn doubleCircle univ (closeCircle (1 / 8)) n (torsionGrid n) := by
  refine ⟨subset_univ _, ?_⟩
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  obtain ⟨k, hk, he⟩ := torsion_separates n (x - y) (sub_ne_zero.mpr hxy) (by
    rw [smul_sub, torsionGrid_killed n x hx, torsionGrid_killed n y hy, sub_self])
  have hxz := (mem_ball_dynEntourage.mp hzx) k hk
  have hyz := (mem_ball_dynEntourage.mp hzy) k hk
  change dist (doubleCircle^[k] x) (doubleCircle^[k] z) < 1 / 8 at hxz
  change dist (doubleCircle^[k] y) (doubleCircle^[k] z) < 1 / 8 at hyz
  have hdist : dist (doubleCircle^[k] x) (doubleCircle^[k] y) = 1 / 2 := by
    rw [double_iterate, double_iterate, dist_eq_norm, ← smul_sub, he]
  have ht := dist_triangle_right (doubleCircle^[k] x) (doubleCircle^[k] y)
    (doubleCircle^[k] z)
  linarith

private theorem circle_entropy_lower :
    (Real.log 2 : EReal) ≤ coverEntropy doubleCircle univ := by
  have hcount (n : ℕ) : (2 ^ n : ℕ∞) ≤ netMaxcard doubleCircle univ (closeCircle (1 / 8)) n := by
    simpa only [torsionGrid_card, Nat.cast_pow, Nat.cast_ofNat] using
      (torsionGrid_net n).card_le_netMaxcard
  have hg := ExpGrowth.expGrowthSup_monotone (fun n => ENat.toENNReal_mono (hcount n))
  have he : ExpGrowth.expGrowthSup (fun n : ℕ => ((2 ^ n : ℕ∞).toENNReal)) =
      (Real.log 2 : EReal) := by
    simp only [ENat.toENNReal_pow, ENat.toENNReal_ofNat, ExpGrowth.expGrowthSup_pow]
    rw [ENNReal.log_pos_real (by norm_num) (by norm_num)]
    norm_num
  rw [he] at hg
  exact hg.trans (netEntropyEntourage_le_coverEntropy (T := doubleCircle) (F := univ)
    (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1 / 8)))

private def spanningGrid (q : ℕ) : Finset Circle :=
  (Finset.range q).image fun j : ℕ => (((j : ℝ) / q : ℝ) : Circle)

private theorem spanningGrid_cover (M : ℕ) (hM : 0 < M) (n : ℕ) :
    IsDynCoverOf doubleCircle univ (closeCircle (1 / (M : ℝ))) n
      (spanningGrid (M * 2 ^ n)) := by
  classical
  intro x _
  let q := M * 2 ^ n
  have hq : 0 < q := Nat.mul_pos hM (pow_pos (by norm_num) _)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).1
  have ht0 : 0 ≤ t := (AddCircle.equivIco (1 : ℝ) 0 x).2.1
  have ht1 : t < 1 := by simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2.2
  have htx : (t : Circle) = x := AddCircle.coe_equivIco
  let j := ⌊t * q⌋₊
  have hj : j < q := (Nat.floor_lt (mul_nonneg ht0 hqr.le)).mpr (by nlinarith)
  have hjle : (j : ℝ) ≤ t * q := Nat.floor_le (mul_nonneg ht0 hqr.le)
  have hjlt : t * q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hδ0 : 0 ≤ t - (j : ℝ) / q := by
    exact sub_nonneg.mpr ((div_le_iff₀ hqr).mpr hjle)
  have hδ1 : t - (j : ℝ) / q < 1 / q := by
    apply (lt_div_iff₀ hqr).mpr
    have he : (t - (j : ℝ) / q) * q = t * q - j := by field_simp
    rw [he]
    linarith
  refine ⟨((j : ℝ) / q : ℝ), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · apply mem_dynEntourage.mpr
    intro k hk
    change dist (doubleCircle^[k] x) (doubleCircle^[k] (((j : ℝ) / q : ℝ) : Circle)) < _
    rw [double_iterate, double_iterate, dist_eq_norm, ← smul_sub, ← htx,
      ← AddCircle.coe_sub]
    have hnorm : ‖((t - (j : ℝ) / q : ℝ) : Circle)‖ ≤ t - (j : ℝ) / q := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hδ0] using
        (QuotientAddGroup.norm_mk_le_norm (m := t - (j : ℝ) / q)
          (S := AddSubgroup.zmultiples (1 : ℝ)))
    have hpow : (2 ^ k : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ (2 : ℕ)) hk.le)
    calc
      _ ≤ (2 ^ k : ℕ) * ‖((t - (j : ℝ) / q : ℝ) : Circle)‖ := norm_nsmul_le
      _ ≤ (2 ^ k : ℝ) * (t - (j : ℝ) / q) := by push_cast; gcongr
      _ ≤ (2 ^ n : ℝ) * (t - (j : ℝ) / q) := mul_le_mul_of_nonneg_right hpow hδ0
      _ < (2 ^ n : ℝ) * (1 / q) := mul_lt_mul_of_pos_left hδ1 (pow_pos (by norm_num) _)
      _ = 1 / (M : ℝ) := by dsimp [q]; push_cast; field_simp

private theorem circle_entropy_upper (F : Set Circle) (V : SetRel Circle Circle)
    (hV : V ∈ 𝓤 Circle) : coverEntropyEntourage doubleCircle F V ≤ (Real.log 2 : EReal) := by
  obtain ⟨r, hr, hrV⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  let M := m + 1
  have hM : 0 < M := Nat.succ_pos _
  have hclose : closeCircle (1 / (M : ℝ)) ⊆ V := by
    intro p hp
    exact hrV (hp.trans (by simpa [M] using hm))
  have hbound (n : ℕ) : coverMincard doubleCircle F V n ≤ (M * 2 ^ n : ℕ) := by
    have hc := (spanningGrid_cover M hM n).of_entourage_subset hclose
    have hcF : IsDynCoverOf doubleCircle F V n (spanningGrid (M * 2 ^ n)) :=
      fun x hx => hc (mem_univ x)
    apply hcF.coverMincard_le_card.trans
    exact_mod_cast (show (spanningGrid (M * 2 ^ n)).card ≤ M * 2 ^ n from by
      unfold spanningGrid
      exact Finset.card_image_le.trans_eq (Finset.card_range _))
  have hg : ExpGrowth.expGrowthSup (fun n => (coverMincard doubleCircle F V n).toENNReal) ≤
      ExpGrowth.expGrowthSup (fun n : ℕ => (2 : ℝ≥0∞) ^ n) := by
    apply ExpGrowth.expGrowthSup_le_of_eventually_le (b := (M : ℝ≥0∞)) (by simp)
    exact Eventually.of_forall fun n => by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENat.toENNReal_mul,
        ENat.toENNReal_pow, ENat.toENNReal_ofNat, ENat.toENNReal_coe] using
        ENat.toENNReal_mono (hbound n)
  change ExpGrowth.expGrowthSup (fun n => (coverMincard doubleCircle F V n).toENNReal) ≤ _
  refine hg.trans_eq ?_
  rw [ExpGrowth.expGrowthSup_pow, ENNReal.log_pos_real (by norm_num) (by norm_num)]
  norm_num

private def coordinate (n : ℕ) (x : DyadicSolenoid) : Circle := x.1 n

private def coordinateFilter (n : ℕ) : Filter (DyadicSolenoid × DyadicSolenoid) :=
  Filter.comap (Prod.map (coordinate n) (coordinate n)) (𝓤 Circle)

private theorem coordinateFilter_le (j N : ℕ) (hj : j ≤ N) :
    coordinateFilter N ≤ coordinateFilter j := by
  let m := 2 ^ (N - j)
  have he (x : DyadicSolenoid) : coordinate j x = m • coordinate N x := by
    simpa only [coordinate, Nat.add_sub_of_le hj] using (coordinates x j (N - j)).symm
  have hp : Prod.map (coordinate j) (coordinate j) =
      (Prod.map (fun t : Circle => m • t) (fun t : Circle => m • t)) ∘
        (Prod.map (coordinate N) (coordinate N)) := by
    funext p
    exact Prod.ext (he p.1) (he p.2)
  unfold coordinateFilter
  rw [hp, ← Filter.comap_comap]
  exact Filter.comap_mono (Filter.map_le_iff_le_comap.mp
    (show UniformContinuous (fun t : Circle => m • t) from uniformContinuous_const_nsmul m))

private theorem native_uniformity :
    𝓤 DyadicSolenoid = ⨅ n, coordinateFilter n := by
  change Filter.comap (fun p : DyadicSolenoid × DyadicSolenoid => (p.1.1, p.2.1))
    (𝓤 (ℕ → Circle)) = _
  rw [Pi.uniformity, Filter.comap_iInf]
  simp only [Filter.comap_comap]
  rfl

private theorem coordinate_cofinal (U : SetRel DyadicSolenoid DyadicSolenoid)
    (hU : U ∈ 𝓤 DyadicSolenoid) :
    ∃ (N : ℕ) (V : SetRel Circle Circle), V ∈ 𝓤 Circle ∧
      (Prod.map (coordinate N) (coordinate N)) ⁻¹' V ⊆ U := by
  have hd : Directed (· ≥ ·) coordinateFilter := fun i j =>
    ⟨max i j, coordinateFilter_le i (max i j) (le_max_left _ _),
      coordinateFilter_le j (max i j) (le_max_right _ _)⟩
  rw [native_uniformity] at hU
  obtain ⟨N, hN⟩ := (Filter.mem_iInf_of_directed hd U).mp hU
  obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hN
  exact ⟨N, V, hV, hsub⟩

private theorem coordinate_semiconj (N : ℕ) :
    Semiconj (coordinate N) (fun x : DyadicSolenoid => 2 • x) doubleCircle := by
  intro x
  rfl

private theorem coordinate_uniform (N : ℕ) : UniformContinuous (coordinate N) :=
  (Pi.uniformContinuous_proj (fun _ : ℕ => Circle) N).comp uniformContinuous_subtype_val

private theorem coordinate_zero_surjective : Function.Surjective (coordinate 0) := by
  intro z
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) z
  refine ⟨realFlow t, ?_⟩
  simpa only [coordinate, realFlow, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pow_zero,
    div_one, QuotientAddGroup.mk'_apply] using ht

/-- The exact Bowen-Dinaburg cover entropy of doubling, for the native product-subspace
uniformity of the existing dyadic solenoid. -/
theorem dyadic_doubling_entropy :
    Dynamics.coverEntropy (fun x : DyadicSolenoid => 2 • x) Set.univ =
      (Real.log 2 : EReal) := by
  apply le_antisymm
  · unfold coverEntropy
    apply iSup₂_le
    intro U hU
    obtain ⟨N, V, hV, hVU⟩ := coordinate_cofinal U hU
    obtain ⟨W, hW, hsymm, hWV⟩ := comp_symm_mem_uniformity_sets hV
    letI := hsymm
    apply (coverEntropyEntourage_antitone _ _ ((preimage_mono hWV).trans hVU)).trans
    exact (le_coverEntropyEntourage_image (coordinate_semiconj N) univ).trans
      (circle_entropy_upper _ W hW)
  · have h := coverEntropy_image_le_of_uniformContinuous (coordinate_semiconj 0)
      (coordinate_uniform 0) univ
    rw [Set.image_univ, coordinate_zero_surjective.range_eq] at h
    exact circle_entropy_lower.trans h

#print axioms dyadic_doubling_entropy

end D5.S1.Solenoid.DyadicSolenoid

