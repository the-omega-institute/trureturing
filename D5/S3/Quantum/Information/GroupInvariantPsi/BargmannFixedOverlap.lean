/- GID: D5/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GroupInvariantPsi/BargmannFixedOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed oriented Bargmann traces have exact labeled edge fibers and overlap intervals. -/

import D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann

open Matrix
open D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann

namespace D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap

/-- The squared overlap on an edge of the unit Bloch sphere. -/
noncomputable def squaredOverlap (r s : Fin 3 → ℝ) : ℝ := (1 + r ⬝ᵥ s) / 2

/-- The ordered trace and all three labeled edge weights are realized by unit Bloch vectors. -/
def Realizes (z : ℂ) (u v t : ℝ) : Prop :=
  ∃ r s q : Fin 3 → ℝ, r ⬝ᵥ r = 1 ∧ s ⬝ᵥ s = 1 ∧ q ⬝ᵥ q = 1 ∧
    tripleBargmann r s q = z ∧ squaredOverlap r s = u ∧
    squaredOverlap s q = v ∧ squaredOverlap q r = t

private theorem edge_mem {r s : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) (hs : s ⬝ᵥ s = 1) :
    squaredOverlap r s ∈ Set.Icc (0 : ℝ) 1 := by
  have h := dotProduct_self_star_nonneg (r ⨯₃ s)
  rw [star_trivial, cross_dot_cross, hr, hs, dotProduct_comm s r, ← pow_two] at h
  have h' := sq_le_sq₀ (abs_nonneg (r ⬝ᵥ s)) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨hl, hu⟩ := abs_le.mp (h'.mp (by rw [sq_abs]; linarith))
  exact ⟨by unfold squaredOverlap; linarith, by unfold squaredOverlap; linarith⟩

private theorem volume_sq (r s q : Fin 3 → ℝ)
    (hr : r ⬝ᵥ r = 1) (hs : s ⬝ᵥ s = 1) (hq : q ⬝ᵥ q = 1) :
    (r ⬝ᵥ (s ⨯₃ q)) ^ 2 = 1 + 2 * (r ⬝ᵥ s) * (s ⬝ᵥ q) * (q ⬝ᵥ r) -
      (r ⬝ᵥ s) ^ 2 - (s ⬝ᵥ q) ^ 2 - (q ⬝ᵥ r) ^ 2 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![r, s, q]
  have h := Matrix.det_mul A A.transpose
  rw [Matrix.det_transpose, ← pow_two] at h
  rw [triple_product_eq_det]
  change A.det ^ 2 = _
  rw [← h, Matrix.det_fin_three]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have fold (i j : Fin 3) : (∑ k, A i k * A j k) = A i ⬝ᵥ A j := rfl
  simp only [fold]
  simp only [show A 0 = r from rfl, show A 1 = s from rfl, show A 2 = q from rfl,
    hr, hs, hq, dotProduct_comm s r, dotProduct_comm q s, dotProduct_comm r q]
  ring

private theorem trace_readout (r s q : Fin 3 → ℝ) :
    (tripleBargmann r s q).re = (1 + r ⬝ᵥ s + s ⬝ᵥ q + q ⬝ᵥ r) / 4 ∧
      (tripleBargmann r s q).im = (r ⬝ᵥ (s ⨯₃ q)) / 4 := by
  rw [triple_bargmann_bloch]
  simp

private theorem reconstruct {a b c d : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hc : c ∈ Set.Icc (-1 : ℝ) 1)
    (h : d ^ 2 = 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    ∃ r s q : Fin 3 → ℝ, r ⬝ᵥ r = 1 ∧ s ⬝ᵥ s = 1 ∧ q ⬝ᵥ q = 1 ∧
      r ⬝ᵥ s = a ∧ s ⬝ᵥ q = b ∧ q ⬝ᵥ r = c ∧ r ⬝ᵥ (s ⨯₃ q) = d := by
  have ha' : 0 ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1 + a by linarith [ha.1])]
  have hc' : 0 ≤ 1 - c ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (show 0 ≤ 1 + c by linarith [hc.1])]
  have hfactor : (b - a * c) ^ 2 + d ^ 2 = (1 - a ^ 2) * (1 - c ^ 2) := by linear_combination h
  let k := Real.sqrt (1 - a ^ 2)
  have hk : k ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha'
  by_cases hzero : k = 0
  · have hz : 1 - a ^ 2 = 0 := by rw [← hk, hzero]; norm_num
    have hb : b = a * c := by
      rw [hz, zero_mul] at hfactor
      nlinarith [sq_nonneg d]
    have hd : d = 0 := by
      rw [hz, zero_mul] at hfactor
      nlinarith [sq_nonneg (b - a * c)]
    refine ⟨![0, 0, 1], ![0, 0, a], ![Real.sqrt (1 - c ^ 2), 0, c], ?_⟩
    norm_num [dotProduct, crossProduct, Fin.sum_univ_three, ← pow_two,
      Real.sq_sqrt hc', hb, hd, show a ^ 2 = 1 by linarith]
  · have hnorm : ((b - a * c)/k) ^ 2 + (d/k) ^ 2 = 1 - c ^ 2 := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hzero), hfactor, hk]
      ring
    refine ⟨![0, 0, 1], ![k, 0, a], ![(b - a * c)/k, d/k, c], ?_⟩
    norm_num [dotProduct, crossProduct, Fin.sum_univ_three, ← pow_two, hk]
    refine ⟨by linarith only [hnorm], ?_, ?_⟩
    · field_simp
      ring
    · field_simp

/-- The labeled edge fiber is exactly the intersection of the edge cube with the
trace's sum and product equations. -/
theorem labeled_edges_iff (z : ℂ) (u v t : ℝ) :
    Realizes z u v t ↔
      u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧ t ∈ Set.Icc 0 1 ∧
      u + v + t = 1 + 2 * z.re ∧ u * v * t = z.re ^ 2 + z.im ^ 2 := by
  constructor
  · rintro ⟨r, s, q, hr, hs, hq, rfl, rfl, rfl, rfl⟩
    obtain ⟨hre, him⟩ := trace_readout r s q
    refine ⟨edge_mem hr hs, edge_mem hs hq, edge_mem hq hr, ?_, ?_⟩
    · rw [hre]
      unfold squaredOverlap
      ring
    · rw [hre, him]
      unfold squaredOverlap
      linear_combination -(volume_sq r s q hr hs hq) / 16
  · rintro ⟨hu, hv, ht, hsum, hprod⟩
    have hgeom : (4 * z.im) ^ 2 = 1 + 2 * (2 * u - 1) * (2 * v - 1) * (2 * t - 1) -
        (2 * u - 1) ^ 2 - (2 * v - 1) ^ 2 - (2 * t - 1) ^ 2 := by
      linear_combination -16 * hprod + 4 * (u + v + t + 1 + 2 * z.re) * hsum - 8 * hsum
    obtain ⟨r, s, q, hr, hs, hq, ha, hb, hc, hd⟩ := reconstruct
      (a := 2 * u - 1) (c := 2 * t - 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hgeom
    obtain ⟨hre, him⟩ := trace_readout r s q
    refine ⟨r, s, q, hr, hs, hq, Complex.ext ?_ ?_, ?_⟩
    · rw [hre, ha, hb, hc]
      linarith
    · rw [him, hd]
      ring
    · unfold squaredOverlap
      rw [ha, hb, hc]
      exact ⟨by ring, by ring, by ring⟩

private theorem interior_sum_le_two {z : ℂ} {u : ℝ} (hu : u < 1)
    (h : 4 * (z.re ^ 2 + z.im ^ 2) ≤ u * (1 + 2 * z.re - u) ^ 2) : 1 + 2 * z.re - u ≤ 2 := by
  have hid : 0 ≤ (1 - u) * (u - (2 * z.re - u) ^ 2) := by
    nlinarith only [h, sq_nonneg z.im]
  have hb : 0 ≤ u - (2 * z.re - u) ^ 2 :=
    nonneg_of_mul_nonneg_right hid (by linarith)
  by_contra! hh
  nlinarith [sq_nonneg (2 * z.re - u - 1)]

private theorem sum_le_two {z : ℂ} {u : ℝ} (hu : u ≤ 1) (hx : z.re ≤ 1)
    (hg : 4 * (z.re ^ 2 + z.im ^ 2) ≤ u * (1 + 2 * z.re - u) ^ 2) : 1 + 2 * z.re - u ≤ 2 := by
  rcases hu.eq_or_lt with rfl | hu
  · linarith
  exact interior_sum_le_two hu hg

/-- The first squared overlap is attainable exactly under the guarded cubic bound.
The real-part cap is needed at the coincident endpoint. -/
theorem first_overlap_iff (z : ℂ) (u : ℝ) :
    (∃ v t, Realizes z u v t) ↔
      u ∈ Set.Icc 0 1 ∧ u ≤ 1 + 2 * z.re ∧ z.re ≤ 1 ∧
        4 * (z.re ^ 2 + z.im ^ 2) ≤ u * (1 + 2 * z.re - u) ^ 2 := by
  constructor
  · rintro ⟨v, t, h⟩
    obtain ⟨hu, hv, ht, hs, hp⟩ := (labeled_edges_iff z u v t).mp h
    have hsum : 1 + 2 * z.re - u = v + t := by linarith
    refine ⟨hu, by linarith [hv.1, ht.1], by linarith [hu.2, hv.2, ht.2], ?_⟩
    rw [← hp, hsum]
    nlinarith only [mul_nonneg hu.1 (sq_nonneg (v - t))]
  · rintro ⟨hu, hs, hx, hg⟩
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst u
      have hx0 : z.re = 0 := by nlinarith [sq_nonneg z.im]
      have hy0 : z.im = 0 := by nlinarith [sq_nonneg z.re]
      refine ⟨0, 1,(labeled_edges_iff z 0 0 1).mpr ⟨hu, hu, by simp, ?_⟩⟩
      norm_num [hx0, hy0]
    · let s := 1 + 2 * z.re - u
      let p := (z.re ^ 2 + z.im ^ 2)/u
      have hs0 : 0 ≤ s := sub_nonneg.mpr hs
      have hs2 : s ≤ 2 := sum_le_two hu.2 hx hg
      have hp0 : 0 ≤ p := div_nonneg (by positivity) hpos.le
      have hpu : p * u = z.re ^ 2 + z.im ^ 2 := div_mul_cancel₀ _ hpos.ne'
      have hdisc : 0 ≤ s ^ 2 - 4 * p := by
        apply nonneg_of_mul_nonneg_left (b := u) _ hpos
        rw [sub_mul, mul_assoc]
        change 0 ≤ (1 + 2 * z.re - u) ^ 2 * u - 4 * (p * u)
        rw [hpu]
        nlinarith only [hg]
      have hcomp : 0 ≤ 1 - s + p := by
        apply nonneg_of_mul_nonneg_right (a := u) _ hpos
        calc
          u * (1 - s + p) = (z.re - u) ^ 2 + z.im ^ 2 := by
            dsimp only [s]
            linear_combination hpu
          _ ≥ 0 := by positivity
      let d := Real.sqrt (s ^ 2 - 4 * p)
      have hd : d ^ 2 = s ^ 2 - 4 * p := Real.sq_sqrt hdisc
      have hd0 : 0 ≤ d := Real.sqrt_nonneg _
      have hds : d ≤ s := (sq_le_sq₀ hd0 hs0).mp (by linarith)
      have hds' : d ≤ 2 - s := (sq_le_sq₀ hd0 (sub_nonneg.mpr hs2)).mp (by nlinarith)
      refine ⟨(s + d)/2,(s - d)/2,(labeled_edges_iff z u _ _).mpr
        ⟨hu, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
      constructor
      · dsimp [s]
        ring
      · linear_combination -u/4 * hd + hpu

private theorem cubic_le_peak {S u : ℝ} (hS : 0 ≤ S) (hu : u ≤ S) :
    27 * (u * (S - u) ^ 2) ≤ 4 * S ^ 3 := by
  nlinarith only [mul_nonneg (sq_nonneg (S - 3 * u)) (by linarith : 0 ≤ 4 * S - 3 * u)]

private theorem cubic_strictMono (S : ℝ) (hS : 0 < S) :
    StrictMonoOn (fun u => u * (S - u) ^ 2) (Set.Icc 0 (S/3)) := by
  intro a ha b hb hab
  have hp : 0 < (S - b) * (S - 3 * b) + (b - a) * (2 * S - 2 * b - a) := by
    have h₁ := mul_nonneg (by linarith [hb.2] : 0 ≤ S - b)
      (by linarith [hb.2] : 0 ≤ S - 3 * b)
    have h₂ := mul_pos (sub_pos.mpr hab) (by linarith [ha.2, hb.2] : 0 < 2 * S - 2 * b - a)
    linarith
  nlinarith only [mul_pos (sub_pos.mpr hab) hp]

private theorem cubic_strictAnti (S : ℝ) (hS : 0 < S) :
    StrictAntiOn (fun u => u * (S - u) ^ 2) (Set.Icc (S/3) (min 1 S)) := by
  intro a ha b hb hab
  have hp : 0 < (S - b) * (2 * a + b - S) + a * (b - a) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr (hb.2.trans (min_le_right _ _)))
      (by linarith [ha.1] : 0 ≤ 2 * a + b - S)
    have h₂ := mul_pos (by linarith [ha.1] : 0 < a) (sub_pos.mpr hab)
    linarith
  nlinarith only [mul_pos (sub_pos.mpr hab) hp]

/-- For a realized trace the two unique branch roots bound exactly
the possible first overlaps. Each branch includes the peak. -/
theorem overlap_interval (z : ℂ)
    (hsupport : ∃ u v t, Realizes z u v t) :
    let S := 1 + 2 * z.re
    let w := z.re ^ 2 + z.im ^ 2
    let g := fun u : ℝ => u * (S - u) ^ 2
    ∃ l h : ℝ,
      (∀ a, (a ∈ Set.Icc 0 (S/3) ∧ g a = 4 * w) ↔ a = l) ∧
      (∀ a, (a ∈ Set.Icc (S/3) (min 1 S) ∧ g a = 4 * w) ↔ a = h) ∧
      (∀ u, (∃ v t, Realizes z u v t) ↔ u ∈ Set.Icc l h) := by
  intro S w g
  obtain ⟨u, v, t, hu⟩ := hsupport
  obtain ⟨hu01, huS, hx, hgu⟩ := (first_overlap_iff z u).mp ⟨v, t, hu⟩
  change u ≤ S at huS
  change 4 * w ≤ g u at hgu
  have hw : 0 ≤ w := by positivity
  have hS : 0 < S := by
    by_contra! h
    have hz : S = 0 := le_antisymm h (hu01.1.trans huS)
    have hu0 : u = 0 := le_antisymm (huS.trans hz.le) hu01.1
    have hw0 : w = 0 := by
      simp [g, hu0] at hgu
      linarith
    have hx0 : z.re = 0 := by dsimp [w] at hw0; nlinarith [sq_nonneg z.im]
    dsimp [S] at hz
    linarith
  have hSm : S/3 ≤ min 1 S := le_min (by dsimp [S]; linarith) (by linarith)
  have hpeak : 4 * w ≤ g (S/3) := by
    have h := cubic_le_peak hS.le huS
    have he : 27 * g (S/3) = 4 * S ^ 3 := by dsimp [g]; ring
    change 27 * g u ≤ 4 * S ^ 3 at h
    rw [← he] at h
    linarith
  have hend : g (min 1 S) ≤ 4 * w := by
    rcases le_total S 1 with h | h
    · rw [min_eq_right h]
      dsimp [g]
      nlinarith
    · rw [min_eq_left h]
      dsimp [g, S, w]
      nlinarith only [sq_nonneg z.im]
  have hcont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨l, hl, hle⟩ := intermediate_value_Icc (show 0 ≤ S/3 by linarith)
    hcont.continuousOn (show 4 * w ∈ Set.Icc (g 0) (g (S/3)) from
      ⟨by dsimp [g]; linarith, hpeak⟩)
  obtain ⟨h, hh, hhe⟩ := intermediate_value_Icc' hSm hcont.continuousOn
    (show 4 * w ∈ Set.Icc (g (min 1 S)) (g (S/3)) from ⟨hend, hpeak⟩)
  have hm := cubic_strictMono S hS
  have ha := cubic_strictAnti S hS
  refine ⟨l, h, ?_, ?_, ?_⟩
  · intro a
    exact ⟨fun ⟨ham, hae⟩ => hm.injOn ham hl (hae.trans hle.symm),
      fun e => e.symm ▸ ⟨hl, hle⟩⟩
  · intro a
    exact ⟨fun ⟨ham, hae⟩ => ha.injOn ham hh (hae.trans hhe.symm),
      fun e => e.symm ▸ ⟨hh, hhe⟩⟩
  · intro q
    rw [first_overlap_iff]
    change (q ∈ Set.Icc 0 1 ∧ q ≤ S ∧ z.re ≤ 1 ∧ 4 * w ≤ g q) ↔ q ∈ Set.Icc l h
    constructor
    · rintro ⟨hq, hqS, _, hge⟩
      constructor
      · by_contra! hlt
        have ht := hm (show q ∈ Set.Icc 0 (S/3) from ⟨hq.1, hlt.le.trans hl.2⟩) hl hlt
        linarith
      · by_contra! hlt
        have ht := ha hh (show q ∈ Set.Icc (S/3) (min 1 S) from
          ⟨hh.1.trans hlt.le, le_min hq.2 hqS⟩) hlt
        linarith
    · intro hq
      have hbound := hq.2.trans hh.2
      refine ⟨⟨hl.1.trans hq.1, hbound.trans (min_le_left _ _)⟩,
        hbound.trans (min_le_right _ _), hx, ?_⟩
      rcases le_total q (S/3) with hq' | hq'
      · rw [← hle]
        exact hm.monotoneOn hl ⟨hl.1.trans hq.1, hq'⟩ hq.1
      · rw [← hhe]
        exact ha.antitoneOn ⟨hq', hbound⟩ hh hq.2

/-- At the cubic maximum the entire labeled fiber consists of the equal-edge triple.
The real-part cap includes the coincident value. -/
theorem equal_edges_at_threshold (z : ℂ) (hx : z.re ≤ 1)
    (hmax : 27 * (z.re ^ 2 + z.im ^ 2) = (1 + 2 * z.re) ^ 3) (u v t : ℝ) :
    Realizes z u v t ↔
      u = (1 + 2 * z.re)/3 ∧ v = (1 + 2 * z.re)/3 ∧ t = (1 + 2 * z.re)/3 := by
  have first {a b c : ℝ} (h : Realizes z a b c) : a = (1 + 2 * z.re)/3 := by
    let S := 1 + 2 * z.re
    obtain ⟨ha, haS, _, hg⟩ := (first_overlap_iff z a).mp ⟨b, c, h⟩
    change a ≤ S at haS
    have hS : 0 < S := by
      rcases (ha.1.trans haS).eq_or_lt with he | he
      · change 27 * (z.re ^ 2 + z.im ^ 2) = S ^ 3 at hmax
        rw [← he] at hmax
        have hx : z.re = 0 := by nlinarith [sq_nonneg z.im]
        dsimp [S] at he
        linarith
      · exact he
    have hidentity : (S - 3 * a) ^ 2 * (4 * S - 3 * a) = 4 * S ^ 3 - 27 * (a * (S - a) ^ 2) := by ring
    have hle : (S - 3 * a) ^ 2 * (4 * S - 3 * a) ≤ 0 := by
      change 27 * (z.re ^ 2 + z.im ^ 2) = S ^ 3 at hmax
      change 4 * (z.re ^ 2 + z.im ^ 2) ≤ a * (S - a) ^ 2 at hg
      linarith
    have hp : 0 < 4 * S - 3 * a := by linarith
    have hh := nonpos_of_mul_nonpos_left hle hp
    change a = S/3
    nlinarith
  have all {a b c : ℝ} (h : Realizes z a b c) :
      a = (1 + 2 * z.re)/3 ∧ b = (1 + 2 * z.re)/3 ∧ c = (1 + 2 * z.re)/3 := by
    obtain ⟨ha, hb, hc, hs, hp⟩ := (labeled_edges_iff z a b c).mp h
    exact ⟨first h,
      first ((labeled_edges_iff z b a c).mpr ⟨hb, ha, hc, by linarith, by linear_combination hp⟩),
      first ((labeled_edges_iff z c a b).mpr ⟨hc, ha, hb, by linarith, by linear_combination hp⟩)⟩
  refine ⟨all, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  let S := 1 + 2 * z.re
  change 27 * (z.re ^ 2 + z.im ^ 2) = S ^ 3 at hmax
  have hS : 0 ≤ S := (Odd.pow_nonneg_iff (a := S) (by decide : Odd 3)).mp (by
    rw [← hmax]
    positivity)
  have hmem : S/3 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by dsimp [S]; linarith⟩
  exact (labeled_edges_iff z _ _ _).mpr
    ⟨hmem, hmem, hmem, by ring, by linear_combination -hmax / 27⟩

end D5.S3.Quantum.Information.GroupInvariantPsi.BargmannFixedOverlap
