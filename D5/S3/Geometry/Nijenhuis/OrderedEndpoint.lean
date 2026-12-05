/- GID: D5/S3/Geometry/Nijenhuis/OrderedEndpoint
   generality: G
   mirror-B: D5/B/S3/Geometry/Nijenhuis/OrderedEndpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite simple endpoints of the original ordered Hamiltonian flow. -/

import D5.S3.Geometry.Nijenhuis.ReverseAttachment
import Mathlib.Analysis.Polynomial.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Function Polynomial
open scoped Topology NNReal Matrix
open D5.S3.Geometry.Nijenhuis.SimpleWallRegularization
open D5.S3.Geometry.Nijenhuis.ReverseAttachment

namespace D5.S3.Geometry.Nijenhuis.OrderedEndpoint

noncomputable section

private def Q (c : ℝ[X]) (E J s : ℝ) : ℝ := E*s-J-c.eval s/s

private def numerator (c : ℝ[X]) (E J s : ℝ) : ℝ :=
  c.eval s + J*s - E*s^2

private theorem mul_Q (c : ℝ[X]) (E J s : ℝ) (hs : s ≠ 0) :
    -s * Q c E J s = numerator c E J s := by
  unfold Q numerator
  field_simp
  ring

private theorem near_zero (c : ℝ[X]) (E J : ℝ) (hc : 0 < c.eval 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c.eval 0 ∧
      (∀ s, |s| < δ → c.eval 0 / 2 < numerator c E J s) ∧
      StrictMonoOn (Q c E J) (Ioo (-δ) 0) := by
  let N := fun s : ℝ => E*s^2 + c.eval s - s*c.derivative.eval s
  have hN : Continuous N := by
    dsimp [N]
    fun_prop
  have hA : Continuous (numerator c E J) := by
    unfold numerator
    fun_prop
  have hNe : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < N s :=
    hN.continuousAt.tendsto.eventually_const_lt (by simpa [N] using hc)
  have hAe : ∀ᶠ s in 𝓝 (0 : ℝ), c.eval 0 / 2 < numerator c E J s :=
    hA.continuousAt.tendsto.eventually_const_lt (by simpa [numerator] using half_lt_self hc)
  obtain ⟨l, u, hlu, hsub⟩ := (hNe.and hAe).exists_Ioo_subset
  let δ := min (min (-l) u) (c.eval 0)
  have hδ : 0 < δ := lt_min (lt_min (neg_pos.mpr hlu.1) hlu.2) hc
  have hgood (s : ℝ) (hs : |s| < δ) : 0 < N s ∧ c.eval 0 / 2 < numerator c E J s := by
    have hl : δ ≤ -l := (min_le_left _ _).trans (min_le_left _ _)
    have hu : δ ≤ u := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
    exact hsub ⟨by linarith, hs₂.trans_le hu⟩
  refine ⟨δ, hδ, min_le_right _ _, fun s hs => (hgood s hs).2, ?_⟩
  have hderiv (s : ℝ) (hs : s ∈ Ioo (-δ) 0) :
      HasDerivAt (Q c E J) (N s / s^2) s := by
    have hne : s ≠ 0 := ne_of_lt hs.2
    have hd := (((hasDerivAt_id s).const_mul E).sub_const J).sub
      ((c.hasDerivAt s).div (hasDerivAt_id s) hne)
    convert hd using 1
    · rfl
    · change (E*s^2+c.eval s-s*c.derivative.eval s) / s^2 =
          E*1 - (c.derivative.eval s*s-c.eval s*1) / s^2
      field_simp
      ring
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo ..)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
  · exact fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt
  · intro s hs
    have hs : s ∈ Ioo (-δ) 0 := interior_subset hs
    have hn := (hgood s (by rw [abs_of_neg hs.2]; linarith [hs.1])).1
    exact div_pos hn (sq_pos_of_ne_zero (ne_of_lt hs.2))

private theorem eventually_Q_neg (c : ℝ[X]) (E J : ℝ)
    (hdeg : 2 < c.natDegree) (hlc : 0 < c.leadingCoeff) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s ≥ M, Q c E J s < 0 := by
  have hc : c ≠ 0 := fun h => by simp [h] at hlc
  let d : ℝ[X] := X^2
  have hd : d.degree < c.degree := by
    rw [Polynomial.degree_eq_natDegree hc]
    simpa [d, Polynomial.degree_X_pow] using hdeg
  have hl : 0 < c.leadingCoeff / d.leadingCoeff := by simpa [d] using hlc
  have hh := c.div_tendsto_atTop_of_degree_gt' d hd hl
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hh.eventually_gt_atTop (E + |J| + 1))
  refine ⟨max 1 M, le_max_left _ _, fun s hs => ?_⟩
  have hs₁ : 1 ≤ s := (le_max_left _ _).trans hs
  have hsp : 0 < s := by linarith
  have h := hM s ((le_max_right _ _).trans hs)
  have h' : E + |J| + 1 < c.eval s / s^2 := by simpa [d] using h
  have h'' : (E + |J| + 1) * s < c.eval s / s := by
    apply (lt_div_iff₀ hsp).2
    have := (lt_div_iff₀ (sq_pos_of_pos hsp)).1 h'
    nlinarith only [this]
  have hJ := mul_le_mul_of_nonneg_left hs₁ (abs_nonneg J)
  have hJs : 0 ≤ |J| * s + J := by
    linarith [neg_abs_le J]
  unfold Q
  nlinarith only [h'', hJs, hsp]

private theorem sign_on {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) (hne : ∀ t ∈ I, f t ≠ 0)
    {u : ℝ} (hu : u ∈ I) (hfu : 0 < f u) :
    ∀ t ∈ I, 0 < f t := by
  intro t ht
  by_contra! hft
  rcases le_total u t with hut | htu
  · obtain ⟨v, hv, he⟩ := intermediate_value_Icc' hut
      (hf.mono (hI.ordConnected.out hu ht)) (show 0 ∈ Icc (f t) (f u) from ⟨hft, hfu.le⟩)
    exact hne v (hI.ordConnected.out hu ht hv) he
  · obtain ⟨v, hv, he⟩ := intermediate_value_Icc htu
      (hf.mono (hI.ordConnected.out ht hu)) (show 0 ∈ Icc (f t) (f u) from ⟨hft, hfu.le⟩)
    exact hne v (hI.ordConnected.out ht hu hv) he

private theorem eventually_at_sup {I : Set ℝ} (hI : Convex ℝ I)
    (hne : I.Nonempty) (hb : BddAbove I) {u : ℝ} (hu : u ∈ I) (huT : u < sSup I) :
    ∀ᶠ t in 𝓝[<] (sSup I), t ∈ I ∧ u ≤ t := by
  filter_upwards [Ioo_mem_nhdsLT huT] with t ht
  obtain ⟨v, hv, htv⟩ := (lt_csSup_iff hb hne).1 ht.2
  exact ⟨hI.ordConnected.out hu hv ⟨ht.1.le, htv.le⟩, ht.1.le⟩

private theorem lt_sup_of_open {I : Set ℝ} (hI : IsOpen I) (hb : BddAbove I)
    {u : ℝ} (hu : u ∈ I) : u < sSup I := by
  obtain ⟨l, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hI.mem_nhds hu)
  obtain ⟨t, hut, htv⟩ := exists_between huv.2
  exact hut.trans_le (le_csSup hb (hsub ⟨huv.1.trans hut, htv⟩))

/-- A right-end approach, including intervals unbounded above a priori. -/
def ApproachesZero (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ u ∈ I, ∀ t ∈ I, u ≤ t → |y t| < ε

private theorem separatedEndpoint (c : ℝ[X]) (E J : ℝ) (hc : 0 < c.eval 0)
    (hdeg : 2 < c.natDegree) (hlc : 0 < c.leadingCoeff)
    {I : Set ℝ} (hIo : IsOpen I) (hI : Convex ℝ I) {x y p r : ℝ → ℝ}
    (hxy : ∀ t ∈ I, y t < x t ∧ x t ≠ 0 ∧ y t ≠ 0)
    (hlevels : ∀ t ∈ I, p t ^ 2 = 2 * Q c E J (x t) ∧ r t ^ 2 = 2 * Q c E J (y t))
    (hx : ∀ t ∈ I, HasDerivAt x (p t / (x t-y t)) t)
    (hy : ∀ t ∈ I, HasDerivAt y (-r t / (x t-y t)) t)
    (hp : ContinuousOn p I) (hr : ContinuousOn r I)
    (happroach : ApproachesZero I y) :
    ∃ T a p₀ : ℝ, IsLUB I T ∧ 0 < a ∧ separatedEnergy c a p₀ = E*a-J ∧
      Tendsto x (𝓝[<] T) (𝓝 a) ∧ Tendsto y (𝓝[<] T) (𝓝 0) ∧
      Tendsto p (𝓝[<] T) (𝓝 p₀) ∧
      Tendsto (fun t => y t*r t) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨δ, hδ, hδc, hn, hmono⟩ := near_zero c E J hc
  obtain ⟨u, hu, hnear⟩ := happroach δ hδ
  let U := I ∩ Ici u
  have huU : u ∈ U := ⟨hu, mem_Ici.mpr le_rfl⟩
  have hU : Convex ℝ U := hI.inter (convex_Ici _)
  have hsmall {t : ℝ} (ht : t ∈ U) : y t ∈ Ioo (-δ) 0 ∧ 1 ≤ r t ^ 2 := by
    have habs := hnear t ht.1 ht.2
    have hnum := hn (y t) habs
    have he := mul_Q c E J (y t) (hxy t ht.1).2.2
    have hlev := (hlevels t ht.1).2
    have hid : -y t * r t ^ 2 = 2 * numerator c E J (y t) := by
      rw [hlev, ← he]
      ring
    have hpos : 0 < -y t := pos_of_mul_pos_left (by linarith [hid]) (sq_nonneg _)
    have hyv : y t ∈ Ioo (-δ) 0 := ⟨(abs_lt.mp habs).1, by linarith⟩
    refine ⟨hyv, ?_⟩
    by_contra! h
    have hb : -y t * r t ^ 2 < -y t * 1 := mul_lt_mul_of_pos_left h hpos
    linarith [hyv.1]
  have hfuture (t : ℝ) (ht : t ∈ U) (ε : ℝ) (hε : 0 < ε) :
      ∃ v ∈ U, t ≤ v ∧ |y v| < ε := by
    obtain ⟨v, hv, hclose⟩ := happroach ε hε
    have hw : max t v ∈ I := max_rec' (· ∈ I) ht.1 hv
    exact ⟨max t v, ⟨hw, mem_Ici.mpr ((mem_Ici.mp ht.2).trans (le_max_left _ _))⟩, le_max_left _ _,
      hclose _ hw (le_max_right _ _)⟩
  have hrneg : ∀ t ∈ U, r t < 0 := by
    intro t ht
    by_contra! hh
    have hne (v : ℝ) (hv : v ∈ U) : r v ≠ 0 := by
      intro he
      have := (hsmall hv).2
      rw [he] at this
      norm_num at this
    have hrpos := sign_on hU (hr.mono inter_subset_left) hne ht (lt_of_le_of_ne hh (hne t ht).symm)
    have hyanti : AntitoneOn y U := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos hU
      · exact fun v hv => (hy v hv.1).continuousAt.continuousWithinAt
      · exact fun v hv => (hy v (interior_subset hv : v ∈ U).1).hasDerivWithinAt
      · intro v hv
        have hvU : v ∈ U := interior_subset hv
        exact (div_neg_of_neg_of_pos (neg_neg_of_pos (hrpos v hvU))
          (sub_pos.mpr (hxy v hvU.1).1)).le
    obtain ⟨v, hv, htv, hclose⟩ := hfuture t ht (-y t) (by linarith [(hsmall ht).1.2])
    have := hyanti ht hv htv
    rw [abs_of_neg (hsmall hv).1.2] at hclose
    linarith
  have hxpos : ∀ t ∈ U, 0 < x t := by
    intro t ht
    by_contra! htneg
    have hxcon : ContinuousOn x U := fun v hv => (hx v hv.1).continuousAt.continuousWithinAt
    have hneg := sign_on hU hxcon.neg (fun v hv => neg_ne_zero.mpr (hxy v hv.1).2.1) ht
      (neg_pos.mpr (lt_of_le_of_ne htneg (hxy t ht.1).2.1))
    have hxs (v : ℝ) (hv : v ∈ U) : x v ∈ Ioo (-δ) 0 :=
      ⟨(hsmall hv).1.1.trans (hxy v hv.1).1, neg_pos.mp (hneg v hv)⟩
    have hpne (v : ℝ) (hv : v ∈ U) : p v ≠ 0 := by
      intro he
      have hnum := hn (x v) (by rw [abs_of_neg (hxs v hv).2]; linarith [(hxs v hv).1])
      have hmul := mul_Q c E J (x v) (hxy v hv.1).2.1
      have hlev := (hlevels v hv.1).1
      simp [he] at hlev
      rw [show Q c E J (x v) = 0 by linarith] at hmul
      linarith
    have hppos (v : ℝ) (hv : v ∈ U) : 0 < p v := by
      by_contra! hh
      have hpneg := sign_on hU (hp.mono inter_subset_left).neg
        (fun w hw => neg_ne_zero.mpr (hpne w hw)) hv
        (neg_pos.mpr (lt_of_le_of_ne hh (hpne v hv)))
      have hxanti : AntitoneOn x U := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos hU hxcon
        · exact fun w hw => (hx w (interior_subset hw : w ∈ U).1).hasDerivWithinAt
        · intro w hw
          have hwU : w ∈ U := interior_subset hw
          exact (div_neg_of_neg_of_pos (neg_pos.mp (hpneg w hwU))
            (sub_pos.mpr (hxy w hwU.1).1)).le
      obtain ⟨w, hw, hvw, hclose⟩ := hfuture v hv (-x v) (by linarith [(hxs v hv).2])
      have := hxanti hv hw hvw
      have hlt := (hxy w hw.1).1
      rw [abs_of_neg (hsmall hw).1.2] at hclose
      linarith
    have hgap : MonotoneOn (fun v => x v-y v) U := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg hU (hxcon.sub
        (fun v hv => (hy v hv.1).continuousAt.continuousWithinAt))
      · intro v hv
        have hvU : v ∈ U := interior_subset hv
        exact ((hx v hvU.1).sub (hy v hvU.1)).hasDerivWithinAt
      · intro v hv'
        have hv : v ∈ U := interior_subset hv'
        have hQ := hmono (hsmall hv).1 (hxs v hv) (hxy v hv.1).1
        have hlev := hlevels v hv.1
        have hd := sub_pos.mpr (hxy v hv.1).1
        have hspeed : -r v ≤ p v := by
          by_contra! hh
          have hm := mul_self_lt_mul_self (hppos v hv).le hh
          nlinarith only [hm, hlev.1, hlev.2, hQ]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right hspeed hd.le)
    have hd := (hxy t ht.1).1
    obtain ⟨v, hv, htv, hclose⟩ := hfuture t ht (x t-y t) (sub_pos.mpr hd)
    have hgap' := hgap ht hv htv
    rw [abs_of_neg (hsmall hv).1.2] at hclose
    linarith [(hxs v hv).2]
  obtain ⟨M, hM, hlarge⟩ := eventually_Q_neg c E J hdeg hlc
  have hxb (t : ℝ) (ht : t ∈ U) : x t ∈ Icc δ M := by
    have hQ : 0 ≤ Q c E J (x t) := by linarith [(hlevels t ht.1).1, sq_nonneg (p t)]
    have hpos := hxpos t ht
    refine ⟨?_, le_of_not_ge ?_⟩
    · by_contra! hh
      have hnum := hn (x t) (by rwa [abs_of_pos hpos])
      have he := mul_Q c E J (x t) (ne_of_gt hpos)
      have hle := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) hQ
      linarith
    · exact fun hh => (not_lt_of_ge hQ) (hlarge _ hh)
  have hyLower (t : ℝ) (ht : t ∈ U) : 1 / (M+δ) ≤ -r t / (x t-y t) := by
    have hneg := hrneg t ht
    have hs : 1 ≤ -r t := by
      by_contra! h
      have hm := mul_self_lt_mul_self (neg_nonneg.mpr hneg.le) h
      nlinarith only [hm, (hsmall ht).2]
    have hd := sub_pos.mpr (hxy t ht.1).1
    have hD : 0 < M + δ := by linarith
    have hle : x t-y t ≤ M+δ := by linarith [(hxb t ht).2, (hsmall ht).1.1]
    exact (one_div_le_one_div_of_le hd hle).trans
      (div_le_div_of_nonneg_right hs hd.le)
  have hyGrowth : MonotoneOn (fun t => y t - (1 / (M+δ)) * t) U := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hU
    · exact fun t ht => ((hy t ht.1).sub ((hasDerivAt_id t).const_mul _)).continuousAt.continuousWithinAt
    · exact fun t ht => ((hy t (interior_subset ht : t ∈ U).1).sub
        ((hasDerivAt_id t).const_mul _)).hasDerivWithinAt
    · intro t ht
      simpa only [mul_one] using sub_nonneg.mpr (hyLower t (interior_subset ht))
  have hb : BddAbove I := by
    refine ⟨u + (M+δ)*(-y u), fun t ht => ?_⟩
    have hD : 0 < M+δ := by linarith
    by_cases hut : u ≤ t
    · have htU : t ∈ U := ⟨ht, hut⟩
      have hh := hyGrowth huU htU hut
      have hyneg := (hsmall htU).1.2
      have hle : (1 / (M+δ)) * (t-u) ≤ -y u := by linarith
      rw [one_div_mul_eq_div, div_le_iff₀ hD] at hle
      linarith only [hle]
    · have := mul_nonneg hD.le (neg_nonneg.mpr (hsmall huU).1.2.le)
      linarith
  let T := sSup I
  have hIs : IsLUB I T := isLUB_csSup ⟨u,hu⟩ hb
  have huT := lt_sup_of_open hIo hb hu
  have htail := eventually_at_sup hI ⟨u,hu⟩ hb hu huT
  have hyl : Tendsto y (𝓝[<] T) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨v,hv,hclose⟩ := happroach ε hε
    filter_upwards [eventually_at_sup hI ⟨u,hu⟩ hb hv (lt_sup_of_open hIo hb hv)]
      with t ht using (by simpa [Real.dist_eq] using hclose t ht.1 ht.2)
  have hQc : ContinuousOn (Q c E J) (Icc δ M) := by
    unfold Q
    fun_prop (disch := exact fun s hs => ne_of_gt (hδ.trans_le hs.1))
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hQc).bddAbove
  change ∀ s ∈ Q c E J '' Icc δ M, s ≤ m at hm
  let K : ℝ≥0 := ⟨Real.sqrt (2*m) / δ, by positivity⟩
  have hxLip : LipschitzOnWith K x U := by
    apply hU.lipschitzOnWith_of_nnnorm_deriv_le (fun t ht => (hx t ht.1).differentiableAt)
    intro t ht
    have hp2 : p t ^ 2 ≤ 2*m := by
      have h := hm _ (mem_image_of_mem (Q c E J) (hxb t ht))
      linarith [(hlevels t ht.1).1]
    have hpB : |p t| ≤ Real.sqrt (2*m) := by
      calc
        |p t| = Real.sqrt (p t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt hp2
    have hd : δ ≤ x t-y t := by linarith [(hxb t ht).1, (hsmall ht).1.2]
    change ‖deriv x t‖ ≤ Real.sqrt (2*m) / δ
    rw [(hx t ht.1).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (hδ.trans_le hd)]
    exact (div_le_div_of_nonneg_right hpB (hδ.trans_le hd).le).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hδ hd)
  obtain ⟨X, hX, hXx⟩ := hxLip.extend_real
  let a := X T
  have hxl : Tendsto x (𝓝[<] T) (𝓝 a) := by
    apply (hX.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    exact htail.mono fun t ht => (hXx ht).symm
  have ha : 0 < a := hδ.trans_le (ge_of_tendsto hxl (htail.mono fun t ht => (hxb t ht).1))
  have hQal : Tendsto (fun t => 2 * Q c E J (x t)) (𝓝[<] T) (𝓝 (2 * Q c E J a)) := by
    have hcont : ContinuousAt (fun s => 2 * Q c E J s) a := by
      unfold Q
      fun_prop (disch := exact ha.ne')
    exact hcont.tendsto.comp hxl
  have hpow : Tendsto (fun t => p t ^ 2) (𝓝[<] T) (𝓝 (2 * Q c E J a)) :=
    hQal.congr' (htail.mono fun t ht => (hlevels t ht.1).1.symm)
  have hQa : 0 ≤ 2 * Q c E J a := ge_of_tendsto hpow (Eventually.of_forall fun _ => sq_nonneg _)
  have habs : Tendsto (fun t => |p t|) (𝓝[<] T) (𝓝 (Real.sqrt (2 * Q c E J a))) := by
    simpa only [Real.sqrt_sq_eq_abs] using hpow.sqrt
  have hpLim : ∃ p₀ : ℝ, Tendsto p (𝓝[<] T) (𝓝 p₀) ∧ p₀^2 = 2 * Q c E J a := by
    rcases hQa.eq_or_lt with he | hn
    · refine ⟨0, ?_, by simpa using he⟩
      have hl : Tendsto (fun t => |p t|) (𝓝[<] T) (𝓝 0) := by simpa [← he] using habs
      simpa only [Real.norm_eq_abs] using (tendsto_zero_iff_norm_tendsto_zero.2 hl)
    · have hpn : ∀ᶠ t in 𝓝[<] T, p t ≠ 0 := (hpow.eventually_const_lt hn).mono
        (fun t ht he => by simp [he] at ht)
      obtain ⟨v, hvT, hv⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hpn
      let W := Ioo (max u v) T
      have hW : Convex ℝ W := convex_Ioo ..
      have hmax : max u v < T := max_lt huT hvT
      have hWsub : W ⊆ I := by
        intro t ht
        obtain ⟨b, hbI, htb⟩ := (lt_csSup_iff hb ⟨u,hu⟩).1 ht.2
        exact hI.ordConnected.out hu hbI ⟨((le_max_left _ _).trans ht.1.le), htb.le⟩
      have hWne (t : ℝ) (ht : t ∈ W) : p t ≠ 0 :=
        hv ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
      obtain ⟨t, ht⟩ := exists_between hmax
      rcases lt_or_gt_of_ne (hWne t ht) with hneg | hpos
      · have hh := sign_on hW (hp.mono hWsub).neg (fun s hs => neg_ne_zero.mpr (hWne s hs))
          ht (neg_pos.mpr hneg)
        refine ⟨-Real.sqrt (2 * Q c E J a), ?_, by rw [neg_sq, Real.sq_sqrt hQa]⟩
        apply habs.neg.congr'
        filter_upwards [Ioo_mem_nhdsLT hmax] with s hs
        rw [abs_of_neg (neg_pos.mp (hh s hs)), neg_neg]
      · have hh := sign_on hW (hp.mono hWsub) hWne ht hpos
        refine ⟨Real.sqrt (2 * Q c E J a), ?_, Real.sq_sqrt hQa⟩
        apply habs.congr'
        filter_upwards [Ioo_mem_nhdsLT hmax] with s hs using abs_of_pos (hh s hs)
  obtain ⟨p₀, hpl, hp₀⟩ := hpLim
  have hrSmall : Tendsto (fun t => y t*r t) (𝓝[<] T) (𝓝 0) := by
    have hN : Continuous (numerator c E J) := by unfold numerator; fun_prop
    have hnlim := hN.continuousAt.tendsto.comp hyl
    have hl := ((hyl.neg.const_mul 2).mul hnlim)
    have hl' : Tendsto (fun t => (y t*r t)^2) (𝓝[<] T) (𝓝 0) := by
      apply (by simpa only [Function.comp_apply, neg_zero, mul_zero, zero_mul] using hl :
        Tendsto (fun t => 2 * -y t * numerator c E J (y t)) (𝓝[<] T) (𝓝 0)).congr'
      filter_upwards [htail] with t ht
      rw [mul_Q c E J (y t) (hxy t ht.1).2.2 |>.symm, mul_pow, (hlevels t ht.1).2]
      ring
    have hlabs := hl'.sqrt
    rw [Real.sqrt_zero] at hlabs
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      (tendsto_zero_iff_norm_tendsto_zero (f := fun t => y t*r t)).2
        (by simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hlabs)
  refine ⟨T,a,p₀,hIs,ha,?_,hxl,hyl,hpl,hrSmall⟩
  unfold separatedEnergy Q at *
  linarith only [hp₀]


private theorem originalDiff (c : ℝ[X]) (s : Phase) (hs : s.1.2 ≠ 0) :
    DifferentiableAt ℝ (originalHamiltonian c) s := by
  let M : Phase → Matrix (Fin 2) (Fin 2) ℝ := fun z => companion z.1.1 z.1.2
  have hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, companion]
  have hmul {U V : Phase → Matrix (Fin 2) (Fin 2) ℝ}
      (hU : ∀ i j, DifferentiableAt ℝ (fun z => U z i j) s)
      (hV : ∀ i j, DifferentiableAt ℝ (fun z => V z i j) s) (i j : Fin 2) :
      DifferentiableAt ℝ (fun z => (U z * V z) i j) s := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hU i 0).mul (hV 0 j)).add ((hU i 1).mul (hV 1 j))
  have hpow (n : ℕ) : ∀ i j, DifferentiableAt ℝ (fun z => (M z ^ n) i j) s := by
    induction n with
    | zero => simpa only [pow_zero] using fun (i j : Fin 2) =>
        differentiableAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    | succ n ih =>
        simpa only [pow_succ] using hmul ih hM
  have hval : ∀ i j, DifferentiableAt ℝ (fun z => aeval (M z) c i j) s := by
    induction c using Polynomial.induction_on' with
    | add p q hp hq =>
        intro i j
        simp only [map_add, Matrix.add_apply]
        exact (hp i j).add (hq i j)
    | monomial n a =>
        intro i j
        simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          one_mul, Matrix.smul_apply, smul_eq_mul]
        exact (hpow n i j).const_mul a
  have hinv (i j : Fin 2) : DifferentiableAt ℝ (fun z => (M z)⁻¹ i j) s := by
    have heq (z : Phase) : (M z)⁻¹ =
        z.1.2⁻¹ • !![0, -(1 : ℝ); z.1.2, -z.1.1] := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
      simp [M, companion, Matrix.det_fin_two]
    simp only [heq, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := exact hs)
  have hpot := hmul hval hinv 0 1
  have hkin : DifferentiableAt ℝ (fun z : Phase =>
      z.2.1*z.2.2 + z.1.1*z.2.2^2/2) s := by fun_prop
  exact hkin.add hpot

/-- The projected velocity in the original companion Hamiltonian coordinates. -/
theorem configurationField (c : ℝ[X]) (s : Phase) (hz : s.1.2 ≠ 0) :
    (hamiltonianField (originalHamiltonian c) s).1 =
      (s.2.2, s.2.1 + s.1.1*s.2.2) := by
  have hG := (originalDiff c s hz).hasFDerivAt
  apply Prod.ext
  · let v : Phase := ((0,0),(1,0))
    have hl : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
    have hd := hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hh : HasDerivAt (fun t : ℝ => originalHamiltonian c (s + t • v)) s.2.2 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_add s.2.1).mul_const s.2.2).add_const
        (s.1.1*s.2.2^2/2 + potential c s.1.1 s.1.2 0 1) using 1
      · ext t
        simp [originalHamiltonian, H, v, Prod.smul_mk, smul_eq_mul]
        ring
      · simp
    exact hd.unique hh
  · let v : Phase := ((0,0),(0,1))
    have hl : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s
    have hd := hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h := (hasDerivAt_id (0 : ℝ)).const_add s.2.2
    have hh : HasDerivAt (fun t : ℝ => originalHamiltonian c (s + t • v))
        (s.2.1 + s.1.1*s.2.2) 0 := by
      convert ((h.const_mul s.2.1).add ((h.pow 2).const_mul s.1.1 |>.div_const 2)).add_const
        (potential c s.1.1 s.1.2 0 1) using 1
      · ext t
        simp [originalHamiltonian, H, v, Prod.smul_mk, smul_eq_mul]
      · simp
        ring
    exact hd.unique hh

private theorem root_velocities (c : ℝ[X]) {η : ℝ → Phase} {σ t : ℝ}
    (hη : HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t)
    (hd : 0 < (η t).1.1^2-4*(η t).1.2) (hz : (η t).1.2 ≠ 0) :
    let S := fun v => orderedRoots (η v)
    HasDerivAt (fun v => (S v).1.1) (σ * (S t).2.1 / ((S t).1.1 - (S t).1.2)) t ∧
    HasDerivAt (fun v => (S v).1.2) (-(σ * (S t).2.2) / ((S t).1.1 - (S t).1.2)) t := by
  dsimp only
  have hcfg := configurationField c (η t) hz
  have hw := hη.fst.fst
  have hz' := hη.fst.snd
  change HasDerivAt (fun v => (η v).1.1) (σ * (hamiltonianField (originalHamiltonian c) (η t)).1.1) t at hw
  change HasDerivAt (fun v => (η v).1.2) (σ * (hamiltonianField (originalHamiltonian c) (η t)).1.2) t at hz'
  rw [hcfg] at hw hz'
  have hD := (hw.pow 2).sub (hz'.const_mul 4)
  have hs := hD.sqrt hd.ne'
  have hx := (hw.neg.add hs).div_const 2
  have hy := (hw.neg.sub hs).div_const 2
  have hsp := Real.sqrt_pos.2 hd
  constructor
  · convert hx using 1
    · rfl
    · simp only [orderedRoots, Pi.sub_apply, Pi.pow_apply]
      field_simp [hsp.ne']
      ring
  · convert hy using 1
    · rfl
    · simp only [orderedRoots, Pi.sub_apply, Pi.pow_apply]
      field_simp [hsp.ne']
      ring

/-- An arbitrary original common-level trajectory approaching its lower zero
root in oriented physical time reaches a finite simple wall and supplies the
matched original germ on the corresponding side. -/
theorem originalEndpoint (c : ℝ[X]) (E J : ℝ) (hc : 0 < c.eval 0)
    (hdeg : 2 < c.natDegree) (hlc : 0 < c.leadingCoeff)
    {I : Set ℝ} (hIo : IsOpen I) (hI : Convex ℝ I) {η : ℝ → Phase} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hη : ∀ t ∈ I, (η t).1.2 ≠ 0 ∧ 0 < (η t).1.1^2-4*(η t).1.2 ∧
      HasDerivAt η (σ • hamiltonianField (originalHamiltonian c) (η t)) t ∧
      originalHamiltonian c (η t) = E ∧ F c (η t).1.1 (η t).1.2 (η t).2.1 (η t).2.2 = J)
    (happroach : ApproachesZero I (fun t => (orderedRoots (η t)).1.2)) :
    ∃ T a p₀ : ℝ, IsLUB I T ∧ 0 < a ∧ separatedEnergy c a p₀ = a*E-J ∧
      Tendsto (fun t => (orderedRoots (η t)).1.1) (𝓝[<] T) (𝓝 a) ∧
      Tendsto (fun t => (orderedRoots (η t)).1.2) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t => (orderedRoots (η t)).2.1) (𝓝[<] T) (𝓝 p₀) ∧
      OriginalSide c E J a p₀ (-σ) (fun q => η (T-q)) := by
  let x := fun t => (orderedRoots (η t)).1.1
  let y := fun t => (orderedRoots (η t)).1.2
  let p := fun t => (orderedRoots (η t)).2.1
  let r := fun t => (orderedRoots (η t)).2.2
  have hs2 : σ^2 = 1 := by rcases hσ with h | h <;> norm_num [h]
  have hxy (t : ℝ) (ht : t ∈ I) : y t < x t ∧ x t ≠ 0 ∧ y t ≠ 0 := by
    have ⟨hlt, _, hz, _⟩ := roots_chart (η t) (hη t ht).2.1
    have hprod : x t * y t ≠ 0 := by rw [hz]; exact (hη t ht).1
    exact ⟨hlt, (mul_ne_zero_iff.mp hprod).1, (mul_ne_zero_iff.mp hprod).2⟩
  have hlev (t : ℝ) (ht : t ∈ I) :
      (σ*p t)^2 = 2 * Q c E J (x t) ∧ (σ*r t)^2 = 2 * Q c E J (y t) := by
    have hh := hη t ht
    have hcp := (roots_chart (η t) hh.2.1).2.2.2
    have ⟨horder, hx, hy⟩ := hxy t ht
    obtain ⟨_, h₁, h₂⟩ := separated_integrals c horder.ne' hx hy (p t) (r t)
    change F c (companionPhase (orderedRoots (η t))).1.1 (companionPhase (orderedRoots (η t))).1.2
      (companionPhase (orderedRoots (η t))).2.1 (companionPhase (orderedRoots (η t))).2.2 =
      x t * originalHamiltonian c (companionPhase (orderedRoots (η t))) - separatedEnergy c (x t) (p t) at h₁
    change F c (companionPhase (orderedRoots (η t))).1.1 (companionPhase (orderedRoots (η t))).1.2
      (companionPhase (orderedRoots (η t))).2.1 (companionPhase (orderedRoots (η t))).2.2 =
      y t * originalHamiltonian c (companionPhase (orderedRoots (η t))) - separatedEnergy c (y t) (r t) at h₂
    rw [hcp, hh.2.2.2.1, hh.2.2.2.2] at h₁ h₂
    simp only [mul_pow, hs2, one_mul, Q, separatedEnergy] at h₁ h₂ ⊢
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have hvel (t : ℝ) (ht : t ∈ I) :=
    root_velocities c (hη t ht).2.2.1 (hη t ht).2.1 (hη t ht).1
  have hp : ContinuousOn (fun t => σ*p t) I := by
    intro t ht
    have h := (hη t ht).2.2.1.continuousAt
    have hy := (hvel t ht).2.continuousAt
    have hh : ContinuousAt (fun v => σ * (-(η v).2.1 + y v*(η v).2.2)) t := by fun_prop
    exact hh.continuousWithinAt
  have hr : ContinuousOn (fun t => σ*r t) I := by
    intro t ht
    have h := (hη t ht).2.2.1.continuousAt
    have hx := (hvel t ht).1.continuousAt
    have hh : ContinuousAt (fun v => σ * (-(η v).2.1 + x v*(η v).2.2)) t := by fun_prop
    exact hh.continuousWithinAt
  obtain ⟨T,a,P,hT,ha,henergy,hxl,hyl,hPl,hrl⟩ := separatedEndpoint c E J hc hdeg hlc
    hIo hI hxy hlev (fun t ht => (hvel t ht).1) (fun t ht => (hvel t ht).2) hp hr happroach
  let p₀ := σ*P
  have hpl : Tendsto p (𝓝[<] T) (𝓝 p₀) := by
    convert hPl.const_mul σ using 1
    ext t
    rw [← mul_assoc, ← pow_two, hs2, one_mul]
  have hry : Tendsto (fun t => y t*r t) (𝓝[<] T) (𝓝 0) := by
    have h := hrl.const_mul σ
    rw [mul_zero] at h
    convert h using 1
    ext t
    calc
      y t*r t = σ^2*(y t*r t) := by rw [hs2, one_mul]
      _ = σ*(y t*(σ*r t)) := by ring
  obtain ⟨u,hu,_⟩ := happroach 1 zero_lt_one
  have hb : BddAbove I := ⟨T,hT.1⟩
  have hsT : sSup I = T := (isLUB_csSup ⟨u,hu⟩ hb).unique hT
  have htail : ∀ᶠ t in 𝓝[<] T, t ∈ I := by
    rw [← hsT]
    exact (eventually_at_sup hI ⟨u,hu⟩ hb hu (lt_sup_of_open hIo hb hu)).mono (fun t ht => ht.1)
  have hwall : Tendsto (fun t => ((η t).1,(η t).2.1)) (𝓝[<] T) (𝓝 ((-a,0),-p₀)) := by
    have hpw := (hry.sub (hxl.mul hpl)).div (hxl.sub hyl) (by simpa using ha.ne')
    have he : -(a*p₀)/a = -p₀ := by field_simp
    have hh := ((hxl.neg.sub hyl).prodMk_nhds (hxl.mul hyl)).prodMk_nhds hpw
    simp only [sub_zero, mul_zero, zero_sub, he] at hh
    apply hh.congr'
    filter_upwards [htail] with t ht
    have eq := (roots_chart (η t) (hη t ht).2.1).2.2.2
    exact congrArg (fun s : Phase => (s.1,s.2.1)) eq
  have hcenter : Tendsto (fun q : ℝ => T-q) (𝓝[>] (0 : ℝ)) (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun q : ℝ => T-q) (𝓝[>] (0 : ℝ)) (𝓝 (T-0)))
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_lt_self _ (mem_Ioi.mp hq)
  refine ⟨T,a,p₀,hT,ha,?_,hxl,hyl,hpl,?_,hwall.comp hcenter⟩
  · simpa [p₀, separatedEnergy, mul_pow, hs2, mul_comm] using henergy
  · filter_upwards [hcenter.eventually htail] with q hq
    obtain ⟨hz,_,hd,hE,hJ⟩ := hη (T-q) hq
    refine ⟨hz, ?_, hE, hJ⟩
    have hinner : HasDerivAt (fun q : ℝ => T-q) (-1) q := (hasDerivAt_id q).const_sub T
    exact (hd.scomp q hinner).congr_deriv (by simp [smul_smul])

end

end D5.S3.Geometry.Nijenhuis.OrderedEndpoint
