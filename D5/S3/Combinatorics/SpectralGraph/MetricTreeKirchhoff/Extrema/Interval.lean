/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Extrema/Interval
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Interval. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Extrema.MidpointPoints

noncomputable section

open Set

namespace Pineda42339

namespace CauchyEdge

def subinterval {k l : ℝ} (e : CauchyEdge k l) (a b : ℝ)
    (hf : MapsTo (fun t => a + t) (Icc 0 b) (Icc 0 l)) : CauchyEdge k b where
  value t := e.value (a + t)
  velocity t := e.velocity (a + t)
  valueDeriv t ht := by
    have hd : HasDerivWithinAt (fun s : ℝ => a + s) 1 (Icc 0 b) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    simpa only [mul_one, Function.comp_def] using (e.valueDeriv (a + t) (hf ht)).comp t hd hf
  velocityDeriv t ht := by
    have hd : HasDerivWithinAt (fun s : ℝ => a + s) 1 (Icc 0 b) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    simpa only [mul_one, Function.comp_def] using (e.velocityDeriv (a + t) (hf ht)).comp t hd hf

end CauchyEdge

namespace Interval

theorem least_frequency {D : ℝ} (hD : 0 < D) :
    IsLeast (SpinalMode.Frequencies D []) (Real.pi / D) := by
  let k := Real.pi / D
  let m := SpinalMode.ofState k D [] (1, 0)
  have hinit := SpinalMode.ofState_initial k D [] (1, 0)
  have htrig : k * D = Real.pi := div_mul_cancel₀ _ hD.ne'
  have hroot : (transfer D k [] (1, 0)).2 = 0 := by
    simp [transfer, rotate, htrig]
  have hm : m.satisfies := SpinalMode.ofState_matches [] (1, 0) (by simp) hroot
  have hg : ∀ e ∈ ([] : List Attachment), 0 < e.1 := by simp
  have hf : Fits D [] := by simp [Fits]
  refine ⟨⟨div_pos Real.pi_pos hD, m, congrArg Prod.snd hinit, hm, fun hz => ?_⟩, ?_⟩
  · have hz' := m.initial_value_zero_of_allZero hD hg hz
    norm_num [m, hinit] at hz'
  · intro j hj
    by_contra! hlt
    have hr := (subthreshold_kirchhoff_iff_neumann_root hD hg hD hf ⟨hj.1, hlt⟩).1 hj.2
    rw [path_no_subthreshold_roots hD] at hr
    exact hr

private def firstHalf {k h : ℝ} (e : CauchyEdge k (h + h)) (hh : 0 < h) :
    CauchyEdge k h :=
  e.subinterval 0 h fun t ht => by
    simpa only [zero_add] using (show t ∈ Icc 0 (h + h) from
      ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hh.le)⟩)

private def secondHalf {k h : ℝ} (e : CauchyEdge k (h + h)) (hh : 0 < h) :
    CauchyEdge k h :=
  e.subinterval h h fun t ht => ⟨add_nonneg hh.le ht.1, by change h + t ≤ h + h; linarith [ht.2]⟩

private def cutAtHalf {h : ℝ} {t : ℝ} (ht : t ∈ Icc 0 (h + h)) : SpineCut h [(h, [])] :=
  if hts : t ≤ h then .here t ⟨ht.1, hts⟩
  else .next (.final (t - h) ⟨sub_nonneg.mpr (le_of_lt (lt_of_not_ge hts)), by linarith [ht.2]⟩)

@[simp] private theorem cutAtHalf_coordinate {h t : ℝ} (ht : t ∈ Icc 0 (h + h)) :
    (cutAtHalf ht).coordinate = t := by
  unfold cutAtHalf
  split
  · rfl
  · change h + (t - h) = t
    ring

private theorem distance_spine {last : ℝ} {xs : List Attachment} (p q : SpineCut last xs) :
    ModePoint.pathDistance (.spine p) (.spine q) = |q.coordinate - p.coordinate| := by
  change (if p.coordinate = q.coordinate ∧ (none : Option (ℕ × ℕ)) = none
    then |(0 : ℝ) - 0| else 0 + |q.coordinate - p.coordinate| + 0) = _
  by_cases he : p.coordinate = q.coordinate <;> simp [he]

private theorem split_extrema {k h : ℝ} (hh : 0 < h) (e : CauchyEdge k (h + h))
    (hk : k = Real.pi / (h + h)) (hN : e.velocity 0 = 0) (hR : e.velocity (h + h) = 0)
    (hne : ¬ ∀ t ∈ Icc 0 (h + h), e.value t = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 (h + h)) (ht : t ∈ Icc 0 (h + h))
    (hp : ∀ u ∈ Icc 0 (h + h), e.value u ≤ e.value s)
    (hq : ∀ u ∈ Icc 0 (h + h), e.value t ≤ e.value u) :
    |t - s| = h + h := by
  let m : SpinalMode k h [(h, [])] := .cons (firstHalf e hh) .nil (.finish (secondHalf e hh))
  have hNm : m.initial.2 = 0 := by
    change e.velocity (0 + 0) = 0
    simpa using hN
  have hm : m.satisfies := by
    change e.value (h + 0) = e.value (0 + h) ∧ True ∧
      e.velocity (h + 0) + 0 = e.velocity (0 + h) ∧ e.velocity (h + h) = 0
    simp [hR]
  have hpoint (p : ModePoint h [(h, [])]) :
      p.position ∈ Icc 0 (h + h) ∧ m.valueAt p = e.value p.position := by
    cases p with
    | spine p =>
      cases p with
      | here u hu =>
        change u ∈ Icc 0 (h + h) ∧ e.value (0 + u) = e.value u
        exact ⟨⟨hu.1, hu.2.trans (le_add_of_nonneg_right hh.le)⟩, by rw [zero_add]⟩
      | next p =>
        cases p with
        | final u hu => exact ⟨⟨add_nonneg hh.le hu.1, by change h + u ≤ h + h; linarith [hu.2]⟩, rfl⟩
    | pendant hg i u hu => exact Fin.elim0 i
    | later p =>
      cases p with
      | spine p =>
        cases p with
        | final u hu => exact ⟨⟨add_nonneg hh.le hu.1, by change h + u ≤ h + h; linarith [hu.2]⟩, rfl⟩
  have hn : ¬m.allZero := by
    intro hz
    apply hne
    intro u hu
    by_cases hh' : u ≤ h
    · have hl := hz.1 u ⟨hu.1, hh'⟩
      change e.value (0 + u) = 0 at hl
      simpa using hl
    · have hu' : u - h ∈ Icc 0 h :=
        ⟨sub_nonneg.mpr (le_of_lt (lt_of_not_ge hh')), by linarith [hu.2]⟩
      have hr := hz.2.2 (u - h) hu'
      change e.value (h + (u - h)) = 0 at hr
      rwa [show h + (u - h) = u by ring] at hr
  have hp' (r : ModePoint h [(h, [])]) : m.valueAt r ≤ m.valueAt (.spine (cutAtHalf hs)) := by
    rw [(hpoint r).2, (hpoint (.spine (cutAtHalf hs))).2]
    change e.value r.position ≤ e.value (cutAtHalf hs).coordinate
    rw [cutAtHalf_coordinate]
    exact hp _ (hpoint r).1
  have hq' (r : ModePoint h [(h, [])]) : m.valueAt (.spine (cutAtHalf ht)) ≤ m.valueAt r := by
    rw [(hpoint (.spine (cutAtHalf ht))).2, (hpoint r).2]
    change e.value (cutAtHalf ht).coordinate ≤ e.value r.position
    rw [cutAtHalf_coordinate]
    exact hq _ (hpoint r).1
  have hls : ∀ l ∈ ([] : List ℝ), l ∈ Ioc 0 h := by simp
  have hmin : IsLeast (SpinalMode.Frequencies h [(h, [])]) k := hk.symm ▸ Midpoint.least_frequency hh hls
  have hd := Midpoint.all_extrema hh hls hmin m hNm hm hn _ _ hp' hq'
  rw [distance_spine, cutAtHalf_coordinate, cutAtHalf_coordinate] at hd
  exact hd

theorem all_extrema {k D : ℝ} (hD : 0 < D) (hmin : IsLeast (SpinalMode.Frequencies D []) k)
    (m : SpinalMode k D []) (hN : m.initial.2 = 0) (hm : m.satisfies) (hn : ¬m.allZero)
    (p q : ModePoint D []) (hp : ∀ r, m.valueAt r ≤ m.valueAt p)
    (hq : ∀ r, m.valueAt q ≤ m.valueAt r) : p.pathDistance q = D := by
  have hk : k = Real.pi / D :=
    le_antisymm (hmin.2 (least_frequency hD).1) ((least_frequency hD).2 hmin.1)
  have hD' : D = D / 2 + D / 2 := by ring
  generalize he : D / 2 = h at hD'
  have hh : 0 < h := he ▸ half_pos hD
  clear he
  subst D
  cases m with
  | finish e =>
    cases p with
    | spine p =>
      cases p with
      | final s hs =>
        cases q with
        | spine q =>
          cases q with
          | final t ht =>
            rw [distance_spine]
            exact split_extrema hh e hk hN hm hn hs ht
              (fun u hu => hp (.spine (.final u hu))) (fun u hu => hq (.spine (.final u hu)))

end Interval
end Pineda42339
