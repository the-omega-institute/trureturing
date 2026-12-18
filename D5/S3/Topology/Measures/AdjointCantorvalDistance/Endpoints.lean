/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/Endpoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hausdorff continuity of the geometric distance centers at the low-range endpoints. -/

module
public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Metric TopologicalSpace Filter

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Endpoints
open AdjointCantorvalDistance Classification Continuity

private theorem missing_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 3) {t : ℝ}
    (ht : t ∈ missingSums p) : t ≤ p / (1 + p) := by
  obtain ⟨hc, hn, hstep, _⟩ := Intersection.compact_missing_sums p hp hp'
  obtain ⟨m, hm⟩ := hc.exists_isGreatest hn
  have hm0 := hm.1.1.1
  have hp2 : p ^ 2 < 1 := by nlinarith [Intersection.three_sq_le hp hp']
  have hL0 : 0 ≤ p / (1 + p) := by positivity
  have hL : p - p ^ 2 + p ^ 2 * (p / (1 + p)) = p / (1 + p) := by
    field_simp [show 1 + p ≠ 0 by positivity]
    ring
  have hb : p - p ^ 2 ≤ p / (1 + p) := by
    linarith [mul_nonneg (sq_nonneg p) hL0]
  have hp2b := Intersection.three_sq_le hp hp'
  have hmstep := hm.1
  conv at hmstep => rw [hstep]
  have hmb : m ≤ p / (1 + p) := by
    rcases hmstep with ((⟨s, hs, he⟩ | ⟨s, hs, he⟩) | h) | ⟨s, hs, he⟩
    · have hmul := mul_le_mul_of_nonneg_left (hm.2 hs) (sq_nonneg p)
      have hnon := mul_nonneg (sub_nonneg.mpr hp2.le) hm0
      nlinarith
    · have hmul := mul_nonneg (sq_nonneg p) hs.1.1
      linarith
    · linarith [h.2]
    · have hmul := mul_le_mul_of_nonneg_left (hm.2 hs) (sq_nonneg p)
      by_contra! hh
      have hprod := mul_pos (sub_pos.mpr hp2) (sub_pos.mpr hh)
      nlinarith
  exact (hm.2 ht).trans hmb

private theorem only_lowest {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 3)
    (hquarter : 1 / 4 < p) (h₂ : candidateCoordinate p 0 < 0)
    (h₃ : p / (1 + p) < candidateCoordinate p 1) :
    distanceCenter (adjoint p) = {0} ∪
      range (fun j : ℕ => (p ^ 2) ^ j * (p - p ^ 2)) := by
  have hband : Intersection.intersectionBand p = {p - p ^ 2} := by
    ext d
    rw [mem_singleton_iff]
    constructor
    · intro hd
      have hcut : (1 / 2 - p) < p := by linarith
      have hup : d < p := by
        by_contra! h
        rcases hd.2 with hI | ⟨s, hs, he⟩
        · linarith [hI.2]
        · have hsL := missing_le hp hp' hs
          have h₃' : 1 / 2 - p + p / 2 * (p / (1 + p)) < p - p ^ 3 := by
            have h := mul_lt_mul_of_pos_left h₃ (show 0 < p / 2 by positivity)
            have he' : 1 / 2 - p + p / 2 * candidateCoordinate p 1 = p - p ^ 3 := by
              unfold candidateCoordinate
              field_simp [hp.ne']
              ring
            linarith only [h, he']
          have hm := mul_le_mul_of_nonneg_left hsL (show 0 ≤ p / 2 by positivity)
          linarith [pow_pos hp 3]
      rcases hd.1 with ((he | ⟨n, rfl⟩) | hI)
      · exact (ne_of_lt hup (show d = p from he)).elim
      · cases n with
        | zero => rfl
        | succ n =>
          have hpow : p ^ (n + 1 + 1) ≤ p ^ 2 :=
            pow_le_pow_of_le_one hp.le (by linarith) (by omega)
          have hs : candidateCoordinate p 1 ≤ candidateCoordinate p (n + 1) := by
            unfold candidateCoordinate
            linarith
          rcases (discrete_center_iff hp hp' (n + 1)).mp
            (Intersection.fundamental_subset_third hp hp' hd) with hneg | hK
          · have hL : 0 ≤ p / (1 + p) := by positivity
            exfalso
            linarith only [hL, h₃, hs, hneg]
          · have hL := missing_le hp hp' hK
            exfalso
            linarith only [h₃, hs, hL]
      · exact (not_le_of_gt hup hI.1).elim
    · rintro rfl
      have h := (discrete_center_iff hp hp' 0).mpr (Or.inl h₂.le)
      apply Intersection.mem_fundamentalBand_third hp hp' h
      have hh := mul_pos hp (show 0 < 1 - 3 * p / 2 by linarith)
      change p ^ 2 / 2 < p - p ^ 2
      linarith
  rw [Intersection.intersection_formula p hp hp']
  change {0} ∪ ⋃ j : ℕ, (fun d => (p ^ 2) ^ j * d) '' Intersection.intersectionBand p = _
  rw [hband]
  congr 1
  ext d
  simp only [mem_iUnion, mem_image, mem_singleton_iff, mem_range]
  constructor
  · rintro ⟨j, t, rfl, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, _, rfl, rfl⟩

private theorem lowest_match {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (j : ℕ) :
    |(p ^ 2) ^ j * (p - p ^ 2) - (q ^ 2) ^ j * (q - q ^ 2)| ≤ 5 * |p - q| := by
  rw [show (p ^ 2) ^ j * (p - p ^ 2) - (q ^ 2) ^ j * (q - q ^ 2) =
    ((p ^ 2) ^ j - (q ^ 2) ^ j) * (p - p ^ 2) +
      (q ^ 2) ^ j * ((p - p ^ 2) - (q - q ^ 2)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, ← pow_mul, ← pow_mul]
  have hb : |p - p ^ 2| ≤ 1 := by
    rw [abs_le]
    have h := mul_nonneg hp.1 (show 0 ≤ 1 - p by linarith [hp.2])
    constructor <;> linarith [sq_nonneg p, hp.2]
  have hb' : |(p - p ^ 2) - (q - q ^ 2)| ≤ 3 * |p - q| :=
    discrete_distance_lip hp hq 0
  have h₁ := mul_le_mul (pow_parameter_bound hp hq (2 * j)) hb
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (show |(q ^ 2) ^ j| ≤ 1 by
      rw [abs_of_nonneg (pow_nonneg (sq_nonneg q) j)]
      exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hq.1 (by linarith [hq.2])))
    hb' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  rw [← pow_mul] at h₂
  linarith

/-- Both center maps are Hausdorff continuous at the paper's lower join with
the middle range. The local center has only the lowest candidate and its scales. -/
public theorem continuousAt_lower_join
    (q : Ioo (0 : ℝ) (1 / 2)) (he : (q : ℝ) = 69 / 250) :
    ContinuousAt normalizedCenter q ∧ ContinuousAt literalCenter q := by
  suffices h : ContinuousAt normalizedCenter q from ⟨h, (literal_continuousAt_iff q).mpr h⟩
  have hthird : (q : ℝ) < 1 / 3 := by rw [he]; norm_num
  have hquarter : 1 / 4 < (q : ℝ) := by rw [he]; norm_num
  have h₂ : candidateCoordinate q 0 < 0 := by rw [he]; norm_num [candidateCoordinate]
  have h₃ : (q : ℝ) / (1 + q) < candidateCoordinate q 1 := by
    rw [he]
    norm_num [candidateCoordinate]
  have hh : Continuous (fun p : Ioo (0 : ℝ) (1 / 2) => (p : ℝ) / (1 + p)) :=
    continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      fun p => by linarith [p.2.1]
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hEq := only_lowest q.2.1 hthird.le hquarter h₂ h₃
  filter_upwards [eventually_in_third hthird,
    continuous_subtype_val.continuousAt (x := q).eventually (Ioi_mem_nhds hquarter),
    (coordinate_continuous 0).continuousAt.eventually (Iio_mem_nhds h₂),
    hh.continuousAt.eventually_lt (coordinate_continuous 1).continuousAt h₃,
    continuous_subtype_val.continuousAt (x := q).eventually
      (ball_mem_nhds (q : ℝ) (show 0 < ε / 5 by positivity))] with p hp hpq hp₂ hp₃ hclose
  have hEp := only_lowest hp.1 hp.2.le hpq hp₂ hp₃
  have hp' : (p : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨p.2.1.le, p.2.2.le⟩
  have hq' : (q : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨q.2.1.le, q.2.2.le⟩
  have transport {u v : Ioo (0 : ℝ) (1 / 2)}
      (hu : (u : ℝ) ∈ Icc (0 : ℝ) (1 / 2)) (hv : (v : ℝ) ∈ Icc (0 : ℝ) (1 / 2))
      (eu : distanceCenter (adjoint u) = {0} ∪
        range (fun j : ℕ => ((u : ℝ) ^ 2) ^ j * (u - (u : ℝ) ^ 2)))
      (ev : distanceCenter (adjoint v) = {0} ∪
        range (fun j : ℕ => ((v : ℝ) ^ 2) ^ j * (v - (v : ℝ) ^ 2))) :
      ∀ d ∈ (normalizedCenter u : Set ℝ), ∃ c ∈ (normalizedCenter v : Set ℝ),
        |d - c| ≤ 5 * |(u : ℝ) - v| := by
    intro d hd
    change d ∈ distanceCenter (adjoint u) at hd
    rw [eu] at hd
    rcases hd with hd | ⟨j, rfl⟩
    · have he : d = 0 := hd
      subst d
      exact ⟨0, ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩,
        by simp⟩
    · refine ⟨((v : ℝ) ^ 2) ^ j * (v - (v : ℝ) ^ 2), ?_, lowest_match hu hv j⟩
      change _ ∈ distanceCenter (adjoint v)
      rw [ev]
      exact Or.inr ⟨j, rfl⟩
  have hreverse (x : ℝ) (hx : x ∈ (normalizedCenter q : Set ℝ)) :
      ∃ y ∈ (normalizedCenter p : Set ℝ), |x - y| ≤ 5 * |(p : ℝ) - q| := by
    rw [abs_sub_comm (p : ℝ)]
    exact transport hq' hp' hEq hEp x hx
  have hb := compact_dist_le (A := normalizedCenter p) (B := normalizedCenter q)
    (show 0 ≤ 5 * |(p : ℝ) - q| by positivity) (transport hp' hq' hEp hEq) hreverse
  rw [Real.dist_eq] at hclose
  exact hb.trans_lt (by linarith)

private theorem band_subset_quarter (p : ℝ) :
    Intersection.intersectionBand p ⊆ quarterBand p := by
  intro d hd
  rcases hd.1 with h | hd'
  · exact Or.inl (Or.inl h)
  · rcases hd.2 with hm | hm
    · exact Or.inl (Or.inr ⟨hd'.1, hm.2⟩)
    · exact Or.inr hm

private theorem center_to_quarter {p : Ioo (0 : ℝ) (1 / 2)} (hp : (p : ℝ) ≤ 1 / 3)
    (q : Ioc (0 : ℝ) (1 / 4)) :
    ∀ x ∈ (normalizedCenter p : Set ℝ), ∃ y ∈ (normalizedCenter (quarterRatio q) : Set ℝ),
      |x - y| ≤ 5 * |(p : ℝ) - q| := by
  intro x hx
  change x ∈ distanceCenter (adjoint p) at hx
  rw [Intersection.intersection_formula p p.2.1 hp] at hx
  change x ∈ {0} ∪ ⋃ j : ℕ, (fun d => ((p : ℝ) ^ 2) ^ j * d) '' Intersection.intersectionBand p at hx
  rcases hx with hx | hx
  · rw [mem_singleton_iff] at hx
    subst x
    exact ⟨0, ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩, by simp⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hts⟩ := quarter_transport ⟨p.2.1, hp⟩ q.2 t (band_subset_quarter _ ht)
    refine ⟨((q : ℝ) ^ 2) ^ j * s, ?_, ?_⟩
    · change _ ∈ distanceCenter (adjoint q)
      rw [all_distance_formula q q.2.1 q.2.2]
      exact Or.inr (mem_iUnion.mpr ⟨j, s, hs, rfl⟩)
    · have hb := center_mem_unit (q := p) (Intersection.fundamental_subset_third p.2.1 hp ht)
      have hpow := pow_parameter_bound (p := (p : ℝ)) (q := (q : ℝ))
        ⟨p.2.1.le, p.2.2.le⟩ ⟨q.2.1.le, q.2.2.trans (by norm_num)⟩ (2 * j)
      have hscale : ((q : ℝ) ^ 2) ^ j ≤ 1 :=
        pow_le_one₀ (sq_nonneg _) (pow_le_one₀ q.2.1.le (q.2.2.trans (by norm_num)))
      have h₁ := mul_le_mul hpow (show |t| ≤ 1 by rw [abs_of_nonneg hb.1]; exact hb.2)
        (abs_nonneg _) (by positivity)
      have h₂ := mul_le_mul hscale hts (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      rw [show ((p : ℝ) ^ 2) ^ j * t - ((q : ℝ) ^ 2) ^ j * s =
        (((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j) * t + ((q : ℝ) ^ 2) ^ j * (t - s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (q : ℝ)) j)]
      rw [← pow_mul, ← pow_mul] at ⊢
      rw [← pow_mul] at h₂
      linarith

private theorem lower_match_of_compact {α : Type} [TopologicalSpace α]
    {F : α → NonemptyCompacts ℝ} {q : α} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ (F q : Set ℝ), ∀ᶠ p in nhds q, ∃ y ∈ (F p : Set ℝ), |y - x| < ε / 2) :
    ∀ᶠ p in nhds q, ∀ x ∈ (F q : Set ℝ), ∃ y ∈ (F p : Set ℝ), |x - y| < ε := by
  obtain ⟨S, hS, hcover⟩ := (F q).isCompact.elim_nhds_subcover (fun x => ball x (ε / 2))
    (fun x _ => ball_mem_nhds x (half_pos hε))
  have hn : ∀ᶠ p in nhds q, ∀ x ∈ S, ∃ y ∈ (F p : Set ℝ), |y - x| < ε / 2 :=
    (eventually_all_finset S).mpr fun x hx => h x (hS x hx)
  filter_upwards [hn] with p hp x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨y, hy, hyc⟩ := hp c hc
  rw [mem_ball, Real.dist_eq] at hxc
  rw [abs_sub_comm y c] at hyc
  exact ⟨y, hy, (abs_sub_le_add _ c _).trans_lt (by linarith)⟩

private theorem quarter_zero_accumulation :
    (0 : ℝ) ∈ closure (missingSums (1 / 4) ∩ Ioi 0) := by
  let q : ℝ := 1 / 4
  have hq : 0 < q := by norm_num [q]
  have hq' : q ≤ 1 / 3 := by norm_num [q]
  have hs := (Intersection.compact_missing_sums q hq hq').2.2.1
  have he (j : ℕ) : (q ^ 2) ^ j * (2 * q ^ 2) ∈ missingSums q := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul, hs]
      exact Or.inl (Or.inr ⟨le_rfl, by norm_num [q]⟩)
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact hs.symm ▸ Or.inl (Or.inl (Or.inl ⟨_, ih, rfl⟩))
  have ht : Tendsto (fun j : ℕ => (q ^ 2) ^ j * (2 * q ^ 2)) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
        (show q ^ 2 < 1 by norm_num [q])).mul_const (2 * q ^ 2)
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun j => ⟨he j, mul_pos (pow_pos (sq_pos_of_pos hq) _)
    (mul_pos (by norm_num) (sq_pos_of_pos hq))⟩

private theorem quarter_band_lower (q : Ioo (0 : ℝ) (1 / 2)) (he : (q : ℝ) = 1 / 4)
    (hthird : (q : ℝ) < 1 / 3) {x : ℝ} (hx : x ∈ quarterBand q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ y ∈ (normalizedCenter p : Set ℝ), |y - x| < ε := by
  have hcut : (4 : ℝ) - 1 / (q : ℝ) = 0 := by rw [he]; norm_num
  have ha : (4 : ℝ) - 1 / (q : ℝ) ∈ closure (missingSums q ∩ Ioi (4 - 1 / (q : ℝ))) := by
    rw [hcut, he]
    exact quarter_zero_accumulation
  have hqmatch := upper_cutoff_recovered_of_accumulation q hthird ha ε hε
  have hhalf : (1 / 2 : ℝ) - q = q := by rw [he]; norm_num
  rcases hx with ((hx | hx) | hx) | hx
  · have he' : x = q := hx
    simpa only [he'] using hqmatch
  · obtain ⟨n, rfl⟩ := hx
    have hneg : candidateCoordinate q n < 0 := by
      unfold candidateCoordinate
      rw [hcut]
      linarith [pow_pos q.2.1 (n + 1)]
    have hc : Continuous (fun p : Ioo (0 : ℝ) (1 / 2) => (p : ℝ) - (p : ℝ) ^ (n + 2)) :=
      continuous_subtype_val.sub (continuous_subtype_val.pow _)
    filter_upwards [candidate_persists_of_strict_or_interior q hthird n (Or.inl hneg),
      hc.continuousAt.eventually (ball_mem_nhds _ hε)] with p hp hclose
    exact ⟨_, hp, Real.dist_eq .. ▸ hclose⟩
  · have he' : x = q := le_antisymm (hhalf ▸ hx.2) hx.1
    simpa only [he'] using hqmatch
  · obtain ⟨t, ht, rfl⟩ := hx
    rcases eq_or_lt_of_le ht.1.1 with hzero | hpos
    · subst t
      simp only [mul_zero, add_zero, hhalf]
      exact hqmatch
    · have hp : 0 < (q : ℝ) / 2 := by linarith [q.2.1]
      exact upper_match hthird ht (by linarith [mul_pos hp hpos]) ε hε

private theorem quarter_point_lower (q : Ioo (0 : ℝ) (1 / 2)) (he : (q : ℝ) = 1 / 4)
    (hthird : (q : ℝ) < 1 / 3) {x : ℝ} (hx : x ∈ (normalizedCenter q : Set ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ y ∈ (normalizedCenter p : Set ℝ), |y - x| < ε := by
  change x ∈ distanceCenter (adjoint q) at hx
  rw [all_distance_formula q q.2.1 he.le] at hx
  change x ∈ {0} ∪ ⋃ j : ℕ, (fun d => ((q : ℝ) ^ 2) ^ j * d) '' quarterBand q at hx
  rcases hx with hx | hx
  · rw [mem_singleton_iff] at hx
    subst x
    exact Eventually.of_forall fun _ => ⟨0, ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩, by simpa⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    clear hx
    filter_upwards [eventually_in_third hthird,
      quarter_band_lower q he hthird ht (ε / 2) (half_pos hε),
      continuous_subtype_val.continuousAt (x := q).eventually
        (ball_mem_nhds (q : ℝ) (show 0 < ε / 4 by positivity))] with p hp hy hclose
    obtain ⟨y, hy, hyt⟩ := hy
    have hmem : ((p : ℝ) ^ 2) ^ j * y ∈ (normalizedCenter p : Set ℝ) := by
      induction j with
      | zero => simpa using hy
      | succ j ih =>
        rw [pow_succ', mul_assoc]
        exact Intersection.scale_distance_third hp.1 hp.2.le ih
    refine ⟨_, hmem, ?_⟩
    have ht₁ : |t| ≤ 1 := by
      have hb : t ∈ (normalizedCenter q : Set ℝ) := by
        change t ∈ distanceCenter (adjoint q)
        rw [all_distance_formula q q.2.1 he.le]
        exact Or.inr (mem_iUnion.mpr ⟨0, t, ht, by simp⟩)
      have hm := center_mem_unit hb
      rw [abs_of_nonneg hm.1]
      exact hm.2
    have hpow := pow_parameter_bound (p := (p : ℝ)) (q := (q : ℝ))
      ⟨p.2.1.le, p.2.2.le⟩ ⟨q.2.1.le, q.2.2.le⟩ (2 * j)
    have hscale : ((p : ℝ) ^ 2) ^ j ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (pow_le_one₀ p.2.1.le (by linarith [p.2.2]))
    have h₁ := mul_le_mul hpow ht₁ (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hscale hyt.le (abs_nonneg _) (by positivity)
    rw [show ((p : ℝ) ^ 2) ^ j * y - ((q : ℝ) ^ 2) ^ j * t =
      (((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j) * t + ((p : ℝ) ^ 2) ^ j * (y - t) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [Real.dist_eq] at hclose
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (p : ℝ)) j)]
    rw [← pow_mul, ← pow_mul ((q : ℝ))]
    rw [← pow_mul] at h₂
    linarith

/-- The geometric center is Hausdorff continuous at one quarter in both units. -/
public theorem continuousAt_quarter (q : Ioo (0 : ℝ) (1 / 2)) (he : (q : ℝ) = 1 / 4) :
    ContinuousAt normalizedCenter q ∧ ContinuousAt literalCenter q := by
  suffices h : ContinuousAt normalizedCenter q from ⟨h, (literal_continuousAt_iff q).mpr h⟩
  have hthird : (q : ℝ) < 1 / 3 := by rw [he]; norm_num
  let u : Ioc (0 : ℝ) (1 / 4) := ⟨q, q.2.1, he.le⟩
  have hu : quarterRatio u = q := Subtype.ext rfl
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hlow := lower_match_of_compact (F := normalizedCenter) (q := q) (half_pos hε)
    (fun x hx => quarter_point_lower q he hthird hx (ε / 2 / 2) (by positivity))
  filter_upwards [eventually_in_third hthird, hlow,
    continuous_subtype_val.continuousAt (x := q).eventually
      (ball_mem_nhds (q : ℝ) (show 0 < ε / 10 by positivity))] with p hp hlo hclose
  rw [Real.dist_eq] at hclose
  have hup := center_to_quarter hp.2.le u
  rw [hu] at hup
  refine (compact_dist_le (A := normalizedCenter p) (B := normalizedCenter q)
    (D := ε / 2) (by positivity) (fun x hx => ?_) (fun x hx => ?_)).trans_lt (by linarith)
  · obtain ⟨y, hy, hxy⟩ := hup x hx
    change |x - y| ≤ 5 * |(p : ℝ) - q| at hxy
    exact ⟨y, hy, by linarith⟩
  · obtain ⟨y, hy, hxy⟩ := hlo x hx
    exact ⟨y, hy, hxy.le⟩

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Endpoints
