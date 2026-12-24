/- GID: D5/S3/Topology/Measures/AdjointCantorvalDistance/Continuity
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/AdjointCantorvalDistance/Continuity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hausdorff transport for compact missing-sum sets and geometric distance centers. -/

module

public import D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import all D5.S3.Topology.Measures.AdjointCantorvalDistance
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Classification
import all D5.S3.Topology.Measures.AdjointCantorvalDistance.Intersection
import D5.S3.Topology.Measures.AdjointCantorvalDistance.HighRatio
import Mathlib.Tactic

/-! Quantitative Hausdorff transport for the three affine branches and their
connector, and its application to the geometric distance centers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Metric TopologicalSpace

namespace D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity

open AdjointCantorvalDistance Classification

private theorem affine_dist (a b x y : ℝ) :
    |(b + a * x) - (b + a * y)| = |a| * |x - y| := by
  rw [show b + a * x - (b + a * y) = a * (x - y) by ring, abs_mul]

private theorem abs_sub_le_add (x y z : ℝ) :
    |x - z| ≤ |x - y| + |y - z| := by
  rw [← show x - y + (y - z) = x - z by ring]
  exact abs_add_le _ _

private theorem interval_transport {a b c d x L : ℝ}
    (hx : x ∈ Icc a b) (hcd : c ≤ d) (ha : |a - c| ≤ L) (hb : |b - d| ≤ L) :
    ∃ y ∈ Icc c d, |x - y| ≤ L := by
  have hL := (abs_nonneg _).trans ha
  refine ⟨max c (min x d), ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩, ?_⟩
  rw [abs_le] at ha hb ⊢
  constructor
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
    exact ⟨by linarith [hx.1, ha.1], (min_le_left _ _).trans (by linarith)⟩
  · have hm : x - L ≤ min x d := le_min (by linarith) (by linarith [hx.2, hb.2])
    have := hm.trans (le_max_right c (min x d))
    linarith

private theorem square_parameter_bound {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (1 / 3)) (hq : q ∈ Icc (0 : ℝ) (1 / 3)) :
    |p ^ 2 - q ^ 2| ≤ (2 / 3) * |p - q| := by
  rw [show p ^ 2 - q ^ 2 = (p + q) * (p - q) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hp.1 hq.1)]
  exact mul_le_mul_of_nonneg_right (by linarith [hp.2, hq.2]) (abs_nonneg _)

private theorem step_transport {p q : ℝ} {A B : Set ℝ} {H : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (1 / 3)) (hq : q ∈ Icc (0 : ℝ) (1 / 3))
    (hA : A ⊆ Icc 0 1) (hH : 0 ≤ H)
    (hmatch : ∀ x ∈ A, ∃ y ∈ B, |x - y| ≤ H) :
    ∀ x ∈ compactStep p A, ∃ y ∈ compactStep q B, |x - y| ≤ (1 / 9) * H + 2 * |p - q| := by
  have hsq := square_parameter_bound hp hq
  have hq2 : q ^ 2 ≤ 1 / 9 := by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2), hq.2]
  have habs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |x| ≤ 1 :=
    (abs_of_nonneg hx.1).trans_le hx.2
  have hbranch (f g : ℝ → ℝ) (hx : ∀ x ∈ A, |f x - g x| ≤ 2 * |p - q|)
      (hg : ∀ x y, |g x - g y| = q ^ 2 * |x - y|) :
      ∀ x ∈ f '' A, ∃ y ∈ g '' B, |x - y| ≤ (1 / 9) * H + 2 * |p - q| := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hmatch x hxA
    refine ⟨g y, ⟨y, hy, rfl⟩, (abs_sub_le_add _ (g x) _).trans ?_⟩
    rw [hg]
    have hm := mul_le_mul hq2 hxy (abs_nonneg _) (by norm_num : 0 ≤ (1 / 9 : ℝ))
    linarith [hx x hxA]
  have hfirst : ∀ x ∈ A, |p ^ 2 * x - q ^ 2 * x| ≤ 2 * |p - q| := by
    intro x hx
    rw [← sub_mul, abs_mul]
    have h := mul_le_mul hsq (habs x (hA hx)) (abs_nonneg _) (by positivity)
    linarith [abs_nonneg (p - q)]
  have hsecond : ∀ x ∈ A,
      |(2 * p ^ 2 - p ^ 2 * x) - (2 * q ^ 2 - q ^ 2 * x)| ≤ 2 * |p - q| := by
    intro x hx
    have hx' := hA hx
    rw [show 2 * p ^ 2 - p ^ 2 * x - (2 * q ^ 2 - q ^ 2 * x) =
      (p ^ 2 - q ^ 2) * (2 - x) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ 2 - x by linarith [hx'.2])]
    have h := mul_le_mul hsq (show 2 - x ≤ 2 by linarith [hx'.1])
      (by linarith [hx'.2]) (by positivity)
    linarith [abs_nonneg (p - q)]
  have hlast : ∀ x ∈ A,
      |(p - p ^ 2 + p ^ 2 * x) - (q - q ^ 2 + q ^ 2 * x)| ≤ 2 * |p - q| := by
    intro x hx
    have hx' := hA hx
    rw [show p - p ^ 2 + p ^ 2 * x - (q - q ^ 2 + q ^ 2 * x) =
      (p - q) + (p ^ 2 - q ^ 2) * (x - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hx'.2)]
    have h := mul_le_mul hsq (show -(x - 1) ≤ 1 by linarith [hx'.1])
      (by linarith [hx'.2]) (by positivity)
    linarith [abs_nonneg (p - q)]
  intro x hx
  rcases hx with ((hx | hx) | hx) | hx
  · obtain ⟨y, hy, hd⟩ := hbranch _ _ hfirst
      (fun u v => by rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q)]) x hx
    exact ⟨y, Or.inl (Or.inl (Or.inl hy)), hd⟩
  · obtain ⟨y, hy, hd⟩ := hbranch _ _ hsecond
      (fun u v => by
        rw [show 2 * q ^ 2 - q ^ 2 * u - (2 * q ^ 2 - q ^ 2 * v) =
          q ^ 2 * (v - u) by ring, abs_mul, abs_of_nonneg (sq_nonneg q), abs_sub_comm v u]) x hx
    exact ⟨y, Or.inl (Or.inl (Or.inr hy)), hd⟩
  · have ha : |2 * p ^ 2 - 2 * q ^ 2| ≤ 2 * |p - q| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      linarith [abs_nonneg (p - q)]
    have hb : |(p - p ^ 2) - (q - q ^ 2)| ≤ 2 * |p - q| := by
      rw [show p - p ^ 2 - (q - q ^ 2) = (p - q) - (p ^ 2 - q ^ 2) by ring]
      linarith [abs_sub (p - q) (p ^ 2 - q ^ 2), abs_nonneg (p - q)]
    obtain ⟨y, hy, hd⟩ := interval_transport hx
      (by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]) ha hb
    exact ⟨y, Or.inl (Or.inr hy), by linarith⟩
  · obtain ⟨y, hy, hd⟩ := hbranch _ _ hlast
      (fun u v => by rw [affine_dist (q ^ 2) (q - q ^ 2) u v,
        abs_of_nonneg (sq_nonneg q)]) x hx
    exact ⟨y, Or.inr hy, hd⟩

private theorem exists_dist_le_hausdorff {A B : NonemptyCompacts ℝ} {x : ℝ}
    (hx : x ∈ (A : Set ℝ)) : ∃ y ∈ (B : Set ℝ), |x - y| ≤ dist A B := by
  obtain ⟨y, hy, he⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
  exact ⟨y, hy, by
    rw [← Real.dist_eq, ← he, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded)⟩

/-- The missing odd-gap sums as a point of the Hausdorff metric space. -/
public def missingCompact (q : Ioc (0 : ℝ) (1 / 3)) : NonemptyCompacts ℝ :=
  ⟨⟨missingSums q, (Intersection.compact_missing_sums q q.2.1 q.2.2).1⟩,
    (Intersection.compact_missing_sums q q.2.1 q.2.2).2.1⟩

/-- Quantitative Hausdorff transport throughout the compact recursion's ratio range. -/
public theorem missingCompact_lipschitz : LipschitzWith (9 / 4) missingCompact := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hp : (p : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := ⟨p.2.1.le, p.2.2⟩
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := ⟨q.2.1.le, q.2.2⟩
  have transport (u v : Ioc (0 : ℝ) (1 / 3))
      (hu : (u : ℝ) ∈ Icc (0 : ℝ) (1 / 3)) (hv : (v : ℝ) ∈ Icc (0 : ℝ) (1 / 3)) :
      ∀ x ∈ missingSums u, ∃ y ∈ missingSums v,
        |x - y| ≤ (1 / 9) * dist (missingCompact u) (missingCompact v) + 2 * |(u : ℝ) - v| := by
    intro x hx
    have h := step_transport (B := missingSums v) hu hv
      (show missingSums u ⊆ Icc 0 1 from sdiff_subset)
      dist_nonneg (fun _ hx' => exists_dist_le_hausdorff (A := missingCompact u)
        (B := missingCompact v) hx')
    have hpu := (Intersection.compact_missing_sums u u.2.1 u.2.2).2.2.1
    have hpv := (Intersection.compact_missing_sums v v.2.1 v.2.2).2.2.1
    rw [← hpu, ← hpv] at h
    exact h x hx
  have h : dist (missingCompact p) (missingCompact q) ≤
      (1 / 9) * dist (missingCompact p) (missingCompact q) + 2 * |(p : ℝ) - q| := by
    conv_lhs => rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine hausdorffDist_le_of_mem_dist (by positivity) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hd⟩ := transport p q hp hq x hx
      exact ⟨y, hy, by simpa only [Real.dist_eq] using hd⟩
    · obtain ⟨y, hy, hd⟩ := transport q p hq hp x hx
      rw [dist_comm (missingCompact q), abs_sub_comm (q : ℝ)] at hd
      exact ⟨y, hy, by simpa only [Real.dist_eq] using hd⟩
  change dist (missingCompact p) (missingCompact q) ≤
    ((9 / 4 : NNReal) : ℝ) * dist (p : ℝ) (q : ℝ)
  push_cast
  rw [Real.dist_eq]
  linarith

private theorem center_isCompact {A : Set ℝ} (hA : IsCompact A) (hne : A.Nonempty) :
    IsCompact (distanceCenter A) := by
  obtain ⟨x, hx⟩ := hne
  let distances (u : A) := (fun v => |(u : ℝ) - v|) '' A
  have hc (u : A) : IsCompact (distances u) :=
    hA.image (continuous_const.sub continuous_id).abs
  have he : distanceCenter A = ⋂ u : A, distances u := by
    ext d
    rw [mem_iInter]
    constructor
    · exact fun hd u => hd.2 u u.2
    · intro hd
      obtain ⟨v, _, rfl⟩ := hd ⟨x, hx⟩
      exact ⟨abs_nonneg _, fun u hu => hd ⟨u, hu⟩⟩
  rw [he]
  exact (hc ⟨x, hx⟩).of_isClosed_subset
    (isClosed_iInter fun u => (hc u).isClosed) (iInter_subset distances ⟨x, hx⟩)

private theorem adjoint_compact (q : Ioo (0 : ℝ) (1 / 2)) : IsCompact (adjoint q) :=
  isCompact_Icc.diff (isOpen_iUnion fun n => gaps_open q q.2.1 (2 * n + 1))

private theorem adjoint_zero_mem (q : Ioo (0 : ℝ) (1 / 2)) : (0 : ℝ) ∈ adjoint q := by
  refine ⟨by simp, ?_⟩
  intro hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  exact (gaps_bounds q.2.1 q.2.2 _ hn).1.false

/-- The normalized centers, using the genuine metric on nonempty compact sets. -/
public def normalizedCenter (q : Ioo (0 : ℝ) (1 / 2)) : NonemptyCompacts ℝ :=
  ⟨⟨distanceCenter (adjoint q), center_isCompact (adjoint_compact q) ⟨0, adjoint_zero_mem q⟩⟩,
    ⟨0, le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩⟩

/-- The centers of the odd-filled adjoints of the literal series starting at q¹. -/
public noncomputable def literalCenter (q : Ioo (0 : ℝ) (1 / 2)) : NonemptyCompacts ℝ :=
  (normalizedCenter q).map (fun d => (q / (1 - q)) * d) (continuous_const.mul continuous_id)

private theorem literalCenter_carrier (q : Ioo (0 : ℝ) (1 / 2)) :
    (literalCenter q : Set ℝ) = distanceCenter (literalAdjoint q) := by
  rw [literal_adjoint_image q.2.1 q.2.2,
    distance_center_image (div_pos q.2.1 (by linarith [q.2.2]))]
  rfl

private theorem center_mem_unit {q : Ioo (0 : ℝ) (1 / 2)} {x : ℝ}
    (hx : x ∈ (normalizedCenter q : Set ℝ)) : x ∈ Icc (0 : ℝ) 1 := by
  change x ∈ distanceCenter (adjoint q) at hx
  obtain ⟨y, hy, he⟩ := hx.2 0 (adjoint_zero_mem q)
  rw [zero_sub, abs_neg, abs_of_nonneg hy.1.1] at he
  exact ⟨hx.1, he ▸ hy.1.2⟩

/-- Inclusion of the quarter range into the full geometric ratio range. -/
public def quarterRatio (q : Ioc (0 : ℝ) (1 / 4)) : Ioo (0 : ℝ) (1 / 2) :=
  ⟨q, q.2.1, q.2.2.trans_lt (by norm_num)⟩

private theorem pow_parameter_bound {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    |p ^ n - q ^ n| ≤ 2 * |p - q| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p ^ (n + 1) - q ^ (n + 1) =
      p ^ n * (p - q) + (p ^ n - q ^ n) * q by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp.1 _), abs_of_nonneg hq.1]
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_one₀ hp.1 (hp.2.trans (by norm_num)) (n := n)) (abs_nonneg (p - q))
    have h2 := mul_le_mul ih hq.2 hq.1 (by positivity)
    linarith

private def quarterBand (q : ℝ) : Set ℝ :=
  {q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q (1 / 2 - q) ∪
    (fun t => 1 / 2 - q + q / 2 * t) '' missingSums q

private theorem quarter_transport {p q : ℝ} (hp : p ∈ Ioc (0 : ℝ) (1 / 3))
    (hq : q ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∀ x ∈ quarterBand p, ∃ y ∈ quarterBand q, |x - y| ≤ 3 * |p - q| := by
  intro x hx
  have hδ := abs_nonneg (p - q)
  rcases hx with ((hx | hx) | hx) | hx
  · rw [mem_singleton_iff] at hx
    subst x
    exact ⟨q, Or.inl (Or.inl (Or.inl rfl)), by linarith⟩
  · obtain ⟨n, rfl⟩ := hx
    have h := pow_parameter_bound ⟨hp.1.le, hp.2.trans (by norm_num)⟩
      ⟨hq.1.le, hq.2.trans (by norm_num)⟩ (n + 2)
    refine ⟨q - q ^ (n + 2), Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)), ?_⟩
    rw [show p - p ^ (n + 2) - (q - q ^ (n + 2)) = p - q - (p ^ (n + 2) - q ^ (n + 2))
      by ring]
    exact (abs_sub _ _).trans (by linarith)
  · obtain ⟨y, hy, hd⟩ := interval_transport hx (show q ≤ 1 / 2 - q by linarith [hq.2])
      (show |p - q| ≤ |p - q| from le_rfl)
      (by rw [show 1 / 2 - p - (1 / 2 - q) = q - p by ring, abs_sub_comm])
    exact ⟨y, Or.inl (Or.inr hy), by linarith⟩
  · obtain ⟨t, ht, rfl⟩ := hx
    let u : Ioc (0 : ℝ) (1 / 3) := ⟨p, hp.1, hp.2⟩
    let v : Ioc (0 : ℝ) (1 / 3) := ⟨q, hq.1, hq.2.trans (by norm_num)⟩
    obtain ⟨s, hs, hts⟩ := exists_dist_le_hausdorff (A := missingCompact u)
      (B := missingCompact v) ht
    have hlip := missingCompact_lipschitz.dist_le_mul u v
    change dist (missingCompact u) (missingCompact v) ≤ ((9 / 4 : NNReal) : ℝ) * dist p q at hlip
    push_cast at hlip
    rw [Real.dist_eq] at hlip
    have hts' := hts.trans hlip
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht.1
    refine ⟨1 / 2 - q + q / 2 * s, Or.inr ⟨s, hs, rfl⟩, ?_⟩
    rw [show (1 / 2 - p + p / 2 * t) - (1 / 2 - q + q / 2 * s) =
      -(p - q) + (p - q) * (t / 2) + (q / 2) * (t - s) by ring]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |p - q| * |t / 2| ≤ |p - q| * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith [ht'.1])]; linarith [ht'.2]) hδ
    have h₂ : (q / 2) * |t - s| ≤ (1 / 8) * ((9 / 4) * |p - q|) :=
      mul_le_mul (by linarith [hq.2]) hts' (abs_nonneg _) (by norm_num)
    have h₃ := abs_add_le (-(p - q)) ((p - q) * (t / 2))
    rw [abs_neg, abs_mul] at h₃
    rw [abs_mul, abs_of_nonneg (show 0 ≤ q / 2 by linarith [hq.1])]
    linarith

private theorem quarter_center_transport (p q : Ioc (0 : ℝ) (1 / 4)) :
    ∀ x ∈ (normalizedCenter (quarterRatio p) : Set ℝ),
      ∃ y ∈ (normalizedCenter (quarterRatio q) : Set ℝ), |x - y| ≤ 5 * |(p : ℝ) - q| := by
  intro x hx
  have hδ := abs_nonneg ((p : ℝ) - q)
  have hp : (p : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨p.2.1.le, p.2.2.trans (by norm_num)⟩
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨q.2.1.le, q.2.2.trans (by norm_num)⟩
  have hband {t : ℝ} (ht : t ∈ quarterBand p) : |t| ≤ 1 := by
    have ht' : t ∈ (normalizedCenter (quarterRatio p) : Set ℝ) := by
      change t ∈ distanceCenter (adjoint p)
      rw [all_distance_formula p p.2.1 p.2.2]
      exact Or.inr (mem_iUnion.mpr ⟨0, t, ht, by simp⟩)
    obtain ⟨ht₁, ht₂⟩ := center_mem_unit ht'
    rwa [abs_of_nonneg ht₁]
  change x ∈ distanceCenter (adjoint p) at hx
  rw [all_distance_formula p p.2.1 p.2.2] at hx
  change x ∈ {0} ∪ ⋃ j : ℕ, (fun d => ((p : ℝ) ^ 2) ^ j * d) '' quarterBand p at hx
  rcases hx with hz | hx
  · rw [mem_singleton_iff] at hz
    subst x
    exact ⟨0, ⟨le_rfl, fun u hu => ⟨u, hu, by simp⟩⟩, by simp⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hts⟩ := quarter_transport ⟨p.2.1, p.2.2.trans (by norm_num)⟩ q.2 t ht
    refine ⟨((q : ℝ) ^ 2) ^ j * s, ?_, ?_⟩
    · change ((q : ℝ) ^ 2) ^ j * s ∈ distanceCenter (adjoint q)
      rw [all_distance_formula q q.2.1 q.2.2]
      exact Or.inr (mem_iUnion.mpr ⟨j, s, hs, rfl⟩)
    · have hpow : |((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j| ≤ 2 * |(p : ℝ) - q| := by
        rw [← pow_mul, ← pow_mul]
        exact pow_parameter_bound hp hq _
      have hscale : ((q : ℝ) ^ 2) ^ j ≤ 1 :=
        pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hq.1 (hq.2.trans (by norm_num)))
      have h₁ := mul_le_mul hpow (hband ht) (abs_nonneg _) (by positivity)
      have h₂ := mul_le_mul hscale hts (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      rw [show ((p : ℝ) ^ 2) ^ j * t - ((q : ℝ) ^ 2) ^ j * s =
        (((p : ℝ) ^ 2) ^ j - ((q : ℝ) ^ 2) ^ j) * t + ((q : ℝ) ^ 2) ^ j * (t - s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg (q : ℝ)) j)]
      linarith

private theorem compact_dist_le {A B : NonemptyCompacts ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hAB : ∀ x ∈ (A : Set ℝ), ∃ y ∈ (B : Set ℝ), |x - y| ≤ D)
    (hBA : ∀ y ∈ (B : Set ℝ), ∃ x ∈ (A : Set ℝ), |y - x| ≤ D) :
    dist A B ≤ D := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  exact hausdorffDist_le_of_mem_dist hD
    (fun x hx => by simpa only [Real.dist_eq] using hAB x hx)
    (fun y hy => by simpa only [Real.dist_eq] using hBA y hy)

/-- The normalized center is Hausdorff Lipschitz on the closed-at-the-top quarter range. -/
public theorem normalized_quarter_lipschitz :
    LipschitzWith 5 (fun q : Ioc (0 : ℝ) (1 / 4) => normalizedCenter (quarterRatio q)) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  change dist (normalizedCenter (quarterRatio p)) (normalizedCenter (quarterRatio q)) ≤
    (5 : ℝ) * dist (p : ℝ) (q : ℝ)
  rw [Real.dist_eq]
  refine compact_dist_le (by positivity) (quarter_center_transport p q) ?_
  simpa only [abs_sub_comm (q : ℝ) (p : ℝ)] using quarter_center_transport q p

private noncomputable def scaleCompact (p : ℝ × NonemptyCompacts ℝ) : NonemptyCompacts ℝ :=
  p.2.map (fun x => p.1 * x) (continuous_const.mul continuous_id)

private theorem continuous_scaleCompact : Continuous scaleCompact := by
  exact continuous_snd.nonemptyCompacts_map' (by fun_prop)

private theorem continuous_height :
    Continuous (fun q : Ioo (0 : ℝ) (1 / 2) => (q : ℝ) / (1 - q)) :=
  continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
    fun q => by linarith [q.2.2]

/-- Positive normalization preserves the continuity points of the full center family. -/
public theorem literal_continuousAt_iff (q : Ioo (0 : ℝ) (1 / 2)) :
    ContinuousAt literalCenter q ↔ ContinuousAt normalizedCenter q := by
  constructor
  · intro hl
    have hinv : Continuous (fun p : Ioo (0 : ℝ) (1 / 2) => ((p : ℝ) / (1 - p))⁻¹) :=
      continuous_height.inv₀ fun p => (div_pos p.2.1 (by linarith [p.2.2])).ne'
    have he : (fun p : Ioo (0 : ℝ) (1 / 2) =>
        scaleCompact (((p : ℝ) / (1 - p))⁻¹, literalCenter p)) = normalizedCenter := by
      funext p
      apply NonemptyCompacts.ext
      change (fun x : ℝ => ((p : ℝ) / (1 - p))⁻¹ * x) ''
        ((fun x : ℝ => ((p : ℝ) / (1 - p)) * x) '' (normalizedCenter p : Set ℝ)) = _
      rw [image_image]
      have hp : ((p : ℝ) / (1 - p)) ≠ 0 :=
        (div_pos p.2.1 (by linarith [p.2.2])).ne'
      simp only [← mul_assoc, inv_mul_cancel₀ hp, one_mul, image_id']
    rw [← he]
    exact continuous_scaleCompact.continuousAt.comp (hinv.continuousAt.prodMk hl)
  · intro hn
    exact continuous_scaleCompact.continuousAt.comp (continuous_height.continuousAt.prodMk hn)

/-- The quarter-range interior and the open trivial-center range consist of
Hausdorff continuity points for both normalizations. -/
public theorem continuousAt_of_lt_quarter_or_high (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) < 1 / 4 ∨ 47 / 100 < (q : ℝ)) :
    ContinuousAt normalizedCenter q ∧ ContinuousAt literalCenter q := by
  rcases hq with hlo | hhi
  · suffices h : ContinuousAt normalizedCenter q from ⟨h, (literal_continuousAt_iff q).mpr h⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 4 - (q : ℝ)) (ε / 5), lt_min (by linarith) (by positivity), ?_⟩
    intro p hp
    change |(p : ℝ) - q| < _ at hp
    have hpq : (p : ℝ) ≤ 1 / 4 :=
      le_of_lt (by linarith [(abs_lt.mp (hp.trans_le (min_le_left _ _))).2])
    let u : Ioc (0 : ℝ) (1 / 4) := ⟨p, p.2.1, hpq⟩
    let v : Ioc (0 : ℝ) (1 / 4) := ⟨q, q.2.1, hlo.le⟩
    have h := normalized_quarter_lipschitz.dist_le_mul u v
    change dist (normalizedCenter p) (normalizedCenter q) ≤ (5 : ℝ) * |(p : ℝ) - q| at h
    linarith [hp.trans_le (min_le_right _ _)]
  · have hset (p : Ioo (0 : ℝ) (1 / 2)) (hp : 47 / 100 ≤ (p : ℝ)) :
        normalizedCenter p = {(0 : ℝ)} := by
      apply NonemptyCompacts.ext
      exact HighRatio.normalized_center_eq_singleton p hp p.2.2
    have hnear : ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q, 47 / 100 < (p : ℝ) :=
      continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds hhi)
    have he : normalizedCenter =ᶠ[nhds q]
        (fun _ : Ioo (0 : ℝ) (1 / 2) => ({(0 : ℝ)} : NonemptyCompacts ℝ)) :=
      hnear.mono fun p hp => hset p hp.le
    have hLit : literalCenter =ᶠ[nhds q]
        (fun _ : Ioo (0 : ℝ) (1 / 2) => ({(0 : ℝ)} : NonemptyCompacts ℝ)) :=
      hnear.mono fun p hp => NonemptyCompacts.ext
        ((literalCenter_carrier p).trans (HighRatio.literal_center_eq_singleton p hp.le p.2.2))
    exact ⟨continuousAt_const.congr he.symm, continuousAt_const.congr hLit.symm⟩

/-- The candidate q−q^(n+2) in the missing odd-gap-sum coordinate. -/
public noncomputable def candidateCoordinate (q : ℝ) (n : ℕ) : ℝ :=
  4 - 1 / q - 2 * q ^ (n + 1)

private theorem gap_curve {p x : ℝ} {n : ℕ} (_hp : p ∈ Ioo (0 : ℝ) (1 / 3))
    (hx : x ∈ gaps p n) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f p = x ∧
      (∀ q ∈ Ioo (0 : ℝ) (1 / 3), f q ∈ gaps q n) ∧
      ∀ u ∈ Ioo (0 : ℝ) (1 / 3), ∀ v ∈ Ioo (0 : ℝ) (1 / 3),
        |f u - f v| ≤ (3 / 2) * |u - v| := by
  induction n generalizing x with
  | zero =>
    change p < x ∧ x < 1 - p at hx
    let t := (x - p) / (1 - 2 * p)
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      have hd : 0 < 1 - 2 * p := by linarith [_hp.2]
      exact ⟨div_pos (by linarith [hx.1]) hd, (div_lt_one hd).mpr (by linarith [hx.2])⟩
    refine ⟨fun q => q + (1 - 2 * q) * t, by fun_prop, ?_, ?_, ?_⟩
    · dsimp only [t]
      rw [mul_div_cancel₀ _ (show 1 - 2 * p ≠ 0 by linarith [_hp.2])]
      ring
    · intro q hq
      change q < q + (1 - 2 * q) * t ∧ q + (1 - 2 * q) * t < 1 - q
      have hpos : 0 < 1 - 2 * q := by linarith [hq.2]
      constructor
      · linarith [mul_pos hpos ht.1]
      · linarith [mul_lt_mul_of_pos_left ht.2 hpos]
    · intro u _ v _
      rw [show u + (1 - 2 * u) * t - (v + (1 - 2 * v) * t) =
        (u - v) * (1 - 2 * t) by ring, abs_mul]
      apply (mul_le_mul_of_nonneg_left (show |1 - 2 * t| ≤ 3 / 2 by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) (abs_nonneg _)).trans_eq
      ring
  | succ n ih =>
    have wrap (a : ℝ) (ha : a = 0 ∨ a = 1) {y : ℝ} (hy : y ∈ gaps p n) :
        ∃ f : ℝ → ℝ, Continuous f ∧ f p = a * (1 - p) + p * y ∧
          (∀ q ∈ Ioo (0 : ℝ) (1 / 3), f q ∈ gaps q (n + 1)) ∧
          ∀ u ∈ Ioo (0 : ℝ) (1 / 3), ∀ v ∈ Ioo (0 : ℝ) (1 / 3),
            |f u - f v| ≤ (3 / 2) * |u - v| := by
      obtain ⟨f, hf, he, hm, hLip⟩ := ih hy
      refine ⟨fun q => a * (1 - q) + q * f q, by fun_prop, by dsimp only; rw [he], ?_, ?_⟩
      · intro q hq
        rcases ha with rfl | rfl
        · exact Or.inl ⟨f q, hm q hq, by ring⟩
        · exact Or.inr ⟨f q, hm q hq, by ring⟩
      · intro u hu v hv
        have hfu := gaps_bounds hu.1 (hu.2.trans (by norm_num)) n (hm u hu)
        have hA : |f u - a| ≤ 1 := by
          rw [abs_le]
          rcases ha with rfl | rfl <;> constructor <;> linarith [hfu.1, hfu.2]
        have h₁ := mul_le_mul_of_nonneg_left hA (abs_nonneg (u - v))
        have h₂ := mul_le_mul hv.2.le (hLip u hu v hv) (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [show a * (1 - u) + u * f u - (a * (1 - v) + v * f v) =
          (u - v) * (f u - a) + v * (f u - f v) by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg hv.1.le]
        linarith
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · simpa only [zero_mul, zero_add] using wrap 0 (Or.inl rfl) hy
    · simpa only [one_mul] using wrap 1 (Or.inr rfl) hy

private theorem odd_sum_curve {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 3))
    (hx : x ∈ oddGapSums p) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f p = x ∧
      (∀ q ∈ Ioo (0 : ℝ) (1 / 3), f q ∈ oddGapSums q) ∧
      ∀ u ∈ Ioo (0 : ℝ) (1 / 3), ∀ v ∈ Ioo (0 : ℝ) (1 / 3),
        |f u - f v| ≤ 3 * |u - v| := by
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz
  obtain ⟨f, hf, hef, hmf, hlf⟩ := gap_curve hp hi
  obtain ⟨g, hg, heg, hmg, hlg⟩ := gap_curve hp hj
  refine ⟨fun q => f q + g q, hf.add hg, by dsimp only; rw [hef, heg], ?_, ?_⟩
  · exact fun q hq => ⟨f q, mem_iUnion.mpr ⟨i, hmf q hq⟩, g q,
      mem_iUnion.mpr ⟨j, hmg q hq⟩, rfl⟩
  · intro u hu v hv
    rw [show f u + g u - (f v + g v) = (f u - f v) + (g u - g v) by ring]
    exact (abs_add_le _ _).trans (by linarith [hlf u hu v hv, hlg u hu v hv])

private theorem candidate_coordinate_speed {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 3))
    (hq : q ∈ Ioo (0 : ℝ) (1 / 3)) (hpq : p ≤ q) (n : ℕ) :
    5 * (q - p) ≤ candidateCoordinate q n - candidateCoordinate p n := by
  have hpqprod : p * q ≤ 1 / 9 := by
    calc
      p * q ≤ (1 / 3) * (1 / 3) := mul_le_mul hp.2.le hq.2.le hq.1.le (by norm_num)
      _ = 1 / 9 := by ring
  have hrec : 9 * (q - p) ≤ 1 / p - 1 / q := by
    rw [show 1 / p - 1 / q = (q - p) / (p * q) by
      field_simp [hp.1.ne', hq.1.ne']]
    apply (le_div_iff₀ (mul_pos hp.1 hq.1)).mpr
    calc
      9 * (q - p) * (p * q) ≤ 9 * (q - p) * (1 / 9) :=
        mul_le_mul_of_nonneg_left hpqprod (by linarith)
      _ = q - p := by ring
  have habs := pow_parameter_bound (p := q) (q := p)
    ⟨hq.1.le, hq.2.le.trans (by norm_num)⟩ ⟨hp.1.le, hp.2.le.trans (by norm_num)⟩ (n + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr hpq)] at habs
  unfold candidateCoordinate
  linarith [(abs_le.mp habs).2]

private theorem frontier_odd_sums {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 3))
    (hx : x ∈ frontier (missingSums p)) :
    x ∈ closure (oddGapSums p) := by
  have hK := (Intersection.compact_missing_sums p hp.1 hp.2.le).1
  have hxK : x ∈ missingSums p := hK.isClosed.closure_eq ▸ hx.1
  have hb := Intersection.missing_subset_third hp.1 hp.2.le hxK
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx0 : x = 0
  · obtain ⟨u, hu, hu'⟩ := Intersection.small_odd_point_third hp.1 hp.2.le
      (ε / 2) (by positivity)
    have hu0 := (odd_bounds hp.1 (hp.2.trans (by norm_num)) hu).1
    exact ⟨u + u, ⟨u, hu, u, hu, rfl⟩, by
      rw [Real.dist_eq, hx0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith⟩
  · have hx' : 0 < x := lt_of_le_of_ne hb.1 (Ne.symm hx0)
    have hx₁ : x < 1 := hb.2.trans_lt (hp.2.trans (by norm_num))
    have hnot : x ∈ closure (missingSums p)ᶜ := by
      rw [closure_compl, mem_compl_iff]
      exact hx.2
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hnot
      (min ε (min x (1 - x))) (lt_min hε (lt_min hx' (by linarith)))
    rw [Real.dist_eq] at hyx
    have hy0 := abs_lt.mp (hyx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hy1 := abs_lt.mp (hyx.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨y, ?_, by rw [Real.dist_eq]; exact hyx.trans_le (min_le_left _ _)⟩
    by_contra h
    exact hy ⟨⟨by linarith [hy0.2], by linarith [hy1.1]⟩, h⟩

/-- A candidate at the real boundary is approached by parameters at which its
coordinate lies in an open odd-gap sum and is strictly positive. -/
public theorem candidate_boundary_approachable (q : ℝ) (hq : q ∈ Ioo (0 : ℝ) (1 / 3))
    (n : ℕ) (h : candidateCoordinate q n ∈ frontier (missingSums q)) :
    q ∈ closure {p ∈ Ioo (0 : ℝ) (1 / 3) | candidateCoordinate p n ∈ oddGapSums p} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (min (q / 2) ((1 / 3 - q) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hq.1]) (by linarith [hq.2]))
  have hdlo : δ ≤ q / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdhi : δ ≤ (1 / 3 - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo : q - δ ∈ Ioo (0 : ℝ) (1 / 3) :=
    ⟨by linarith [hq.1],
      by linarith [hq.2]⟩
  have hhi : q + δ ∈ Ioo (0 : ℝ) (1 / 3) :=
    ⟨by linarith [hq.1],
      by linarith [hq.2]⟩
  obtain ⟨x, hx, hxq⟩ := Metric.mem_closure_iff.mp (frontier_odd_sums hq h) δ hδ
  rw [Real.dist_eq] at hxq
  obtain ⟨f, hf, he, hm, hLip⟩ := odd_sum_curve hq hx
  let G := fun p => candidateCoordinate p n - f p
  have hG : ContinuousOn G (Icc (q - δ) (q + δ)) := by
    intro p hp
    have hp₀ : p ≠ 0 := ne_of_gt (hlo.1.trans_le hp.1)
    unfold G candidateCoordinate
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hleft : G (q - δ) ≤ 0 := by
    have hs := candidate_coordinate_speed hlo hq (by linarith) n
    have hl := abs_le.mp (hLip (q - δ) hlo q hq)
    rw [he, show q - δ - q = -δ by ring, abs_neg, abs_of_pos hδ] at hl
    dsimp only [G]
    linarith [(abs_lt.mp hxq).2, hl.1]
  have hright : 0 ≤ G (q + δ) := by
    have hs := candidate_coordinate_speed hq hhi (by linarith) n
    have hl := abs_le.mp (hLip (q + δ) hhi q hq)
    rw [he, show q + δ - q = δ by ring, abs_of_pos hδ] at hl
    dsimp only [G]
    linarith [(abs_lt.mp hxq).1, hl.2]
  obtain ⟨p, hp, hpG⟩ := intermediate_value_Icc (show q - δ ≤ q + δ by linarith) hG
    ⟨hleft, hright⟩
  have hp' : p ∈ Ioo (0 : ℝ) (1 / 3) := ⟨hlo.1.trans_le hp.1, hp.2.trans_lt hhi.2⟩
  have hep : candidateCoordinate p n = f p := sub_eq_zero.mp hpG
  refine ⟨p, ⟨hp', hep ▸ hm p hp'⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hd : δ ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith [hp.1, hp.2]

private def discreteDistance (q : ℝ) (n : ℕ) : ℝ :=
  q - q ^ (n + 2)

private theorem discrete_distance_ge {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) (n : ℕ) :
    q - q ^ 2 ≤ discreteDistance q n := by
  unfold discreteDistance
  have h := pow_le_pow_of_le_one hq.le (show q ≤ 1 by linarith) (show 2 ≤ n + 2 by omega)
  linarith

private theorem discrete_distance_lip {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2))
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (n : ℕ) :
    |discreteDistance p n - discreteDistance q n| ≤ 3 * |p - q| := by
  unfold discreteDistance
  rw [show p - p ^ (n + 2) - (q - q ^ (n + 2)) = p - q - (p ^ (n + 2) - q ^ (n + 2))
    by ring]
  exact (abs_sub _ _).trans (by linarith [pow_parameter_bound hp hq (n + 2)])

private theorem discrete_center_iff {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) (n : ℕ) :
    discreteDistance q n ∈ distanceCenter (adjoint q) ↔
      candidateCoordinate q n ≤ 0 ∨ candidateCoordinate q n ∈ missingSums q := by
  let d := discreteDistance q n
  have hb : q ^ 2 / 2 < d := by
    have hm := mul_pos hq (show 0 < 1 - 3 * q / 2 by linarith)
    linarith [discrete_distance_ge hq hq' n]
  have hc : d = 1 / 2 - q + q / 2 * candidateCoordinate q n := by
    unfold d discreteDistance candidateCoordinate
    rw [pow_succ' q (n + 1)]
    field_simp [hq.ne']
    ring
  have hs : d ∈ {q} ∪ (range fun n : ℕ => q - q ^ (n + 2)) ∪ Icc q ((1 - q) / 2) :=
    Or.inl (Or.inr ⟨n, rfl⟩)
  change d ∈ distanceCenter (adjoint q) ↔ _
  constructor
  · intro hd
    have hI := (Intersection.mem_fundamentalBand_third hq hq' hd hb).2
    rcases hI with hI | ⟨t, ht, he⟩
    · have hp : q / 2 * candidateCoordinate q n ≤ 0 := by linarith [hI.2]
      exact Or.inl (nonpos_of_mul_nonpos_right hp (by positivity))
    · have he' : t = candidateCoordinate q n :=
        (mul_left_cancel₀ (show q / 2 ≠ 0 by positivity)) (by linarith)
      exact Or.inr (he' ▸ ht)
  · intro h
    apply Intersection.fundamental_subset_third hq hq'
    refine ⟨hs, ?_⟩
    rcases h with h | h
    · have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q / 2 by positivity) h
      exact Or.inl ⟨by linarith [sq_nonneg q], by linarith⟩
    · exact Or.inr ⟨candidateCoordinate q n, h, hc.symm⟩

private theorem discrete_separation {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3) {n m : ℕ}
    (hnm : m ≠ n) :
    q ^ (n + 2) * (1 - q) ≤ |discreteDistance q m - discreteDistance q n| := by
  have hq₁ : q ≤ 1 := by linarith
  unfold discreteDistance
  rw [show q - q ^ (m + 2) - (q - q ^ (n + 2)) = q ^ (n + 2) - q ^ (m + 2) by ring]
  rcases lt_or_gt_of_ne hnm with h | h
  · have hpow : q ^ (n + 2) ≤ q ^ (m + 2 + 1) :=
      pow_le_pow_of_le_one hq.le hq₁ (by omega)
    rw [pow_succ q (m + 2)] at hpow
    have hpow' : q ^ (n + 2) ≤ q ^ (m + 2) :=
      pow_le_pow_of_le_one hq.le hq₁ (by omega)
    rw [abs_sub_comm]
    have hd : q ^ (n + 2) * (1 - q) ≤ q ^ (m + 2) - q ^ (n + 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hpow' (show 0 ≤ 1 - q by linarith)]
    exact hd.trans (le_abs_self _)
  · have hpow : q ^ (m + 2) ≤ q ^ (n + 2 + 1) :=
      pow_le_pow_of_le_one hq.le hq₁ (by omega)
    rw [pow_succ q (n + 2)] at hpow
    exact (show q ^ (n + 2) * (1 - q) ≤ q ^ (n + 2) - q ^ (m + 2) by linarith).trans
      (le_abs_self _)

private theorem isolated_discrete {q p : ℝ} (hq : 0 < q) (hq' : q ≤ 1 / 3)
    (hp : 0 < p) (hp' : p ≤ 1 / 3) (n : ℕ) {d ε : ℝ}
    (hε : 0 < ε) (hε₁ : 4 * ε ≤ discreteDistance q n - q ^ 2 / 2)
    (hε₂ : 4 * ε ≤ q ^ (n + 2) * (1 - q)) (hpq : |p - q| < ε)
    (hd : d ∈ distanceCenter (adjoint p)) (hdq : |d - discreteDistance q n| < ε) :
    d = discreteDistance p n := by
  have hs := square_parameter_bound ⟨hp.le, hp'⟩ ⟨hq.le, hq'⟩
  have hb : p ^ 2 / 2 < d := by linarith [(abs_le.mp hs).2, (abs_lt.mp hdq).1]
  have hI := (Intersection.mem_fundamentalBand_third hp hp' hd hb).1
  have hupper : d < p := by
    unfold discreteDistance at hdq
    have hpow := pow_nonneg hq.le (n + 2)
    have hpw : q ^ (n + 2) * (1 - q) ≤ q ^ (n + 2) := by nlinarith
    linarith [(abs_lt.mp hdq).2, (abs_lt.mp hpq).1]
  rcases hI with ((he | ⟨m, hm⟩) | he)
  · exact (ne_of_lt hupper (show d = p from he)).elim
  · change discreteDistance p m = d at hm
    by_cases hmn : m = n
    · simpa [hmn] using hm.symm
    · have ht := discrete_distance_lip (p := p) (q := q) ⟨hp.le, hp'.trans (by norm_num)⟩
        ⟨hq.le, hq'.trans (by norm_num)⟩ m
      rw [hm] at ht
      have hsep := discrete_separation hq hq' hmn
      have hclose := abs_sub_le_add (discreteDistance q m) d (discreteDistance q n)
      rw [abs_sub_comm (discreteDistance q m) d] at hclose
      linarith
  · exact (not_le_of_gt hupper he.1).elim

/-- A hit on the missing-sum boundary forces discontinuity of the full center
in both units. This applies to all candidate indices on the stated interval. -/
public theorem not_continuousAt_of_candidate_boundary (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) < 1 / 3) (n : ℕ)
    (h : candidateCoordinate q n ∈ frontier (missingSums q)) :
    ¬ ContinuousAt normalizedCenter q ∧ ¬ ContinuousAt literalCenter q := by
  suffices hn : ¬ ContinuousAt normalizedCenter q from
    ⟨hn, fun hl => hn ((literal_continuousAt_iff q).mp hl)⟩
  intro hcont
  have hqK := (Intersection.compact_missing_sums q q.2.1 hq.le).1
  have hcK : candidateCoordinate q n ∈ missingSums q := hqK.isClosed.closure_eq ▸ h.1
  have hqC : discreteDistance q n ∈ (normalizedCenter q : Set ℝ) :=
    (discrete_center_iff q.2.1 hq.le n).mpr (Or.inr hcK)
  let ε := min ((discreteDistance q n - (q : ℝ) ^ 2 / 2) / 4)
    ((q : ℝ) ^ (n + 2) * (1 - q) / 4)
  have hε : 0 < ε := by
    have hmul := mul_pos q.2.1 (show 0 < 1 - 3 * (q : ℝ) / 2 by linarith)
    have hgap := discrete_distance_ge q.2.1 hq.le n
    have hp : 0 < (q : ℝ) ^ (n + 2) * (1 - q) :=
      mul_pos (pow_pos q.2.1 _) (by linarith)
    exact lt_min (by linarith) (by linarith)
  have hε₁ : 4 * ε ≤ discreteDistance q n - (q : ℝ) ^ 2 / 2 := by
    have hmin : ε ≤ _ := min_le_left _ _
    linarith
  have hε₂ : 4 * ε ≤ (q : ℝ) ^ (n + 2) * (1 - q) := by
    have hmin : ε ≤ _ := min_le_right _ _
    linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨p, ⟨hp, hpout⟩, hpq⟩ := Metric.mem_closure_iff.mp
    (candidate_boundary_approachable q ⟨q.2.1, hq⟩ n h) (min δ ε) (lt_min hδ hε)
  rw [dist_comm, Real.dist_eq] at hpq
  let v : Ioo (0 : ℝ) (1 / 2) := ⟨p, hp.1, hp.2.trans (by norm_num)⟩
  have hnear' := hnear (x := v) (hpq.trans_le (min_le_left _ _))
  obtain ⟨d, hd, hdq⟩ := exists_dist_le_hausdorff
    (A := normalizedCenter q) (B := normalizedCenter v) hqC
  rw [dist_comm] at hdq
  have hdq' : |d - discreteDistance q n| < ε := by
    rw [abs_sub_comm]
    exact hdq.trans_lt hnear'
  have he := isolated_discrete q.2.1 hq.le hp.1 hp.2.le n hε hε₁ hε₂
    (hpq.trans_le (min_le_right _ _)) hd hdq'
  change d ∈ distanceCenter (adjoint p) at hd
  rw [he, discrete_center_iff hp.1 hp.2.le] at hd
  exact hd.elim (fun hs => (not_le_of_gt (Intersection.sums_bounds_third hp.1 hp.2.le hpout).1) hs)
    (fun hs => hs.2 hpout)

private theorem coordinate_continuous (n : ℕ) :
    Continuous (fun q : Ioo (0 : ℝ) (1 / 2) => candidateCoordinate q n) := by
  unfold candidateCoordinate
  exact (continuous_const.sub (continuous_const.div continuous_subtype_val
    fun q => q.2.1.ne')).sub (continuous_const.mul (continuous_subtype_val.pow _))

private theorem eventually_in_third {q : Ioo (0 : ℝ) (1 / 2)} (hq : (q : ℝ) < 1 / 3) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q, (p : ℝ) ∈ Ioo (0 : ℝ) (1 / 3) :=
  (continuous_subtype_val.continuousAt (x := q).eventually (Iio_mem_nhds hq)).mono
    fun p hp => ⟨p.2.1, hp⟩

/-- A strictly negative candidate coordinate, or one in the interior of the
missing sums, gives a discrete distance that persists throughout a neighborhood. -/
public theorem candidate_persists_of_strict_or_interior (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) < 1 / 3) (n : ℕ)
    (h : candidateCoordinate q n < 0 ∨ candidateCoordinate q n ∈ interior (missingSums q)) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      (p : ℝ) - (p : ℝ) ^ (n + 2) ∈ (normalizedCenter p : Set ℝ) := by
  rcases h with hneg | hint
  · filter_upwards [eventually_in_third hq,
      (coordinate_continuous n).continuousAt.eventually (Iio_mem_nhds hneg)] with p hp hs
    exact (discrete_center_iff hp.1 hp.2.le n).mpr (Or.inl hs.le)
  · have hK := interior_subset hint
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hu : candidateCoordinate q n < 1 :=
      (Intersection.missing_subset_third q.2.1 hq.le hK).2.trans_lt (by linarith)
    filter_upwards [eventually_in_third hq,
      (coordinate_continuous n).continuousAt.eventually (ball_mem_nhds _ (half_pos hε)),
      (coordinate_continuous n).continuousAt.eventually (Iio_mem_nhds hu),
      continuous_subtype_val.continuousAt (x := q).eventually
        (ball_mem_nhds (q : ℝ) (show 0 < ε / 6 by positivity))] with p hp hclose hup hpq
    apply (discrete_center_iff hp.1 hp.2.le n).mpr
    by_cases hs : candidateCoordinate p n ≤ 0
    · exact Or.inl hs
    · refine Or.inr ⟨⟨le_of_lt (lt_of_not_ge hs), hup.le⟩, ?_⟩
      intro hbad
      obtain ⟨f, _, hfp, hf, hLip⟩ := odd_sum_curve hp hbad
      have hd := hLip q ⟨q.2.1, hq⟩ p hp
      rw [hfp, abs_sub_comm (q : ℝ)] at hd
      have hball : f q ∈ ball (candidateCoordinate q n) ε := by
        rw [Real.dist_eq] at hclose hpq
        rw [mem_ball, Real.dist_eq]
        linarith [abs_sub_le_add (f q) (candidateCoordinate p n) (candidateCoordinate q n)]
      exact (he hball).2 (hf q ⟨q.2.1, hq⟩)

private theorem upper_distance_mem {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 3)
    (ht : t ∈ missingSums p) (hcut : p ≤ 1 / 2 - p + p / 2 * t) :
    1 / 2 - p + p / 2 * t ∈ distanceCenter (adjoint p) := by
  apply Intersection.fundamental_subset_third hp hp'
  have hd := mul_le_mul_of_nonneg_left ht.1.2 (show 0 ≤ p / 2 by positivity)
  exact ⟨Or.inr ⟨hcut, by linarith⟩, Or.inr ⟨t, ht, rfl⟩⟩

private theorem upper_match {q : Ioo (0 : ℝ) (1 / 2)} (hq : (q : ℝ) < 1 / 3) {t : ℝ}
    (ht : t ∈ missingSums q) (hcut : (q : ℝ) < 1 / 2 - q + q / 2 * t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ d ∈ (normalizedCenter p : Set ℝ), |d - (1 / 2 - q + q / 2 * t)| < ε := by
  let y : ℝ := 1 / 2 - q + q / 2 * t
  have hcut' : 0 < y - q := sub_pos.mpr hcut
  let δ := min (ε / 3) ((y - q) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : 3 * δ ≤ ε := by have : δ ≤ ε / 3 := min_le_left _ _; linarith
  have hδcut : 4 * δ ≤ y - q := by have : δ ≤ (y - q) / 4 := min_le_right _ _; linarith
  filter_upwards [eventually_in_third hq,
    continuous_subtype_val.continuousAt (x := q).eventually (ball_mem_nhds (q : ℝ) hδ)]
    with p hp hpq
  rw [Real.dist_eq] at hpq
  let u : Ioc (0 : ℝ) (1 / 3) := ⟨q, q.2.1, hq.le⟩
  let v : Ioc (0 : ℝ) (1 / 3) := ⟨p, hp.1, hp.2.le⟩
  obtain ⟨s, hs, hts⟩ := exists_dist_le_hausdorff (A := missingCompact u)
    (B := missingCompact v) ht
  have hLip := missingCompact_lipschitz.dist_le_mul u v
  change dist (missingCompact u) (missingCompact v) ≤ ((9 / 4 : NNReal) : ℝ) * dist (q : ℝ) p
    at hLip
  push_cast at hLip
  rw [Real.dist_eq, abs_sub_comm (q : ℝ)] at hLip
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht.1
  let d : ℝ := 1 / 2 - p + p / 2 * s
  have hdy : |d - y| ≤ 3 * |(p : ℝ) - q| := by
    change |1 / 2 - (p : ℝ) + (p : ℝ) / 2 * s - (1 / 2 - (q : ℝ) + (q : ℝ) / 2 * t)| ≤ _
    rw [show 1 / 2 - (p : ℝ) + (p : ℝ) / 2 * s - (1 / 2 - (q : ℝ) + (q : ℝ) / 2 * t) =
      ((p : ℝ) - q) * (t / 2 - 1) + (p : ℝ) / 2 * (s - t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (p : ℝ) / 2 by linarith [hp.1]),
      abs_sub_comm s t]
    have h₁ : |(p : ℝ) - q| * |t / 2 - 1| ≤ |(p : ℝ) - q| * 1 :=
      mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])
        (abs_nonneg _)
    have h₂ := mul_le_mul (show (p : ℝ) / 2 ≤ 1 / 6 by linarith [hp.2])
      (hts.trans hLip) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith [abs_nonneg ((p : ℝ) - q)]
  have hpd : (p : ℝ) ≤ d := by linarith [(abs_le.mp hdy).1, (abs_lt.mp hpq).2]
  exact ⟨d, upper_distance_mem hp.1 hp.2.le hs hpd, by linarith⟩

/-- The lower Hausdorff condition at an upper cutoff accumulated from above.
Every neighborhood of the cutoff distance contains a center point at every
sufficiently close parameter. -/
public theorem upper_cutoff_recovered_of_accumulation (q : Ioo (0 : ℝ) (1 / 2))
    (hq : (q : ℝ) < 1 / 3)
    (ha : 4 - 1 / (q : ℝ) ∈ closure (missingSums q ∩ Ioi (4 - 1 / (q : ℝ)))) :
    ∀ ε > 0, ∀ᶠ p : Ioo (0 : ℝ) (1 / 2) in nhds q,
      ∃ d ∈ (normalizedCenter p : Set ℝ), |d - (q : ℝ)| < ε := by
  intro ε hε
  let a : ℝ := 4 - 1 / (q : ℝ)
  obtain ⟨t, ht, hta⟩ := Metric.mem_closure_iff.mp ha (ε / 2) (half_pos hε)
  have he : (q : ℝ) = 1 / 2 - q + q / 2 * a := by
    dsimp only [a]
    field_simp [q.2.1.ne']
    ring
  have hcut : (q : ℝ) < 1 / 2 - q + q / 2 * t := by
    have hm := mul_lt_mul_of_pos_left ht.2 (show 0 < (q : ℝ) / 2 by linarith [q.2.1])
    linarith only [he, hm]
  have hclose : |1 / 2 - (q : ℝ) + (q : ℝ) / 2 * t - q| < ε / 2 := by
    rw [abs_of_pos (sub_pos.mpr hcut)]
    change dist a t < ε / 2 at hta
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)] at hta
    calc
      1 / 2 - (q : ℝ) + (q : ℝ) / 2 * t - q = (q : ℝ) / 2 * (t - a) := by
        linarith only [he]
      _ ≤ t - a := mul_le_of_le_one_left (sub_nonneg.mpr ht.2.le) (by linarith [q.2.2])
      _ < ε / 2 := hta
  filter_upwards [upper_match hq ht.1 hcut (ε / 2) (half_pos hε)] with p hp
  obtain ⟨d, hd, hdy⟩ := hp
  exact ⟨d, hd, (abs_sub_le_add _ _ _).trans_lt (by linarith only [hdy, hclose])⟩

end D5.S3.Topology.Measures.AdjointCantorvalDistance.Continuity
