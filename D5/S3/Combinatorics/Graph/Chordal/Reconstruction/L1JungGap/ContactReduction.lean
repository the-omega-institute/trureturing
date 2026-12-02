/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/ContactReduction
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient ell-one circumradii admit finite balanced contact certificates. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap.SignProjection
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Ambient centers and contact reduction in real finite-dimensional ell-one -/

namespace SimpleGraph.L1JungGap

open Set Filter Metric
open scoped BigOperators Topology
open LpHullGap (CoordinateSpace cubeSign signDot rawSign)

noncomputable section

local instance l1Exponent : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨by simp⟩

variable {d : ℕ}

local notation "X" => CoordinateSpace 1 d

/-- The maximum distance from a center to a nonempty finite cloud. -/
def finiteRadius (s : Finset X) (hs : s.Nonempty) (c : X) : ℝ :=
  s.sup' hs fun y => ‖y - c‖

/-- A dimension-dependent ambient radius bound for finite clouds of diameter at most one. -/
def FiniteJungBound (d : ℕ) (r : ℝ) : Prop :=
  ∀ s : Finset (CoordinateSpace 1 d), s.Nonempty → (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 1) →
    ∃ c : CoordinateSpace 1 d, ∀ y ∈ s, ‖y - c‖ ≤ r

/-- An ambient radius bound for all nonempty clouds of diameter at most one. -/
def JungBound (d : ℕ) (r : ℝ) : Prop :=
  ∀ S : Set (CoordinateSpace 1 d), S.Nonempty → (∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1) →
    ∃ c : CoordinateSpace 1 d, ∀ y ∈ S, ‖y - c‖ ≤ r

/-- Compactness extends a uniform finite-cloud bound to arbitrary clouds. -/
theorem jungBound_iff_finiteJungBound (r : ℝ) :
    JungBound d r ↔ FiniteJungBound d r := by
  classical
  constructor
  · intro h s hs hd
    exact h (s : Set X) (by simpa using hs) (by simpa using hd)
  · intro h S hS hd
    obtain ⟨a, ha⟩ := hS
    let B (b : S) := Metric.closedBall b.val r
    have hfinite (t : Finset S) : (Metric.closedBall a r ∩ ⋂ b ∈ t, B b).Nonempty := by
      let s := insert a (t.image Subtype.val)
      have hsub (b : X) (hb : b ∈ s) : b ∈ S := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
        exact i.property
      obtain ⟨c, hc⟩ := h s (Finset.insert_nonempty a _) fun x hx y hy => hd x (hsub x hx) y (hsub y hy)
      refine ⟨c, ?_, Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun hb => ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hc a (Finset.mem_insert_self a _)
      · simpa [B, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
          hc b.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb))
    obtain ⟨c, _, hc⟩ := (isCompact_closedBall a r).inter_iInter_nonempty B (fun _ => isClosed_closedBall)
      hfinite
    exact ⟨c, fun b hb => by
      simpa [B, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using Set.mem_iInter.mp hc ⟨b, hb⟩⟩

theorem finiteRadius_le_iff (s : Finset X) (hs : s.Nonempty) (c : X) (r : ℝ) :
    finiteRadius s hs c ≤ r ↔ ∀ y ∈ s, ‖y - c‖ ≤ r :=
  Finset.sup'_le_iff hs _

theorem exists_minimizing_center (s : Finset X) (hs : s.Nonempty) :
    ∃ c : X, ∀ z : X, finiteRadius s hs c ≤ finiteRadius s hs z := by
  obtain ⟨a, ha⟩ := hs.exists_mem
  let r := finiteRadius s hs a
  have hr : 0 ≤ r := (norm_nonneg (a - a)).trans (Finset.le_sup' (fun y => ‖y - a‖) ha)
  have hcont : Continuous (finiteRadius s hs) :=
    Continuous.finset_sup'_apply hs (fun y _ => (continuous_const.sub continuous_id).norm)
  obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall a r).exists_isMinOn
    ⟨a, Metric.mem_closedBall_self hr⟩ hcont.continuousOn
  refine ⟨c, fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall a r
  · exact hmin hz
  have hl : r < ‖a - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
  exact (hmin (Metric.mem_closedBall_self hr)).trans (hl.le.trans (Finset.le_sup' (fun y => ‖y - z‖) ha))

private theorem norm_coordinate (x : X) : ‖x‖ = ∑ k, |x k| := by
  simpa only [Real.rpow_one] using LpHullGap.coordinate_norm_rpow (p := 1) (by norm_num) x

private theorem sign_le_norm (s : Fin d → Bool) (x : X) : signDot s x ≤ ‖x‖ := by
  rw [norm_coordinate]
  exact (le_abs_self _).trans (LpHullGap.abs_signDot_le_sum_abs s x)

private theorem norm_attained (x : X) : ∃ s : Fin d → Bool, signDot s x = ‖x‖ := by
  classical
  refine ⟨fun k => decide (0 ≤ x k), ?_⟩
  rw [norm_coordinate]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : 0 ≤ x k
  · simp [cubeSign, h, abs_of_nonneg h]
  · simp [cubeSign, h, abs_of_neg (lt_of_not_ge h)]

def signVector (s : Fin d → Bool) : X :=
  WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k => cubeSign (s k)

private theorem dual_sign (l : X →L[ℝ] ℝ) (s : Fin d → Bool) :
    l (signVector s) =
      signDot s (fun k => l (PiLp.basisFun (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d) k)) := by
  let e := PiLp.basisFun (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d)
  have hv := e.sum_repr (signVector s)
  rw [← hv]
  simp [signDot, e, signVector, smul_eq_mul]

private def activeSigns (s : Finset X) (hs : s.Nonempty) (c : X) : Set X :=
  {v | ∃ y ∈ s, ∃ η : Fin d → Bool, v = signVector η ∧
    signDot η (y - c) = finiteRadius s hs c}

private theorem activeSigns_finite (s : Finset X) (hs : s.Nonempty) (c : X) :
    (activeSigns s hs c).Finite := by
  apply (Set.finite_range (signVector (d := d))).subset
  rintro v ⟨y, hy, η, rfl, hη⟩
  exact ⟨η, rfl⟩

private theorem zero_mem_active_hull (s : Finset X) (hs : s.Nonempty) (c : X)
    (hmin : ∀ z, finiteRadius s hs c ≤ finiteRadius s hs z) :
    0 ∈ convexHull ℝ (activeSigns s hs c) := by
  classical
  let R := finiteRadius s hs c
  by_contra h
  obtain ⟨l, b, hb, hl⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (activeSigns s hs c)) ((activeSigns_finite s hs c).isCompact_convexHull ℝ).isClosed h
  let v : X := WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k =>
    l (PiLp.basisFun (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d) k)
  have hpositive (y : X) (hy : y ∈ s) (η : Fin d → Bool)
      (he : signDot η (y - c) = R) : 0 < signDot η v := by
    have hb' : 0 < b := by simpa using hb
    have hlt := hl (signVector η) (subset_convexHull ℝ _ ⟨y, hy, η, rfl, he⟩)
    rw [dual_sign] at hlt
    exact hb'.trans hlt
  have hsmall (y : s) (η : Fin d → Bool) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, signDot η (y.val - c) - t * signDot η v < R := by
    have hle : signDot η (y.val - c) ≤ R := (sign_le_norm η (y.val - c)).trans
      (Finset.le_sup' (fun z => ‖z - c‖) y.property)
    rcases hle.lt_or_eq with hlt | he
    · have hcont : Continuous (fun t : ℝ => signDot η (y.val - c) - t * signDot η v) :=
        continuous_const.sub (continuous_id.mul continuous_const)
      have hlt' : signDot η (y.val - c) - 0 * signDot η v < R := by
        simpa only [zero_mul, sub_zero] using hlt
      have hm : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          signDot η (y.val - c) - t * signDot η v < R :=
        (hcont.continuousAt.tendsto.eventually (Iio_mem_nhds hlt'))
      exact hm.filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      change signDot η (y.val - c) - t * signDot η v < R
      rw [he]
      exact sub_lt_self _ (mul_pos ht' (hpositive y.val y.property η he))
  obtain ⟨t, ht⟩ := ((Filter.eventually_all.2 fun y : s =>
    Filter.eventually_all.2 (hsmall y))).exists
  have hbetter (y : X) (hy : y ∈ s) : ‖y - (c + t • v)‖ < R := by
    obtain ⟨η, hη⟩ := norm_attained (y - (c + t • v))
    have he : signDot η (y - (c + t • v)) =
        signDot η (y - c) - t * signDot η v := by
      change rawSign (p := 1) η (y - (c + t • v)) =
        rawSign (p := 1) η (y - c) - t * rawSign (p := 1) η v
      simp only [map_sub, map_add, map_smul, smul_eq_mul]
      ring
    calc
      ‖y - (c + t • v)‖ = signDot η (y - (c + t • v)) := hη.symm
      _ = signDot η (y - c) - t * signDot η v := he
      _ < R := ht ⟨y, hy⟩ η
  obtain ⟨y, hy, he⟩ := s.exists_mem_eq_sup' hs (fun y => ‖y - (c + t • v)‖)
  have hlt : finiteRadius s hs (c + t • v) < R := he.trans_lt (hbetter y hy)
  exact (hmin _).not_gt hlt

/-- The translated sites and positive weights of a minimal active-sign support. -/
structure Contacts (d n : ℕ) (R : ℝ) where
  site : Fin n → CoordinateSpace 1 d
  sign : Fin n → Fin d → Bool
  weight : Fin n → ℝ
  independent : AffineIndependent ℝ (signVector ∘ sign)
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1
  balance : ∀ k, ∑ i, weight i * cubeSign (sign i k) = 0
  active : ∀ i, signDot (sign i) (site i) = R
  fits : ∀ i, ‖site i‖ ≤ R
  diameter : ∀ i j, ‖site i - site j‖ ≤ 1

/-- At a minimizing center, a diameter-one cloud has a positive, affinely
independent active-sign certificate of size at most the dimension plus one. -/
theorem exists_contacts_at_minimum (s : Finset X) (hs : s.Nonempty) (c : X)
    (hc : ∀ z, finiteRadius s hs c ≤ finiteRadius s hs z)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ n ≤ d + 1 ∧
      ∃ C : Contacts d n (finiteRadius s hs c), ∀ i, C.site i + c ∈ s := by
  classical
  obtain ⟨ι, hι, z, w, hz, hind, hpos, hsum, hbal⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_mem_active_hull s hs c hc)
  let : Fintype ι := hι
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  have hcard : n ≤ d + 1 := by
    have h := hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [n, Module.finrank_eq_card_basis
      (PiLp.basisFun (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d))] using h
  have hn : 0 < n := by
    by_contra! hh
    have he : (Finset.univ : Finset ι) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    rw [he, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hsites (i : Fin n) : ∃ y ∈ s, ∃ η : Fin d → Bool,
      z (e i) = signVector η ∧ signDot η (y - c) = finiteRadius s hs c :=
    hz ⟨e i, rfl⟩
  choose y hy η hv ha using hsites
  refine ⟨n, hn, hcard, {
    site := fun i => y i - c
    sign := η
    weight := w ∘ e
    independent := ?_
    weight_pos := fun i => hpos (e i)
    weight_sum := ?_
    balance := ?_
    active := ha
    fits := fun i => Finset.le_sup' (fun z => ‖z - c‖) (hy i)
    diameter := fun i j => by simpa only [sub_sub_sub_cancel_right] using hdiam _ (hy i) _ (hy j)
  }, ?_⟩
  · have he : signVector ∘ η = z ∘ e := funext fun i => (hv i).symm
    rw [he]
    exact hind.comp_embedding e.toEmbedding
  · exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hsum
  · intro k
    let ev := (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ).comp
      (WithLp.linearEquiv (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d → ℝ)).toLinearMap
    have he (i : Fin n) : ev (z (e i)) = cubeSign (η i k) := by rw [hv]; rfl
    simp_rw [← he]
    have hb := congrArg ev hbal
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hb
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hb
  · intro i
    simpa only [sub_add_cancel] using hy i

/-- Every nonempty finite cloud of diameter at most one has a contact certificate. -/
theorem exists_contacts (s : Finset X) (hs : s.Nonempty)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 1) :
    ∃ (c : X) (n : ℕ), 0 < n ∧ n ≤ d + 1 ∧ Nonempty (Contacts d n (finiteRadius s hs c)) := by
  obtain ⟨c, hc⟩ := exists_minimizing_center s hs
  obtain ⟨n, hn, hcard, C, _⟩ := exists_contacts_at_minimum s hs c hc hdiam
  exact ⟨c, n, hn, hcard, ⟨C⟩⟩

namespace Contacts

variable {n : ℕ} {R : ℝ} (C : Contacts d n R)

theorem sign_agrees (i : Fin n) (k : Fin d) : 0 ≤ cubeSign (C.sign i k) * C.site i k := by
  have hi (j : Fin d) : 0 ≤ |C.site i j| - cubeSign (C.sign i j) * C.site i j := by
    cases C.sign i j
    · simpa only [cubeSign, Bool.false_eq_true, ite_false, neg_mul, one_mul, sub_nonneg] using
        neg_le_abs (C.site i j)
    · simpa only [cubeSign, ite_true, one_mul, sub_nonneg] using le_abs_self (C.site i j)
  have hz : ∑ j, (|C.site i j| - cubeSign (C.sign i j) * C.site i j) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← norm_coordinate]
    change ‖C.site i‖ - signDot (C.sign i) (C.site i) ≤ 0
    rw [C.active i]
    linarith [C.fits i]
  have hk := Finset.single_le_sum (fun j _ => hi j) (Finset.mem_univ k)
  have he : |C.site i k| = cubeSign (C.sign i k) * C.site i k := by
    linarith [hi k, hk.trans hz]
  rw [← he]
  exact abs_nonneg _

theorem shore_weight (k : Fin d) (b : Bool) :
    ∑ i ∈ Finset.univ.filter (fun i => C.sign i k = b), C.weight i = 1 / 2 := by
  classical
  let T := Finset.univ.filter fun i => C.sign i k = true
  let F := Finset.univ.filter fun i => C.sign i k = false
  have hsum : (∑ i ∈ T, C.weight i) + (∑ i ∈ F, C.weight i) = 1 := by
    rw [← C.weight_sum]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases C.sign i k <;> simp
  have hdiff : (∑ i ∈ T, C.weight i) - (∑ i ∈ F, C.weight i) = 0 := by
    rw [← C.balance k]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases C.sign i k <;> simp [cubeSign]
  cases b
  · change (∑ i ∈ F, C.weight i) = _
    linarith
  · change (∑ i ∈ T, C.weight i) = _
    linarith

theorem radius_identity (j : Fin n) :
    ∑ i, C.weight i * signDot (C.sign i) (C.site i - C.site j) = R := by
  have hb : ∑ i, C.weight i * signDot (C.sign i) (C.site j) = 0 := by
    simp only [signDot, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, C.balance, zero_mul, Finset.sum_const_zero]
  simp only [show ∀ i, signDot (C.sign i) (C.site i - C.site j) =
      signDot (C.sign i) (C.site i) - signDot (C.sign i) (C.site j) from
        fun i => (rawSign (p := 1) (C.sign i)).map_sub _ _,
    mul_sub, Finset.sum_sub_distrib, C.active, ← Finset.sum_mul, C.weight_sum, one_mul]
  have hb' : ∑ i, C.weight i * signDot (C.sign i) (C.site j) = 0 := hb
  rw [hb', sub_zero]

theorem slack_identity (j : Fin n) :
    ∑ i ∈ Finset.univ.erase j,
      C.weight i * (1 - signDot (C.sign i) (C.site i - C.site j)) = (1 - R) - C.weight j := by
  let f := fun i => C.weight i * (1 - signDot (C.sign i) (C.site i - C.site j))
  change ∑ i ∈ Finset.univ.erase j, f i = _
  have hh := Finset.sum_erase_add (s := Finset.univ) (f := f) (Finset.mem_univ j)
  have hsum : ∑ i, f i = 1 - R := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, mul_one, C.weight_sum, C.radius_identity]
  have hj : f j = C.weight j := by
    simp [f, signDot]
  rw [hsum, hj] at hh
  linarith

theorem weight_le_deficit (j : Fin n) : C.weight j ≤ 1 - R := by
  have h := Finset.sum_nonneg (s := Finset.univ.erase j) fun i _ =>
    mul_nonneg (C.weight_pos i).le
      (sub_nonneg.mpr ((sign_le_norm (C.sign i) _).trans (C.diameter i j)))
  have hε : 0 ≤ (1 - R) - C.weight j := (C.slack_identity j) ▸ h
  linarith

end Contacts

end
end SimpleGraph.L1JungGap
