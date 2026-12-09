/- GID: D5/S3/Geometry/FiniteGateOrbit/Covering
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGateOrbit/Covering
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Chronological H,T north-pole orbit, exact covering margins and hull thresholds. -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.LinearCombination

/-! The literal two-letter Bloch-state orbit of Quantum Geometry §16.3. -/

noncomputable section
namespace D5.S3.Geometry.FiniteGateOrbit

open Set Metric

abbrev Space := EuclideanSpace ℝ (Fin 3)

def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

@[simp] private theorem point_x (x y z : ℝ) : point x y z 0 = x := rfl
@[simp] private theorem point_y (x y z : ℝ) : point x y z 1 = y := rfl
@[simp] private theorem point_z (x y z : ℝ) : point x y z 2 = z := rfl

private theorem point_eq (x y z u v w : ℝ) :
    point x y z = point u v w ↔ x = u ∧ y = v ∧ z = w := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Space => p 0) h,
      congrArg (fun p : Space => p 1) h, congrArg (fun p : Space => p 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

abbrev d : ℝ := Real.sqrt 2
abbrev a : ℝ := d / 2
abbrev b : ℝ := d - 1

private theorem d_sq : d ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem d_pos : 0 < d := Real.sqrt_pos.2 (by norm_num)
private theorem d_lower : (7 : ℝ) / 5 < d := by nlinarith only [d_sq, d_pos]
private theorem d_upper : d < (10 : ℝ) / 7 := by nlinarith only [d_sq, d_pos]

private theorem norm_sq (v : Space) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

private theorem inner_eq (u v : Space) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

/-- Each literal letter costs one step. -/
inductive Gate where
  | H
  | T
  deriving DecidableEq

/-- The Bloch actions in the basis X, Y, Z. The T coefficient is √2/2 = 1/√2. -/
def act : Gate → Space → Space
  | .H, v => point (v 2) (-v 1) (v 0)
  | .T, v => point (a * (v 0 - v 1)) (a * (v 0 + v 1)) (v 2)

def north : Space := point 0 0 1

/-- Read a word from left to right, applying each letter to the current state. -/
def endpoint (word : List Gate) : Space := word.foldl (fun v g => act g v) north

open Classical in
def successors (s : Finset Space) : Finset Space := s.image (act .H) ∪ s.image (act .T)

open Classical in
/-- Reachable states at a budget, with coincident states merged. -/
def orbit : ℕ → Finset Space
  | 0 => {north}
  | n + 1 => orbit n ∪ successors (orbit n)

private theorem orbit_mono : Monotone orbit :=
  monotone_nat_of_le_succ fun _ => Finset.subset_union_left

open Classical in
private theorem mem_successors (s : Finset Space) (v : Space) :
    v ∈ successors s ↔ ∃ g p, p ∈ s ∧ act g p = v := by
  simp only [successors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨.H, p, hp, rfl⟩
    · exact ⟨.T, p, hp, rfl⟩
  · rintro ⟨g, p, hp, rfl⟩
    cases g
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

/-- The recurrence enumerates precisely the literal words of length at most the budget. -/
theorem mem_orbit_iff (n : ℕ) (v : Space) :
    v ∈ orbit n ↔ ∃ w : List Gate, w.length ≤ n ∧ endpoint w = v := by
  classical
  induction n generalizing v with
  | zero => simp [orbit, endpoint, eq_comm]
  | succ n ih =>
    rw [orbit, Finset.mem_union, mem_successors, ih]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨g, p, hp, rfl⟩)
      · exact ⟨w, by omega, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := (ih p).1 hp
        exact ⟨w ++ [g], by simpa using Nat.succ_le_succ hw, by simp [endpoint]⟩
    · rintro ⟨w, hw, rfl⟩
      cases w using List.reverseRecOn with
      | nil => exact Or.inl ⟨[], by simp, rfl⟩
      | append_singleton w g =>
        refine Or.inr ⟨g, endpoint w, (ih _).2 ⟨w, ?_, rfl⟩, by simp [endpoint]⟩
        simpa using hw

private theorem orbit_unit (n : ℕ) {v : Space} (hv : v ∈ orbit n) : ‖v‖ = 1 := by
  classical
  induction n generalizing v with
  | zero =>
    have h : v = north := Finset.mem_singleton.1 hv
    rw [h]
    have hn := norm_sq north
    norm_num only [north, point_x, point_y, point_z] at hn
    change ‖point 0 0 1‖ = 1
    nlinarith [norm_nonneg (point 0 0 1)]
  | succ n ih =>
    rw [orbit, Finset.mem_union, mem_successors] at hv
    rcases hv with hv | ⟨g, p, hp, rfl⟩
    · exact ih hv
    have hp' := norm_sq p
    rw [ih hp] at hp'
    have h := norm_sq (act g p)
    have ha : a ^ 2 = 1 / 2 := by unfold a; nlinarith only [d_sq]
    have hn : ‖act g p‖ ^ 2 = 1 := by
      cases g <;> simp only [act, point_x, point_y, point_z] at h ⊢ <;>
        nlinarith only [h, hp', ha, congrArg
        (fun t : ℝ => t * (p 0 ^ 2 + p 1 ^ 2)) ha]
    nlinarith [norm_nonneg (act g p)]

open Classical in
/-- Points reaching their minimum word length at exactly this budget. -/
def frontier : ℕ → Finset Space
  | 0 => orbit 0
  | n + 1 => orbit (n + 1) \ orbit n

/-- Only the previous first arrivals can generate new states. -/
private theorem frontier_succ (n : ℕ) :
    frontier (n + 1) = successors (frontier n) \ orbit n := by
  classical
  cases n with
  | zero =>
    ext v
    simp [frontier, orbit]
    tauto
  | succ n =>
    ext v
    simp only [frontier, Finset.mem_sdiff, mem_successors]
    change (v ∈ orbit (n+2) ∧ v ∉ orbit (n+1)) ↔
      (∃ g p, (p ∈ orbit (n+1) ∧ p ∉ orbit n) ∧ act g p = v) ∧ v ∉ orbit (n+1)
    rw [show orbit (n+2) = orbit (n+1) ∪ successors (orbit (n+1)) from rfl,
      Finset.mem_union, mem_successors]
    constructor
    · rintro ⟨hv | ⟨g, p, hp, rfl⟩, hn⟩
      · exact (hn hv).elim
      · refine ⟨⟨g, p, ⟨hp, ?_⟩, rfl⟩, hn⟩
        intro h
        exact hn (Finset.mem_union_right _ ((mem_successors _ _).2 ⟨g, p, h, rfl⟩))
    · rintro ⟨⟨g, p, hp, rfl⟩, hn⟩
      exact ⟨Or.inr ⟨g, p, hp.1, rfl⟩, hn⟩

open Classical in
private theorem orbit_succ_frontier (n : ℕ) : orbit (n + 1) = orbit n ∪ frontier (n + 1) := by
  ext v
  simp only [frontier, Finset.mem_union, Finset.mem_sdiff]
  have h := @orbit_mono n (n+1) (Nat.le_succ n) v
  tauto

/-- The first arrivals grouped by minimum word length. -/
def arrivals (n : Fin 7) : List Space :=
  match n.val with
  | 0 => [north]
  | 1 => [point 1 0 0]
  | 2 => [point a a 0]
  | 3 => [point 0 1 0, point 0 (-a) a]
  | 4 => [point (-a) a 0, point 0 (-1) 0, point (1/2) (-(1/2)) a]
  | 5 => [point (-1) 0 0, point 0 (-a) (-a), point a (-a) 0, point a 0 a,
    point a (1/2) (1/2)]
  | _ => [point 0 0 (-1), point (-a) (-a) 0, point (1/2) (-(1/2)) (-a),
    point 0 a a, point (1/2) (1/2) a, point ((1-a)/2) ((1+a)/2) (1/2)]

/-- The certified list of all states through budget n, for n ≤ 6. -/
def cumulative : ℕ → List Space
  | 0 => arrivals 0
  | n + 1 => cumulative n ++ arrivals (Fin.ofNat 7 (n + 1))

private theorem t_images :
    act .T north = north ∧
    act .T (point 1 0 0) = point a a 0 ∧
    act .T (point a a 0) = point 0 1 0 ∧
    act .T (point 0 1 0) = point (-a) a 0 ∧
    act .T (point 0 (-a) a) = point (1/2) (-(1/2)) a ∧
    act .T (point (-a) a 0) = point (-1) 0 0 ∧
    act .T (point 0 (-1) 0) = point a (-a) 0 ∧
    act .T (point (1/2) (-(1/2)) a) = point a 0 a ∧
    act .T (point (-1) 0 0) = point (-a) (-a) 0 ∧
    act .T (point 0 (-a) (-a)) = point (1/2) (-(1/2)) (-a) ∧
    act .T (point a (-a) 0) = point 1 0 0 ∧
    act .T (point a 0 a) = point (1/2) (1/2) a ∧
    act .T (point a (1/2) (1/2)) = point ((1-a)/2) ((1+a)/2) (1/2) := by
  have ha : a ^ 2 = 1 / 2 := by unfold a; nlinarith only [d_sq]
  simp only [act, north, point_x, point_y, point_z, point_eq]
  and_intros <;> first | trivial | nlinarith only [ha]

open Classical in
private theorem cumulative_nodup (n : Fin 7) : (cumulative n).Nodup := by
  fin_cases n <;>
    norm_num [cumulative, arrivals, north, List.nodup_cons, List.mem_cons, point_eq] <;>
    and_intros <;> (intro h; dsimp only [a] at h; linarith only [h, d_lower, d_upper])

set_option maxHeartbeats 1000000 in
-- The six closed transitions normalize the cumulative lists and compare their memberships.
open Classical in
private theorem arrival_step (n : Fin 6) :
    (cumulative n).toFinset ∪ successors (arrivals (Fin.castSucc n)).toFinset =
      (cumulative (n.val + 1)).toFinset := by
  have hH (x y z : ℝ) : act .H (point x y z) = point z (-y) x := rfl
  have hN : act .H north = point 1 0 0 := by simp [north, hH]
  rcases t_images with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩
  fin_cases n <;> ext v <;>
    norm_num [cumulative, arrivals, successors, Finset.image_insert, Finset.image_singleton,
      t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, hH, hN] <;> tauto

open Classical in
/-- All six transitions exhaust the new points and account for every collision. -/
theorem first_arrivals (n : Fin 7) :
    frontier n = (arrivals n).toFinset ∧ orbit n = (cumulative n).toFinset := by
  cases n with
  | mk n hn =>
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hprev := ih (Nat.lt_of_succ_lt hn)
      have ho : orbit (n + 1) = (cumulative (n + 1)).toFinset := by
        rw [orbit_succ_frontier, frontier_succ]
        have hcancel : orbit n ∪ (successors (frontier n) \ orbit n) =
            orbit n ∪ successors (frontier n) := by
          ext v
          simp only [Finset.mem_union, Finset.mem_sdiff]
          tauto
        rw [hcancel, hprev.1, hprev.2]
        exact arrival_step ⟨n, by omega⟩
      refine ⟨?_, ho⟩
      have hi : Fin.ofNat 7 (n+1) = ⟨n+1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
      have hd := cumulative_nodup ⟨n+1, hn⟩
      change (cumulative (n+1)).Nodup at hd
      rw [cumulative, hi, List.nodup_append] at hd
      rw [frontier, ho, hprev.2, cumulative, hi, List.toFinset_append]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
      have hdis : v ∈ cumulative n → v ∉ arrivals ⟨n + 1, hn⟩ :=
        fun hx hy => hd.2.2 v hx v hy rfl
      tauto

theorem orbit_count (n : Fin 7) :
    (orbit n).card = (![1, 2, 3, 5, 8, 13, 19] : Fin 7 → ℕ) n := by
  classical
  rw [(first_arrivals n).2, List.toFinset_card_of_nodup (cumulative_nodup n)]
  fin_cases n <;> rfl


/-! ## Support, angular covering and hull inclusion -/

def hull (n : ℕ) : Set Space := convexHull ℝ (orbit n : Set Space)

private theorem north_mem (n : ℕ) : north ∈ orbit n :=
  orbit_mono (Nat.zero_le n) (by simp [orbit])

/-- The largest dot product with a reachable state. -/
def height (n : ℕ) (u : Space) : ℝ :=
  (orbit n).sup' ⟨north, north_mem n⟩ (inner ℝ u)

private theorem height_le_iff (n : ℕ) (u : Space) (c : ℝ) :
    height n u ≤ c ↔ ∀ s ∈ orbit n, inner ℝ u s ≤ c :=
  Finset.sup'_le_iff _ _

private theorem inner_le_height (n : ℕ) (u : Space) {s : Space} (hs : s ∈ orbit n) :
    inner ℝ u s ≤ height n u :=
  Finset.le_sup' _ hs

/-- The signed minimum support height on the ambient unit sphere. -/
def margin (n : ℕ) : ℝ := sInf (height n '' sphere (0 : Space) 1)

/-- The angular distance to the closest reachable state. -/
def nearestAngle (n : ℕ) (u : Space) : ℝ :=
  (orbit n).inf' ⟨north, north_mem n⟩ (fun s => Real.arccos (inner ℝ u s))

/-- The largest closest-state distance on the ambient unit sphere. -/
def coveringRadius (n : ℕ) : ℝ := sSup (nearestAngle n '' sphere (0 : Space) 1)

private theorem margin_isLeast (n : ℕ) : IsLeast (height n '' sphere (0 : Space) 1) (margin n) := by
  have hc : Continuous (height n) := by
    unfold height
    exact Continuous.finset_sup'_apply (f := fun (s u : Space) => inner ℝ u s) _ fun _ _ =>
      continuous_id.inner continuous_const
  have hcompact := (isCompact_sphere (0 : Space) 1).image hc
  have hn : north ∈ sphere (0 : Space) 1 := by
    simpa [mem_sphere, dist_zero_right] using orbit_unit 0 (north_mem 0)
  exact hcompact.isLeast_sInf ⟨height n north, ⟨north, hn, rfl⟩⟩

private theorem margin_le_height (n : ℕ) (u : Space) (hu : ‖u‖ = 1) :
    margin n ≤ height n u :=
  (margin_isLeast n).2 ⟨u, by simpa [mem_sphere, dist_zero_right] using hu, rfl⟩

private theorem margin_eq_of_bounds (n : ℕ) (m : ℝ)
    (lower : ∀ u : Space, ‖u‖ = 1 → m ≤ height n u)
    (attain : ∃ u : Space, ‖u‖ = 1 ∧ height n u ≤ m) : margin n = m := by
  obtain ⟨u, hu, he⟩ := (margin_isLeast n).1
  obtain ⟨v, hv, hle⟩ := attain
  exact le_antisymm ((margin_le_height n v hv).trans hle)
    (he ▸ lower u (by simpa [mem_sphere, dist_zero_right] using hu))

/-- The spherical covering radius is the arccosine of the signed margin. -/
theorem coveringRadius_eq (n : ℕ) : coveringRadius n = Real.arccos (margin n) := by
  have hnear (u : Space) : nearestAngle n u = Real.arccos (height n u) := by
    obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup' ⟨north, north_mem n⟩ (inner ℝ u)
    apply le_antisymm
    · rw [show height n u = inner ℝ u s from he]
      exact Finset.inf'_le _ hs
    · exact Finset.le_inf' _ _ fun t ht => Real.arccos_le_arccos (inner_le_height n u ht)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨u, hu, he⟩ := (margin_isLeast n).1
    exact ⟨u, hu, by rw [hnear, he]⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [hnear]
    exact Real.arccos_le_arccos ((margin_isLeast n).2 ⟨u, hu, rfl⟩)

private theorem hull_inner_le (n : ℕ) (u : Space) {p : Space} (hp : p ∈ hull n) :
    inner ℝ u p ≤ height n u :=
  convexHull_min (fun _ hs => inner_le_height n u hs)
    (convex_halfSpace_le ((innerSL ℝ u).toLinearMap).isLinear (height n u)) hp

/-- A centered closed ball of nonnegative radius fits exactly up to the signed margin. -/
theorem closedBall_subset_hull (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    closedBall (0 : Space) r ⊆ hull n ↔ r ≤ margin n := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := (margin_isLeast n).1
    have hun : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
    have hmem : r • u ∈ closedBall (0 : Space) r := by
      simp [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hun]
    have hp := hull_inner_le n u (h hmem)
    simpa [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hun] using hp
  · intro h p hp
    have hclosed : IsClosed (hull n) := (orbit n).finite_toSet.isClosed_convexHull (𝕜 := ℝ)
    by_contra hn
    obtain ⟨f, c, hf, hpc⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hclosed hn
    let v := (InnerProductSpace.toDual ℝ Space).symm f
    have he (x : Space) : inner ℝ v x = f x := InnerProductSpace.toDual_symm_apply
    have hv : v ≠ 0 := by
      intro hv
      have h1 := hf north (subset_convexHull ℝ _ (north_mem n))
      rw [← he] at h1 hpc
      simp [hv] at h1 hpc
      linarith
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Space := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, hvp.ne']
    have hvs : v = ‖v‖ • u := by simp [u, smul_smul, hvp.ne']
    have htop : height n u ≤ c / ‖v‖ := (height_le_iff n u _).2 fun s hs => by
      have hb := hf s (subset_convexHull ℝ _ hs)
      change f s < c at hb
      rw [← he, hvs, real_inner_smul_left] at hb
      exact (le_div_iff₀ hvp).2 (by linarith)
    have hnorm : ‖p‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hp
    change c < f p at hpc
    rw [← he, hvs, real_inner_smul_left] at hpc
    have hinner := real_inner_le_norm u p
    rw [hu, one_mul] at hinner
    have hh := hinner.trans (hnorm.trans (h.trans ((margin_le_height n u hu).trans htop)))
    exact (not_lt_of_ge ((le_div_iff₀ hvp).1 hh)) (by linarith)


/-! ## Sharp support certificates and wrapping budgets -/

private theorem norm_point (x y z : ℝ) : ‖point x y z‖ ^ 2 = x^2 + y^2 + z^2 := by
  rw [norm_sq, point_x, point_y, point_z]

private theorem a_mul_d : a * d = 1 := by unfold a; nlinarith only [d_sq]

private theorem two_a : 2 * a = d := by unfold a; ring

private theorem mem_cumulative (n : Fin 7) (v : Space) :
    v ∈ orbit n ↔ v ∈ cumulative n := by
  classical
  rw [(first_arrivals n).2, List.mem_toFinset]

/-- Normalize the supporting, respectively polar, vector. -/
private theorem norm_inv_smul (v : Space) (h : ‖v‖ ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  simp [norm_smul, h]

private theorem negative_certificate (n : ℕ) (v : Space) (hv : 0 < ‖v‖)
    (hface : ∀ s ∈ orbit n, 1 ≤ inner ℝ v s)
    (havg : ∀ u : Space, inner ℝ u v ≤ ‖v‖ ^ 2 * height n u) :
    margin n = -1 / ‖v‖ := by
  apply margin_eq_of_bounds
  · intro u hu
    have h := real_inner_le_norm (-u) v
    rw [inner_neg_left, norm_neg, hu, one_mul] at h
    have hlo : -‖v‖ ≤ inner ℝ u v := by linarith
    apply (div_le_iff₀ hv).2
    have hp := mul_le_mul_of_nonneg_left (hlo.trans (havg u)) (inv_nonneg.mpr hv.le)
    rw [show ‖v‖⁻¹ * (-‖v‖) = -1 by field_simp,
      show ‖v‖⁻¹ * (‖v‖ ^ 2 * height n u) = height n u * ‖v‖ by field_simp] at hp
    exact hp
  · refine ⟨-(‖v‖⁻¹ • v), by simpa only [norm_neg] using norm_inv_smul v hv.ne',
      (height_le_iff _ _ _).2 fun s hs => ?_⟩
    rw [inner_neg_left, real_inner_smul_left, div_eq_inv_mul]
    have hh := mul_le_mul_of_nonneg_left (hface s hs) (inv_nonneg.mpr hv.le)
    linarith

private theorem early_norm (v : Space) (q : ℝ) (h : ‖v‖ ^ 2 = q) : ‖v‖ = Real.sqrt q := by
  rw [← h, Real.sqrt_sq (norm_nonneg v)]

private theorem margin_zero : margin 0 = -1 := by
  have hn : ‖north‖ = 1 := orbit_unit 0 (north_mem 0)
  have h := negative_certificate 0 north (by linarith) (by
    intro s hs
    have he : s = north := Finset.mem_singleton.1 hs
    simp [he, hn]) (by
    intro u
    simpa [hn] using inner_le_height 0 u (north_mem 0))
  simpa [hn] using h

private theorem margin_one : margin 1 = -1 / Real.sqrt 2 := by
  let v := point 1 0 1
  have hn : ‖v‖ = Real.sqrt 2 := early_norm _ _ (by norm_num [v, norm_point])
  rw [← hn]
  apply negative_certificate _ _ (by rw [hn]; exact d_pos)
  · intro s hs
    rw [show 1 = (1 : Fin 7).val from rfl, mem_cumulative] at hs
    norm_num [cumulative, arrivals, north] at hs
    rcases hs with rfl | rfl <;> norm_num [v, north, inner_eq]
  · intro u
    have h₁ := inner_le_height 1 u (north_mem 1)
    have h₂ := inner_le_height 1 u (s := point 1 0 0)
      ((mem_cumulative 1 _).2 (by simp [cumulative, arrivals]))
    norm_num [v, north, inner_eq, norm_point] at h₁ h₂ ⊢
    linarith

private theorem margin_two : margin 2 = -1 / Real.sqrt (5 - 2*d) := by
  let v := point 1 b 1
  have hn : ‖v‖ ^ 2 = 5 - 2*d := by
    dsimp only [v]; rw [norm_point]
    unfold b
    nlinarith only [d_sq]
  rw [← early_norm _ _ hn]
  apply negative_certificate _ _ (by nlinarith only [hn, norm_nonneg v, d_upper])
  · intro s hs
    rw [show 2 = (2 : Fin 7).val from rfl, mem_cumulative] at hs
    norm_num [cumulative, arrivals, north] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num [v, north, inner_eq, b];
      nlinarith only [a_mul_d]
  · intro u
    have hz := inner_le_height 2 u (north_mem 2)
    have hx := inner_le_height 2 u (s := point 1 0 0)
      ((mem_cumulative 2 _).2 (by simp [cumulative, arrivals]))
    have ha := inner_le_height 2 u (s := point a a 0)
      ((mem_cumulative 2 _).2 (by simp [cumulative, arrivals]))
    rw [hn]
    norm_num [v, north, inner_eq, b] at hz hx ha ⊢
    have hp : 0 ≤ 2 - d := by linarith only [d_upper]
    have hab : (2-d) * a = d-1 := by nlinarith only [two_a, a_mul_d]
    have he₁ := congrArg (fun t : ℝ => t * u 0) hab
    have he₂ := congrArg (fun t : ℝ => t * u 1) hab
    nlinarith only [hz, mul_le_mul_of_nonneg_left hx hp,
      mul_le_mul_of_nonneg_left ha hp, he₁, he₂]

private theorem margin_three : margin 3 = -1 / Real.sqrt (5 + 2*d) := by
  let v := point 1 1 (1+d)
  have hn : ‖v‖ ^ 2 = 5 + 2*d := by dsimp only [v]; rw [norm_point]; nlinarith only [d_sq]
  rw [← early_norm _ _ hn]
  apply negative_certificate _ _ (by nlinarith only [hn, norm_nonneg v, d_pos])
  · intro s hs
    rw [show 3 = (3 : Fin 7).val from rfl, mem_cumulative] at hs
    norm_num [cumulative, arrivals, north] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [v, north, inner_eq]; nlinarith only [d_pos, d_lower, two_a, a_mul_d]
  · intro u
    have hx := inner_le_height 3 u (s := point 1 0 0)
      ((mem_cumulative 3 _).2 (by simp [cumulative, arrivals]))
    have hy := inner_le_height 3 u (s := point 0 1 0)
      ((mem_cumulative 3 _).2 (by simp [cumulative, arrivals]))
    have ha := inner_le_height 3 u (s := point 0 (-a) a)
      ((mem_cumulative 3 _).2 (by simp [cumulative, arrivals]))
    rw [hn]
    norm_num [v, inner_eq] at hx hy ha ⊢
    have hp : 0 ≤ 2 + d := by linarith only [d_pos]
    have hab : (2+d) * a = 1+d := by nlinarith only [two_a, a_mul_d]
    have he₁ := congrArg (fun t : ℝ => t * u 1) hab
    have he₂ := congrArg (fun t : ℝ => t * u 2) hab
    nlinarith only [hx, mul_le_mul_of_nonneg_left hy hp,
      mul_le_mul_of_nonneg_left ha hp, he₁, he₂]

private theorem margin_four : margin 4 = 0 := by
  apply margin_eq_of_bounds
  · intro u _
    have h₁ := inner_le_height 4 u (s := point 0 1 0)
      ((mem_cumulative 4 _).2 (by simp [cumulative, arrivals]))
    have h₂ := inner_le_height 4 u (s := point 0 (-1) 0)
      ((mem_cumulative 4 _).2 (by simp [cumulative, arrivals]))
    norm_num [inner_eq] at h₁ h₂
    linarith
  · refine ⟨point 0 0 (-1), ?_, (height_le_iff _ _ _).2 ?_⟩
    · rw [early_norm _ _ (norm_point 0 0 (-1))]
      norm_num
    · intro s hs
      rw [show 4 = (4 : Fin 7).val from rfl, mem_cumulative] at hs
      norm_num [cumulative, arrivals, north] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [inner_eq] <;> linarith only [two_a, d_pos]

private def Polar (n : ℕ) (v : Space) : Prop := ∀ s ∈ orbit n, inner ℝ v s ≤ 1

private theorem polar_certificate (n : ℕ) (v : Space) (hv : 0 < ‖v‖)
    (hmax : ∀ w : Space, Polar n w → ‖w‖ ≤ ‖v‖) (hfeas : Polar n v) :
    margin n = 1 / ‖v‖ := by
  apply margin_eq_of_bounds
  · intro u hu
    have hpos : 0 < height n u := by
      by_contra! hn
      have hR : 0 ≤ ‖v‖ + 1 := by positivity
      have hp : Polar n ((‖v‖+1) • u) := by
        intro s hs
        rw [real_inner_smul_left]
        have hh := (inner_le_height n u hs).trans hn
        linarith [mul_nonpos_of_nonneg_of_nonpos hR hh]
      have ht := hmax _ hp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, hu, mul_one] at ht
      linarith
    have hp : Polar n ((height n u)⁻¹ • u) := by
      intro s hs
      rw [real_inner_smul_left, ← div_eq_inv_mul]
      exact (div_le_one hpos).2 (inner_le_height n u hs)
    have hh := hmax _ hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hu, mul_one] at hh
    rw [← one_div] at hh
    exact (div_le_iff₀ hv).2 (by linarith [(div_le_iff₀ hpos).1 hh])
  · refine ⟨‖v‖⁻¹ • v, norm_inv_smul v hv.ne', (height_le_iff _ _ _).2 ?_⟩
    intro s hs
    rw [real_inner_smul_left, one_div]
    simpa using mul_le_mul_of_nonneg_left (hfeas s hs) (inv_nonneg.mpr hv.le)

private theorem polar_row {n : Fin 7} {v s : Space} (h : Polar n v)
    (hs : s ∈ cumulative n) : inner ℝ v s ≤ 1 :=
  h s ((mem_cumulative n s).2 hs)

private theorem polar_five_bound (v : Space) (hv : Polar 5 v) : ‖v‖ ^ 2 ≤ 7 := by
  let x := v 0
  let y := v 1
  let z := v 2
  have hx₁ := polar_row (n := 5) hv (s := point 1 0 0) (by simp [cumulative, arrivals])
  have hx₂ := polar_row (n := 5) hv (s := point (-1) 0 0) (by simp [cumulative, arrivals])
  have hy₁ := polar_row (n := 5) hv (s := point 0 1 0) (by simp [cumulative, arrivals])
  have hy₂ := polar_row (n := 5) hv (s := point 0 (-1) 0) (by simp [cumulative, arrivals])
  have hz₁ := polar_row (n := 5) hv (s := north) (by simp [cumulative, arrivals])
  have hz₂ := polar_row (n := 5) hv (s := point 0 (-a) (-a)) (by simp [cumulative, arrivals])
  have hxy₁ := polar_row (n := 5) hv (s := point a a 0) (by simp [cumulative, arrivals])
  have hxy₂ := polar_row (n := 5) hv (s := point (-a) a 0) (by simp [cumulative, arrivals])
  norm_num [inner_eq, north] at hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ hxy₁ hxy₂
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx₁⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy₁⟩
  have hz : -d-y ≤ z := by
    have h := mul_le_mul_of_nonneg_right hz₂ d_pos.le
    nlinarith only [h, congrArg (fun t : ℝ => t*y) a_mul_d,
      congrArg (fun t : ℝ => t*z) a_mul_d]
  -- For y near -1 the upper face z = 1 gives the larger absolute bound.
  rw [norm_sq]
  change x^2 + y^2 + z^2 ≤ 7
  have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx2 hy2
  by_cases hy0 : y ≤ 0
  · have hz'' : |z| ≤ d := abs_le.mpr ⟨by linarith, by linarith only [hz₁, d_lower]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hz'' 2
    rw [sq_abs, d_sq] at h
    linarith
  have hz'' : |z| ≤ d+y := abs_le.mpr
    ⟨by linarith, by linarith only [hz₁, d_lower, hy0]⟩
  have hzs := pow_le_pow_left₀ (abs_nonneg _) hz'' 2
  rw [sq_abs] at hzs
  by_cases hyb : y ≤ b
  · have hb : 0 ≤ b := by unfold b; linarith only [d_lower]
    have hyb2 := pow_le_pow_left₀ (le_of_not_ge hy0) hyb 2
    have hdys := pow_le_pow_left₀ ((abs_nonneg z).trans hz'')
      (show d+y ≤ d+b by linarith only [hyb]) 2
    unfold b at hyb2 hdys
    nlinarith only [hx2, hyb2, hdys, hzs, d_sq, d_lower, mul_le_mul_of_nonneg_left hyb d_pos.le]
  · have hxy : |x| ≤ d-y := by
      apply abs_le.mpr
      have h₁ := mul_le_mul_of_nonneg_right hxy₁ d_pos.le
      have h₂ := mul_le_mul_of_nonneg_right hxy₂ d_pos.le
      have he₁ := congrArg (fun t : ℝ => t*x) a_mul_d
      have he₂ := congrArg (fun t : ℝ => t*y) a_mul_d
      constructor <;> nlinarith only [h₁, h₂, he₁, he₂]
    have hxs := pow_le_pow_left₀ (abs_nonneg _) hxy 2
    rw [sq_abs] at hxs
    nlinarith only [hxs, hzs, hy2, d_sq]

private theorem polar_six_bound (v : Space) (hv : Polar 6 v) : ‖v‖ ^ 2 ≤ 5 - 2*d := by
  let x := v 0
  let y := v 1
  let z := v 2
  have hx₁ := polar_row (n := 6) hv (s := point 1 0 0) (by simp [cumulative, arrivals])
  have hx₂ := polar_row (n := 6) hv (s := point (-1) 0 0) (by simp [cumulative, arrivals])
  have hy₁ := polar_row (n := 6) hv (s := point 0 1 0) (by simp [cumulative, arrivals])
  have hy₂ := polar_row (n := 6) hv (s := point 0 (-1) 0) (by simp [cumulative, arrivals])
  have hz₁ := polar_row (n := 6) hv (s := north) (by simp [cumulative, arrivals])
  have hz₂ := polar_row (n := 6) hv (s := point 0 0 (-1)) (by simp [cumulative, arrivals])
  have h₁ := polar_row (n := 6) hv (s := point a a 0) (by simp [cumulative, arrivals])
  have h₂ := polar_row (n := 6) hv (s := point (-a) a 0) (by simp [cumulative, arrivals])
  have h₃ := polar_row (n := 6) hv (s := point a (-a) 0) (by simp [cumulative, arrivals])
  have h₄ := polar_row (n := 6) hv (s := point (-a) (-a) 0) (by simp [cumulative, arrivals])
  norm_num [inner_eq, north] at hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ h₁ h₂ h₃ h₄
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx₁⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by linarith, hy₁⟩
  have hz : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz₁⟩
  have hxy : |x| + |y| ≤ d := by
    have he₁ := congrArg (fun t : ℝ => t*x) a_mul_d
    have he₂ := congrArg (fun t : ℝ => t*y) a_mul_d
    rcases le_total 0 x with hxp | hxn <;> rcases le_total 0 y with hyp | hyn
    · rw [abs_of_nonneg hxp, abs_of_nonneg hyp]
      nlinarith only [mul_le_mul_of_nonneg_right h₁ d_pos.le, he₁, he₂]
    · rw [abs_of_nonneg hxp, abs_of_nonpos hyn]
      nlinarith only [mul_le_mul_of_nonneg_right h₃ d_pos.le, he₁, he₂]
    · rw [abs_of_nonpos hxn, abs_of_nonneg hyp]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ d_pos.le, he₁, he₂]
    · rw [abs_of_nonpos hxn, abs_of_nonpos hyn]
      nlinarith only [mul_le_mul_of_nonneg_right h₄ d_pos.le, he₁, he₂]
  have endpoint_bound (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hp₁ : p ≤ 1) (hqp : q ≤ p) (hpq : p+q ≤ d) :
      p^2 + q^2 ≤ 4 - 2*d := by
    by_cases h : p ≤ a
    · have ha : a^2 = 1/2 := by unfold a; nlinarith only [d_sq]
      have hq₂ := pow_le_pow_left₀ hq (hqp.trans h) 2
      have hp₂ := pow_le_pow_left₀ hp h 2
      linarith only [ha, hq₂, hp₂, d_upper]
    · have hq₂ := pow_le_pow_left₀ hq (by linarith : q ≤ d-p) 2
      have hfactor := mul_nonneg (sub_nonneg.mpr hp₁)
        (show 0 ≤ p+1-d by linarith only [h, two_a, d_upper])
      nlinarith only [hq₂, hfactor, d_sq]
  have hxy₂ : |x|^2 + |y|^2 ≤ 4-2*d := by
    rcases le_total |y| |x| with h | h
    · exact endpoint_bound _ _ (abs_nonneg _) (abs_nonneg _) hx h hxy
    · rw [add_comm]
      exact endpoint_bound _ _ (abs_nonneg _) (abs_nonneg _) hy h (by linarith)
  have hzsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs, sq_abs] at hxy₂
  rw [sq_abs] at hzsq
  rw [norm_sq]
  change x^2 + y^2 + z^2 ≤ 5 - 2*d
  linarith

private theorem margin_five : margin 5 = 1 / Real.sqrt 7 := by
  let v := point b 1 (-1-d)
  have hv : ‖v‖ ^ 2 = 7 := by dsimp only [v]; rw [norm_point]; unfold b; nlinarith only [d_sq]
  rw [← early_norm _ _ hv]
  apply polar_certificate _ _ (by nlinarith only [hv, norm_nonneg v])
  · intro w hw
    nlinarith only [polar_five_bound w hw, hv, norm_nonneg w, norm_nonneg v]
  · intro s hs
    rw [show 5 = (5 : Fin 7).val from rfl, mem_cumulative] at hs
    norm_num [cumulative, arrivals, north] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [v, north, inner_eq, b] <;>
      nlinarith only [two_a, a_mul_d, d_lower, d_upper]

private theorem margin_six : margin 6 = 1 / Real.sqrt (5 - 2*d) := by
  let v := point (-1) b (-1)
  have hv : ‖v‖ ^ 2 = 5 - 2*d := by dsimp only [v]; rw [norm_point]; unfold b; nlinarith only [d_sq]
  rw [← early_norm _ _ hv]
  apply polar_certificate _ _ (by nlinarith only [hv, norm_nonneg v, d_upper])
  · intro w hw
    nlinarith only [polar_six_bound w hw, hv, norm_nonneg w, norm_nonneg v]
  · intro s hs
    rw [show 6 = (6 : Fin 7).val from rfl, mem_cumulative] at hs
    norm_num [cumulative, arrivals, north] at hs
    rcases hs with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [v, north, inner_eq, b] <;>
      nlinarith only [two_a, a_mul_d, d_lower, d_upper]

/-- Exact signed support margins for budgets zero through six. -/
theorem exact_margins (n : Fin 7) :
    margin n = ![-1, -1 / Real.sqrt 2, -1 / Real.sqrt (5-2*d), -1 / Real.sqrt (5+2*d),
      0, 1 / Real.sqrt 7, 1 / Real.sqrt (5-2*d)] n := by
  fin_cases n
  · exact margin_zero
  · exact margin_one
  · exact margin_two
  · exact margin_three
  · exact margin_four
  · exact margin_five
  · exact margin_six

/-- The origin first belongs to the hull at four letters and to its ambient interior at five. -/
theorem wrapping_thresholds (n : ℕ) :
    ((0 : Space) ∈ hull n ↔ 4 ≤ n) ∧ ((0 : Space) ∈ interior (hull n) ↔ 5 ≤ n) := by
  have origin_iff (k : ℕ) : (0 : Space) ∈ hull k ↔ 0 ≤ margin k := by
    simpa [closedBall_zero] using closedBall_subset_hull k 0 le_rfl
  have interior_iff (k : ℕ) : (0 : Space) ∈ interior (hull k) ↔ 0 < margin k := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    constructor
    · rintro ⟨r, hr, h⟩
      have hsub := (closedBall_subset_hull k (r/2) (by positivity)).1
        ((closedBall_subset_ball (by linarith : r/2 < r)).trans h)
      linarith
    · intro h
      exact ⟨margin k, h, ball_subset_closedBall.trans ((closedBall_subset_hull _ _ h.le).2 le_rfl)⟩
  have hm : Monotone hull := fun _ _ h => convexHull_mono (orbit_mono h)
  have h₃ : (0 : Space) ∉ hull 3 := by
    rw [origin_iff, margin_three]
    exact not_le.mpr (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
  have h₄ : (0 : Space) ∈ hull 4 := by rw [origin_iff, margin_four]
  have hi₄ : (0 : Space) ∉ interior (hull 4) := by rw [interior_iff, margin_four]; exact lt_irrefl _
  have hi₅ : (0 : Space) ∈ interior (hull 5) := by rw [interior_iff, margin_five]; positivity
  constructor
  · constructor
    · intro hn
      by_contra! h
      exact h₃ (hm (by omega : n ≤ 3) hn)
    · intro h
      exact hm h h₄
  · constructor
    · intro hn
      by_contra! h
      exact hi₄ (interior_mono (hm (by omega : n ≤ 4)) hn)
    · intro h
      exact interior_mono (hm h) hi₅

end D5.S3.Geometry.FiniteGateOrbit
