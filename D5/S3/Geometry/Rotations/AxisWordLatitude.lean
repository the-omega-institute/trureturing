/- GID: D5/S3/Geometry/Rotations/AxisWordLatitude
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/AxisWordLatitude
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality]
   utility: none
   digest: Exact latitude bands for prescribed chronological words in the full axis circles. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import D5.S3.Geometry.TwoAxisFiniteRotation
import D5.S3.QuadraticForms.CycleRankThreePsdCompletion

/-! Reachability for prescribed words and sharp spherical latitude bounds. -/

noncomputable section

open Real Set InnerProductGeometry
open scoped InnerProductSpace

namespace D5.S3.Geometry.Rotations.AxisWordLatitude

open D5.S3.Geometry.TwoAxisFiniteRotation (Space Orthogonal axisCircle)
-- The helpers retain the declaration identities pinned by their frozen modules.
open private equal_latitude from D5.S3.Geometry.TwoAxisFiniteRotation
open private insert_triangle from D5.S3.QuadraticForms.CycleRankThreePsdCompletion

/-- Each slot applies an actual orthogonal map in its assigned circle. -/
def Reachable : List Space → Space → Space → Prop
  | [], x, y => y = x
  | a :: rest, x, y => ∃ R : Orthogonal, R ∈ axisCircle a ∧ Reachable rest (R x) y

/-- The initial colatitude followed by the successive axis separations. -/
def links (x : Space) : List Space → List ℝ
  | [] => []
  | a :: rest => angle x a :: links a rest

/-- Update the lower and upper colatitudes at the next axis. -/
def advance (band : ℝ × ℝ) (δ : ℝ) : ℝ × ℝ :=
  (max 0 (max (band.1 - δ) (δ - band.2)),
   min π (min (band.2 + δ) (2 * π - band.1 - δ)))

/-- Starting at zero gives a singleton at the first side, then the interval recurrence. -/
def latitudeBand (sides : List ℝ) : ℝ × ℝ :=
  sides.foldl advance (0, 0)

/-- Fold each link to its acute representative, then reflect the band for odd parity. -/
def foldedBand (sides : List ℝ) : ℝ × ℝ :=
  let short := sides.map (fun s => min s (π - s))
  let S := short.sum
  let M := short.foldl max 0
  let A := max 0 (2 * M - S)
  let B := min π S
  if Odd (sides.countP (fun s => decide (π / 2 < s))) then (π - B, π - A) else (A, B)

private theorem reachable_snoc (axes : List Space) (x a y : Space) :
    Reachable (axes ++ [a]) x y ↔
      ∃ z : Space, Reachable axes x z ∧ ∃ R : Orthogonal, R ∈ axisCircle a ∧ R z = y := by
  induction axes generalizing x with
  | nil =>
    simp only [List.nil_append, Reachable]
    constructor
    · rintro ⟨R, hR, h⟩
      exact ⟨x, rfl, R, hR, h.symm⟩
    · rintro ⟨z, rfl, R, hR, h⟩
      exact ⟨R, hR, h.symm⟩
  | cons b rest ih =>
    simp only [List.cons_append, Reachable, ih]
    constructor
    · rintro ⟨T, hT, z, hz, R, hR, he⟩
      exact ⟨z, ⟨T, hT, hz⟩, R, hR, he⟩
    · rintro ⟨z, ⟨T, hT, hz⟩, R, hR, he⟩
      exact ⟨T, hT, z, hz, R, hR, he⟩

private theorem links_snoc (x a : Space) (axes : List Space) :
    links x (axes ++ [a]) = links x axes ++ [angle (axes.getLastD x) a] := by
  induction axes generalizing x with
  | nil => rfl
  | cons b rest ih =>
    simpa only [List.cons_append, links, List.getLastD_cons] using
      congrArg (List.cons (angle x b)) (ih b)

private theorem orbit_iff {a z y : Space} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    (∃ R : Orthogonal, R ∈ axisCircle a ∧ R z = y) ↔ angle a z = angle a y := by
  constructor
  · rintro ⟨R, hR, rfl⟩
    have hfix : R a = a := hR.2
    have hm : angle (R a) (R z) = angle a z := R.toLinearIsometry.angle_map a z
    exact (by simpa only [hfix] using hm.symm)
  · intro h
    apply equal_latitude a z y (hz.trans hy.symm)
    rw [inner_eq_cos_angle_of_norm_eq_one ha hz, inner_eq_cos_angle_of_norm_eq_one ha hy, h]

private theorem angle_mem (a b : Space) : angle a b ∈ Icc 0 π :=
  ⟨angle_nonneg a b, angle_le_pi a b⟩

private theorem angle_eq_on_Icc {r s : ℝ} (hr : r ∈ Icc 0 π) (hs : s ∈ Icc 0 π)
    (h : cos r = cos s) : r = s :=
  injOn_cos hr hs h

private theorem triangle_iff {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {r t : ℝ} (hr : r ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    (∃ z : Space, ‖z‖ = 1 ∧ angle a z = r ∧ angle b z = t) ↔
      |r - t| ≤ angle a b ∧ angle a b ≤ r + t ∧ angle a b + r + t ≤ 2 * π := by
  constructor
  · rintro ⟨z, _, rfl, rfl⟩
    have h₁ := angle_le_angle_add_angle a b z
    have h₂ := angle_le_angle_add_angle b a z
    have h₃ := angle_le_angle_add_angle a z b
    have h₄ := angle_le_angle_add_angle a (-z) b
    rw [angle_comm b a] at h₂
    rw [angle_comm z b] at h₃
    rw [angle_neg_right, angle_neg_left, angle_comm z b] at h₄
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, h₃, by linarith⟩
  · rintro ⟨habs, hadd, hper⟩
    obtain ⟨z, hzz, haz, hzb⟩ := insert_triangle (a := r) (b := t) (c := angle a b) ht
      (abs_le.mpr ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩)
      (by linarith [abs_le.mp habs]) (by linarith) a b
      (inner_self_eq_one_of_norm_eq_one ha) (inner_self_eq_one_of_norm_eq_one hb)
      (inner_eq_cos_angle_of_norm_eq_one ha hb)
    have hz : ‖z‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hzz
      nlinarith [norm_nonneg z]
    refine ⟨z, hz, angle_eq_on_Icc (angle_mem a z) hr ?_, angle_eq_on_Icc (angle_mem b z) ht ?_⟩
    · rwa [← inner_eq_cos_angle_of_norm_eq_one ha hz]
    · rwa [← inner_eq_cos_angle_of_norm_eq_one hb hz, real_inner_comm]

private theorem advance_mem_iff {L U d t : ℝ} (hLU : L ≤ U)
    (hd : d ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :
    t ∈ Icc (advance (L, U) d).1 (advance (L, U) d).2 ↔
      ∃ r ∈ Icc L U, |r - t| ≤ d ∧ d ≤ r + t ∧ d + r + t ≤ 2 * π := by
  simp only [advance, mem_Icc, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨_, hLd, hdU⟩, _, hUd, hper⟩
    have hd0 := hd.1
    have hdπ := hd.2
    have ht0 := ht.1
    have htπ := ht.2
    refine ⟨max L (max (d - t) (t - d)), ⟨le_max_left .., ?_⟩, ?_⟩
    · exact max_le hLU (max_le (by linarith) (by linarith))
    have hdt := le_trans (le_max_left (d - t) (t - d)) (le_max_right L _)
    have htd := le_trans (le_max_right (d - t) (t - d)) (le_max_right L _)
    have hupper : max L (max (d - t) (t - d)) ≤ d + t :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    have hsum : max L (max (d - t) (t - d)) ≤ 2 * π - d - t :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨r, ⟨hl, hu⟩, ⟨hr₁, hr₂⟩, hr₃, hr₄⟩
    exact ⟨⟨ht.1, by linarith, by linarith⟩, ht.2, by linarith, by linarith⟩

private theorem reachable_norm {axes : List Space} {x y : Space}
    (hx : ‖x‖ = 1) (h : Reachable axes x y) : ‖y‖ = 1 := by
  induction axes generalizing x with
  | nil => simpa [Reachable] using h ▸ hx
  | cons a axes ih =>
    obtain ⟨R, _, h⟩ := h
    exact ih (by simpa using hx) h

private theorem unit_angle_zero {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = 0 ↔ y = x := by
  constructor
  · intro h
    obtain ⟨_, c, hc, rfl⟩ := angle_eq_zero_iff.mp h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hx, mul_one] at hy
    simp [hy]
  · rintro rfl
    exact angle_self (by intro h; simp [h] at hx)

private theorem band_bounds {sides : List ℝ} (hs : ∀ d ∈ sides, d ∈ Icc 0 π) :
    let B := latitudeBand sides
    0 ≤ B.1 ∧ B.1 ≤ B.2 ∧ B.2 ≤ π := by
  induction sides using List.reverseRecOn with
  | nil => exact ⟨le_rfl, le_rfl, pi_pos.le⟩
  | append_singleton ds d ih =>
    obtain ⟨hl, hlu, hu⟩ := ih (fun b hb => hs b (List.mem_append_left _ hb))
    have hd : d ∈ Icc 0 π := hs d (by simp)
    have hd₀ := hd.1
    have hd₁ := hd.2
    simp only [latitudeBand, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨le_max_left .., ?_, min_le_left ..⟩
    change max 0 (max ((latitudeBand ds).1 - d) (d - (latitudeBand ds).2)) ≤
      min π (min ((latitudeBand ds).2 + d) (2 * π - (latitudeBand ds).1 - d))
    simp only [max_le_iff, le_min_iff]
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

private theorem links_valid (x : Space) (axes : List Space) :
    ∀ d ∈ links x axes, d ∈ Icc 0 π := by
  induction axes generalizing x with
  | nil => simp [links]
  | cons a rest ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact angle_mem x a
    · exact ih a d hd

private theorem last_unit {axes : List Space} {x : Space}
    (hx : ‖x‖ = 1) (ha : ∀ a ∈ axes, ‖a‖ = 1) : ‖axes.getLastD x‖ = 1 := by
  cases axes with
  | nil => exact hx
  | cons a rest => exact ha _ (List.getLast_mem _)

private theorem reachable_band (axes : List Space) (x : Space) (hx : ‖x‖ = 1)
    (ha : ∀ a ∈ axes, ‖a‖ = 1) (y : Space) (hy : ‖y‖ = 1) :
    let B := latitudeBand (links x axes)
    Reachable axes x y ↔ angle (axes.getLastD x) y ∈ Icc B.1 B.2 := by
  induction axes using List.reverseRecOn generalizing y with
  | nil =>
    simpa [Reachable, latitudeBand, links, le_antisymm_iff] using (unit_angle_zero hx hy).symm
  | append_singleton axes b ih =>
    have has : ∀ a ∈ axes, ‖a‖ = 1 := fun a h => ha a (List.mem_append_left _ h)
    have hb := ha b (by simp)
    let a := axes.getLastD x
    have hau : ‖a‖ = 1 := last_unit hx has
    obtain ⟨hl, hlu, hu⟩ := band_bounds (links_valid x axes)
    simp only [links_snoc, latitudeBand, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getLastD_concat]
    have hstep := advance_mem_iff hlu (angle_mem a b) (angle_mem b y)
    simp only [Prod.mk.eta, a, latitudeBand] at hstep
    rw [reachable_snoc, hstep]
    constructor
    · rintro ⟨z, hz, hR⟩
      have hzn := reachable_norm hx hz
      have hr := (ih has z hzn).mp hz
      have ht := (orbit_iff hb hzn hy).mp hR
      exact ⟨angle a z, hr, (triangle_iff hau hb (angle_mem a z) (angle_mem b y)).mp
        ⟨z, hzn, rfl, ht⟩⟩
    · rintro ⟨r, hr, ht⟩
      obtain ⟨z, hzn, haz, hbz⟩ := (triangle_iff hau hb
        ⟨hl.trans hr.1, hr.2.trans hu⟩ (angle_mem b y)).mpr ht
      exact ⟨z, (ih has z hzn).mpr (haz ▸ hr), (orbit_iff hb hzn hy).mpr hbz⟩

private def reflectBand (band : ℝ × ℝ) : ℝ × ℝ := (π - band.2, π - band.1)

private theorem reflect_involutive (band : ℝ × ℝ) :
    reflectBand (reflectBand band) = band := by
  apply Prod.ext <;> simp [reflectBand]

private theorem sub_min_eq (x y z : ℝ) : x - min y z = max (x - y) (x - z) := by
  rcases le_total y z with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

private theorem sub_max_eq (x y z : ℝ) : x - max y z = min (x - y) (x - z) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

private theorem advance_supplement (band : ℝ × ℝ) (d : ℝ) :
    advance band (π - d) = reflectBand (advance band d) := by
  apply Prod.ext
  · change max 0 (max (band.1 - (π - d)) (π - d - band.2)) =
      π - min π (min (band.2 + d) (2 * π - band.1 - d))
    rw [sub_min_eq, sub_min_eq, sub_self, max_comm (π - (band.2 + d))]
    congr 2 <;> ring
  · change min π (min (band.2 + (π - d)) (2 * π - band.1 - (π - d))) =
      π - max 0 (max (band.1 - d) (d - band.2))
    rw [sub_max_eq, sub_max_eq, sub_zero, min_comm (π - (band.1 - d))]
    congr 2 <;> ring

private theorem advance_reflect (band : ℝ × ℝ) (d : ℝ) :
    advance (reflectBand band) d = reflectBand (advance band d) := by
  rw [← advance_supplement]
  apply Prod.ext
  · change max 0 (max (π - band.2 - d) (d - (π - band.1))) =
      max 0 (max (band.1 - (π - d)) (π - d - band.2))
    rw [max_comm (π - band.2 - d)]
    congr 2 <;> ring
  · change min π (min (π - band.1 + d) (2 * π - (π - band.2) - d)) =
      min π (min (band.2 + (π - d)) (2 * π - band.1 - (π - d)))
    rw [min_comm (π - band.1 + d)]
    congr 2 <;> ring

private def shortBand (S M : ℝ) : ℝ × ℝ := (max 0 (2 * M - S), min π S)

private theorem advance_short {S M d : ℝ} (hMS : M ≤ S) (hM : M ≤ π / 2)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ π / 2) :
    advance (shortBand S M) d = shortBand (S + d) (max M d) := by
  have hp := pi_pos
  have hL : max 0 (2 * M - S) ≤ π / 2 := max_le (by linarith) (by linarith)
  have hupper : π ≤ 2 * π - max 0 (2 * M - S) - d := by linarith
  apply Prod.ext
  · change max 0 (max (max 0 (2 * M - S) - d) (d - min π S)) =
      max 0 (2 * max M d - (S + d))
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · change min π (min (min π S + d) (2 * π - max 0 (2 * M - S) - d)) = min π (S + d)
    rw [← min_assoc, min_eq_left ((min_le_left _ _).trans hupper)]
    rcases le_total S π with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, min_eq_left (by linarith : π ≤ π + d),
        min_eq_left (by linarith : π ≤ S + d)]

private theorem short_link_bounds {d : ℝ} (hd : d ∈ Icc 0 π) :
    0 ≤ min d (π - d) ∧ min d (π - d) ≤ π / 2 := by
  refine ⟨le_min hd.1 (by linarith [hd.2]), ?_⟩
  rcases le_total d (π / 2) with h | h
  · exact (min_le_left ..).trans h
  · exact (min_le_right ..).trans (by linarith)

private theorem short_list_bounds {short : List ℝ}
    (hs : ∀ b ∈ short, 0 ≤ b ∧ b ≤ π / 2) :
    short.foldl max 0 ≤ short.sum ∧ short.foldl max 0 ≤ π / 2 := by
  induction short using List.reverseRecOn with
  | nil => exact ⟨le_rfl, by positivity⟩
  | append_singleton bs b ih =>
    obtain ⟨hm, hπ⟩ := ih (fun c hc => hs c (List.mem_append_left _ hc))
    have hb := hs b (by simp)
    have hsum : 0 ≤ bs.sum := List.sum_nonneg (fun c hc => (hs c (List.mem_append_left _ hc)).1)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    exact ⟨max_le (by linarith [hb.1]) (by linarith), max_le hπ hb.2⟩

private theorem band_eq_folded (sides : List ℝ) (hs : ∀ d ∈ sides, d ∈ Icc 0 π) :
    latitudeBand sides = foldedBand sides := by
  induction sides using List.reverseRecOn with
  | nil => simp [latitudeBand, foldedBand, pi_pos.le]
  | append_singleton ds d ih =>
    have hds : ∀ c ∈ ds, c ∈ Icc 0 π := fun c hc => hs c (List.mem_append_left _ hc)
    have hd := hs d (by simp)
    let short := ds.map (fun s => min s (π - s))
    let b := min d (π - d)
    let count := ds.countP (fun s => decide (π / 2 < s))
    obtain ⟨hMS, hM⟩ := short_list_bounds (short := short) (by
      intro c hc
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
      exact short_link_bounds (hds s hs))
    obtain ⟨hb₀, hb₁⟩ := short_link_bounds hd
    have hstep := advance_short hMS hM hb₀ hb₁
    change advance (shortBand short.sum (short.foldl max 0)) b =
      shortBand (short.sum + b) (max (short.foldl max 0) b) at hstep
    have hband : foldedBand ds =
        if Odd count then reflectBand (shortBand short.sum (short.foldl max 0))
        else shortBand short.sum (short.foldl max 0) := rfl
    have hnew : foldedBand (ds ++ [d]) =
        if Odd (count + if π / 2 < d then 1 else 0) then
          reflectBand (shortBand (short.sum + b) (max (short.foldl max 0) b))
        else shortBand (short.sum + b) (max (short.foldl max 0) b) := by
      simp [foldedBand, shortBand, reflectBand, short, b, count, List.foldl_append]
    rw [show latitudeBand (ds ++ [d]) = advance (latitudeBand ds) d by
      simp [latitudeBand, List.foldl_append], ih hds, hband, hnew]
    by_cases hlong : π / 2 < d
    · have hb : b = π - d := min_eq_right (by linarith)
      have he : d = π - b := by rw [hb]; ring
      rw [ite_eq_left hlong, he, advance_supplement]
      by_cases hp : Odd count <;> simp [Nat.odd_add_one, hp, advance_reflect, hstep,
        reflect_involutive]
    · have hb : b = d := min_eq_left (by linarith [le_of_not_gt hlong])
      rw [ite_eq_right hlong, add_zero, ← hb]
      by_cases hp : Odd count <;> simp [hp, advance_reflect, hstep]

/-- The interval recurrence and folded formula give the same exact band. Every
latitude in the band has a reachable unit representative, including either endpoint. -/
theorem prescribed_axis_word (axes : List Space) (x : Space) (hx : ‖x‖ = 1)
    (ha : ∀ a ∈ axes, ‖a‖ = 1) :
    latitudeBand (links x axes) = foldedBand (links x axes) ∧
      (let a := axes.getLastD x
       let band := latitudeBand (links x axes)
       (∀ y : Space, ‖y‖ = 1 → (Reachable axes x y ↔ angle a y ∈ Icc band.1 band.2)) ∧
         (∀ t ∈ Icc band.1 band.2,
           ∃ y : Space, ‖y‖ = 1 ∧ Reachable axes x y ∧ angle a y = t) ∧
         band.1 ≤ band.2) := by
  have hvalid := links_valid x axes
  obtain ⟨hl, hlu, hu⟩ := band_bounds hvalid
  have hau := last_unit hx ha
  refine ⟨band_eq_folded _ hvalid, reachable_band axes x hx ha, ?_, hlu⟩
  intro t ht
  have ht' : t ∈ Icc 0 π := ⟨hl.trans ht.1, ht.2.trans hu⟩
  let a := axes.getLastD x
  change ‖a‖ = 1 at hau
  have haa : angle a a = 0 := angle_self (by intro h; simp [h] at hau)
  obtain ⟨y, hy, hay, _⟩ := (triangle_iff hau hau ht' ht').mpr (by
    rw [haa, sub_self, abs_zero]
    exact ⟨le_rfl, by linarith [ht'.1], by linarith [ht'.2]⟩)
  exact ⟨y, hy, (reachable_band axes x hx ha y hy).mpr (hay.symm ▸ ht), hay⟩

end D5.S3.Geometry.Rotations.AxisWordLatitude
