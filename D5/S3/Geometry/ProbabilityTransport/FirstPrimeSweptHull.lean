/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeSweptHull
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeSweptHull
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four vertices generate the entire first-prime swept convex hull. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import all D5.S3.Geometry.ProbabilityTransport.ClockOffsetHull
import all D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint generation for the paired responses in the active first-prime window. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull

open Real Set
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (X Y response startVertices sweptVertices upperSupport upper_boundary)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
  (x_pos rate_ray_antitone lowerRay lower_boundary)

noncomputable section

private theorem vertical_mem {P : Set (ℝ × ℝ)} (hP : Convex ℝ P)
    {x low high y : ℝ} (hl : (x, low) ∈ P) (hu : (x, high) ∈ P)
    (hly : low ≤ y) (hyu : y ≤ high) : (x, y) ∈ P := by
  obtain rfl | hgap := (hly.trans hyu).eq_or_lt
  · exact (le_antisymm hly hyu ▸ hl)
  let θ := (y-low)/(high-low)
  have hden : 0 < high-low := sub_pos.mpr hgap
  have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hly) hden.le,
    (div_le_iff₀ hden).2 (by linarith only [hyu])⟩
  have hmem := hP.segment_subset hl hu (lineMap_mem_segment ℝ (x,low) (x,high) hθ)
  have hprod : θ*(high-low) = y-low := div_mul_cancel₀ _ hden.ne'
  have heq : AffineMap.lineMap (x,low) (x,high) θ = (x,y) := by
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1-θ)*x+θ*x = x
      ring
    · change (1-θ)*low+θ*high = y
      linarith only [hprod]
  exact heq ▸ hmem

private theorem fixed_rate_mem {s d t₀ t₁ t : ℝ} (hs : 0 < s) (ht : t ∈ Icc t₀ t₁) :
    response s d t ∈ convexHull ℝ ({0, response s d t₀, response s d t₁} : Set (ℝ × ℝ)) := by
  obtain heq | h01 := (ht.1.trans ht.2).eq_or_lt
  · have he := le_antisymm ht.2 (heq ▸ ht.1)
    subst t
    exact subset_convexHull ℝ _ (by simp)
  let u := s*t₀-log 2
  let v := s*t₁-log 2
  let w := s*t-log 2
  let r := (v-u)/2
  let τ := r+(w-u)
  have huv : 0 < v-u := sub_pos.mpr (sub_lt_sub_right (mul_lt_mul_of_pos_left h01 hs) _)
  have huw : u ≤ w := sub_le_sub_right (mul_le_mul_of_nonneg_left ht.1 hs.le) _
  have hwv : w ≤ v := sub_le_sub_right (mul_le_mul_of_nonneg_left ht.2 hs.le) _
  let α := sinh (v-w)/sinh (v-u)
  let β := sinh (w-u)/sinh (v-u)
  have hden : 0 < sinh (v-u) := sinh_pos_iff.mpr huv
  have hα := sinh_nonneg_iff.mpr (sub_nonneg.mpr hwv)
  have hβ := sinh_nonneg_iff.mpr (sub_nonneg.mpr huw)
  have hsum : α+β ≤ 1 := by
    dsimp only [α,β]
    rw [← add_div]
    apply (div_le_one hden).2
    rw [show v-u = v-w+(w-u) by ring, sinh_add]
    exact add_le_add (le_mul_of_one_le_right hα (one_le_cosh _))
      (le_mul_of_one_le_left hβ (one_le_cosh _))
  have hinterp (q : ℝ) : α*sinh (u+q)+β*sinh (v+q) = sinh (w+q) := by
    have hh := ClockOffsetHull.sinh_interpolation r τ (u-r+q)
    rw [show 3*r-τ = v-w by dsimp only [r,τ]; ring,
      show r+(u-r+q) = u+q by ring,
      show τ-r = w-u by dsimp only [τ]; ring,
      show 3*r+(u-r+q) = v+q by dsimp only [r]; ring,
      show 2*r = v-u by dsimp only [r]; ring,
      show τ+(u-r+q) = w+q by dsimp only [τ]; ring] at hh
    dsimp only [α,β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hh, mul_comm,
      mul_div_cancel_right₀ _ hden.ne']
  refine mem_convexHull_of_exists_fintype ![1-(α+β), α, β]
    ![0, response s d t₀, response s d t₁] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · change (0 : ℝ) ≤ 1-(α+β)
      exact sub_nonneg.mpr hsum
    · exact div_nonneg hα hden.le
    · exact div_nonneg hβ hden.le
  · simp [Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, smul_zero, zero_add]
    apply Prod.ext
    · change α*sinh u+β*sinh v = sinh w
      simpa only [add_zero] using hinterp 0
    · change α*sinh (s*(t₀+d)-log 2)+β*sinh (s*(t₁+d)-log 2) = sinh (s*(t+d)-log 2)
      have hshift (z : ℝ) : s*z-log 2+s*d = s*(z+d)-log 2 := by ring
      simpa only [u,v,w,hshift] using hinterp (s*d)

private theorem time_ratio_le {s d t₀ t : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hlo : log 2 < s*t₀) (ht : t₀ ≤ t) : Y s d t/X s t ≤ Y s d t₀/X s t₀ := by
  have hlo' := hlo.trans_le (mul_le_mul_of_nonneg_left ht hs.le)
  have h := ClockReadoutBox.slope_anti (s*d) (mul_pos hs hd)
    (show s*t₀-log 2 ∈ Ioi 0 from sub_pos.mpr hlo)
    (show s*t-log 2 ∈ Ioi 0 from sub_pos.mpr hlo')
    (sub_le_sub_right (mul_le_mul_of_nonneg_left ht hs.le) _)
  have hshift (v : ℝ) : s*v-log 2+s*d = s*(v+d)-log 2 := by ring
  simpa only [ClockReadoutBox.responseRatio, hshift, X, Y] using h

/-- The convex hull of the dormant zero and the three paired endpoint responses. -/
@[expose] public def endpointHull (a b d t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ ({0, response a d t₀, response b d t₀, response b d t₁} : Set (ℝ × ℝ))

/-- Four responses generate the entire swept convex hull in the strict first-prime window. -/
public theorem endpoint_hull {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a*t₀) (hhi : b*(t₁+d) < log 3)
    (haS : a ∈ rates) (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    convexHull ℝ (sweptVertices rates d t₀ t₁) = endpointHull a b d t₀ t₁ := by
  let A := response a d t₀
  let B := response b d t₀
  let F := response b d t₁
  let V : Set (ℝ × ℝ) := {0,A,B,F}
  let P := convexHull ℝ V
  let L := lowerRay b d t₁
  have hP := convex_convexHull ℝ V
  have hstarts : startVertices a b d t₀ ⊆ V := by
    simp [startVertices,V,A,B,insert_subset_iff]
  have hstartHull := convexHull_mono (𝕜 := ℝ) hstarts
  have hfast : ({0,B,F} : Set (ℝ × ℝ)) ⊆ V := by
    simp [V, insert_subset_iff]
  have hfastHull := convexHull_mono (𝕜 := ℝ) hfast
  have h0V : 0 ∈ V := by simp [V]
  have hAV : A ∈ V := by simp [V]
  have hFV : F ∈ V := by simp [V]
  have h0k : (0 : ℝ × ℝ) ∈ sweptVertices rates d t₀ t₁ := mem_insert 0 _
  have htL : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl,h01⟩
  have htR : t₁ ∈ Icc t₀ t₁ := ⟨h01,le_rfl⟩
  have hAk : A ∈ sweptVertices rates d t₀ t₁ := mem_insert_of_mem _ ⟨a,haS,t₀,htL,rfl⟩
  have hBk : B ∈ sweptVertices rates d t₀ t₁ := mem_insert_of_mem _ ⟨b,hbS,t₀,htL,rfl⟩
  have hFk : F ∈ sweptVertices rates d t₀ t₁ := mem_insert_of_mem _ ⟨b,hbS,t₁,htR,rfl⟩
  apply le_antisymm
  · apply convexHull_min _ hP
    intro p hp
    rcases hp with rfl | ⟨s,hs,t,ht,rfl⟩
    · exact subset_convexHull ℝ V h0V
    have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have ha : 0 < a := pos_of_mul_pos_left (hlog.trans hlo) ht₀.le
    have hle := (hS hbS).1
    have hb := ha.trans_le hle
    have hsb := hS hs
    obtain heq | hab := hle.eq_or_lt
    · have hsb' : b ≤ s := heq ▸ hsb.1
      obtain rfl := le_antisymm hsb.2 hsb'
      exact hfastHull (fixed_rate_mem (d := d) hb ht)
    have hk : response s d t ∈ convexHull ℝ (sweptVertices rates d t₀ t₁) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ ⟨s,hs,t,ht,rfl⟩)
    have hl := lower_boundary hd ht₀ h01 hlo hhi.le hbS hS
    obtain ⟨hx,hlow⟩ := hl.2.1 _ hk
    have hlowP : (X s t,L (X s t)) ∈ P :=
      segment_subset_convexHull h0V hFV (hl.2.2 _ hx).1
    have hspos := ha.trans_le hsb.1
    by_cases hxA : X s t ≤ A.1
    · let m := A.2/A.1
      have hAx : 0 < A.1 := x_pos hlo
      have hAxS : log 2 < s*t₀ := hlo.trans_le (mul_le_mul_of_nonneg_right hsb.1 ht₀.le)
      have hXst : 0 < X s t := x_pos (hAxS.trans_le (mul_le_mul_of_nonneg_left ht.1 hspos.le))
      have htcap : t₀+d ≤ t₁+d := by linarith only [h01]
      have hcap := (mul_le_mul_of_nonneg_left htcap hb.le).trans hhi.le
      have hrate := (rate_ray_antitone ht₀ hd hlo hcap).antitoneOn ⟨le_rfl,hab.le⟩ hsb hsb.1
      have htime := time_ratio_le hspos hd hAxS ht.1
      have hup : Y s d t ≤ m*X s t := (div_le_iff₀ hXst).mp (htime.trans hrate)
      let θ := X s t/A.1
      have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg hx.1 hAx.le, (div_le_iff₀ hAx).2 (by simpa using hxA)⟩
      have hseg := segment_subset_convexHull (𝕜 := ℝ) h0V hAV
        (lineMap_mem_segment ℝ (0 : ℝ × ℝ) A hθ)
      have hθx : θ*A.1 = X s t := div_mul_cancel₀ _ hAx.ne'
      have he : AffineMap.lineMap (0 : ℝ × ℝ) A θ = (X s t,m*X s t) := by
        rw [AffineMap.lineMap_apply_module]
        apply Prod.ext
        · change (1-θ)*0+θ*A.1 = X s t
          simpa using hθx
        · change (1-θ)*0+θ*A.2 = m*X s t
          simp only [mul_zero, zero_add, m, θ]
          ring
      exact vertical_mem hP hlowP (he ▸ hseg) hlow hup
    · by_cases hxB : X s t ≤ B.1
      · have hu := upper_boundary hab hd ht₀ h01 hlo hhi haS hbS hS
        have hmem := (hu.2.2.2 (X s t) ⟨(lt_of_not_ge hxA).le,hxB⟩).2
        exact vertical_mem hP hlowP (hstartHull hmem) hlow (hu.2.2.1 _ hk)
      · let r := s*t/b
        have hr : b*r = s*t := by rw [mul_comm]; exact div_mul_cancel₀ _ hb.ne'
        have hBst : b*t₀ ≤ s*t := by
          have h : b*t₀-log 2 ≤ s*t-log 2 :=
            sinh_strictMono.le_iff_le.mp (lt_of_not_ge hxB).le
          linarith only [h]
        have hsF : s*t ≤ b*t₁ := by
          have h : s*t-log 2 ≤ b*t₁-log 2 := sinh_strictMono.le_iff_le.mp hx.2
          linarith only [h]
        have hrange : r ∈ Icc t₀ t₁ := ⟨(le_div_iff₀ hb).2 (by simpa [mul_comm] using hBst),
          (div_le_iff₀ hb).2 (by simpa [mul_comm] using hsF)⟩
        have hx_eq : X b r = X s t := by simp only [X,hr]
        have hy_le : Y s d t ≤ Y b d r := by
          apply sinh_strictMono.monotone
          have hmul := mul_le_mul_of_nonneg_right hsb.2 hd.le
          nlinarith only [hmul,hr]
        have hfastPoint := hfastHull (fixed_rate_mem (d := d) hb hrange)
        have hhiP : (X s t,Y b d r) ∈ P := by
          change (X b r,Y b d r) ∈ P at hfastPoint
          simpa only [hx_eq] using hfastPoint
        exact vertical_mem hP hlowP hhiP hlow hy_le
  · apply convexHull_mono
    simpa only [V, insert_subset_iff, singleton_subset_iff] using ⟨h0k,hAk,hBk,hFk⟩

end
end D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
