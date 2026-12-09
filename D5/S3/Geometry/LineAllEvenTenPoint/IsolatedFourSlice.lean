/- GID: D5/S3/Geometry/LineAllEvenTenPoint/IsolatedFourSlice
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Isolated Four Slice). -/
import D5.S3.Geometry.LineAllEvenTenPoint.IsolatedFourSlicePlanar

/-! Restricting line-all-even from a spatial configuration to its sole active
score fiber, and excluding a marked four-point quotient fiber. -/

namespace LineAllEven42059.Sweep.RealSweep

open scoped Classical BigOperators

private theorem projection_eq_along_scaled {V : Type*} [AddCommGroup V] [Module ℝ V]
    {w a b : V} {c : ℝ} (hc : c ≠ 0) :
    directionProjection (c • w) a = directionProjection (c • w) b ↔
      directionProjection w a = directionProjection w b := by
  simp only [directionProjection_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t * c, by rw [mul_smul, ← ht]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t / c, by rw [← mul_smul, div_mul_cancel₀ _ hc, ht]⟩

private theorem projection_eq_vertical {a b : ℝ × ℝ} :
    directionProjection ((0, 1) : ℝ × ℝ) a = directionProjection ((0, 1) : ℝ × ℝ) b ↔
      a.1 = b.1 := by
  rw [directionProjection_eq_iff]
  constructor
  · rintro ⟨t, ht⟩
    have h := congrArg Prod.fst ht
    change b.1 - a.1 = t * 0 at h
    rw [mul_zero, sub_eq_zero] at h
    exact h.symm
  · intro h
    refine ⟨b.2 - a.2, Prod.ext ?_ ?_⟩
    · change b.1 - a.1 = (b.2 - a.2) * 0
      rw [h, sub_self, mul_zero]
    · change b.2 - a.2 = (b.2 - a.2) * 1
      rw [mul_one]

private theorem projection_eq_nonvertical {a b : ℝ × ℝ} {t : ℝ} :
    directionProjection ((1, t) : ℝ × ℝ) a = directionProjection ((1, t) : ℝ × ℝ) b ↔
      a.2 - t * a.1 = b.2 - t * b.1 :=
  directionProjection_eq_iff.trans
    (score_eq_iff_direction (e := LinearEquiv.refl ℝ (ℝ × ℝ))).symm

section Spatial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- In the isolated score fiber, the spatial loss along a nonvertical
direction with base coordinates `(1,s)` equals the loss of its height score. -/
theorem isolatedScoreFiber_loss {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s t l : ℝ} {w : V} (hw : baseCoordinates e w = (1, s)) (ht : height w = t)
    (hIso : activeBaseScores S e s = {l}) :
    scoreDeficit S (baseScore e s) (spatialLiftScore e height t) l =
      S.card - (S.image (directionProjection w)).card := by
  simpa only [hIso, Finset.sum_singleton] using
    sum_active_spatialLiftDeficit S e height hh hw ht

/-- If the only occupied quotient line with more than one base point is the
score-`l` line, then the planar slice over it inherits projection parity.
The vertical direction counts its occupied base points. The other directions
use the spatial deficit concentrated on this slice. -/
theorem lineAllEven_isolatedScoreFiber {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (height : V →ₗ[ℝ] ℝ) (hh : height d = 1)
    {s l : ℝ} (hEven : Even S.card) (hLines : LineAllEven S)
    (hIso : activeBaseScores S e s = {l})
    (hSlice : Even (scoreFiber S (baseScore e s) l).card)
    (hBase : Even ((scoreFiber S (baseScore e s) l).image (directionProjection d)).card) :
    LineAllEven ((scoreFiber S (baseScore e s) l).image
      (fun a => ((baseCoordinates e a).1, height a))) := by
  let T := scoreFiber S (baseScore e s) l
  let xy : V → ℝ × ℝ := fun a => ((baseCoordinates e a).1, height a)
  let J := T.image xy
  change LineAllEven J
  intro w hw
  by_cases hw₁ : w.1 = 0
  · have hw₂ : w.2 ≠ 0 := fun he => hw (Prod.ext hw₁ he)
    have hwscale : w = w.2 • ((0, 1) : ℝ × ℝ) := Prod.ext
      (by change w.1 = w.2 * 0; rw [hw₁, mul_zero])
      (by change w.2 = w.2 * 1; rw [mul_one])
    have hc : (J.image (directionProjection w)).card = (J.image Prod.fst).card := by
      apply slice_card_images_eq_of_same_fibers
      intro a _ b _
      rw [hwscale, projection_eq_along_scaled hw₂, projection_eq_vertical]
    have hc' : (J.image Prod.fst).card = (T.image (directionProjection d)).card := by
      rw [Finset.image_image]
      apply slice_card_images_eq_of_same_fibers
      intro a ha b hb
      change (baseCoordinates e a).1 = (baseCoordinates e b).1 ↔ _
      constructor
      · intro hx
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hs := ha'.trans hb'.symm
        change (baseCoordinates e a).2 - s * (baseCoordinates e a).1 =
          (baseCoordinates e b).2 - s * (baseCoordinates e b).1 at hs
        rw [hx, sub_left_inj] at hs
        exact e.injective (Prod.ext hx hs)
      · intro h
        exact congrArg (fun q => (e q).1) h
    rw [hc, hc']
    exact hBase
  · let t := w.2 / w.1
    have hwscale : w = w.1 • ((1, t) : ℝ × ℝ) := Prod.ext
      (by change w.1 = w.1 * 1; rw [mul_one])
      (by change w.2 = w.1 * (w.2 / w.1); rw [mul_comm, div_mul_cancel₀ _ hw₁])
    have hc : (J.image (directionProjection w)).card =
        (T.image (spatialLiftScore e height t)).card := by
      rw [Finset.image_image]
      apply slice_card_images_eq_of_same_fibers
      intro a _ b _
      change directionProjection w (xy a) = directionProjection w (xy b) ↔ _
      rw [hwscale, projection_eq_along_scaled hw₁, projection_eq_nonvertical]
      rfl
    obtain ⟨v, hv, hvt⟩ := exists_spatialLiftDirection e height hh s t
    have hvne : v ≠ 0 := by
      intro he
      subst v
      have h := congrArg Prod.fst hv
      simp at h
    have hLoss := isolatedScoreFiber_loss e height hh hv hvt hIso
    change T.card - (T.image (spatialLiftScore e height t)).card =
      S.card - (S.image (directionProjection v)).card at hLoss
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hLines v hvne
    obtain ⟨c, hcc⟩ := hSlice
    have hle₁ : (T.image (spatialLiftScore e height t)).card ≤ T.card := Finset.card_image_le
    have hle₂ : (S.image (directionProjection v)).card ≤ S.card := Finset.card_image_le
    rw [hc, even_iff_two_dvd]
    refine ⟨(T.image (spatialLiftScore e height t)).card / 2, ?_⟩
    change T.card = c + c at hcc
    omega

private theorem card_isolated_slice_of_mark {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) {s l : ℝ} {m : QuotientPlane d}
    (hFour : ((scoreFiber S (baseScore e s) l).image (directionProjection d)).card = 4)
    (hMark : m ∈ (scoreFiber S (baseScore e s) l).image (directionProjection d))
    (hWeights : ∀ q ∈ (scoreFiber S (baseScore e s) l).image (directionProjection d),
      ((scoreFiber S (baseScore e s) l).filter (fun a => directionProjection d a = q)).card =
        if q = m then 3 else 1) :
    (scoreFiber S (baseScore e s) l).card = 6 := by
  let T := scoreFiber S (baseScore e s) l
  let Q := T.image (directionProjection d)
  have hsum : T.card = ∑ q ∈ Q, (if q = m then 3 else 1 : ℕ) := by
    rw [Finset.card_eq_sum_card_image (directionProjection d) T]
    exact Finset.sum_congr rfl hWeights
  have hrest : ∑ q ∈ Q.erase m, (if q = m then 3 else 1 : ℕ) = (Q.erase m).card := by
    calc
      _ = ∑ _q ∈ Q.erase m, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [ite_eq_right (Finset.ne_of_mem_erase hq)]
      _ = _ := by simp
  rw [← Finset.sum_erase_add _ _ hMark, hrest, ite_eq_left rfl,
    Finset.card_erase_of_mem hMark] at hsum
  change Q.card = 4 at hFour
  rw [hFour] at hsum
  exact hsum

/-- An isolated four-point score block cannot contain the marked triple of
an even-sized line-all-even spatial configuration. The weights in this score
fiber must be three over the mark and one over each other quotient point. -/
theorem isolatedMarkedFour_impossible {S : Finset V} {d : V}
    (e : QuotientPlane d ≃ₗ[ℝ] ℝ × ℝ) (hd : d ≠ 0)
    {s l : ℝ} {m : QuotientPlane d} (hEven : Even S.card) (hLines : LineAllEven S)
    (hIso : activeBaseScores S e s = {l})
    (hFour : ((scoreFiber S (baseScore e s) l).image (directionProjection d)).card = 4)
    (hMark : m ∈ (scoreFiber S (baseScore e s) l).image (directionProjection d))
    (hWeights : ∀ q ∈ (scoreFiber S (baseScore e s) l).image (directionProjection d),
      ((scoreFiber S (baseScore e s) l).filter (fun a => directionProjection d a = q)).card =
        if q = m then 3 else 1) : False := by
  obtain ⟨height, hh⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  have hSlice := card_isolated_slice_of_mark e hFour hMark hWeights
  let T := scoreFiber S (baseScore e s) l
  let xy : V → ℝ × ℝ := fun a => ((baseCoordinates e a).1, height a)
  have hInj : Set.InjOn xy (T : Set V) := by
    intro a ha b hb he
    have hx := congrArg Prod.fst he
    have hz := congrArg Prod.snd he
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have hs := ha'.trans hb'.symm
    change (baseCoordinates e a).2 - s * (baseCoordinates e a).1 =
      (baseCoordinates e b).2 - s * (baseCoordinates e b).1 at hs
    change (baseCoordinates e a).1 = (baseCoordinates e b).1 at hx
    rw [hx, sub_left_inj] at hs
    exact eq_of_baseCoordinates_eq_height_eq e height hh (Prod.ext hx hs) hz
  have hJ : (T.image xy).card = 6 := (Finset.card_image_of_injOn hInj).trans hSlice
  apply sixPoint_planar_not_lineAllEven (by simp [Module.finrank_prod, Module.finrank_self]) hJ
  exact lineAllEven_isolatedScoreFiber e height hh hEven hLines hIso
    (hSlice ▸ (show Even 6 from ⟨3, rfl⟩))
    (hFour ▸ (show Even 4 from ⟨2, rfl⟩))

end Spatial

end LineAllEven42059.Sweep.RealSweep

#check LineAllEven42059.Sweep.RealSweep.isolatedMarkedFour_impossible
#print axioms LineAllEven42059.Sweep.RealSweep.isolatedScoreFiber_loss
#print axioms LineAllEven42059.Sweep.RealSweep.lineAllEven_isolatedScoreFiber
#print axioms LineAllEven42059.Sweep.RealSweep.isolatedMarkedFour_impossible
