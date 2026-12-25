/- GID: D5/S3/Combinatorics/Polycubes/FourRowEvenRadius
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourRowEvenRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact zero-or-one loss for up to four rectangular score rows at even radius. -/
import D5.S3.Combinatorics.Polycubes.FourRowVertex
import D5.S3.Combinatorics.Polycubes.FourRowParityFill

/-! Omega original. Halving the mixed box quantizes the optimum at even radius. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FourRowEvenRadius

open Finset Set
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FourRowParityFill
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

/-- Translate the common score offset and halve a vertex of a doubled score box. -/
theorem half_vertex {ι κ : Type*} [Fintype ι]
    (u : ι → ℤ) (a : κ → ι → ℝ) (b : ℤ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun _ => 0) (fun i => 2 * (u i : ℝ))
      a (fun _ => b)).extremePoints ℝ) :
    (fun o => (x o - (if o = none then (b : ℝ) else 0)) / 2) ∈
      (boundedScore (fun _ => 0) (fun i => u i) a (fun _ => 0)).extremePoints ℝ := by
  classical
  let T : Option ι → ℝ := fun o => if o = none then b else 0
  let f : (Option ι → ℝ) →ᵃ[ℝ] (Option ι → ℝ) := AffineMap.homothety (-T) 2
  have hf_apply (y : Option ι → ℝ) (o : Option ι) : f y o = 2 * y o + T o := by
    simp only [f, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let v (o : Option ι) := (x o - T o) / 2
  have hf : f v = x := by
    ext o
    rw [hf_apply]
    dsimp [v]
    ring
  have hbox (y : Option ι → ℝ) :
      y ∈ boundedScore (fun _ => 0) (fun i => u i) a (fun _ => 0) ↔
        f y ∈ boundedScore (fun _ => 0) (fun i => 2 * (u i : ℝ)) a (fun _ => b) := by
    have hsum (j : κ) : ∑ i, a j i * f y (some i) = 2 * ∑ i, a j i * y (some i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [hf_apply, T, reduceCtorEq, ite_false, add_zero]
      ring
    constructor <;> rintro ⟨hcoord, hrow⟩
    · constructor
      · intro i
        have hi := hcoord i
        change 0 ≤ y (some i) ∧ y (some i) ≤ (u i : ℝ) at hi
        change 0 ≤ f y (some i) ∧ f y (some i) ≤ 2 * (u i : ℝ)
        simp only [hf_apply, T, reduceCtorEq, ite_false, add_zero]
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · intro j
        have hj := hrow j
        change y none ≤ 0 + ∑ i, a j i * y (some i) at hj
        change f y none ≤ (b : ℝ) + ∑ i, a j i * f y (some i)
        rw [hsum]
        simp only [hf_apply, T, ite_true]
        linarith
    · constructor
      · intro i
        have hi := hcoord i
        change 0 ≤ f y (some i) ∧ f y (some i) ≤ 2 * (u i : ℝ) at hi
        simp only [hf_apply, T, reduceCtorEq, ite_false, add_zero] at hi
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · intro j
        have hj := hrow j
        change f y none ≤ (b : ℝ) + ∑ i, a j i * f y (some i) at hj
        rw [hsum] at hj
        simp only [hf_apply, T, ite_true] at hj
        change y none ≤ 0 + ∑ i, a j i * y (some i)
        linarith
  obtain ⟨hmem, hext⟩ := mem_extremePoints_iff_left.mp hx
  refine mem_extremePoints_iff_left.mpr ⟨(hbox v).mpr (hf ▸ hmem), ?_⟩
  intro y hy z hz hseg
  have hseg' : x ∈ openSegment ℝ (f y) (f z) := by
    rw [← image_openSegment ℝ f, ← hf]
    exact ⟨v, hseg, rfl⟩
  have he := hext _ ((hbox y).mp hy) _ ((hbox z).mp hz) hseg'
  ext o
  have h := congrFun (he.trans hf.symm) o
  rw [hf_apply, hf_apply] at h
  change y o = v o
  linarith

/-- Test an integer score on the grouped parity grid for a rectangular cover. -/
theorem rectangle_score_test {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (hS : (signFamily L R D).Nonempty)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hgen : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S)
    (p : ℤ) :
    p ≤ gridLevel (signFamily L R D) hS r ↔
      ∃ y : Finset (Finset (Fin k)) → ℤ,
        (∀ W ∈ groups M, parityOK (low M r W) (high M r W) (y W)) ∧
        (∀ S ∈ M, p ≤ ∑ W ∈ groups M, coefficient S W * y W) := by
  classical
  by_cases hD : (bilateralAxes L R).card ≤ D
  · exact compressed_rectangle_scores L R D r e hS hD M p hsub hgen
  let b := (bilateralAxes L R).card
  have hb : D ≤ b := by dsimp [b]; omega
  have hs : signFamily L R b = signFamily L R D := by
    ext s
    simp only [mem_signFamily]
    exact ⟨fun ⟨σ, hσ, he⟩ => ⟨σ, hb.trans hσ, he⟩,
      fun ⟨σ, _, he⟩ => ⟨σ, all_feasible_at_floor L R σ, he⟩⟩
  have ht : thresholdSigns (marginGap L R ∘ e) (2 * (b : ℤ) - baseCapacity L R) =
      thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R) := by
    ext s
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := exists_originalSign e h
      exact alignedSigns_mem e (hs ▸ hq)
    · intro h
      obtain ⟨q, hq, rfl⟩ := exists_originalSign e h
      exact alignedSigns_mem e (hs.symm ▸ hq)
  have hsb : (signFamily L R b).Nonempty := hs.symm ▸ hS
  have htst := compressed_rectangle_scores L R b r e hsb (by rfl) M p
  dsimp only at htst
  rw [ht] at htst
  have hlevel {A B : Finset (Axis L R → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : A = B) : gridLevel A hA r = gridLevel B hB r := by
    subst B
    rfl
  rw [← hlevel hsb hS hs]
  exact htst hsub hgen

/-- At even radius a cover by at most four rectangle rows gives either an even
optimizing vertex on the grid, or a one-unit loss with exactly three odd
interior coordinates. All other coordinates in the second case are endpoints. -/
theorem rectangle_even_radius {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 4) (hr : r % 2 = 0) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      (∃ x ∈ K.extremePoints ℝ, ∀ y ∈ K, y none ≤ x none) ∧
      ∀ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) →
        let I := interiorAxes lo hi x
        let P := gridLevel (signFamily L R D) hS r
        ∃ z : mixed M → ℤ, (∀ i, x (some i) = z i) ∧
          ((x none = (P : ℝ) ∧ ∀ i, z i % 2 = 0) ∨
            (x none = (P : ℝ) + 1 ∧ Fintype.card I = 3 ∧
              (∀ i : I, z i.val % 2 = 1) ∧
              ∀ i : mixed M, x (some i) ∉ Set.Ioo (lo i) (hi i) →
                z i % 2 = 0)) := by
  classical
  intro F hsub hgen a c lo hi K
  let _ : Nonempty M := ⟨⟨hM.choose, hM.choose_spec⟩⟩
  obtain ⟨hS, v, hvertex, hmax, hlo, hhi⟩ := four_group_rounding L R D r e M hM hm hsub hgen
  refine ⟨hS, ⟨v, hvertex, hmax⟩, ?_⟩
  intro x hx hxmax I P
  have hval : x none = v none := le_antisymm
    (hmax x (mem_extremePoints_iff_left.mp hx).1)
    (hxmax v (mem_extremePoints_iff_left.mp hvertex).1)
  have hbound : x none ≤ (P : ℝ) + 2 := by
    rw [hval]
    refine hhi.trans (add_le_add_right ?_ _)
    norm_cast
    split
    · omega
    · apply le_trans (min_le_right _ _)
      split_ifs <;> omega
  have hlower : (P : ℝ) ≤ x none := hlo.trans_eq hval.symm
  have hl (W : Finset (Finset (Fin k))) : low M r W = 0 := by simp [low, hr]
  have h2 (W : Finset (Finset (Fin k))) :
      high M r W = 2 * ((axesAt M W).card * (r / 2) : ℕ) := by
    have h := span (axesAt M W).card r
    simpa [high, hr] using h
  let u (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
  have hleft (i : mixed M) : lo i = 0 := by simp [lo, hl]
  have hright (i : mixed M) : hi i = 2 * (u i : ℝ) := by
    change (high M r i.val : ℝ) = 2 * (u i : ℝ)
    exact_mod_cast (show high M r i.val = 2 * u i from h2 i.val)
  have hsign (S : M) (i : mixed M) : a S i = 1 ∨ a S i = -1 := by
    dsimp [a, coefficient]
    split <;> simp
  let S₀ : M := ⟨hM.choose, hM.choose_spec⟩
  let b := c S₀
  have hc (S : M) : c S = b := by
    dsimp [b, c]
    apply sum_congr rfl
    intro W hW
    by_cases h : W = M
    · simp [h, coefficient, S.property, S₀.property]
    · have hz : W = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hn => (mem_sdiff.mp hW).2 (mem_filter.mpr ⟨(mem_sdiff.mp hW).1, hn, h⟩))
      simp [hz, coefficient]
  have hb : b % 2 = 0 := by
    apply Int.dvd_iff_emod_eq_zero.mp
    apply dvd_sum
    intro W _
    have hd : (2 : ℤ) ∣ fixedValue M r W := by
      by_cases hw : W = M
      · rw [fixedValue, ite_eq_left hw, h2]
        exact dvd_mul_right _ _
      · rw [fixedValue, ite_eq_right hw, hl]
        exact dvd_zero _
    exact hd.mul_left _
  let y (o : Option (mixed M)) := (x o - (if o = none then (b : ℝ) else 0)) / 2
  have hy : y ∈ (boundedScore (fun _ => 0) (fun i => u i)
      (fun j i => (a j i : ℝ)) (fun _ : M => 0)).extremePoints ℝ := by
    apply half_vertex
    have hh : K = boundedScore (fun _ => 0) (fun i => 2 * (u i : ℝ))
        (fun j i => (a j i : ℝ)) (fun _ : M => b) := by
      simp only [K, show lo = fun _ => 0 from funext hleft,
        show hi = fun i => 2 * (u i : ℝ) from funext hright, hc]
    rwa [← hh]
  let J := interiorAxes (fun _ => ((0 : ℤ) : ℝ)) (fun i => (u i : ℝ)) y
  obtain ⟨z, t, hz, ht, hpar⟩ := half_grid_vertex (fun _ => 0) u a (fun _ => 0)
    hsign (by simp) ((Fintype.card_coe M).trans_le hm) y (by simpa only [Int.cast_zero] using hy)
  have hpoint (i : mixed M) : x (some i) = (z i : ℝ) := by
    have h := hz i
    simp only [y, reduceCtorEq, ite_false, sub_zero] at h
    linarith
  have hscore : x none = ((b + t : ℤ) : ℝ) := by
    simp only [y, ite_true] at ht
    push_cast
    linarith
  have hinterior (i : mixed M) : x (some i) ∈ Ioo (lo i) (hi i) ↔
      y (some i) ∈ Ioo (0 : ℝ) (u i : ℝ) := by
    rw [hleft, hright]
    simp only [Set.mem_Ioo, y, reduceCtorEq, ite_false, sub_zero]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  let equivIJ : I ≃ J := Equiv.subtypeEquivRight (fun i => by
    simpa only [Int.cast_zero] using hinterior i)
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have htest := rectangle_score_test L R D r e M hS hsub hgen
  refine ⟨z, hpoint, ?_⟩
  rcases hpar with ⟨_, heven⟩ | ⟨hodd, hthree, hoddJ⟩
  · left
    refine ⟨le_antisymm ?_ hlower, heven⟩
    have hlegal (i : mixed M) : parityOK (low M r i.val) (high M r i.val) (z i) := by
      have hh := hbox.1 i
      change (low M r i.val : ℝ) ≤ x (some i) ∧ x (some i) ≤ (high M r i.val : ℝ) at hh
      rw [hpoint] at hh
      refine ⟨?_, ?_, by simpa [hl] using heven i⟩
      · exact_mod_cast hh.1
      · exact_mod_cast hh.2
    obtain ⟨w, hw, hread⟩ := extend_mixed M r z hlegal
    have htest' : b + t ≤ P := (htest (b + t)).mpr ⟨w, hw, fun S hS' => by
      rw [hread]
      let U : M := ⟨S, hS'⟩
      have h := hbox.2 U
      change x none ≤ (c U : ℝ) + ∑ i, (a U i : ℝ) * x (some i) at h
      simp only [hscore, hpoint] at h
      change b + t ≤ (∑ i : mixed M, a U i * z i) + c U
      rw [add_comm (∑ i : mixed M, a U i * z i)]
      exact_mod_cast h⟩
    rw [hscore]
    exact_mod_cast htest'
  · right
    have hPeven : P % 2 = 0 := by
      by_contra hP
      obtain ⟨w, hw, hread⟩ := (htest P).mp le_rfl
      have hnext : P + 1 ≤ P := (htest (P + 1)).mpr ⟨w, hw, fun S hS' => by
        have he : (∑ W ∈ groups M, coefficient S W * w W) % 2 = 0 := by
          apply Int.dvd_iff_emod_eq_zero.mp
          apply dvd_sum
          intro W hW
          have hparity := (hw W hW).2.2
          rw [hl, sub_zero] at hparity
          exact (Int.dvd_iff_emod_eq_zero.mpr hparity).mul_left _
        have hp := hread S hS'
        omega⟩
      omega
    have hmin : P ≤ b + t := by rw [hscore] at hlower; exact_mod_cast hlower
    have hmax' : b + t ≤ P + 2 := by rw [hscore] at hbound; exact_mod_cast hbound
    have heq : b + t = P + 1 := by omega
    refine ⟨by rw [hscore, heq, Int.cast_add, Int.cast_one],
      (Fintype.card_congr equivIJ).trans hthree,
      fun i => hoddJ (equivIJ i), ?_⟩
    intro i hi'
    have hb' := hbox.1 i
    rcases eq_or_lt_of_le hb'.1 with h | h
    · have hz0 : z i = 0 := by
        exact_mod_cast (show (z i : ℝ) = 0 by rw [← hpoint, ← h, hleft])
      simp [hz0]
    · have hh : x (some i) = hi i := by
        exact le_antisymm hb'.2 (le_of_not_gt fun h' => hi' ⟨h, h'⟩)
      have hz2 : z i = 2 * u i := by
        exact_mod_cast (show (z i : ℝ) = 2 * (u i : ℝ) by rw [← hpoint, hh, hright])
      omega

end D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
