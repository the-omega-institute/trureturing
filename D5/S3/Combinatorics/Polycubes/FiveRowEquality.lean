/- GID: D5/S3/Combinatorics/Polycubes/FiveRowEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rectangular cover of at most five feasible positive sets attains the sharp loss exactly at the exceptional signed vertex. -/
import D5.S3.Combinatorics.Polycubes.FiveRowEqualityEndpoint

/-! The rectangular score at a maximizing vertex has loss seven thirds precisely for the exceptional four-coordinate pattern. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowEquality

open Finset Set
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FiveRowVertex
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FourRowParityFill
open D5.S3.Combinatorics.Polycubes.FourRowVertex
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private theorem rectangle_parity_normalization {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (ref : M)
    (hS : (signFamily L R D).Nonempty) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lower (i : mixed M) : ℤ := low M r i.val
    let width (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
    let baseline (S : M) : ℤ := c S + ∑ i, a S i * lower i
    let b := baseline ref
    let off (S : M) : ℤ := (baseline S - b) / 2
    let T (o : Option (mixed M)) : ℝ := o.elim (b : ℝ) (fun i => (lower i : ℝ))
    let K := boundedScore (fun i => (lower i : ℝ)) (fun i => (high M r i.val : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (c j : ℝ))
    let B := boundedScore (fun _ : mixed M => (0 : ℝ)) (fun i => (width i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))
    (∀ S i, a S i = 1 ∨ a S i = -1) ∧
    (∀ S, c S = c ref) ∧
    (∀ z, (fun o => 2 * z o + T o) ∈ K ↔ z ∈ B) ∧
    (∀ s : ℤ, s ≤ gridLevel (signFamily L R D) hS r ↔
      ∃ z : mixed M → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ width i) ∧
        ∀ j : M, s ≤ b + 2 * (off j + ∑ i, a j i * z i)) := by
  classical
  intro F hsub hgen a c lower width baseline b off T K B
  let hi (i : mixed M) : ℝ := high M r i.val
  let P := gridLevel (signFamily L R D) hS r
  have htest := rectangle_score_test L R D r e M hS hsub hgen
  have hspan (i : mixed M) : high M r i.val = lower i + 2 * width i := by
    simpa [high, low, lower, width] using span (axesAt M i.val).card r
  have hsign (S : M) (i : mixed M) : a S i = 1 ∨ a S i = -1 := by
    dsimp [a, coefficient]
    split <;> simp
  have hc (S : M) : c S = c ref := by
    dsimp [c]
    apply sum_congr rfl
    intro W hW
    by_cases h : W = M
    · simp [h, coefficient, S.property, ref.property]
    · have hz : W = ∅ := not_nonempty_iff_eq_empty.mp
        (fun hn => (mem_sdiff.mp hW).2 (mem_filter.mpr ⟨(mem_sdiff.mp hW).1, hn, h⟩))
      simp [hz, coefficient]
  have hdiff (S : M) : (2 : ℤ) ∣ baseline S - b := by
    dsimp [baseline, b]
    rw [hc S, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    rcases hsign S i with hs | hs <;> rcases hsign ref i with ht | ht <;> norm_num [hs, ht]
  have hoff (S : M) : baseline S = b + 2 * off S := by
    have h := Int.dvd_iff_emod_eq_zero.mp (hdiff S)
    dsimp [off]
    omega
  have hrow (z : Option (mixed M) → ℝ) (S : M) :
      (c S : ℝ) + ∑ i, (a S i : ℝ) * (2 * z (some i) + (lower i : ℝ)) =
        (b : ℝ) + 2 * ((off S : ℝ) + ∑ i, (a S i : ℝ) * z (some i)) := by
    have hSum : (∑ i, (a S i : ℝ) * (2 * z (some i) + (lower i : ℝ))) =
        2 * (∑ i, (a S i : ℝ) * z (some i)) + ∑ i, (a S i : ℝ) * (lower i : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    have hbase : (c S : ℝ) + ∑ i, (a S i : ℝ) * (lower i : ℝ) =
        (b : ℝ) + 2 * (off S : ℝ) := by exact_mod_cast hoff S
    rw [hSum]
    linarith only [hbase]
  have hmap (z : Option (mixed M) → ℝ) :
      (fun o => 2 * z o + T o) ∈ K ↔ z ∈ B := by
    have hbound (i : mixed M) : hi i = (lower i : ℝ) + 2 * (width i : ℝ) := by
      change (high M r i.val : ℝ) = _
      exact_mod_cast hspan i
    change ((∀ i : mixed M, (lower i : ℝ) ≤ 2 * z (some i) + (lower i : ℝ) ∧
        2 * z (some i) + (lower i : ℝ) ≤ hi i) ∧
      ∀ j : M, 2 * z none + (b : ℝ) ≤
        (c j : ℝ) + ∑ i, (a j i : ℝ) * (2 * z (some i) + (lower i : ℝ))) ↔
      ((∀ i : mixed M, 0 ≤ z (some i) ∧ z (some i) ≤ (width i : ℝ)) ∧
        ∀ j : M, z none ≤ (off j : ℝ) + ∑ i, (a j i : ℝ) * z (some i))
    simp only [hbound, hrow]
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨fun i => ⟨by linarith only [(hp i).1], by linarith only [(hp i).2]⟩,
        fun j => by linarith only [hq j]⟩
    · rintro ⟨hp, hq⟩
      exact ⟨fun i => ⟨by linarith only [(hp i).1], by linarith only [(hp i).2]⟩,
        fun j => by linarith only [hq j]⟩
  have hrowInt (z : mixed M → ℤ) (j : M) :
      c j + ∑ i, a j i * (lower i + 2 * z i) = b + 2 * (off j + ∑ i, a j i * z i) := by
    have h := hrow (fun o => o.elim 0 fun i => (z i : ℝ)) j
    change (c j : ℝ) + ∑ i, (a j i : ℝ) * (2 * (z i : ℝ) + (lower i : ℝ)) =
      (b : ℝ) + 2 * ((off j : ℝ) + ∑ i, (a j i : ℝ) * (z i : ℝ)) at h
    have hh : c j + ∑ i, a j i * (2 * z i + lower i) = b + 2 * (off j + ∑ i, a j i * z i) := by
      exact_mod_cast h
    rw [← hh]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [add_comm (lower i)]
  have hGrid (s : ℤ) : s ≤ P ↔ ∃ z : mixed M → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ width i) ∧
      ∀ j : M, s ≤ b + 2 * (off j + ∑ i, a j i * z i) := by
    rw [htest]
    constructor
    · rintro ⟨w, hw, hs⟩
      let z (i : mixed M) := (w i.val - lower i) / 2
      have hw' (i : mixed M) := hw i.val (mem_filter.mp i.property).1
      have hrepr (i : mixed M) : w i.val = lower i + 2 * z i := by
        have hp := (hw' i).2.2
        change (w i.val - lower i) % 2 = 0 at hp
        dsimp [z]
        omega
      refine ⟨z, fun i => ?_, fun j => ?_⟩
      · have hh := hw' i
        rw [hspan i, hrepr i] at hh
        change lower i ≤ lower i + 2 * z i ∧
          lower i + 2 * z i ≤ lower i + 2 * width i ∧ _ at hh
        omega
      · have hread := (hs j.val j.property).trans
          (fixed_mono M r _ j.property w fun W hW => ⟨(hw W hW).1, (hw W hW).2.1⟩)
        rw [← sum_coe_sort] at hread
        change s ≤ (∑ i, a j i * w i.val) + c j at hread
        simp_rw [hrepr] at hread
        rw [add_comm] at hread
        rw [hrowInt] at hread
        exact hread
    · rintro ⟨z, hz, hread⟩
      let zw (i : mixed M) := lower i + 2 * z i
      have hlegal (i : mixed M) : parityOK (low M r i.val) (high M r i.val) (zw i) := by
        rw [parityOK, hspan]
        have hh := hz i
        change lower i ≤ lower i + 2 * z i ∧
          lower i + 2 * z i ≤ lower i + 2 * width i ∧
          (lower i + 2 * z i - lower i) % 2 = 0
        omega
      obtain ⟨w, hw, hwread⟩ := extend_mixed M r zw hlegal
      refine ⟨w, hw, fun S hS' => ?_⟩
      rw [hwread]
      let j : M := ⟨S, hS'⟩
      change s ≤ (∑ i, a j i * zw i) + c j
      rw [add_comm]
      exact (hrowInt z j).symm ▸ hread j
  exact ⟨hsign, hc, hmap, hGrid⟩

private theorem rectangle_necessary_fraction_pattern {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 5) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∀ (hS : (signFamily L R D).Nonempty) (x : Option (mixed M) → ℝ),
      x ∈ K.extremePoints ℝ → x none - (gridLevel (signFamily L R D) hS r : ℝ) = 7 / 3 →
      let y (i : mixed M) := (x (some i) - lo i) / 2
      let I := {i : mixed M // (⌊y i⌋ : ℝ) < y i}
      let dist (i : mixed M) := min (Int.fract (y i)) (1 - Int.fract (y i))
      ∃ (coords : Fin 4 ≃ I) (rows : M ≃ Fin 5),
        (∀ i, dist (coords i).val = (FiveRowEqualityCorner.distinguishedResidue i : ℝ) / 6) ∧
        ∀ j i, (if 1 / 2 ≤ Int.fract (y (coords i).val) then
          -a j (coords i).val else a j (coords i).val) =
          D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.sign (FiveRowEqualityCorner.rowPattern (rows j)) i := by
  classical
  intro F hsub hgen a c lo hi K hS x hx hgap
  let P := gridLevel (signFamily L R D) hS r
  let lower (i : mixed M) : ℤ := low M r i.val
  let width (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
  let ref : M := ⟨hM.choose, hM.choose_spec⟩
  let baseline (S : M) : ℤ := c S + ∑ i, a S i * lower i
  let b := baseline ref
  let off (S : M) : ℤ := (baseline S - b) / 2
  let T (o : Option (mixed M)) : ℝ := o.elim (b : ℝ) (fun i => (lower i : ℝ))
  let B := boundedScore (fun _ : mixed M => (0 : ℝ)) (fun i => (width i : ℝ))
    (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))
  let y (o : Option (mixed M)) := (x o - T o) / 2
  obtain ⟨hsign, hc, hmap, hGrid⟩ :=
    rectangle_parity_normalization L R D r e M ref hS hsub hgen
  change (∀ S i, a S i = 1 ∨ a S i = -1) at hsign
  change (∀ S, c S = c ref) at hc
  change (∀ s : ℤ, s ≤ P ↔ ∃ z : mixed M → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ width i) ∧
    ∀ j : M, s ≤ b + 2 * (off j + ∑ i, a j i * z i)) at hGrid
  have hy : y ∈ B.extremePoints ℝ := D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.translated_half_vertex K B T x hx hmap
  have hκ : Fintype.card M ≤ 5 := (Fintype.card_coe M).trans_le hm
  have hy' : y ∈ (boundedScore (fun _ => ((0 : ℤ) : ℝ)) (fun i => (width i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))).extremePoints ℝ := by
    simpa only [Int.cast_zero] using hy
  obtain ⟨m, hpos, h3, numer, hnum⟩ := common_denominator_vertex lower
    (fun i => high M r i.val) a c hsign (by intro j j'; rw [hc j, hc j', sub_self]; rfl)
    hκ x hx
  let nT (o : Option (mixed M)) : ℤ := o.elim b lower
  have hT (o : Option (mixed M)) : T o = (nT o : ℝ) := by cases o <;> rfl
  let nz (o : Option (mixed M)) : ℤ := numer o - m * nT o
  have hnz (o : Option (mixed M)) : (2 * (m : ℝ)) * y o = (nz o : ℝ) := by
    dsimp [y, nz]
    push_cast
    rw [hT]
    linear_combination hnum o
  have hbad (z : mixed M → ℤ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ width i) :
      ∃ j : M, (off j : ℝ) + ∑ i, (a j i : ℝ) * (z i : ℝ) ≤ y none - 7 / 6 := by
    by_contra! hrows
    let thresh := ⌊y none - 7 / 6⌋ + 1
    have hthreshold (j : M) : thresh ≤ off j + ∑ i, a j i * z i := by
      have h : y none - 7 / 6 < ((off j + ∑ i, a j i * z i : ℤ) : ℝ) := by
        push_cast
        exact hrows j
      have h' : ⌊y none - 7 / 6⌋ < off j + ∑ i, a j i * z i := Int.floor_lt.mpr h
      exact Int.add_one_le_iff.mpr h' 
    have hwitness : b + 2 * thresh ≤ P :=
      (hGrid _).mpr ⟨z, hz, fun j => by have h := hthreshold j; omega⟩
    have hyx : x none = (b : ℝ) + 2 * y none := by dsimp [y, T]; ring
    have hwR : (b : ℝ) + 2 * (thresh : ℝ) ≤ (P : ℝ) := by exact_mod_cast hwitness
    have ht : y none - 7 / 6 < (thresh : ℝ) := by
      simpa only [thresh, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (y none - 7 / 6)
    change x none - (P : ℝ) = 7 / 3 at hgap
    linarith only [hgap, hyx, ht, hwR]
  have hresult := FiveRowEqualityCorner.necessary_fraction_pattern (fun _ => 0) width a off hsign hκ y hy'
    m hpos h3 nz hnz hbad
  exact hresult

/-- Four fractional coordinates exhaust the possible interior axes of a five-row vertex. -/
private theorem outside_fractional_axes_at_endpoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ)
    (hrows : Fintype.card κ ≤ 5)
    (hfrac : Fintype.card {i : ι // (⌊x (some i)⌋ : ℝ) < x (some i)} = 4)
    (i : ι) (hi : ¬ (⌊x (some i)⌋ : ℝ) < x (some i)) :
    x (some i) = (l i : ℝ) ∨ x (some i) = (u i : ℝ) := by
  classical
  let I := {i : ι // (⌊x (some i)⌋ : ℝ) < x (some i)}
  let J := interiorAxes (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) x
  have hbox := (mem_extremePoints_iff_left.mp hx).1
  have hstrict (k : I) : (l k.val : ℝ) < x (some k.val) ∧ x (some k.val) < (u k.val : ℝ) := by
    have hlow := Int.le_floor.mpr (hbox.1 k.val).1
    have hlowR : (l k.val : ℝ) ≤ (⌊x (some k.val)⌋ : ℝ) := by exact_mod_cast hlow
    have huR : (⌊x (some k.val)⌋ : ℝ) < (u k.val : ℝ) := k.property.trans_le (hbox.1 k.val).2
    have hu : ⌊x (some k.val)⌋ < u k.val := by exact_mod_cast huR
    have hu' : (⌊x (some k.val)⌋ : ℝ) + 1 ≤ (u k.val : ℝ) := by exact_mod_cast (show ⌊x (some k.val)⌋ + 1 ≤ u k.val from by omega)
    exact ⟨hlowR.trans_lt k.property, (Int.lt_floor_add_one _).trans_le hu'⟩
  let embed (k : I) : J := ⟨k.val, hstrict k⟩
  have he : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun k : J => k.val) h)
  have hupper := vertex_interior_card (fun i => (l i : ℝ)) (fun i => (u i : ℝ)) a c x hx
  change Fintype.card J + 1 ≤ Fintype.card κ at hupper
  have hlower := Fintype.card_le_of_injective embed he
  change Fintype.card I = 4 at hfrac
  have hsame : Fintype.card I = Fintype.card J := by omega
  have hs := ((Fintype.bijective_iff_injective_and_card embed).mpr ⟨he, hsame⟩).2
  by_contra! hh
  have hl : (l i : ℝ) < x (some i) := lt_of_le_of_ne (hbox.1 i).1 (Ne.symm hh.1)
  have hu : x (some i) < (u i : ℝ) := lt_of_le_of_ne (hbox.1 i).2 hh.2
  obtain ⟨k, hk⟩ := hs ⟨i, hl, hu⟩
  have hki : k.val = i := congrArg Subtype.val hk
  exact hi (by simpa only [← hki] using k.property)

set_option maxHeartbeats 1800000 in
private theorem rectangle_exceptional_shape_suffices {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 5) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∀ (hS : (signFamily L R D).Nonempty) (x : Option (mixed M) → ℝ),
      x ∈ K.extremePoints ℝ → (∀ z ∈ K, z none ≤ x none) →
      (let y (i : mixed M) := (x (some i) - lo i) / 2
      let I := {i : mixed M // (⌊y i⌋ : ℝ) < y i}
      let dist (i : mixed M) := FiveRowEqualityEndpoint.nearestDistance (y i)
      ∃ (coords : Fin 4 ≃ I) (rows : M ≃ Fin 5),
        (∀ i, dist (coords i).val = FiveRowEqualityEndpoint.fractionalPoint i) ∧
        ∀ j i, (if 1 / 2 ≤ Int.fract (y (coords i).val) then
          -a j (coords i).val else a j (coords i).val) =
          D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.sign (FiveRowEqualityCorner.rowPattern (rows j)) i) →
      x none - (gridLevel (signFamily L R D) hS r : ℝ) = 7 / 3 := by
  classical
  intro F hsub hgen a c lo hi K hS x hx hmax hShape
  let P := gridLevel (signFamily L R D) hS r
  let lower (i : mixed M) : ℤ := low M r i.val
  let width (i : mixed M) : ℤ := (axesAt M i.val).card * (r / 2)
  let ref : M := ⟨hM.choose, hM.choose_spec⟩
  let baseline (S : M) : ℤ := c S + ∑ i, a S i * lower i
  let b := baseline ref
  let off (S : M) : ℤ := (baseline S - b) / 2
  let T (o : Option (mixed M)) : ℝ := o.elim (b : ℝ) (fun i => (lower i : ℝ))
  let B := boundedScore (fun _ : mixed M => (0 : ℝ)) (fun i => (width i : ℝ))
    (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))
  let y (o : Option (mixed M)) := (x o - T o) / 2
  obtain ⟨hsign, hc, hmap, hGrid⟩ :=
    rectangle_parity_normalization L R D r e M ref hS hsub hgen
  change (∀ S i, a S i = 1 ∨ a S i = -1) at hsign
  change (∀ S, c S = c ref) at hc
  change (∀ s : ℤ, s ≤ P ↔ ∃ z : mixed M → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ width i) ∧
    ∀ j : M, s ≤ b + 2 * (off j + ∑ i, a j i * z i)) at hGrid
  have hy : y ∈ B.extremePoints ℝ := D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.translated_half_vertex K B T x hx hmap
  have hκ : Fintype.card M ≤ 5 := (Fintype.card_coe M).trans_le hm
  have hy' : y ∈ (boundedScore (fun _ => ((0 : ℤ) : ℝ)) (fun i => (width i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ))).extremePoints ℝ := by
    simpa only [Int.cast_zero] using hy
  rcases hShape with ⟨coords, rows, hParts, hSigns⟩
  let p (i : mixed M) : Prop := (⌊y (some i)⌋ : ℝ) < y (some i)
  let J := {i : mixed M // ¬ p i}
  let axes : Fin 4 ⊕ Fin (Fintype.card J) ≃ mixed M :=
    (Equiv.sumCongr coords (Fintype.equivFin J).symm).trans (Equiv.sumCompl p)
  have hax (i : Fin 4) : axes (Sum.inl i) = (coords i).val := rfl
  have hInt (i : Fin (Fintype.card J)) : ¬ p (axes (Sum.inr i)) :=
    ((Fintype.equivFin J).symm i).property
  have hyBox := (mem_extremePoints_iff_left.mp hy).1
  have hNormalTight (j : M) :
      (off j : ℝ) + ∑ i, (a j i : ℝ) * y (some i) = y none := by
    let tight := {j : M // y none = (off j : ℝ) + ∑ i, (a j i : ℝ) * y (some i)}
    have hf (i : {i : mixed M // p i}) :
      (0 : ℝ) < y (some i.val) ∧ y (some i.val) < (width i.val : ℝ) := by
      have h0 : (0 : ℝ) ≤ y (some i.val) := (hyBox.1 i.val).1
      have hloZ : (0 : ℤ) ≤ ⌊y (some i.val)⌋ := Int.le_floor.mpr (by simpa only [Int.cast_zero] using h0)
      have hlo : (0 : ℝ) ≤ (⌊y (some i.val)⌋ : ℝ) := by exact_mod_cast hloZ
      have h' : (⌊y (some i.val)⌋ : ℝ) < (width i.val : ℝ) :=
        i.property.trans_le (hyBox.1 i.val).2
      have hu : ⌊y (some i.val)⌋ < width i.val := by exact_mod_cast h'
      have hu' : (⌊y (some i.val)⌋ : ℝ) + 1 ≤ (width i.val : ℝ) := by
        exact_mod_cast (show ⌊y (some i.val)⌋ + 1 ≤ width i.val from by omega)
      exact ⟨hlo.trans_lt i.property, (Int.lt_floor_add_one _).trans_le hu'⟩
    let embed (i : {i : mixed M // p i}) :
        interiorAxes (fun _ => 0) (fun i => (width i : ℝ)) y := ⟨i.val, hf i⟩
    have hb := Fintype.card_le_of_injective embed
      (fun i k h => Subtype.ext (congrArg (fun s : interiorAxes (fun _ => 0)
        (fun i => (width i : ℝ)) y => s.val) h))
    have hiCount : Fintype.card {i : mixed M // p i} = 4 := (Fintype.card_congr coords).symm.trans (Fintype.card_fin 4)
    have hCount := tight_rows_outnumber_interior (fun _ => 0) (fun i => (width i : ℝ))
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ)) y hy
    change Fintype.card (interiorAxes (fun _ => 0) (fun i => (width i : ℝ)) y) + 1 ≤ Fintype.card tight at hCount
    have hle : Fintype.card tight ≤ Fintype.card M :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have heq : Fintype.card tight = Fintype.card M := by omega
    have hs : Function.Surjective (fun row : tight => row.val) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, heq⟩).2
    obtain ⟨s, rfl⟩ := hs j
    exact s.property.symm
  have hvMax (z : Option (mixed M) → ℝ) (hz : z ∈ B) : z none ≤ y none := by
    have hmax' := hmax _ ((hmap z).mpr hz)
    change 2 * z none + T none ≤ x none at hmax'
    dsimp [y]
    linarith only [hmax']
  have hUpperRow (w : mixed M → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (width i : ℝ)) :
      ∃ j : M, (off j : ℝ) + ∑ i, (a j i : ℝ) * w i ≤ y none := by
    classical
    let scores (j : M) : ℝ := (off j : ℝ) + ∑ i, (a j i : ℝ) * w i
    let A := (Finset.univ : Finset M).image scores
    have hn : A.Nonempty := ⟨scores ref, mem_image_of_mem _ (mem_univ _)⟩
    let q := A.min' hn
    let z (o : Option (mixed M)) := o.elim q w
    have hz : z ∈ B :=
      ⟨hw, fun j => Finset.min'_le A _ (mem_image_of_mem _ (mem_univ j))⟩
    obtain ⟨j, _, he⟩ := mem_image.mp (Finset.min'_mem A hn)
    exact ⟨j, by change scores j ≤ y none; rw [he]; exact hvMax z hz⟩
  have hWidth (i : mixed M) : 0 < width i := by
    obtain ⟨k, _, hk⟩ := mem_image.mp (mem_filter.mp i.property).1
    have hmemb : k ∈ axesAt M i.val := by simp [axesAt, hk]
    have hsize : 0 < (axesAt M i.val).card := Finset.card_pos.mpr ⟨k, hmemb⟩
    have hRad : 0 < r / 2 := by
      by_contra! hn
      have hh : r / 2 = 0 := Nat.eq_zero_of_le_zero hn
      have hh' : (r : ℤ) / 2 = 0 := by exact_mod_cast hh
      have hw : width (coords 0).val = 0 := by simp [width, hh']
      have hb := hyBox.1 (coords 0).val
      have he : y (some (coords 0).val) = 0 := le_antisymm (by simpa [hw] using hb.2) hb.1
      have hf := (coords 0).property
      change (⌊y (some (coords 0).val)⌋ : ℝ) < y (some (coords 0).val) at hf
      rw [he] at hf
      norm_num at hf
    dsimp [width]
    exact_mod_cast Nat.mul_pos hsize hRad
  have hEndpoint (k : Fin (Fintype.card J)) :
      y (some (axes (Sum.inr k))) = 0 ∨
        y (some (axes (Sum.inr k))) = (width (axes (Sum.inr k)) : ℝ) := by
    have hCount : Fintype.card {i : mixed M // p i} = 4 :=
      (Fintype.card_congr coords).symm.trans (Fintype.card_fin 4)
    simpa only [Int.cast_zero] using outside_fractional_axes_at_endpoint (fun _ => 0) width
      (fun j i => (a j i : ℝ)) (fun j => (off j : ℝ)) y hy' hκ hCount
      (axes (Sum.inr k)) (hInt k)
  let dir (i : mixed M) : ℤ := FiveRowEqualityEndpoint.boxDirection 0 (y (some i))
  let columns (i : Fin (Fintype.card J)) (j : Fin 5) :=
    decide (a (rows.symm j) (axes (Sum.inr i)) * dir (axes (Sum.inr i)) = 1)
  have hRows (j : Fin 5) (i : Fin 4) :
      a (rows.symm j) (axes (Sum.inl i)) * dir (axes (Sum.inl i)) =
        FiveRowEqualityEndpoint.basisCoeff j i := by
    rw [hax]
    have hh := hSigns (rows.symm j) i
    rw [Equiv.apply_symm_apply] at hh
    have hf : (⌊y (some (coords i).val)⌋ : ℝ) < y (some (coords i).val) := (coords i).property
    let v := y (some (coords i).val)
    have hm : (if 1 / 2 ≤ Int.fract v then -a (rows.symm j) (coords i).val
      else a (rows.symm j) (coords i).val) = FiveRowEqualityEndpoint.basisCoeff j i := hh
    change a (rows.symm j) (coords i).val * FiveRowEqualityEndpoint.boxDirection 0 v = _
    unfold FiveRowEqualityEndpoint.boxDirection
    rw [ite_eq_left hf]
    unfold FiveRowEqualityEndpoint.directionToFraction FiveRowEqualityEndpoint.nearUpper
    simp only [decide_eq_true_eq]
    by_cases hz : 1 / 2 ≤ Int.fract v
    · rw [ite_eq_left hz, mul_neg, mul_one]
      exact (ite_eq_left hz).symm.trans hm
    · rw [ite_eq_right hz, mul_one]
      exact (ite_eq_right hz).symm.trans hm
  have hCols (j : Fin 5) (i : Fin (Fintype.card J)) :
      a (rows.symm j) (axes (Sum.inr i)) * dir (axes (Sum.inr i)) =
        FiveRowEqualityEndpoint.column (columns i) j := by
    rcases hsign (rows.symm j) (axes (Sum.inr i)) with ha | ha <;>
      rcases FiveRowEqualityEndpoint.boxDirection_sign 0 (y (some (axes (Sum.inr i)))) with hd | hd <;>
      simp [columns, FiveRowEqualityEndpoint.column, ha, show dir (axes (Sum.inr i)) = _ from hd]
  have hScore := FiveRowEqualityEndpoint.recognized_face_has_sharp_gap axes (fun _ => 0) width
    (fun i => y (some i)) (y none) (fun j i => a (rows.symm j) i) (fun j => off (rows.symm j))
    columns P b (fun i => by simpa only [Int.cast_zero] using (Set.mem_Icc.mp (hyBox.1 i)))
    (fun i => by rw [hax]; exact (coords i).property) hInt
    (fun i => by simpa only [Int.cast_zero] using hEndpoint i) (fun i => hWidth _) (fun i => by rw [hax]; exact hParts i)
    hRows hCols (fun j => hNormalTight (rows.symm j))
    (fun w hw => by
      obtain ⟨j, hj⟩ := hUpperRow w (fun i => by simpa only [Int.cast_zero] using hw i)
      exact ⟨rows j, by simpa using hj⟩)
    (fun s => by
      rw [hGrid]
      constructor
      · rintro ⟨z, hz, hj⟩
        exact ⟨z, hz, fun j => hj (rows.symm j)⟩
      · rintro ⟨z, hz, hj⟩
        exact ⟨z, hz, fun j => by simpa using hj (rows j)⟩)
  have hh : y none = (x none - (b : ℝ)) / 2 := rfl
  change x none - (P : ℝ) = 7 / 3
  linarith only [hScore, hh]

/-- The sharp loss occurs exactly at a maximizing vertex of the exceptional signed form. -/
theorem rectangle_exceptional_shape_iff {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 5) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∀ (hS : (signFamily L R D).Nonempty) (x : Option (mixed M) → ℝ),
      x ∈ K.extremePoints ℝ → (∀ z ∈ K, z none ≤ x none) →
      let y (i : mixed M) := (x (some i) - lo i) / 2
      let I := {i : mixed M // (⌊y i⌋ : ℝ) < y i}
      let dist (i : mixed M) := FiveRowEqualityEndpoint.nearestDistance (y i)
      x none - (gridLevel (signFamily L R D) hS r : ℝ) = 7 / 3 ↔
      ∃ (coords : Fin 4 ≃ I) (rows : M ≃ Fin 5),
        (∀ i, dist (coords i).val = FiveRowEqualityEndpoint.fractionalPoint i) ∧
        ∀ j i, (if 1 / 2 ≤ Int.fract (y (coords i).val) then
          -a j (coords i).val else a j (coords i).val) =
          D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding.sign (FiveRowEqualityCorner.rowPattern (rows j)) i := by
  classical
  intro F hsub hgen a c lo hi K hS x hx hmax y I dist
  constructor
  · intro hGap
    obtain ⟨coords, rows, hParts, hSigns⟩ :=
      rectangle_necessary_fraction_pattern L R D r e M hM hm hsub hgen hS x hx hGap
    refine ⟨coords, rows, fun i => ?_, hSigns⟩
    have hPart (j : Fin 4) : (FiveRowEqualityCorner.distinguishedResidue j : ℝ) / 6 =
        FiveRowEqualityEndpoint.fractionalPoint j := by
      fin_cases j <;> norm_num [FiveRowEqualityCorner.distinguishedResidue,
        FiveRowEqualityEndpoint.fractionalPoint]
    exact (hParts i).trans (hPart i)
  · exact rectangle_exceptional_shape_suffices L R D r e M hM hm hsub hgen hS x hx hmax

end D5.S3.Combinatorics.Polycubes.FiveRowEquality
