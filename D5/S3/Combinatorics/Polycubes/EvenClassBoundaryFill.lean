/- GID: D5/S3/Combinatorics/Polycubes/EvenClassBoundaryFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/EvenClassBoundaryFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact score and all-even optimality of class-boundary fill probes. -/
import D5.S3.Combinatorics.Polycubes.ClassCountFillRate
import D5.S3.Combinatorics.Polycubes.CommonSuffixFill
import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

/-! An exact single-boundary criterion on the even parity grid. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MultiGapFill
open D5.S3.Combinatorics.Polycubes.CommonSuffixFill
open D5.S3.Combinatorics.Polycubes.ClassCountFillRate
open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

namespace D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill

private def suffixSum {n : ℕ} (a : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), p j
  map_add' _ _ := sum_add_distrib
  map_smul' _ _ := mul_sum .. |>.symm

private theorem hull_suffix_count {n : ℕ} (m g : Fin n → ℕ) (H : ℤ) (a u : ℕ)
    (hu : ∀ p : Fin n → ℕ, (∀ j, p j ≤ m j) →
      requiredCapacity m g H ≤ ∑ j, g j * p j → u ≤ suffixCount p a) :
    ∀ q ∈ classCountHull m g H, (u : ℝ) ≤ suffixSum a q := by
  apply convexHull_min _ (convex_halfSpace_ge (suffixSum a).isLinear u)
  rintro _ ⟨p, hp, hcap, rfl⟩
  have h := hu p hp hcap
  dsimp [suffixCount] at h
  change (u : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), (p j : ℝ)
  rw [sum_filter]
  exact_mod_cast h

variable {d k n : ℕ} {L R : Fin d → ℕ} {m : Fin n → ℕ} {D r : ℕ}

private def weight (t : Axis L R → Fin (r + 1)) : (Axis L R → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (r - 2 * (t i).val : ℝ) * x i
  map_add' _ _ := by simp [mul_add, sum_add_distrib]
  map_smul' _ _ := by simp [smul_eq_mul, mul_left_comm, mul_sum]

private theorem cast_dot (t : Axis L R → Fin (r + 1)) (σ : Fin d → Bool) :
    (probeDot t (reversedSign L R σ) : ℝ) = weight t (signVector L R σ) := by
  unfold probeDot
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  cases h : σ i.val <;> simp [reversedSign, signVector, h]

/-- The worst integer score is also the attained minimum of its real linear extension
on the convex direction hull. -/
private theorem probe_real_min (t : Axis L R → Fin (r + 1))
    (hA : (signFamily L R D).Nonempty) :
    let y := (probeMin (signFamily L R D) hA t : ℝ)
    (∀ x ∈ convexHull ℝ (feasibleVectors L R D), y ≤ weight t x) ∧
    ∃ x ∈ feasibleVectors L R D, y = weight t x := by
  classical
  intro y
  constructor
  · apply convexHull_min _ (convex_halfSpace_ge (weight t).isLinear y)
    rintro _ ⟨σ, hs, rfl⟩
    have hmem : reversedSign L R σ ∈ signFamily L R D := mem_signFamily.mpr ⟨σ, hs, rfl⟩
    have h : y ≤ (probeDot t (reversedSign L R σ) : ℝ) := by
      dsimp [y]
      exact_mod_cast probeMin_le_dot _ hA t hmem
    change y ≤ weight t (signVector L R σ)
    simpa only [cast_dot t σ] using h
  · obtain ⟨s, hs, he⟩ := mem_image.mp (min'_mem _ (hA.image (probeDot t)))
    obtain ⟨σ, hf, rfl⟩ := mem_signFamily.mp hs
    refine ⟨_, ⟨σ, hf, rfl⟩, ?_⟩
    change probeDot t (reversedSign L R σ) = probeMin (signFamily L R D) hA t at he
    simp only [y, ← he, cast_dot]

private theorem weighted_suffix {r : ℕ} (t : Axis L R → Fin (r + 1))
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (a : ℕ)
    (ht : ∀ j i, alignedCoordinate t (e (b ⟨j,i⟩)) =
      if a ≤ j.val then (r : ℤ) else 0)
    (x : Axis L R → ℝ) :
    weight t x = (r : ℝ) * ∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), ∑ i,
      (if L (e (b ⟨j,i⟩)).val ≤ R (e (b ⟨j,i⟩)).val then (1 : ℝ) else -1) *
        x (e (b ⟨j,i⟩)) := by
  let e' := b.trans e
  have hcoef (j : Fin n) (i : Fin (m j)) :
      (r : ℝ) - 2 * (t (e (b ⟨j,i⟩))).val =
        ((if a ≤ j.val then (r : ℝ) else 0) *
          if L (e (b ⟨j,i⟩)).val ≤ R (e (b ⟨j,i⟩)).val then 1 else -1) := by
    have hh := ht j i
    unfold alignedCoordinate at hh
    let v := e (b ⟨j,i⟩)
    change ((if L v.val ≤ R v.val then (-1 : ℤ) else 1) *
      _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered (t v)) = _ at hh
    unfold _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered at hh
    change (r : ℝ) - 2 * (t v).val =
      (if a ≤ j.val then (r : ℝ) else 0) * (if L v.val ≤ R v.val then 1 else -1)
    have hreal := congrArg (fun z : ℤ => (z : ℝ)) hh
    by_cases horder : L v.val ≤ R v.val <;> by_cases ha : a ≤ j.val <;>
      simp only [horder, ha, ite_true, ite_false, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat] at hreal ⊢ <;> linarith
  change (∑ i, ((r : ℝ) - 2 * (t i).val) * x i) = _
  rw [← e'.sum_comp (fun i => ((r : ℝ) - 2 * (t i).val) * x i), Fintype.sum_sigma, mul_sum, sum_filter]
  apply sum_congr rfl
  intro j _
  simp only [e', Equiv.trans_apply]
  simp_rw [hcoef]
  by_cases ha : a ≤ j.val
  · simp only [ha, ite_true, mul_sum, mul_assoc]
  · simp [ha]

end D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill


namespace D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill

variable {d k n : ℕ} {L R : Fin d → ℕ} {m g : Fin n → ℕ} {D r : ℕ}

private theorem cast_suffixCount (p : Fin n → ℕ) (a : ℕ) :
    (suffixCount p a : ℝ) = ∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), (p j : ℝ) := by
  unfold suffixCount
  rw [sum_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

private theorem step_score_from_count_hull
    (hA : (signFamily L R D).Nonempty) (t : Axis L R → Fin (r + 1))
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (a u : ℕ)
    (hm : ∀ j, 0 < m j)
    (hg : ∀ j i, marginGap L R (e (b ⟨j,i⟩)) = g j)
    (ht : ∀ j i, alignedCoordinate t (e (b ⟨j,i⟩)) =
      if a ≤ j.val then (r : ℤ) else 0) :
    let H := 2 * (D : ℤ) - baseCapacity L R
    let feasibleCount (p : Fin n → ℕ) :=
      (∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j * p j
    (∃ p, feasibleCount p ∧ suffixCount p a = u) →
    (∀ p, feasibleCount p → u ≤ suffixCount p a) →
    probeMin (signFamily L R D) hA t = (r : ℤ) * (2 * (u : ℤ) - suffixCount m a) := by
  intro H feasibleCount ha hall
  obtain ⟨project, lift⟩ := rectangle_count_hull e b D g hm hg
  obtain ⟨lower, x, hx, hmin⟩ := probe_real_min t hA
  let aligned (x : Axis L R → ℝ) (j : Fin n) (i : Fin (m j)) :=
    (if L (e (b ⟨j,i⟩)).val ≤ R (e (b ⟨j,i⟩)).val then (1 : ℝ) else -1) *
      x (e (b ⟨j,i⟩))
  have via_totals (v : Axis L R → ℝ) (q : Fin n → ℝ)
      (hq : ∀ j, ∑ i, aligned v j i = 2 * q j - m j) :
      weight t v = (r : ℝ) * (2 * suffixSum a q - (suffixCount m a : ℝ)) := by
    rw [weighted_suffix t e b a ht]
    change (r : ℝ) * (∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), ∑ i, aligned v j i) = _
    simp_rw [hq]
    rw [sum_sub_distrib, ← mul_sum, cast_suffixCount]
    rfl
  have hlow (q : Fin n → ℝ) (hq : q ∈ classCountHull m g H) :
      (u : ℝ) ≤ suffixSum a q := hull_suffix_count m g H a u
        (fun p hp hcap => hall p ⟨hp, hcap⟩) q hq
  have cast_eq : (probeMin (signFamily L R D) hA t : ℝ) =
      (r : ℝ) * (2 * (u : ℝ) - (suffixCount m a : ℝ)) := by
    apply le_antisymm
    · obtain ⟨p, hp, hpmin⟩ := ha
      let q : Fin n → ℝ := fun j => (p j : ℝ)
      have hq : q ∈ classCountHull m g H := subset_convexHull ℝ _ ⟨p, hp.1, hp.2, rfl⟩
      obtain ⟨v, hv, hcoord, _⟩ := lift q hq
      have htotal (j : Fin n) : ∑ i, aligned v j i = 2 * q j - m j := by
        have hpos : (0 : ℝ) < m j := by exact_mod_cast hm j
        have hh (i : Fin (m j)) : aligned v j i = (2 * q j - m j) / m j := hcoord j i
        simp_rw [hh]
        simp [mul_div_cancel₀ _ hpos.ne']
      have hread : suffixSum a q = (u : ℝ) := by
        change (∑ j ∈ univ.filter (fun j : Fin n => a ≤ j.val), (p j : ℝ)) = _
        rw [← cast_suffixCount, hpmin]
      have h := lower v hv
      rw [via_totals _ _ htotal, hread] at h
      exact h
    · obtain ⟨q, hq, htotal, _⟩ := project x (subset_convexHull ℝ _ hx)
      rw [hmin, via_totals _ _ htotal]
      exact mul_le_mul_of_nonneg_left (by linarith [hlow q hq]) (by positivity)
  exact_mod_cast cast_eq

section Probes

private def evenStepProbe {n k : ℕ} {m : Fin n → ℕ}
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (a r : ℕ) :
    Axis L R → Fin (r+1) :=
  fun i => alignIndex i ⟨if a ≤ (b.symm (e.symm i)).1.val then r else r/2, by split <;> omega⟩

private theorem centered_evenStepProbe {n k : ℕ} {m : Fin n → ℕ}
    (e : Fin k ≃ Axis L R) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k) (a r : ℕ)
    (hr : Even r) (j : Fin n) (i : Fin (m j)) :
    alignedCoordinate (evenStepProbe e b a r) (e (b ⟨j,i⟩)) =
      if a ≤ j.val then (r : ℤ) else 0 := by
  let p : (Σ j : Fin n, Fin (m j)) := ⟨j,i⟩
  have hsymm : b.symm (e.symm (e (b p))) = p := by simp only [Equiv.symm_apply_apply]
  unfold alignedCoordinate
  rw [← centered_alignIndex]
  change _root_.D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered (alignIndex _ (alignIndex _ _)) = _
  rw [alignIndex_twice]
  change 2 * ((if a ≤ (b.symm (e.symm (e (b p)))).1.val then r else r/2 : ℕ) : ℤ) -
    r = if a ≤ j.val then (r : ℤ) else 0
  rw [hsymm]
  change 2 * ((if a ≤ j.val then r else r/2 : ℕ) : ℤ) - r =
    if a ≤ j.val then (r : ℤ) else 0
  obtain ⟨u,hu⟩ := hr
  split <;> simp_all <;> omega


end Probes

private theorem convex_upper (hA : (signFamily L R D).Nonempty)
    (v : Axis L R → ℝ) (hv : v ∈ convexHull ℝ (feasibleVectors L R D)) (r : ℕ) :
    (gridLevel (signFamily L R D) hA r : ℝ) ≤ r * l1Norm v := by
  classical
  obtain ⟨t, _, hmax⟩ := mem_image.mp (max'_mem _ (univ_nonempty.image
    (probeMin (signFamily L R D) hA (r := r))))
  change probeMin (signFamily L R D) hA t = gridLevel (signFamily L R D) hA r at hmax
  have h := (probe_real_min t hA).1 v hv
  rw [hmax] at h
  refine h.trans ?_
  unfold l1Norm
  rw [mul_sum]
  change (∑ i, ((r : ℝ) - 2 * (t i).val) * v i) ≤ _
  apply sum_le_sum
  intro i _
  change ((r : ℝ) - 2 * (t i).val) * v i ≤ (r : ℝ) * |v i|
  have ht : ((t i).val : ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (t i).isLt
  have hnonneg : (0 : ℝ) ≤ (t i).val := Nat.cast_nonneg _
  have hcoeff : |(r : ℝ) - 2 * (t i).val| ≤ r :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))

private theorem convex_lower (hA : (signFamily L R D).Nonempty)
    (hk : (bilateralAxes L R).card ≤ D) (hne : (feasibleVectors L R D).Nonempty)
    (v : Axis L R → ℝ) (hv : v ∈ convexHull ℝ (feasibleVectors L R D))
    (hmin : ∀ x ∈ convexHull ℝ (feasibleVectors L R D), l1Norm v ≤ l1Norm x)
    (r : ℕ) :
    (r : ℝ) * l1Norm v - (bilateralAxes L R).card ≤
      (gridLevel (signFamily L R D) hA r : ℝ) := by
  obtain ⟨u, hu, hminu, _, N, hN, _⟩ := optimal_fill_rate L R D hk hne
  have heq := (hmin u hu).antisymm (hminu v hv)
  obtain ⟨hatt, hleast, hlo, _⟩ := hN (r + 1) (Nat.succ_pos _)
  rw [← heq] at hlo
  have hTick := least_tick_grid_identity L R D r _ hk hA hatt hleast
  have hcast : (2 : ℝ) * (N (r + 1) : ℝ) = 2 * ((r : ℝ) + 1) * D -
      (bilateralAxes L R).card * r + (gridLevel (signFamily L R D) hA r : ℝ) := by
    exact_mod_cast hTick
  push_cast at hlo
  linarith



/-- The best one-boundary probe is optimal at all even radii exactly at equality of
the signed suffix minimum and the continuous class-count value. -/
theorem class_boundary_even_criterion (e : Fin k ≃ Axis L R)
    (D : ℕ)
    (hk : (bilateralAxes L R).card ≤ D) (hne : (feasibleVectors L R D).Nonempty) :
    let hA := signFamily_nonempty L R D hne
    ∃ (n : ℕ) (m g : Fin n → ℕ) (b : (Σ j : Fin n, Fin (m j)) ≃ Fin k),
      StrictMono g ∧ (∀ j, 0 < m j) ∧ (∀ j i, marginGap L R (e (b ⟨j,i⟩)) = g j) ∧
      let H := 2 * (D : ℤ) - baseCapacity L R
      let C := classCountHull m g H
      let cost (q : Fin n → ℝ) := ∑ j, |2 * q j - (m j : ℝ)|
      let admissible (p : Fin n → ℕ) :=
        (∀ j, p j ≤ m j) ∧ requiredCapacity m g H ≤ ∑ j, g j * p j
      ∃ q ∈ C, (∀ p ∈ C, cost q ≤ cost p) ∧
        ∃ u : ℕ → ℕ, (∀ j ≤ n, (∃ p, admissible p ∧ suffixCount p j = u j) ∧
          ∀ p, admissible p → u j ≤ suffixCount p j) ∧
        let S (j : ℕ) : ℤ := 2 * (u j : ℤ) - suffixCount m j
        (∃ a ≤ n, ∀ j ≤ n, S j ≤ S a) ∧
        ∀ a ≤ n,
          (∀ r : ℕ, Even r → ∃ t : Axis L R → Fin (r + 1),
            (∀ j i, alignedCoordinate t (e (b ⟨j, i⟩)) = if a ≤ j.val then (r : ℤ) else 0) ∧
            probeMin (signFamily L R D) hA t = (r : ℤ) * S a) ∧
          ((∀ r : ℕ, Even r → gridLevel (signFamily L R D) hA r = (r : ℤ) * S a) ↔
            cost q = (S a : ℝ)) ∧
          ∀ r : ℕ, ((bilateralAxes L R).card : ℝ) < r * (cost q - S a) →
            (r : ℤ) * S a < gridLevel (signFamily L R D) hA r := by
  classical
  intro hA
  let sorted := Tuple.sort (marginGap L R ∘ e)
  have hsorted : Monotone (marginGap L R ∘ (sorted.trans e)) :=
    Tuple.monotone_sort (marginGap L R ∘ e)
  obtain ⟨n, m, g, b₀, u, hg, hm, hgaps, hmins, _, _, _, _⟩ :=
    common_suffix_fill (sorted.trans e) hsorted D hA hk
  let b := b₀.trans sorted
  refine ⟨n,m,g,b,hg,hm,hgaps,?_⟩
  intro H C cost admissible
  obtain ⟨project, lift⟩ := rectangle_count_hull e b D g hm hgaps
  obtain ⟨v,hv,hmin,_,_,_,_⟩ := optimal_fill_rate L R D hk hne
  obtain ⟨q,hq,_,hqcost⟩ := project v hv
  have hfloor (p : Fin n → ℝ) (hp : p ∈ C) : l1Norm v ≤ cost p := by
    obtain ⟨x,hx,_,hxp⟩ := lift p hp
    exact (hmin x hx).trans_eq hxp
  have hvq : cost q = l1Norm v := hqcost.antisymm (hfloor q hq)
  refine ⟨q, hq, fun p hp => hqcost.trans (hfloor p hp), u, hmins, ?_⟩
  intro S
  constructor
  · let values := (range (n + 1)).image S
    have hnonempty : values.Nonempty := ⟨_, mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos _))⟩
    obtain ⟨a, ha, hamax⟩ := mem_image.mp (max'_mem values hnonempty)
    refine ⟨a, Nat.le_of_lt_succ (mem_range.mp ha), ?_⟩
    intro j hj
    have hmem : S j ∈ values := mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (le_max' values _ hmem).trans_eq hamax.symm
  · intro a ha
    let P := gridLevel (signFamily L R D) hA
    have step (r : ℕ) (t : Axis L R → Fin (r + 1))
        (ht : ∀ j i, alignedCoordinate t (e (b ⟨j, i⟩)) = if a ≤ j.val then (r : ℤ) else 0) :
        probeMin (signFamily L R D) hA t = (r : ℤ) * S a :=
      step_score_from_count_hull hA t e b a (u a) hm hgaps ht (hmins a ha).1 (hmins a ha).2
    have attain (r : ℕ) (hr : Even r) : ∃ t : Axis L R → Fin (r + 1),
        (∀ j i, alignedCoordinate t (e (b ⟨j, i⟩)) = if a ≤ j.val then (r : ℤ) else 0) ∧
        probeMin (signFamily L R D) hA t = (r : ℤ) * S a := by
      let t := evenStepProbe e b a r
      have ht := centered_evenStepProbe e b a r hr
      exact ⟨t, ht, step r t ht⟩
    have hupper (r : ℕ) : (P r : ℝ) ≤ r * l1Norm v := convex_upper hA v hv r
    have hlower (r : ℕ) : (r : ℝ) * l1Norm v - (bilateralAxes L R).card ≤ (P r : ℝ) :=
      convex_lower hA hk hne v hv hmin r
    have hstrict (r : ℕ) (hr : ((bilateralAxes L R).card : ℝ) < r * (cost q - S a)) :
        (r : ℤ) * S a < P r := by
      rw [hvq] at hr
      exact_mod_cast (show (r : ℝ) * (S a : ℝ) < (P r : ℝ) from by linarith [hlower r])
    refine ⟨attain, ?_, hstrict⟩
    rw [hvq]
    constructor
    · intro hall
      have heven (r : ℕ) (hr : Even r) : (P r : ℝ) = (r : ℝ) * (S a : ℝ) := by
        exact_mod_cast hall r hr
      have hM : (S a : ℝ) ≤ l1Norm v := by
        have ht := hupper 2
        rw [heven 2 (by decide)] at ht
        norm_num at ht
        linarith
      apply le_antisymm _ hM
      by_contra! hgap
      obtain ⟨i, hi⟩ := exists_nat_gt (((bilateralAxes L R).card : ℝ) / (l1Norm v - S a))
      have hgt := (div_lt_iff₀ (sub_pos.mpr hgap)).mp hi
      have hs : (i : ℝ) * (l1Norm v - S a) ≤
          ((i + i : ℕ) : ℝ) * (l1Norm v - S a) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right i i) (sub_nonneg.mpr hgap.le)
      have h := hstrict (i + i) (by rw [hvq]; exact hgt.trans_le hs)
      exact (ne_of_lt h) (hall (i + i) ⟨i, rfl⟩).symm
    · intro hδ r hr
      obtain ⟨t, _, ht⟩ := attain r hr
      apply le_antisymm
      · have h := hupper r
        rw [hδ] at h
        exact_mod_cast h
      · rw [← ht]
        exact le_max' _ _ (mem_image_of_mem _ (mem_univ t))

end D5.S3.Combinatorics.Polycubes.EvenClassBoundaryFill
