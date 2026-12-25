/- GID: D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OddClassBoundaryFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact odd-radius grid and class-boundary optima for two minimal feasible sets. -/
import D5.S3.Combinatorics.Polycubes.OrderedFillProbe
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The odd parity grid for a threshold with two minimal feasible positive sets. -/

set_option autoImplicit false

open Finset

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

namespace D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def subsetScore (A : Finset ι) (t : ι → ℤ) : ℤ := 2 * (∑ i ∈ A, t i) - ∑ i, t i

private theorem min_pair_score (A B : Finset ι) (t : ι → ℤ) :
    min (subsetScore A t) (subsetScore B t) =
      (∑ i ∈ A ∩ B, t i) - (∑ i ∈ univ \ (A ∪ B), t i) -
        |(∑ i ∈ A \ B, t i) - ∑ i ∈ B \ A, t i| := by
  have ha : (A ∩ B) ⊆ A := inter_subset_left
  have hb : (A ∩ B) ⊆ B := inter_subset_right
  have hA : ∑ i ∈ A \ B, t i = ∑ i ∈ A, t i - ∑ i ∈ A ∩ B, t i := by
    rw [← sum_sdiff ha (f := t)]
    simp
  have hB : ∑ i ∈ B \ A, t i = ∑ i ∈ B, t i - ∑ i ∈ A ∩ B, t i := by
    rw [← sum_sdiff hb (f := t)]
    simp [inter_comm A B]
  have hnot : ∑ i ∈ univ \ (A ∪ B), t i = ∑ i, t i - ∑ i ∈ A ∪ B, t i := by
    rw [← sum_sdiff (subset_univ (A ∪ B)) (f := t)]
    simp
  have ht := sum_union_inter (s₁ := A) (s₂ := B) (f := t)
  rw [hA,hB,hnot]
  unfold subsetScore
  rw [abs_eq_max_neg]
  omega

private theorem two_minimal_score (F : Set (Finset ι)) (A B : Finset ι)
    (hA : A ∈ F) (hB : B ∈ F) (hform : ∀ s ∈ F, A ⊆ s ∨ B ⊆ s)
    (t : ι → ℤ) (ht : ∀ i, 0 ≤ t i) :
    let val := (∑ i ∈ A ∩ B, t i) - (∑ i ∈ univ \ (A ∪ B), t i) -
      |(∑ i ∈ A \ B, t i) - ∑ i ∈ B \ A, t i|
    (∀ s ∈ F, val ≤ subsetScore s t) ∧ ∃ s ∈ F, val = subsetScore s t := by
  intro val
  have he : val = min (subsetScore A t) (subsetScore B t) := (min_pair_score _ _ _).symm
  rw [he]
  constructor
  · intro s hs
    have mono {E : Finset ι} (hEs : E ⊆ s) : subsetScore E t ≤ subsetScore s t := by
      have hcost : ∑ i ∈ E,t i ≤ ∑ i ∈ s,t i :=
        sum_le_sum_of_subset_of_nonneg hEs (fun i _ _ => ht i)
      unfold subsetScore
      omega
    rcases hform s hs with h | h
    · exact (min_le_left _ _).trans (mono h)
    · exact (min_le_right _ _).trans (mono h)
  · rcases le_total (subsetScore A t) (subsetScore B t) with h | h
    · exact ⟨A, hA, min_eq_left h⟩
    · exact ⟨B, hB, min_eq_right h⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def oddValue {h : ℕ} (i : Fin (h + 1)) : ℤ := 1 + 2 * (i.val : ℤ)

private theorem odd_two_minimal_nonnegative (F : Set (Finset ι)) (A B : Finset ι)
    (hA : A ∈ F) (hB : B ∈ F) (hform : ∀ s ∈ F, A ⊆ s ∨ B ⊆ s)
    (x : ι) (hx : A \ B = {x}) (hq : 1 ≤ (B \ A).card) (h : ℕ) :
    let r : ℤ := 2 * (h : ℤ) + 1
    let q : ℤ := (B \ A).card
    let M : ℤ := (A ∩ B).card * r - (univ \ (A ∪ B)).card -
      max (q - r) ((q - 1) % 2)
    (∀ t : ι → Fin (h + 1), ∃ s ∈ F, subsetScore s (fun i => oddValue (t i)) ≤ M) ∧
    ∃ t : ι → Fin (h + 1), (∀ s ∈ F, M ≤ subsetScore s (fun i => oddValue (t i))) := by
  intro r q M
  let C := A ∩ B
  let E := univ \ (A ∪ B)
  let Y := B \ A
  let penalty := max (q - r) ((q - 1) % 2)
  have hValue (a : Fin (h + 1)) : (1 : ℤ) ≤ oddValue a ∧ oddValue a ≤ r := by
    have ha := a.isLt
    unfold oddValue r
    omega
  have hlo (G : Finset ι) (t : ι → Fin (h + 1)) :
      (G.card : ℤ) ≤ ∑ i ∈ G, oddValue (t i) := by
    simpa using sum_le_sum (s := G) (f := fun _ => (1 : ℤ)) (fun i _ => (hValue (t i)).1)
  have hhi (G : Finset ι) (t : ι → Fin (h + 1)) :
      (∑ i ∈ G, oddValue (t i)) ≤ (G.card : ℤ) * r := by
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := G) (g := fun _ => r) (fun i _ => (hValue (t i)).2)
  have hscore (t : ι → Fin (h + 1)) :=
    two_minimal_score F A B hA hB hform (fun i => oddValue (t i))
      (fun i => (by have := (hValue (t i)).1; omega))
  have hxA : x ∈ A := (mem_sdiff.mp (by simp [hx] : x ∈ A \ B)).1
  have hxB : x ∉ B := (mem_sdiff.mp (by simp [hx] : x ∈ A \ B)).2
  have hqZ : 1 ≤ q := by dsimp [q]; exact_mod_cast hq
  constructor
  · intro t
    obtain ⟨_, s, hs, hscore_eq⟩ := hscore t
    rw [hx, sum_singleton] at hscore_eq
    refine ⟨s, hs, ?_⟩
    rw [← hscore_eq]
    have hc := hhi C t
    have he := hlo E t
    have hy := hlo Y t
    change q ≤ _ at hy
    have hsum : ∑ i ∈ Y, oddValue (t i) = q + 2 * (∑ i ∈ Y, ((t i).val : ℤ)) := by
      simp only [oddValue, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum, q, Y]
    have hpen : penalty ≤ |oddValue (t x) - ∑ i ∈ Y, oddValue (t i)| := by
      apply max_le
      · have hn := neg_le_abs (oddValue (t x) - ∑ i ∈ Y, oddValue (t i))
        have ht := (hValue (t x)).2
        omega
      · rw [hsum, abs_eq_max_neg]
        unfold oddValue
        omega
    change (∑ i ∈ C, oddValue (t i)) - (∑ i ∈ E, oddValue (t i)) -
        |oddValue (t x) - ∑ i ∈ Y, oddValue (t i)| ≤
      (C.card : ℤ) * r - E.card - penalty
    linarith only [hc, he, hpen]
  · let u := min r (q - (q - 1) % 2)
    have hu : 1 ≤ u ∧ u ≤ r ∧ u % 2 = 1 := by
      dsimp [u, r]
      omega
    let a : Fin (h + 1) := ⟨((u-1)/2).toNat, by dsimp [r] at hu; omega⟩
    have ha : oddValue a = u := by dsimp [oddValue, a]; omega
    let high : Fin (h + 1) := ⟨h, Nat.lt_succ_self _⟩
    let t : ι → Fin (h + 1) := fun i =>
      if i ∈ C then high else if i = x then a else 0
    have hc : ∑ i ∈ C, oddValue (t i) = (C.card : ℤ) * r := by
      calc
        _ = ∑ _ ∈ C, r := sum_congr rfl (fun i hi => by simp [t, hi, high, oddValue, r, add_comm])
        _ = _ := by simp
    have hRead (i : ι) (hiC : i ∉ C) (hix : i ≠ x) : oddValue (t i) = 1 := by
      simp [t, hiC, hix, oddValue]
    have he : ∑ i ∈ E, oddValue (t i) = E.card := by
      calc
        _ = ∑ _ ∈ E, (1 : ℤ) := sum_congr rfl fun i hi => by
          have hiU := (mem_sdiff.mp hi).2
          exact hRead i (fun hiC => hiU (mem_union_left _ (mem_inter.mp hiC).1))
            (fun hix => hiU (hix ▸ mem_union_left _ hxA))
        _ = _ := by simp
    have hy : ∑ i ∈ Y, oddValue (t i) = q := by
      calc
        _ = ∑ _ ∈ Y, (1 : ℤ) := sum_congr rfl fun i hi => by
          obtain ⟨hiB, hiA⟩ := mem_sdiff.mp hi
          exact hRead i (fun hiC => hiA (mem_inter.mp hiC).1) (fun hix => hxB (hix ▸ hiB))
        _ = q := by simp [q,Y]
    have hxc : x ∉ C := fun hi => hxB (mem_inter.mp hi).2
    have hxt : oddValue (t x) = u := by simp [t, hxc, ha]
    have huq : u ≤ q := by dsimp [u]; omega
    have hgap : |u - q| = penalty := by
      rw [abs_of_nonpos (sub_nonpos.mpr huq)]
      dsimp [u, penalty]
      omega
    refine ⟨t, fun s hs => ?_⟩
    have hval := (hscore t).1 s hs
    rw [hx, sum_singleton] at hval
    change (∑ i ∈ C, oddValue (t i)) - (∑ i ∈ E, oddValue (t i)) -
        |oddValue (t x) - ∑ i ∈ Y, oddValue (t i)| ≤ _ at hval
    rw [hc, he, hxt, hy, hgap] at hval
    exact hval

end

/-- The sign vector assigning positive signs to the given coalition. -/
def coalSign {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ℤ :=
  if i ∈ S then 1 else -1

private theorem sign_score {k : ℕ} (S : Finset (Fin k)) (v : Fin k → ℤ) :
    (∑ i, coalSign S i * v i) = subsetScore S v := by
  unfold coalSign subsetScore
  simp only [ite_mul, one_mul, neg_mul, one_mul]
  rw [show (∑ i, if i ∈ S then v i else -v i) =
      (∑ i, if i ∈ S then 2 * v i else 0) - ∑ i, v i by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i hi
        split <;> omega]
  rw [← sum_filter]
  simp only [filter_mem_eq_inter, univ_inter, mul_sum]

/-- A feasible sign vector is the representative of a coalition. -/
theorem every_coalSign {k : ℕ} (w : Fin k → ℤ) (H : ℤ)
    {s : Fin k → ℤ} (hs : s ∈ thresholdSigns w H) : ∃ S, coalSign S = s := by
  classical
  let S := univ.filter (fun i => s i = 1)
  refine ⟨S, ?_⟩
  funext i
  rcases ((mem_thresholdSigns w H s).mp hs).1 i with hi | hi
  · simp [coalSign, S, hi]
  · simp [coalSign, S, hi]

private theorem grid_index_readout {h : ℕ} (i : Fin (h+1)) :
    D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered
      (⟨h + 1 + i.val, by have := i.isLt; omega⟩ : Fin ((2*h+1)+1)) = oddValue i := by
  change 2 * ((h + 1 + i.val : ℕ) : ℤ) - ((2*h+1 : ℕ) : ℤ) = 1 + 2 * (i.val : ℤ)
  omega

private theorem odd_coord_label {h : ℕ} (j : Fin ((2*h+1)+1))
    (hj : 0 ≤ D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered j) :
    ∃ i : Fin (h+1), oddValue i =
      D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered j := by
  unfold D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered at hj ⊢
  have hb := j.isLt
  refine ⟨⟨j.val - (h + 1), by omega⟩, ?_⟩
  change 1 + 2 * ((j.val - (h+1) : ℕ) : ℤ) = 2 * (j.val : ℤ) - ((2*h+1 : ℕ) : ℤ)
  omega

/-- A coalition is feasible exactly at the threshold on its signed weight. -/
theorem coalSign_threshold {k : ℕ} (w : Fin k → ℤ) (H : ℤ) (S : Finset (Fin k)) :
    coalSign S ∈ thresholdSigns w H ↔ H ≤ 2 * (∑ i ∈ S, w i) - ∑ i, w i := by
  rw [mem_thresholdSigns]
  have hsign : ∀ i, coalSign S i = 1 ∨ coalSign S i = -1 := by
    intro i
    unfold coalSign
    split <;> simp
  have hsum : ∑ i, w i * coalSign S i = subsetScore S w := by
    simpa only [mul_comm] using sign_score S w
  change ((∀ i, coalSign S i = 1 ∨ coalSign S i = -1) ∧ H ≤ (∑ i, w i * coalSign S i)) ↔ _
  rw [hsum]
  simp [hsign, subsetScore]

/-- Exact original-grid optimum of an odd rectangle whose aligned sign family
is generated under inclusion by two winning coalitions. -/
private theorem odd_rectangle_value {d k : ℕ} (L R : Fin d → ℕ) (D h : ℕ)
    (numbering : Fin k ≃ Axis L R) (hk : (bilateralAxes L R).card ≤ D)
    (hS : (signFamily L R D).Nonempty)
    (A B : Finset (Fin k)) (x : Fin k) (hx : A \ B = {x}) (hq : 1 ≤ (B \ A).card)
    (hF : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (numbering i)) - ∑ i, marginGap L R (numbering i) ↔
      A ⊆ S ∨ B ⊆ S) :
    let r : ℤ := 2 * (h : ℤ) + 1
    let q := (B \ A).card
    gridLevel (signFamily L R D) hS (2*h+1) =
      (A ∩ B).card * r - (univ \ (A ∪ B)).card -
      max ((q : ℤ) - r) (((q : ℤ) - 1) % 2) := by
  classical
  let r := 2*h+1
  let H := 2 * (D : ℤ) - baseCapacity L R
  let w := marginGap L R ∘ numbering
  let T := thresholdSigns w H
  let F : Set (Finset (Fin k)) := {S | A ⊆ S ∨ B ⊆ S}
  let M : ℤ := (A ∩ B).card * (2 * (h : ℤ) + 1) - (univ \ (A ∪ B)).card -
      max ((B \ A).card - (2 * (h : ℤ) + 1))
        ((((B \ A).card : ℤ) - 1) % 2)
  dsimp only
  change gridLevel (signFamily L R D) hS r = M
  have hA : A ∈ F := Or.inl Subset.rfl
  have hB : B ∈ F := Or.inr Subset.rfl
  have hmem (S : Finset (Fin k)) : coalSign S ∈ T ↔ S ∈ F :=
    (coalSign_threshold w H S).trans (hF S)
  have hT : T.Nonempty := ⟨coalSign A, (hmem A).2 hA⟩
  obtain ⟨upper, b, lower⟩ := odd_two_minimal_nonnegative F A B hA hB
    (fun _ hmem => hmem) x hx hq h
  let sorted := Tuple.sort (marginGap L R ∘ numbering)
  have hsort : Monotone (marginGap L R ∘ (sorted.trans numbering)) :=
    Tuple.monotone_sort (marginGap L R ∘ numbering)
  obtain ⟨t, ht, _, hopt, _⟩ := ordered_fill_probe (sorted.trans numbering) hsort D r hS hk
  have hcenter (t : Axis L R → Fin (r+1)) (i : Fin k) :
      D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered (alignProbe numbering t i) =
        alignedCoordinate t (numbering i) :=
    centered_alignIndex _ _
  have hdot (v : Axis L R → Fin (r+1)) (x : Fin k → Fin (h+1))
      (hx : ∀ i, oddValue (x i) = alignedCoordinate v (numbering i)) (S : Finset (Fin k)) :
      probeDot (alignProbe numbering v) (coalSign S) = subsetScore S (fun i => oddValue (x i)) := by
    rw [← sign_score]
    unfold probeDot
    apply sum_congr rfl
    intro i _
    change coalSign S i * D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered
      (alignProbe numbering v i) = _
    rw [hcenter, hx]
  apply le_antisymm
  · have hlabel (i : Fin k) :
        ∃ j : Fin (h+1), oddValue j = alignedCoordinate t (numbering i) := by
      obtain ⟨j,hj⟩ := odd_coord_label (alignProbe numbering t i) (by rw [hcenter]; exact ht _)
      exact ⟨j, hj.trans (hcenter t i)⟩
    choose x hx using hlabel
    obtain ⟨S,hSF,hscore⟩ := upper x
    rw [← hopt, min_aligned numbering D hS hT t]
    exact (probeMin_le_dot T hT _ ((hmem S).2 hSF)).trans ((hdot t x hx S).trans_le hscore)
  · let v : Axis L R → Fin (r+1) := fun i => alignIndex i
      ⟨h+1+(b (numbering.symm i)).val, by have := (b (numbering.symm i)).isLt; omega⟩
    have hb (i : Fin k) : oddValue (b i) = alignedCoordinate v (numbering i) := by
      rw [← hcenter]
      change oddValue (b i) =
        D5.S3.Combinatorics.Polycubes.OrderedFillProbe.centered (alignIndex _ (alignIndex _ _))
      rw [alignIndex_twice]
      simpa only [Equiv.symm_apply_apply] using (grid_index_readout (b i)).symm
    have hmin : M ≤ probeMin (signFamily L R D) hS v := by
      rw [min_aligned numbering D hS hT v]
      apply le_min'
      intro u hu
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
      obtain ⟨S,rfl⟩ := every_coalSign w H hs
      rw [hdot v b hb]
      exact lower S ((hmem S).1 hs)
    exact hmin.trans (le_max' _ _ (mem_image_of_mem _ (mem_univ v)))

private theorem equality_threshold (q : ℤ) (hq : 3 ≤ q) (r : ℤ) (hr : 1 ≤ r) (hodd : r % 2 = 1) :
    min (q - 1) |q - r| = max (q - r) ((q - 1) % 2) ↔
      r ≤ q + ((q - 1) % 2) := by
  by_cases h : r ≤ q
  · rw [abs_of_nonneg (by omega : 0 ≤ q-r), min_eq_right (by omega)]
    have hp : (q - 1) % 2 ≤ q - r := by omega
    rw [max_eq_left hp]
    simp [show r ≤ q + (q - 1) % 2 by omega]
  · rw [abs_of_neg (by omega : q-r < 0), max_eq_right (by omega)]
    rw [min_def]
    split <;> omega

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def cutoffProbe (w : ι → ℤ) (r a : ℤ) (i : ι) : ℤ :=
  if a ≤ w i then r else 1

omit [Fintype ι] [DecidableEq ι] in
private theorem cutoff_sum_high (w : ι → ℤ) (r a : ℤ) (E : Finset ι)
    (hE : ∀ i ∈ E, a ≤ w i) :
    ∑ i ∈ E, cutoffProbe w r a i = (E.card : ℤ) * r := by
  calc
    _ = ∑ i ∈ E, r := sum_congr rfl (fun i hi => by simp [cutoffProbe,hE i hi])
    _ = _ := by simp

omit [Fintype ι] [DecidableEq ι] in
private theorem cutoff_sum_low (w : ι → ℤ) (r a : ℤ) (E : Finset ι)
    (hE : ∀ i ∈ E, w i < a) :
    ∑ i ∈ E, cutoffProbe w r a i = E.card := by
  calc
    _ = ∑ i ∈ E, (1 : ℤ) := sum_congr rfl (fun i hi => by simp [cutoffProbe, (hE i hi).not_ge])
    _ = _ := by simp

omit [Fintype ι] in
private theorem cutoff_exclusive_floor (w : ι → ℤ) (r a : ℤ) (hr : 1 ≤ r)
    (B : Finset ι) (x : ι) (hq : 1 ≤ B.card)
    (hw : 1 < B.card → ∀ j ∈ B, w j < w x) :
    min ((B.card : ℤ) - 1) |(B.card : ℤ) - r| ≤
      |cutoffProbe w r a x - ∑ i ∈ B, cutoffProbe w r a i| := by
  by_cases hq1 : 1 < B.card
  · by_cases hx : a ≤ w x
    · by_cases hHigh : ∃ j ∈ B, a ≤ w j
      · obtain ⟨j, hj, hja⟩ := hHigh
        have hRest : ((B.erase j).card : ℤ) ≤ ∑ i ∈ B.erase j, cutoffProbe w r a i := by
          simpa using (sum_le_sum (s := B.erase j) (f := fun _ => (1 : ℤ)) fun i _ => by
            unfold cutoffProbe
            split <;> omega)
        have hCard := card_erase_of_mem hj
        have hSum := sum_erase_add B (cutoffProbe w r a) hj
        have hRead : cutoffProbe w r a j = r := by simp [cutoffProbe, hja]
        have hReadX : cutoffProbe w r a x = r := by simp [cutoffProbe, hx]
        rw [hRead] at hSum
        rw [hReadX, abs_sub_comm r (∑ i ∈ B, cutoffProbe w r a i)]
        exact (min_le_left _ _).trans (by
          have := le_abs_self ((∑ i ∈ B, cutoffProbe w r a i) - r)
          omega)
      · have hlow : ∀ i ∈ B, w i < a := fun i hi =>
          lt_of_not_ge fun h => hHigh ⟨i, hi, h⟩
        rw [cutoff_sum_low w r a B hlow, cutoffProbe, ite_eq_left hx, abs_sub_comm r (B.card : ℤ)]
        exact min_le_right _ _
    · have hlow : ∀ i ∈ B, w i < a := fun i hi => (hw hq1 i hi).trans (lt_of_not_ge hx)
      rw [cutoff_sum_low w r a B hlow, cutoffProbe, ite_eq_right hx, abs_sub_comm 1 (B.card : ℤ)]
      exact (min_le_left _ _).trans (le_abs_self _)
  · have he : B.card = 1 := by omega
    rw [he]
    simp

private theorem separator (w : ι → ℤ) (S : Finset ι)
    (hw : ∀ i ∈ S, ∀ j ∉ S, w j < w i) :
    ∃ a : ℤ, ∀ i, a ≤ w i ↔ i ∈ S := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := mem_image.mp (min'_mem (S.image w) (hS.image w))
    refine ⟨w i, ?_⟩
    intro j
    constructor
    · intro hj
      by_contra hn
      exact (hw i hi j hn).not_ge hj
    · intro h
      rw [hmin]
      exact min'_le _ _ (mem_image_of_mem _ h)
  · by_cases ha : (univ : Finset ι).Nonempty
    · let ma := (univ.image w).max' (ha.image w)
      refine ⟨ma+1, fun i => ?_⟩
      have ht := le_max' (univ.image w) (w i) (mem_image_of_mem _ (mem_univ _))
      have hs : i ∉ S := fun hi => hS ⟨i,hi⟩
      simp only [hs, iff_false]
      change ¬ ma + 1 ≤ w i
      omega
    · exact ⟨0, fun i => (ha ⟨i,mem_univ i⟩).elim⟩

private theorem cutoff_optimum (w : ι → ℤ) (r : ℤ) (hr : 1 ≤ r)
    (F : Set (Finset ι)) (A B : Finset ι)
    (hA : A ∈ F) (hB : B ∈ F) (hF : ∀ S ∈ F, A ⊆ S ∨ B ⊆ S)
    (x : ι) (hsingle : A \ B = {x}) (hq : 1 ≤ (B \ A).card)
    (hCommon : ∀ i ∈ A ∩ B, ∀ j ∉ A ∩ B, w j < w i)
    (hExc : ∀ i ∈ A ∪ B, ∀ j ∉ A ∪ B, w j < w i)
    (hOther : 1 < (B \ A).card → ∀ j ∈ B \ A, w j < w x) :
    let q := (B \ A).card
    let M : ℤ := (A ∩ B).card * r - (univ \ (A ∪ B)).card -
      min ((q : ℤ) - 1) |(q : ℤ) - r|
    (∀ a : ℤ, ∃ S ∈ F, subsetScore S (cutoffProbe w r a) ≤ M) ∧
      ∃ a : ℤ, ∀ S ∈ F, M ≤ subsetScore S (cutoffProbe w r a) := by
  classical
  intro q M
  let C := A ∩ B
  let E := univ \ (A ∪ B)
  let Y := B \ A
  let penalty := min ((q : ℤ) - 1) |(q : ℤ) - r|
  have hscore (a : ℤ) :=
    two_minimal_score F A B hA hB hF (cutoffProbe w r a) (fun i => by
      unfold cutoffProbe
      split <;> omega)
  have readout (a : ℤ) :
      (∀ S ∈ F, (∑ i ∈ C, cutoffProbe w r a i) - (∑ i ∈ E, cutoffProbe w r a i) -
        |cutoffProbe w r a x - ∑ i ∈ Y, cutoffProbe w r a i| ≤
          subsetScore S (cutoffProbe w r a)) ∧
      (∃ S ∈ F, (∑ i ∈ C, cutoffProbe w r a i) - (∑ i ∈ E, cutoffProbe w r a i) -
        |cutoffProbe w r a x - ∑ i ∈ Y, cutoffProbe w r a i| =
          subsetScore S (cutoffProbe w r a)) := by
    simpa [C,E,Y,hsingle] using hscore a
  constructor
  · intro a
    obtain ⟨_, S, hS, hval⟩ := readout a
    refine ⟨S, hS, ?_⟩
    have hc : (∑ i ∈ C, cutoffProbe w r a i) ≤ (C.card : ℤ) * r := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := C) (g := fun _ => r) fun i _ => by
          unfold cutoffProbe
          split <;> omega)
    have he : (E.card : ℤ) ≤ ∑ i ∈ E, cutoffProbe w r a i := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using
        (sum_le_sum (s := E) (f := fun _ => (1 : ℤ)) fun i _ => by
          unfold cutoffProbe
          split <;> omega)
    have hd := cutoff_exclusive_floor w r a hr Y x hq hOther
    change penalty ≤ _ at hd
    rw [← hval]
    change _ ≤ (C.card : ℤ) * r - (E.card : ℤ) - penalty
    linarith only [hc, he, hd]
  · have hx : x ∈ A \ B := by simp [hsingle]
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxB : x ∉ B := (mem_sdiff.mp hx).2
    obtain ⟨a, ha⟩ := separator w C hCommon
    have hc : ∑ i ∈ C, cutoffProbe w r a i = (C.card : ℤ) * r :=
      cutoff_sum_high w r a C fun i hi => (ha i).2 hi
    have hOutside (i : ι) (hi : i ∉ C) : w i < a :=
      lt_of_not_ge fun h => hi ((ha i).1 h)
    have he : ∑ i ∈ E, cutoffProbe w r a i = E.card :=
      cutoff_sum_low w r a E fun i hi => hOutside i fun hh =>
        (mem_sdiff.mp hi).2 (mem_union_left _ (mem_inter.mp hh).1)
    have hy : ∑ i ∈ Y, cutoffProbe w r a i = (q : ℤ) :=
      cutoff_sum_low w r a Y fun i hi => hOutside i fun hh =>
        (mem_sdiff.mp hi).2 (mem_inter.mp hh).1
    have hxa : cutoffProbe w r a x = 1 := by
      simp [cutoffProbe, (hOutside x (fun hh => hxB (mem_inter.mp hh).2)).not_ge]
    have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have scoreA : ∀ S ∈ F, (C.card : ℤ) * r - E.card - ((q : ℤ) - 1) ≤
        subsetScore S (cutoffProbe w r a) := by
      intro S hS
      have hh := (readout a).1 S hS
      rw [hc, he, hy, hxa, abs_sub_comm (1 : ℤ),
        abs_of_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) - 1)] at hh
      exact hh
    by_cases hp : (q : ℤ) - 1 ≤ |(q : ℤ) - r|
    · refine ⟨a, fun S hS => ?_⟩
      simpa only [M, min_eq_left hp] using scoreA S hS
    · have hq1 : 1 < q := by
        have hq0 : 0 ≤ |(q : ℤ) - r| := abs_nonneg _
        omega
      let upper : Finset ι := insert x C
      have hKey : ∀ i ∈ upper, ∀ j ∉ upper, w j < w i := by
        intro i hi j hj
        have hjx : j ≠ x := fun h => hj (mem_insert.mpr (Or.inl h))
        have hjC : j ∉ C := fun h => hj (mem_insert.mpr (Or.inr h))
        rcases mem_insert.mp hi with rfl | hi
        · by_cases hjB : j ∈ B
          · have hnA : j ∉ A := fun h => hjC (mem_inter.mpr ⟨h,hjB⟩)
            exact hOther hq1 j (mem_sdiff.mpr ⟨hjB, hnA⟩)
          · have hnA : j ∉ A := fun h => hjx (by
              have hh : j ∈ A \ B := mem_sdiff.mpr ⟨h,hjB⟩
              simpa [hsingle] using hh)
            exact hExc i (mem_union_left _ hxA) j fun h => (mem_union.mp h).elim hnA hjB
        · exact hCommon i hi j hjC
      obtain ⟨b, hb⟩ := separator w upper hKey
      have hbC : ∑ i ∈ C, cutoffProbe w r b i = (C.card : ℤ) * r :=
        cutoff_sum_high w r b C fun i hi => (hb i).2 (mem_insert.mpr (Or.inr hi))
      have hxB' : cutoffProbe w r b x = r := by
        simp [cutoffProbe, (hb x).2 (mem_insert_self _ _)]
      have hbE : ∑ i ∈ E, cutoffProbe w r b i = E.card :=
        cutoff_sum_low w r b E fun i hi => lt_of_not_ge fun h => by
          have hu := (hb i).1 h
          have hn := (mem_sdiff.mp hi).2
          rcases mem_insert.mp hu with rfl | hc
          · exact hn (mem_union_left _ hxA)
          · exact hn (mem_union_left _ (mem_inter.mp hc).1)
      have hbY : ∑ i ∈ Y, cutoffProbe w r b i = (q : ℤ) :=
        cutoff_sum_low w r b Y fun i hi => lt_of_not_ge fun h => by
          obtain ⟨hiB,hiA⟩ := mem_sdiff.mp hi
          rcases mem_insert.mp ((hb i).1 h) with rfl | hc
          · exact hxB hiB
          · exact hiA (mem_inter.mp hc).1
      refine ⟨b, fun S hS => ?_⟩
      have hh := (readout b).1 S hS
      rw [hbC, hbE, hbY, hxB', abs_sub_comm r] at hh
      simpa only [M, min_eq_right (le_of_lt (lt_of_not_ge hp))] using hh

private def actualCutoff {d k h : ℕ} {L R : Fin d → ℕ} (e : Fin k ≃ Axis L R) (a : ℤ) :
    Axis L R → Fin (2*h+1+1) :=
  fun i => alignIndex i ⟨if a ≤ marginGap L R (e (e.symm i)) then 2*h+1 else h+1, by
    split <;> omega⟩

end

private theorem actualCutoff_coord {d k h : ℕ} {L R : Fin d → ℕ} (e : Fin k ≃ Axis L R)
    (a : ℤ) (i : Fin k) :
    alignedCoordinate (actualCutoff (h := h) e a) (e i) =
      cutoffProbe (marginGap L R ∘ e) (2 * (h : ℤ) + 1) a i := by
  unfold alignedCoordinate
  rw [← centered_alignIndex]
  change centered (alignIndex _ (alignIndex _ _)) = _
  rw [alignIndex_twice]
  simp only [centered, cutoffProbe, Function.comp_apply, Equiv.symm_apply_apply]
  split <;> omega

private theorem actualCutoff_unique {d k h : ℕ} {L R : Fin d → ℕ}
    (e : Fin k ≃ Axis L R) (a : ℤ) (t : Axis L R → Fin (2*h+1+1))
    (ht : ∀ i, alignedCoordinate t (e i) =
      cutoffProbe (marginGap L R ∘ e) (2 * (h : ℤ) + 1) a i) :
    t = actualCutoff (h := h) e a := by
  funext i
  have hcoord := (ht (e.symm i)).trans (actualCutoff_coord e a (e.symm i)).symm
  simp only [Equiv.apply_symm_apply] at hcoord
  unfold alignedCoordinate at hcoord
  rw [← centered_alignIndex, ← centered_alignIndex] at hcoord
  have heq : alignIndex i (t i) = alignIndex i (actualCutoff e a i) := by
    apply Fin.ext
    unfold centered at hcoord
    omega
  exact (alignIndex_twice i (t i)).symm.trans
    ((congrArg (alignIndex i) heq).trans (alignIndex_twice i _))

private theorem cutoff_transport {d k h : ℕ} {L R : Fin d → ℕ}
    (numbering : Fin k ≃ Axis L R) (D : ℕ) (hS : (signFamily L R D).Nonempty)
    (A B : Finset (Fin k)) (a : ℤ)
    (hF : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (numbering i)) - ∑ i, marginGap L R (numbering i) ↔
      A ⊆ S ∨ B ⊆ S) (M : ℤ) :
    let r := (2 * (h : ℤ) + 1)
    let t := actualCutoff (h := h) numbering a
    let score := cutoffProbe (marginGap L R ∘ numbering) r a
    ((∀ S : Finset (Fin k), A ⊆ S ∨ B ⊆ S → M ≤ subsetScore S score) →
      M ≤ probeMin (signFamily L R D) hS t) ∧
    ((∃ S : Finset (Fin k), (A ⊆ S ∨ B ⊆ S) ∧ subsetScore S score ≤ M) →
      probeMin (signFamily L R D) hS t ≤ M) := by
  classical
  intro r t score
  let W := marginGap L R ∘ numbering
  let H := 2 * (D : ℤ) - baseCapacity L R
  let T := thresholdSigns W H
  have hmember (S : Finset (Fin k)) : coalSign S ∈ T ↔ A ⊆ S ∨ B ⊆ S :=
    (coalSign_threshold W H S).trans (hF S)
  have hT : T.Nonempty := ⟨coalSign A, (hmember A).2 (Or.inl Subset.rfl)⟩
  have hdot (S : Finset (Fin k)) :
      probeDot (alignProbe numbering t) (coalSign S) = subsetScore S score := by
    rw [← sign_score]
    apply sum_congr rfl
    intro i _
    change coalSign S i * centered (alignProbe numbering t i) = _
    rw [show centered (alignProbe numbering t i) = alignedCoordinate t (numbering i)
      from centered_alignIndex _ _, actualCutoff_coord numbering a i]
  rw [min_aligned numbering D hS hT t]
  constructor
  · intro hl
    apply le_min'
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    obtain ⟨P,rfl⟩ := every_coalSign W H hs
    rw [hdot]
    exact hl P ((hmember P).1 hs)
  · rintro ⟨S, hSF, hle⟩
    exact (probeMin_le_dot T hT _ ((hmember S).2 hSF)).trans (by rwa [hdot])

section
variable {ι : Type*} [DecidableEq ι]

private def weight (w : ι → ℤ) (X : Finset ι) : ℤ := ∑ i ∈ X, w i

/-- Replacing one member of a feasible coalition by an outsider to make it
infeasible requires a strictly smaller weight. -/
theorem exchange_weight (w : ι → ℤ) (Q : ℤ)
    (X : Finset ι) {i j : ι} (hi : i ∈ X) (hj : j ∉ X)
    (hwin : Q ≤ weight w X) (hlose : weight w (insert j (X.erase i)) < Q) :
    w j < w i := by
  have hnot : j ∉ X.erase i := fun h => hj (mem_of_mem_erase h)
  have hsum := sum_erase_add _ w hi
  have hsum' := sum_insert hnot (f := w)
  dsimp [weight] at hwin hlose
  omega

/-- A threshold family generated under inclusion by two sets cannot have at least
two exclusive elements on both sides. -/
private theorem one_exclusive_side_singleton (w : ι → ℤ) (Q : ℤ) (A B : Finset ι)
    (hA : ¬ A ⊆ B) (hB : ¬ B ⊆ A)
    (h : ∀ X, Q ≤ weight w X ↔ A ⊆ X ∨ B ⊆ X) :
    (A \ B).card = 1 ∨ (B \ A).card = 1 := by
  have hposA : 0 < (A \ B).card := by
    rw [card_pos, sdiff_nonempty]
    exact hA
  have hposB : 0 < (B \ A).card := by
    rw [card_pos, sdiff_nonempty]
    exact hB
  by_contra! hcontra
  obtain ⟨a, ha⟩ := card_pos.mp hposA
  obtain ⟨b, hb⟩ := card_pos.mp hposB
  have hcomp (X Y : Finset ι) (g : ∀ Z, Q ≤ weight w Z ↔ X ⊆ Z ∨ Y ⊆ Z)
      {i j : ι} (hi : i ∈ X \ Y) (hj : j ∈ Y \ X)
      (hcard : 1 < (Y \ X).card) : w j < w i := by
    obtain ⟨hiX, hiY⟩ := mem_sdiff.mp hi
    obtain ⟨hjY, hjX⟩ := mem_sdiff.mp hj
    have hja : j ≠ i := fun e => hiY (e ▸ hjY)
    have hnoX : ¬ X ⊆ insert j (X.erase i) := by
      intro hh
      have hi' := hh hiX
      simp [hja.symm] at hi'
    have hnoY : ¬ Y ⊆ insert j (X.erase i) := by
      intro hh
      have hsub : Y \ X ⊆ {j} := by
        intro x hx
        obtain ⟨hxY,hxX⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp (hh hxY) with he | he
        · simpa only [mem_singleton] using he
        · exact (hxX (mem_of_mem_erase he)).elim
      have hle := card_le_card hsub
      simp at hle
      omega
    apply exchange_weight w Q X hiX hjX ((g X).2 (Or.inl Subset.rfl))
    exact lt_of_not_ge fun hge => ((g _).1 hge).elim hnoX hnoY
  have hab := hcomp A B h ha hb (by omega)
  have hba := hcomp B A (fun X => (h X).trans or_comm) hb ha (by omega)
  omega

private theorem strict_common_weight (w : ι → ℤ) (Q : ℤ) (A B : Finset ι)
    (h : ∀ X, Q ≤ weight w X ↔ A ⊆ X ∨ B ⊆ X)
    {i j : ι} (hi : i ∈ A ∩ B) (hj : j ∉ A ∩ B) : w j < w i := by
  obtain ⟨hiA, hiB⟩ := mem_inter.mp hi
  have hswap (X : Finset ι) (hiX : i ∈ X) (hjX : j ∉ X)
      (hwin : Q ≤ weight w X) : w j < w i := by
    apply exchange_weight w Q X hiX hjX hwin
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    have hmem : i ∉ insert j (X.erase i) := by simp [hji.symm]
    exact lt_of_not_ge fun hh => ((h _).mp hh).elim
      (fun ha => hmem (ha hiA)) (fun hb => hmem (hb hiB))
  by_cases hjA : j ∈ A
  · exact hswap B hiB (fun hjB => hj (mem_inter.mpr ⟨hjA,hjB⟩))
      ((h B).2 (Or.inr Subset.rfl))
  · exact hswap A hiA hjA ((h A).2 (Or.inl Subset.rfl))

private theorem strict_excluded_weight (w : ι → ℤ) (Q : ℤ) (A B : Finset ι)
    (h : ∀ X, Q ≤ weight w X ↔ A ⊆ X ∨ B ⊆ X)
    (hB : ¬ B ⊆ A)
    {i j : ι} (hi : i ∈ A) (hj : j ∉ A ∪ B) : w j < w i := by
  have hjA : j ∉ A := fun hmem => hj (mem_union_left _ hmem)
  have hjB : j ∉ B := fun hmem => hj (mem_union_right _ hmem)
  have hji : j ≠ i := fun e => hjA (e.symm ▸ hi)
  apply exchange_weight w Q A hi hjA ((h A).2 (Or.inl Subset.rfl))
  have hnotA : ¬ A ⊆ insert j (A.erase i) := by
    intro hsub
    have himem := hsub hi
    simp [hji.symm] at himem
  have hnotB : ¬ B ⊆ insert j (A.erase i) := by
    intro hsub
    apply hB
    intro x hx
    rcases mem_insert.mp (hsub hx) with e | he
    · exact (hjB (e ▸ hx)).elim
    · exact mem_of_mem_erase he
  exact lt_of_not_ge fun hwin => ((h _).mp hwin).elim hnotA hnotB

private theorem strict_exclusive_weight (w : ι → ℤ) (Q : ℤ) (A B : Finset ι)
    (h : ∀ X, Q ≤ weight w X ↔ A ⊆ X ∨ B ⊆ X)
    (hB : 1 < (B \ A).card) {i j : ι} (hi : i ∈ A \ B) (hj : j ∈ B \ A) :
    w j < w i := by
  obtain ⟨hiA, hiB⟩ := mem_sdiff.mp hi
  obtain ⟨hjB, hjA⟩ := mem_sdiff.mp hj
  have hji : j ≠ i := fun e => hjA (e.symm ▸ hiA)
  apply exchange_weight w Q A hiA hjA ((h A).2 (Or.inl Subset.rfl))
  have hnotA : ¬ A ⊆ insert j (A.erase i) := by
    intro hsub
    have himem := hsub hiA
    simp [hji.symm] at himem
  have hnotB : ¬ B ⊆ insert j (A.erase i) := by
    intro hsub
    have hsubset : B \ A ⊆ {j} := by
      intro x hx
      obtain ⟨hxB,hxA⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp (hsub hxB) with e | he
      · simpa only [mem_singleton] using e
      · exact (hxA (mem_of_mem_erase he)).elim
    have := card_le_card hsubset
    simp at this
    omega
  exact lt_of_not_ge fun hwin => ((h _).mp hwin).elim hnotA hnotB

end

private theorem compare_odd_penalties (q : ℤ) (hq : 1 ≤ q) (r : ℤ) (hr : 1 ≤ r)
    (hodd : r % 2 = 1) :
    min (q - 1) |q - r| = max (q - r) ((q - 1) % 2) ↔
      q ≤ 2 ∨ r ≤ q + ((q - 1) % 2) := by
  by_cases hsmall : q ≤ 2
  · have heq : q = 1 ∨ q = 2 := by omega
    rcases heq with rfl | rfl
    · rw [min_eq_left (by have := abs_nonneg (1-r); omega), max_eq_right (by omega)]
      simp
    · have habs : (1 : ℤ) ≤ |2-r| := by
        by_cases h : (0 : ℤ) ≤ 2-r
        · rw [abs_of_nonneg h]
          omega
        · rw [abs_of_neg (by omega)]
          omega
      rw [min_eq_left (by omega), max_eq_right (by omega)]
      simp
  · simpa only [hsmall, false_or] using
      equality_threshold q (by omega) r hr hodd

private theorem two_minimal_distance {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (A B : Finset (Fin k))
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A)
    (hF : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      A ⊆ S ∨ B ⊆ S) :
    (bilateralAxes L R).card < D := by
  classical
  have hneA : ¬ A ⊆ ∅ := fun h => hAB (h.trans (empty_subset _))
  have hneB : ¬ B ⊆ ∅ := fun h => hBA (h.trans (empty_subset _))
  have hEmpty := fun h => ((hF ∅).mp h).elim hneA hneB
  rw [sum_empty, mul_zero] at hEmpty
  have hGap : (∑ i, marginGap L R (e i)) =
      ∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i| := by
    calc
      _ = ∑ i : Axis L R, marginGap L R i := e.sum_comp (marginGap L R)
      _ = _ := sum_coe_sort (bilateralAxes L R) (fun i => |(L i : ℤ) - R i|)
  rw [hGap] at hEmpty
  have hStrict : -(∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i|) <
      2 * (D : ℤ) - baseCapacity L R := lt_of_not_ge (by simpa only [zero_sub] using hEmpty)
  have hIndicator (g : Fin d → ℤ) : (∑ i, if i ∈ bilateralAxes L R then g i else 0) =
      ∑ i ∈ bilateralAxes L R, g i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  have hBase : (2 : ℤ) * (bilateralAxes L R).card ≤
      baseCapacity L R - ∑ i ∈ bilateralAxes L R, |(L i : ℤ) - R i| := by
    calc
      _ = ∑ i ∈ bilateralAxes L R, (2 : ℤ) := by simp [mul_comm]
      _ ≤ _ := by
        rw [← hIndicator (fun _ => 2), baseCapacity,
          ← hIndicator (fun i => |(L i : ℤ) - R i|), ← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ bilateralAxes L R
        · have hm := mem_filter.mp hi
          simp only [hi, ite_true]
          rw [abs_eq_max_neg]
          have hLeft : 0 < L i := hm.2.1
          have hRight : 0 < R i := hm.2.2
          omega
        · simp only [hi, ite_false, sub_zero]
          positivity
  omega

/-- Exact odd-grid and single-class-boundary optima when the aligned threshold
family has exactly the two incomparable inclusion-minimal sets `A` and `B`.
The supplied axis numbering need not be sorted. -/
theorem odd_rectangle_cutoffs {d k : ℕ} (L R : Fin d → ℕ) (D h : ℕ)
    (e : Fin k ≃ Axis L R) (A B : Finset (Fin k)) (hAB : ¬ A ⊆ B)
    (hcard : (A \ B).card ≤ (B \ A).card)
    (hF : ∀ S, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ S, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      A ⊆ S ∨ B ⊆ S) :
    let r : ℤ := 2 * (h : ℤ) + 1
    let q : ℤ := (B \ A).card
    let common := (A ∩ B).card * r - (univ \ (A ∪ B)).card
    let M := common - min (q - 1) |q - r|
    let isCutoff (a : ℤ) (t : Axis L R → Fin (2*h+1+1)) :=
      ∀ i, alignedCoordinate t (e i) = if a ≤ marginGap L R (e i) then r else 1
    (bilateralAxes L R).card < D ∧
    ∃ hS : (signFamily L R D).Nonempty,
      (A \ B).card = 1 ∧
      gridLevel (signFamily L R D) hS (2*h+1) = common - max (q-r) ((q-1) % 2) ∧
      (∀ a t, isCutoff a t → probeMin (signFamily L R D) hS t ≤ M) ∧
      (∃ a t, isCutoff a t ∧ probeMin (signFamily L R D) hS t = M) ∧
      (M = gridLevel (signFamily L R D) hS (2*h+1) ↔
        q ≤ 2 ∨ r ≤ q + ((q-1) % 2)) := by
  classical
  intro r q common M isCutoff
  have hBA : ¬ B ⊆ A := by
    intro h
    have hzero : (B \ A).card = 0 := by simp [sdiff_eq_empty_iff_subset.mpr h]
    have hpos : 0 < (A \ B).card := card_pos.mpr (sdiff_nonempty.mpr hAB)
    omega
  have hk := two_minimal_distance L R D e A B hAB hBA hF
  have hS : (signFamily L R D).Nonempty := by
    have hw := (coalSign_threshold (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R) A).mpr ((hF A).2 (Or.inl Subset.rfl))
    obtain ⟨v, hv, _⟩ := exists_originalSign e hw
    exact ⟨v, hv⟩
  refine ⟨hk, hS, ?_⟩
  let w : Fin k → ℤ := marginGap L R ∘ e
  let Q : ℤ := 2 * (D : ℤ) - baseCapacity L R + ∑ i, w i
  have threshold (S : Finset (Fin k)) :
      Q ≤ weight (fun i => 2 * w i) S ↔ A ⊆ S ∨ B ⊆ S := by
    rw [← hF, weight, ← mul_sum]
    dsimp [Q, w]
    omega
  have hp : (A \ B).card = 1 := by
    rcases one_exclusive_side_singleton _ Q A B hAB hBA threshold with h | h
    · exact h
    · have hpos : 0 < (A \ B).card := card_pos.mpr (sdiff_nonempty.mpr hAB)
      omega
  have hq : 1 ≤ (B \ A).card := card_pos.mpr (sdiff_nonempty.mpr hBA)
  obtain ⟨x, hx⟩ := card_eq_one.mp hp
  have hCommon (i : Fin k) (hi : i ∈ A ∩ B) (j : Fin k) (hj : j ∉ A ∩ B) :
      w j < w i := by
    have h := strict_common_weight _ Q A B threshold hi hj
    omega
  have hExcluded (i : Fin k) (hi : i ∈ A ∪ B) (j : Fin k) (hj : j ∉ A ∪ B) :
      w j < w i := by
    rcases mem_union.mp hi with hi | hi
    · have h := strict_excluded_weight _ Q A B threshold hBA hi hj
      omega
    · have swapped (S : Finset (Fin k)) :
          Q ≤ weight (fun i => 2 * w i) S ↔ B ⊆ S ∨ A ⊆ S :=
        (threshold S).trans or_comm
      have h := strict_excluded_weight _ Q B A swapped hAB hi
        (by simpa only [union_comm] using hj)
      omega
  have hOther (hq : 1 < (B \ A).card) (j : Fin k) (hj : j ∈ B \ A) : w j < w x := by
    have hs : x ∈ A \ B := by simp [hx]
    have h := strict_exclusive_weight _ Q A B threshold hq hs hj
    omega
  let F : Set (Finset (Fin k)) := {S | A ⊆ S ∨ B ⊆ S}
  have hr : 1 ≤ r := by dsimp [r]; omega
  obtain ⟨upper, a, lower⟩ := cutoff_optimum w r hr F A B (Or.inl Subset.rfl)
    (Or.inr Subset.rfl) (fun _ h => h) x hx hq hCommon hExcluded hOther
  have hupper (a : ℤ) : probeMin (signFamily L R D) hS (actualCutoff (h := h) e a) ≤ M :=
    (cutoff_transport e D hS A B a hF M).2 (upper a)
  have hgrid := odd_rectangle_value L R D h e hk.le hS A B x hx hq hF
  dsimp only at hgrid
  change gridLevel (signFamily L R D) hS (2*h+1) =
    common - max (q-r) ((q-1) % 2) at hgrid
  refine ⟨hp, hgrid, ?_, ⟨a, actualCutoff e a, actualCutoff_coord e a,
    (hupper a).antisymm ((cutoff_transport e D hS A B a hF M).1 lower)⟩, ?_⟩
  · intro a t ht
    rw [actualCutoff_unique e a t ht]
    exact hupper a
  · have hqZ : 1 ≤ q := by dsimp [q]; exact_mod_cast hq
    have hodd : r % 2 = 1 := by dsimp [r]; omega
    rw [hgrid]
    simpa only [M, sub_right_inj] using compare_odd_penalties q hqZ r hr hodd

end D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill

#print axioms D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill.odd_rectangle_cutoffs
