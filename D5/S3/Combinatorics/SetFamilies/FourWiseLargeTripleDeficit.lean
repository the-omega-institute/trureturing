/- GID: D5/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamilies/FourWiseLargeTripleDeficit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A covering four-wise union family with triple deficit at least three has minimum degree below 0.932 times 2^n/32. -/

import D5.S3.Combinatorics.SetFamilies.SharpTripleDensity
import D5.S3.Combinatorics.SetFamilies.SetFamilyFourier

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering degree unionDeficitAtLeast)
open _root_.D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
open _root_.D5.S3.Combinatorics.SetFamilies.SetFamilyFourier (quartic_degree_inequality)

private theorem numeric_degree_bound {p f d : ℝ} (hp : 0 < p) (hf : 0 < f)
    (hfd : 64 * f ≤ 7 * p) (hdd : 0 ≤ f-2*d)
    (hQuartic : f^4 ≤ (p*f/2) * (f-2*d)^2) :
    d ≤ (7/4) * (1-Real.sqrt (7/32)) * (p/32) ∧
    d < (932/1000) * (p/32) := by
  let u := Real.sqrt (2*f/p)
  let v := Real.sqrt (7/32 : ℝ)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u^2 = 2*f/p := Real.sq_sqrt (by positivity)
  have hv2 : v^2 = 7/32 := Real.sq_sqrt (by norm_num)
  have huv : u ≤ v := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hp]
    linarith
  have hvh : v ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hmul : 0 < p*f/2 := by positivity
  have hsq : (u*f)^2 ≤ (f-2*d)^2 := by
    apply le_of_mul_le_mul_left _ hmul
    calc
      (p*f/2)*(u*f)^2 = f^4 := by
        rw [mul_pow,hu2]
        field_simp
      _ ≤ _ := hQuartic
  have hUD : u*f ≤ f-2*d := by
    by_contra! h
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ h hdd (by decide : 2 ≠ 0))
  have hf' : f = p/2*u^2 := by
    rw [hu2]
    field_simp
  have hpoly : u^2*(1-u) ≤ v^2*(1-v) := by
    have huh := huv.trans hvh
    have h₁ := mul_nonneg hv (sub_nonneg.mpr hvh)
    have h₂ := mul_nonneg hu (sub_nonneg.mpr hvh)
    have h₃ := mul_nonneg hu (sub_nonneg.mpr huh)
    have hn : 0 ≤ v+u-v^2-v*u-u^2 := by nlinarith only [h₁,h₂,h₃,hv]
    have hfactor := mul_nonneg (sub_nonneg.mpr huv) hn
    nlinarith only [hfactor]
  have hFirst : d ≤ (7/4) * (1-v) * (p/32) := by
    have hdp : 2*d ≤ f*(1-u) := by linarith only [hUD]
    rw [hf'] at hdp
    have hscaled := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ p/2)
    rw [hv2] at hscaled
    nlinarith only [hdp,hscaled]
  have hvl : (935/2000 : ℝ) ≤ v :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hNum : (7/4 : ℝ)*(1-v) < 932/1000 := by linarith
  exact ⟨hFirst,hFirst.trans_lt (mul_lt_mul_of_pos_right hNum (by positivity))⟩

private theorem covering_triple_density {n : ℕ} {F : Family n}
    (hD : SubsetClosed F) (hC : covering F) (hF : CrossOmit 3 (fun _ => F)) :
    density F ≤ 7/64 := by
  let P (G : Fin 3 → Family n) : Prop :=
    ∀ B : Family n, G = (fun _ => B) → SubsetClosed B → covering B → density B ≤ 7/64
  have h := shift_induction (t := 3) P
    (fun G hG hR B hB hBD hBC => by
      subst G
      exact (sharp_three_and_four_density n).1 B hBD (hR 0) hBC hG)
    (fun G _ x y hxy ih B hB hBD hBC => by
      subst G
      have h := ih (shiftFamily x y B) rfl
        (subsetClosed_shift (x := x) (y := y) hBD) (covering_shift hBD hBC x y)
      simpa only [density, shiftFamily_card] using h)
    hF
  exact h F rfl hD hC

theorem subsetClosure_deficit {n r d : ℕ} {F : Family n}
    (hF : unionDeficitAtLeast F r d) : unionDeficitAtLeast (subsetClosure F) r d := by
  intro A hA
  have hWitness (i : Fin r) : ∃ B ∈ F, A i ⊆ B := by
    simpa [subsetClosure] using hA i
  choose B hB hAB using hWitness
  have hsub : univ.biUnion A ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨j,hj,hjx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,hj,hAB j hjx⟩
  exact (Nat.add_le_add_right (card_le_card hsub) _).trans (hF B hB)

private theorem degree_gap_nonnegative {n : ℕ} {F : Family n} (hD : SubsetClosed F)
    (x : Fin n) : 0 ≤ (F.card : ℝ) - 2 * degree F x := by
  let containing := F.filter fun A => x ∈ A
  let avoiding := F.filter fun A => x ∉ A
  have hMap : containing.image (fun A => A.erase x) ⊆ avoiding := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    refine mem_filter.mpr ⟨hD A (mem_filter.mp hA).1 _ (erase_subset _ _), notMem_erase _ _⟩
  have hInj : Set.InjOn (fun A : Finset (Fin n) => A.erase x) ↑containing := by
    intro A hA B hB hAB
    change A.erase x = B.erase x at hAB
    rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2, hAB]
  have hCard := card_le_card hMap
  rw [card_image_of_injOn hInj] at hCard
  have hTotal : containing.card + avoiding.card = F.card :=
    card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hDegree : 2 * degree F x ≤ F.card := by
    change 2 * containing.card ≤ F.card
    omega
  have hReal : (2 : ℝ) * degree F x ≤ F.card := by exact_mod_cast hDegree
  exact sub_nonneg.mpr hReal

/-- Frankl and Wang's strict degree bound for a covering family whose triples omit three points. -/
theorem minimum_degree_of_large_triple_deficit {n : ℕ} (hn : 1 ≤ n) (F : Family n)
    (hC : covering F) (hFour : unionDeficitAtLeast F 4 1)
    (hThree : unionDeficitAtLeast F 3 3) :
    ∃ x : Fin n, (degree F x : ℝ) ≤
        (7/4) * (1 - Real.sqrt (7/32)) * ((2 : ℝ)^n / 32) ∧
      (degree F x : ℝ) < (932/1000) * ((2 : ℝ)^n / 32) := by
  let G := subsetClosure F
  let x₀ : Fin n := ⟨0,by omega⟩
  have hs : F ⊆ G := subset_subsetClosure F
  have hGC : covering G := by
    intro j
    obtain ⟨A,hA,hj⟩ := hC j
    exact ⟨A,hs hA,hj⟩
  have hD : SubsetClosed G := subsetClosure_closed F
  have hGT : CrossOmit 3 (fun _ => G) := subsetClosure_cross hThree
  obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset (Fin n)) (degree G) ⟨x₀,mem_univ _⟩
  have hQ := quartic_degree_inequality hD (subsetClosure_deficit hFour)
    (fun j => hx j (mem_univ j))
  have hPos : 0 < (G.card : ℝ) := by
    obtain ⟨A,hA,_⟩ := hGC x₀
    exact_mod_cast card_pos.mpr (show G.Nonempty from ⟨A,hA⟩)
  have hDense : 64 * (G.card : ℝ) ≤ 7 * (2 : ℝ)^n := by
    have h := covering_triple_density hD hGC hGT
    unfold density at h
    have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ)^n)).mp h
    linarith only [h']
  have hBound := numeric_degree_bound (by positivity) hPos hDense (degree_gap_nonnegative hD x) hQ
  have hMono : (degree F x : ℝ) ≤ degree G x := by
    exact_mod_cast card_le_card (filter_subset_filter (fun A => x ∈ A) hs)
  exact ⟨x,hMono.trans hBound.1,hMono.trans_lt hBound.2⟩

end D5.S3.Combinatorics.SetFamilies.FourWiseLargeTripleDeficit
