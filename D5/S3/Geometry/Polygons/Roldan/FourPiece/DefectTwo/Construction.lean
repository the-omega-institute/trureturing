/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction
   generality: I
   mirror-B: D5/B/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/Construction
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A four-piece defect-two partition on every positive Pell side. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.BoundsArea
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.Necessity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The three lattice cuts of Roldán's constructive sufficiency. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open Set

private def pellBounds (n k q : ℤ) (i : Fin 4) : Bounds :=
  ![⟨-n, -k, k-n, n, -n, n-k⟩,
    ⟨-k, 0, -n, n, -n, n⟩,
    ⟨0, n, -n, -q, -n, n-q⟩,
    ⟨0, n, -q, n, -q, n⟩] i

private theorem pell_partition {n k q : ℤ}
    (hk : 0 < k) (hkn : k < n) (hq : 0 < q) (hqn : q < n) :
    Partitions n (fun i => (pellBounds n k q i).cells) ∧
      ∀ i, piece (fun j => (pellBounds n k q j).cells) i = (pellBounds n k q i).region := by
  have kn : (k : ℝ) < n := by exact_mod_cast hkn
  have kn₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have qn : (q : ℝ) < n := by exact_mod_cast hqn
  have qn₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  have strict (i : Fin 4) : (pellBounds n k q i).strict.Nonempty := by
    let z : Fin 4 → Plane := ![(-((n : ℝ)+k)/2, ((n : ℝ)+k)/4),
      (-(k : ℝ)/2, (k : ℝ)/4), ((n : ℝ)/2, -((n : ℝ)+q)/2),
      ((n : ℝ)/4, (n : ℝ)/4)]
    refine ⟨z i, ?_⟩
    fin_cases i <;> simp [z, pellBounds, Bounds.strict] <;> (repeat' apply And.intro) <;> linarith
  have region (i : Fin 4) :
      piece (fun j => (pellBounds n k q j).cells) i = (pellBounds n k q i).region :=
    (pellBounds n k q i).realization_cells (strict i)
  refine ⟨partitions_of_regions ?_ ?_ ?_ ?_, region⟩
  · ext z
    simp only [Set.mem_iUnion, region]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp [pellBounds, hex, Bounds.region, between] at hi ⊢ <;>
        obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hi <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩
    · intro hz
      simp [hex, Bounds.region, between] at hz
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hz
      by_cases hu : z.1 ≤ -(k : ℝ)
      · refine ⟨0, ?_⟩
        simp [pellBounds, Bounds.region, between]
        exact ⟨⟨by linarith, hu⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩
      by_cases hu' : z.1 ≤ 0
      · refine ⟨1, ?_⟩
        simp [pellBounds, Bounds.region, between]
        exact ⟨⟨by linarith, hu'⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩
      by_cases hv : z.2 ≤ -(q : ℝ)
      · refine ⟨2, ?_⟩
        simp [pellBounds, Bounds.region, between]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hv⟩,
          by linarith, by linarith⟩
      · refine ⟨3, ?_⟩
        simp [pellBounds, Bounds.region, between]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith⟩
  · intro i j hij
    rw [region, region, ← Bounds.strict_eq_interior_region, ← Bounds.strict_eq_interior_region]
    refine Set.disjoint_left.mpr fun z hi hj => ?_
    fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | simp [pellBounds, Bounds.strict] at hi hj
      linarith only [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1,
        hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, kn₀]
  · intro i
    obtain ⟨z,hz⟩ := strict i
    by_contra! h
    have hz' := interior_subset (Bounds.strict_eq_interior_region _ ▸ hz)
    rw [← region i] at hz'
    simp [piece, h, realization] at hz'
  · intro i
    rw [region]
    exact (pellBounds n k q i).convex

private theorem axial_sq_le {a b w : ℝ} (hw : 0 ≤ w) (ha : |a| ≤ w)
    (hb : |b| ≤ w) (hab : |a+b| ≤ w) : a^2 + a*b + b^2 ≤ w^2 := by
  have h₁ := sq_le_sq.mpr (ha.trans_eq (abs_of_nonneg hw).symm)
  have h₂ := sq_le_sq.mpr (hb.trans_eq (abs_of_nonneg hw).symm)
  have h₃ := sq_le_sq.mpr (hab.trans_eq (abs_of_nonneg hw).symm)
  rcases le_total 0 a with ha' | ha' <;> rcases le_total 0 b with hb' | hb'
  · nlinarith only [h₃, mul_nonneg ha' hb']
  · rcases le_total 0 (a+b) with hs | hs
    · nlinarith only [h₁, mul_nonpos_of_nonpos_of_nonneg hb' hs]
    · nlinarith only [h₂, mul_nonpos_of_nonneg_of_nonpos ha' hs]
  · rcases le_total 0 (a+b) with hs | hs
    · nlinarith only [h₂, mul_nonpos_of_nonpos_of_nonneg ha' hs]
    · nlinarith only [h₁, mul_nonpos_of_nonneg_of_nonpos hb' hs]
  · nlinarith only [h₃, mul_nonneg_of_nonpos_of_nonpos ha' hb']

private theorem span_upper (B : Bounds) {w : ℝ} (hw : 0 ≤ w)
    (hx : (B.xhi : ℝ) - B.xlo ≤ w) (hy : (B.yhi : ℝ) - B.ylo ≤ w)
    (hs : (B.shi : ℝ) - B.slo ≤ w) {z t : Plane}
    (hz : z ∈ B.region) (ht : t ∈ B.region) : normSq (z-t) ≤ w^2 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hz
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := ht
  change (z.1-t.1)^2 + (z.1-t.1)*(z.2-t.2) + (z.2-t.2)^2 ≤ w^2
  apply axial_sq_le hw <;> rw [abs_le] <;> constructor <;> linarith

private def pellSpan (n k q : ℝ) (i : Fin 4) : ℝ :=
  ![(2*n-k)^2, (2*n)^2, n^2+n*(n-q)+(n-q)^2, (n+q)^2] i

private theorem pell_spans {n k q : ℤ}
    (hk : 0 < k) (hkn : k < n) (hq : 0 < q) (hqn : q < n) (i : Fin 4) :
    MaxSpan (pellBounds n k q i).region (pellSpan n k q i) := by
  have kn : (k : ℝ) < n := by exact_mod_cast hkn
  have kn₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have qn : (q : ℝ) < n := by exact_mod_cast hqn
  have qn₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  let z : Fin 4 → Plane :=
    ![(-(k : ℝ), n), (0, n), (n, -(q : ℝ)), (0, n)]
  let t : Fin 4 → Plane :=
    ![(-(k : ℝ), (k : ℝ)-n), (0, -(n : ℝ)), (0, -(n : ℝ)), (0, -(q : ℝ))]
  refine ⟨?_, ⟨z i, ?_, t i, ?_, ?_⟩⟩
  · intro a ha b hb
    fin_cases i
    · change normSq (a-b) ≤ (2*(n : ℝ)-k)^2
      refine span_upper _ (by linarith) ?_ ?_ ?_ ha hb <;>
        simp [pellBounds] <;> linarith
    · change normSq (a-b) ≤ (2*(n : ℝ))^2
      refine span_upper _ (by linarith) ?_ ?_ ?_ ha hb <;>
        simp [pellBounds] <;> linarith
    · change normSq (a-b) ≤ (n : ℝ)^2 + n*(n-q) + (n-q)^2
      simp [pellBounds, Bounds.region, between] at ha hb
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := ha
      obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := hb
      have hx : |a.1-b.1| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hy : |a.2-b.2| ≤ (n : ℝ)-q := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsx := sq_le_sq.mpr (hx.trans_eq (abs_of_nonneg (by linarith)).symm)
      have hsy := sq_le_sq.mpr (hy.trans_eq (abs_of_nonneg (by linarith)).symm)
      have hmul : (a.1-b.1)*(a.2-b.2) ≤ (n : ℝ)*(n-q) := by
        calc
          _ ≤ |(a.1-b.1)*(a.2-b.2)| := le_abs_self _
          _ = |a.1-b.1| * |a.2-b.2| := abs_mul _ _
          _ ≤ _ := mul_le_mul hx hy (abs_nonneg _) (by linarith)
      change (a.1-b.1)^2 + (a.1-b.1)*(a.2-b.2) + (a.2-b.2)^2 ≤ _
      linarith only [hsx, hsy, hmul]
    · change normSq (a-b) ≤ ((n : ℝ)+q)^2
      refine span_upper _ (by linarith) ?_ ?_ ?_ ha hb <;>
        simp [pellBounds]; linarith
  · fin_cases i <;> simp [z, pellBounds, Bounds.region, between] <;>
      (repeat' apply And.intro) <;> first | omega | linarith
  · fin_cases i <;> simp [t, pellBounds, Bounds.region, between] <;>
      (repeat' apply And.intro) <;> first | omega | linarith
  · fin_cases i <;> simp [z, t, pellSpan, normSq] <;> ring

private theorem pell_parameter_bounds {m x : ℤ} (hm : 0 < m) (hx : 0 < x)
    (h : x^2 - 10 * m^2 = 1) : 2 * m < x ∧ x < 2*(2 * m) ∧ 4 ∣ 2 * m := by
  have mm : 1 ≤ m^2 := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m+1 by omega)]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hh
    nlinarith only [h, mm, mul_nonneg (show 0 ≤ 2 * m-x by omega) (show 0 ≤ 2 * m+x by omega)]
  · by_contra! hh
    nlinarith only [h, mm, mul_nonneg (show 0 ≤ x-4*m by omega) (show 0 ≤ x+4*m by omega)]
  · have hm8 : m^2 % 8 = ((m % 8)^2) % 8 := by simp [pow_two, Int.mul_emod]
    have hx8 : x^2 % 8 = ((x % 8)^2) % 8 := by simp [pow_two, Int.mul_emod]
    have mlo : 0 ≤ m % 8 := by omega
    have mhi : m % 8 < 8 := by omega
    have xlo : 0 ≤ x % 8 := by omega
    have xhi : x % 8 < 8 := by omega
    interval_cases hm' : (m % 8) <;> interval_cases hx' : (x % 8) <;>
      norm_num at hm8 hx8 <;> omega


private theorem pell_areas {n k q : ℤ}
    (hk : 0 < k) (hkn : k < n) (_hq : 0 < q) (hqn : q < n) :
    (pellBounds n k q 0).area = (2*n-k)^2 - n^2 ∧
    (pellBounds n k q 1).area = 3*n^2 - ((2*n-k)^2 - n^2) ∧
    (pellBounds n k q 2).area = 2*n*(n-q) := by
  constructor
  · rw [bounds_area_prefix]
    · simp only [pellBounds, Matrix.cons_val_zero, rectanglePrefix, cornerArea]
      repeat' first | rw [max_eq_right (by omega)] | rw [max_eq_left (by omega)]
      ring
    all_goals simp [pellBounds]; omega
  constructor
  · rw [bounds_area_prefix]
    · simp only [pellBounds, Matrix.cons_val_one, Matrix.cons_val_zero,
        rectanglePrefix, cornerArea]
      repeat' first | rw [max_eq_right (by omega)] | rw [max_eq_left (by omega)]
      ring
    all_goals simp [pellBounds]; omega
  · rw [bounds_area_prefix]
    · simp [pellBounds, rectanglePrefix, cornerArea]
      repeat' first | rw [max_eq_right (by omega)] | rw [max_eq_left (by omega)]
      ring
    all_goals simp [pellBounds]; omega

/-- Roldán's cap, strip and split half on the side of a positive Pell solution. -/
theorem exists_partition_defect_two_of_pell {n m x : ℤ}
    (hm : 0 < m) (hx : 0 < x) (hn : n = 2 * m) (hPell : x^2 - 10 * m^2 = 1) :
    ∃ p : Pieces4, Partitions n p ∧ Noncongruent p ∧ defect p = 2 := by
  obtain ⟨hlt, hgt, hdvd⟩ := pell_parameter_bounds hm hx hPell
  rw [← hn] at hlt hgt hdvd
  obtain ⟨q,hq⟩ := hdvd
  let k := 2*n-x
  have hk : 0 < k := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hq₀ : 0 < q := by omega
  have hqn : q < n := by omega
  let p : Pieces4 := fun i => (pellBounds n k q i).cells
  obtain ⟨hp, hr⟩ := pell_partition hk hkn hq₀ hqn
  have hnx : 2*x^2 = 5*n^2+2 := by rw [hn]; nlinarith only [hPell]
  have hkx : 2*n-k = x := by dsimp [k]; omega
  have hsum := hp.area_sum (show 0 ≤ n by omega)
  change (∑ i, area p i) = _ at hsum
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨ha, hb, hc⟩ := pell_areas hk hkn hq₀ hqn
  rw [hkx] at ha hb
  change area p 0 = _ at ha
  change area p 1 = _ at hb
  change area p 2 = _ at hc
  have hmean : 2 * area p 2 = 3*n^2 := by rw [hc, hq]; ring
  have half : ∀ i : Fin 4, area p 1 ≤ area p i ∧ area p i ≤ area p 0 := by
    intro i
    fin_cases i <;> norm_num <;> omega
  refine ⟨p,hp,?_,?_⟩
  · intro i j hij hcongr
    rw [hr i, hr j] at hcongr
    have he := (pell_spans hk hkn hq₀ hqn i).eq_of_congruent
      (pell_spans hk hkn hq₀ hqn j) hcongr
    have hnx' : 2*(x : ℝ)^2 = 5*(n : ℝ)^2+2 := by exact_mod_cast hnx
    have hkx' : 2*(n : ℝ)-k = x := by exact_mod_cast hkx
    have hq' : (n : ℝ) = 4*q := by exact_mod_cast hq
    have hnn : (1 : ℝ) ≤ (n : ℝ)^2 := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith)
        (show 0 ≤ (n : ℝ)+1 by linarith)]
    have hq'' : (q : ℝ) = n/4 := by linarith
    fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | simp [pellSpan, hkx', hq''] at he
      nlinarith only [he, hnx', hnn]
  · obtain ⟨i,hi⟩ := leastArea_attained p
    obtain ⟨j,hj⟩ := greatestArea_attained p
    have hmin : leastArea p = area p 1 :=
      le_antisymm (least_le_area p 1) (hi ▸ (half i).1)
    have hmax : greatestArea p = area p 0 :=
      le_antisymm (hj ▸ (half j).2) (area_le_greatest p 0)
    unfold defect
    rw [hmin,hmax]
    omega

/-- For sides at least two, the positive Pell family is exactly the set of
sides with a four-piece partition of defect two. -/
theorem exists_partition_defect_two_iff_pell {n : ℤ} (hn : 2 ≤ n) :
    (∃ p : Pieces4, Partitions n p ∧ Noncongruent p ∧ defect p = 2) ↔
      ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2 * m ∧ x^2 - 10 * m^2 = 1 := by
  constructor
  · rintro ⟨p, hp, hnc, hd⟩
    exact hp.pell_of_defect_two hn hnc hd
  · rintro ⟨m, x, hm, hx, he, hPell⟩
    exact exists_partition_defect_two_of_pell hm hx he hPell

end D5.S3.Geometry.Polygons.Roldan.FourPiece
