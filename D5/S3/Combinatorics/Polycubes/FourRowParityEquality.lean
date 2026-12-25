/- GID: D5/S3/Combinatorics/Polycubes/FourRowParityEquality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourRowParityEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigidity of the two-unit parity rounding loss for four signed rows. -/
import D5.S3.Combinatorics.Polycubes.ParityScoreRounding
import Mathlib.InformationTheory.Hamming

/-! Omega original. The equality case of the two-unit loss forces a square of signed rows. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FourRowParityEquality

open Finset
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private abbrev Corner (n : ℕ) := Fin n → Bool

private theorem hammingDist_indicator {n : ℕ} (p q : Corner n) :
    hammingDist p q = ∑ i, if p i = q i then 0 else 1 := by
  calc
    _ = ∑ i, if p i ≠ q i then 1 else 0 := by
      simpa only [hammingDist, Nat.cast_id] using
        (Finset.sum_boole (R := ℕ) (fun i => p i ≠ q i) univ).symm
    _ = _ := sum_congr rfl (fun i _ => by by_cases h : p i = q i <;> simp [h])

private def outside (p : Corner 3) : Finset (Corner 3) :=
  Finset.univ.filter fun q => 1 < hammingDist p q

private theorem outside_card : ∀ p : Corner 3, (outside p).card = 4 := by decide

set_option synthInstance.maxSize 256 in
set_option maxRecDepth 2048 in
/-- Two adjacent centers have two common outside corners. The centers and these two
corners obey a common relation between the two columns transverse to the edge. -/
private theorem adjacent_geometry :
    ∀ p q : Corner 3, p ≠ q → hammingDist p q ≤ 1 →
      (∀ v, hammingDist p v ≤ 1 → hammingDist q v ≤ 1 → v = p ∨ v = q) ∧
      ∃ i k : Fin 3, ∃ b : Bool, i ≠ k ∧
        p i = (b ^^ p k) ∧ q i = (b ^^ q k) ∧
        ∃ v w : Corner 3, v ≠ w ∧
          v ∈ outside p ∧ v ∈ outside q ∧ w ∈ outside p ∧ w ∈ outside q ∧
          v i = (b ^^ v k) ∧ w i = (b ^^ w k) := by
  decide +kernel

private theorem cube_cover (p : Fin 4 → Corner 3) (heavy : Fin 4 → Prop)
    (hnear : ∀ j k, heavy j → heavy k → hammingDist (p j) (p k) ≤ 1)
    (hcover : ∀ q, ∃ j, p j = q ∨ heavy j ∧ hammingDist (p j) q ≤ 1) :
    ∃ i k : Fin 3, ∃ b : Bool, i ≠ k ∧ ∀ j, p j i = (b ^^ p j k) := by
  classical
  have hpair : ∃ r s, heavy r ∧ heavy s ∧ p r ≠ p s := by
    by_contra! hpair
    have hAnchor : ∃ r, ∀ s, heavy s → p r = p s := by
      by_cases h : ∃ r, heavy r
      · obtain ⟨r, hr⟩ := h
        exact ⟨r, fun s hs => hpair r s hr hs⟩
      · exact ⟨0, fun s hs => (h ⟨s, hs⟩).elim⟩
    obtain ⟨r, hr⟩ := hAnchor
    have hsub : outside (p r) ⊆ (Finset.univ.erase r).image p := by
      intro v hv
      have hfar : 1 < hammingDist (p r) v := (mem_filter.mp hv).2
      have hne : p r ≠ v := by
        rintro rfl
        simp at hfar
      obtain ⟨s, hs | ⟨hs, hd⟩⟩ := hcover v
      · exact mem_image.mpr ⟨s, mem_erase.mpr ⟨fun h => hne (h ▸ hs), mem_univ _⟩, hs⟩
      · rw [← hr s hs] at hd
        omega
    have hcard := (card_le_card hsub).trans card_image_le
    rw [outside_card, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨r, s, hr, hs, hrs⟩ := hpair
  obtain ⟨hcommon, i, k, b, hik, hri, hsi, v, w, hvw, hvr, hvs, hwr, hws, hvi, hwi⟩ :=
    adjacent_geometry (p r) (p s) hrs (hnear r s hr hs)
  have hout (q : Corner 3) (hqr : q ∈ outside (p r)) (hqs : q ∈ outside (p s)) :
      ∃ j, p j = q ∧ j ≠ r ∧ j ≠ s := by
    have hfar₁ : 1 < hammingDist (p r) q := (mem_filter.mp hqr).2
    have hfar₂ : 1 < hammingDist (p s) q := (mem_filter.mp hqs).2
    have hne₁ : p r ≠ q := by rintro rfl; simp at hfar₁
    have hne₂ : p s ≠ q := by rintro rfl; simp at hfar₂
    obtain ⟨j, hj | ⟨hj, hd⟩⟩ := hcover q
    · exact ⟨j, hj, fun h => hne₁ (h ▸ hj), fun h => hne₂ (h ▸ hj)⟩
    · rcases hcommon (p j) (hnear r j hr hj) (hnear s j hs hj) with h | h
      · rw [h] at hd
        omega
      · rw [h] at hd
        omega
  obtain ⟨j, hj, hjr, hjs⟩ := hout v hvr hvs
  obtain ⟨m, hm, hmr, hms⟩ := hout w hwr hws
  have hjm : j ≠ m := by rintro rfl; exact hvw (hj.symm.trans hm)
  have hrs' : r ≠ s := fun h => hrs (congrArg p h)
  have hall : ({j, m, r, s} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by simp [hjm, hjr, hjs, hmr, hms, hrs'])
  refine ⟨i, k, b, hik, fun u => ?_⟩
  have hu : u ∈ ({j, m, r, s} : Finset (Fin 4)) := hall ▸ mem_univ u
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · simpa only [hj] using hvi
  · simpa only [hm] using hwi
  · exact hri
  · exact hsi

private def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_bounds (b : Bool) (t : ℝ) (ht : |t| < 1) :
    0 < 1 + sign b * t ∧ 1 + sign b * t < 2 := by
  have h := abs_lt.mp ht
  cases b <;> simp [sign] <;> constructor <;> linarith

private def worst {n : ℕ} (t : Fin n → ℝ) (p : Corner n) : ℝ :=
  ∑ i, (1 + sign (p i) * t i)

private theorem worst_lt {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, |t i| < 1)
    (p : Corner n) (hn : 0 < n) : worst t p < 2 * n := by
  calc
    worst t p < ∑ _i : Fin n, (2 : ℝ) :=
      sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun i _ => (sign_bounds (p i) (t i) (ht i)).2
    _ = 2 * n := by simp [mul_comm]

private theorem worst_pair {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, |t i| < 1)
    (p q : Corner n) :
    worst t p + worst t q ≤ 4 * n - 2 * (hammingDist p q : ℝ) ∧
    (p ≠ (fun i => !q i) → worst t p + worst t q < 4 * n - 2 * (hammingDist p q : ℝ)) := by
  have hpoint (i : Fin n) :
      let L := (1 + sign (p i) * t i) + (1 + sign (q i) * t i)
      L ≤ (if p i = q i then 4 else 2) ∧ (p i = q i → L < 4) := by
    have h₁ := (sign_bounds (p i) (t i) (ht i)).2
    have h₂ := (sign_bounds (q i) (t i) (ht i)).2
    by_cases heq : p i = q i
    · rw [ite_eq_left heq]
      constructor
      · linarith
      · intro _
        linarith
    · rw [ite_eq_right heq]
      refine ⟨?_, fun h => (heq h).elim⟩
      cases hp : p i <;> cases hq : q i <;>
        simp only [hp, hq, sign, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
          at heq ⊢ <;> first | contradiction | linarith
  have hsum : (∑ i : Fin n, if p i = q i then (4 : ℝ) else 2) =
      4 * n - 2 * (hammingDist p q : ℝ) := by
    rw [hammingDist_indicator]
    push_cast
    have hconst : (∑ _i : Fin n, (4 : ℝ)) = 4 * n := by simp [mul_comm]
    rw [mul_sum, ← hconst, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by split <;> norm_num)
  rw [← hsum, worst, worst, ← sum_add_distrib]
  refine ⟨sum_le_sum (fun i _ => (hpoint i).1), fun h => ?_⟩
  have heq : ∃ i, p i = q i := by
    by_contra! hne
    apply h
    funext i
    have hi := hne i
    cases hp : p i <;> cases hq : q i <;> simp_all
  obtain ⟨i, hi⟩ := heq
  exact sum_lt_sum (fun k _ => (hpoint k).1) ⟨i, mem_univ _, by simpa [hi] using (hpoint i).2 hi⟩

private theorem cube_three (p : Fin 4 → Corner 3) (t : Fin 3 → ℝ) (ht : ∀ i, |t i| < 1)
    (s : Fin 4 → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hcover : ∀ q : Corner 3, ∃ j, 2 + s j ≤ worst t (p j) - 2 * (hammingDist (p j) q : ℝ)) :
    ∃ i k : Fin 3, ∃ b : Bool, i ≠ k ∧ ∀ j, p j i = (b ^^ p j k) := by
  classical
  refine cube_cover p (fun j => 4 ≤ worst t (p j)) ?_ ?_
  · intro j k hj hk
    have h := (worst_pair t ht (p j) (p k)).1
    by_contra! hd
    have hd' : (2 : ℝ) ≤ hammingDist (p j) (p k) := by exact_mod_cast (show 2 ≤ _ from hd)
    by_cases hneg : p j = fun i => !(p k i)
    · have hall : hammingDist (p j) (p k) = 3 := by
        simp [hammingDist_indicator, hneg]
      rw [hall] at h
      norm_num at h
      linarith
    · have hstrong := (worst_pair t ht (p j) (p k)).2 hneg
      norm_num at hstrong
      linarith
  · intro q
    obtain ⟨j, hj⟩ := hcover q
    refine ⟨j, or_iff_not_imp_left.mpr fun hne => ⟨?_, ?_⟩⟩
    · have hn : (1 : ℝ) ≤ hammingDist (p j) q := by
        exact_mod_cast (show 1 ≤ hammingDist (p j) q from hammingDist_pos.mpr hne)
      linarith [hs j]
    · have hw := worst_lt t ht (p j) (by decide)
      by_contra! hd
      have hd' : (2 : ℝ) ≤ hammingDist (p j) q := by exact_mod_cast (show 2 ≤ _ from hd)
      norm_num at hw
      linarith [hs j]

private theorem cube_two (p : Fin 4 → Corner 2) (t : Fin 2 → ℝ) (ht : ∀ i, |t i| < 1)
    (s : Fin 4 → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hcover : ∀ q : Corner 2, ∃ j, 2 + s j ≤ worst t (p j) - 2 * (hammingDist (p j) q : ℝ)) :
    Function.Surjective p ∧ (∀ j, s j = 0) ∧ ∀ i, t i = 0 := by
  classical
  have hcenters (q : Corner 2) : ∃ j, p j = q ∧ 2 + s j ≤ worst t (p j) := by
    obtain ⟨j, hj⟩ := hcover q
    have he : p j = q := by
      by_contra hne
      have hd : (1 : ℝ) ≤ hammingDist (p j) q := by
        exact_mod_cast (show 1 ≤ hammingDist (p j) q from hammingDist_pos.mpr hne)
      have hw := worst_lt t ht (p j) (by decide)
      norm_num at hw
      linarith [hs j]
    exact ⟨j, he, by simpa [he] using hj⟩
  have hsurj : Function.Surjective p := fun q => (hcenters q).imp fun _ h => h.1
  have hinj : Function.Injective p :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by decide : Fintype.card (Fin 4) = Fintype.card (Corner 2)))).2 hsurj
  have hlow (j : Fin 4) : 2 + s j ≤ worst t (p j) := by
    obtain ⟨k, hk, hw⟩ := hcenters (p j)
    rwa [hinj hk] at hw
  have hop (q : Corner 2) : worst t q + worst t (fun i => !q i) = 4 := by
    unfold worst
    rw [← sum_add_distrib, Fin.sum_univ_two]
    cases h₀ : q 0 <;> cases h₁ : q 1 <;> simp [sign, h₀, h₁] <;> ring
  have heq (j : Fin 4) : worst t (p j) = 2 ∧ s j = 0 := by
    obtain ⟨k, hk⟩ := hsurj (fun i => !p j i)
    have hsum := hop (p j)
    rw [← hk] at hsum
    constructor <;> linarith [hlow j, hlow k, hs j, hs k]
  refine ⟨hsurj, fun j => (heq j).2, ?_⟩
  have hw (q : Corner 2) : worst t q = 2 := by
    obtain ⟨j, rfl⟩ := hsurj q
    exact (heq j).1
  have h₀ := hw (fun _ => false)
  have h₁ := hw (fun i => i == 0)
  simp [worst, Fin.sum_univ_two, sign] at h₀ h₁
  intro i
  fin_cases i
  · change t 0 = 0
    linarith
  · change t 1 = 0
    linarith

variable {ι : Type*} [Fintype ι]

private theorem proportional_columns_impossible (l u : ι → ℤ) (a : Fin 4 → ι → ℝ)
    (c : Fin 4 → ℝ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ)
    {i k : ι} (hik : i ≠ k)
    (hi : x (some i) ∈ Set.Ioo (l i : ℝ) (u i : ℝ))
    (hk : x (some k) ∈ Set.Ioo (l k : ℝ) (u k : ℝ))
    (b : Bool) (hcol : ∀ j, a j i = sign b * a j k) : False := by
  classical
  have hxlaw := mem_extremePoints_iff_left.mp hx
  let v (q : ι) : ℝ := if q = i then 1 else if q = k then -sign b else 0
  have hsum (j : Fin 4) : ∑ q, a j q * v q = 0 := by
    have he (q : ι) : a j q * v q =
        (if q = i then a j i else 0) + (if q = k then -(a j k * sign b) else 0) := by
      by_cases hqi : q = i
      · subst q
        simp [v, hik]
      · by_cases hqk : q = k
        · subst q
          simp [v, hik.symm]
        · simp [v, hqi, hqk]
    simp_rw [he]
    rw [sum_add_distrib]
    simp [hcol, mul_comm]
  let ε := min (min (x (some i) - l i) (u i - x (some i)))
    (min (x (some k) - l k) (u k - x (some k)))
  have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2))
    (lt_min (sub_pos.mpr hk.1) (sub_pos.mpr hk.2))
  let y (s : ℝ) : Option ι → ℝ := fun q => q.elim (x none) (fun q => x (some q) + s * v q)
  have hfeas (s : ℝ) (hs : |s| ≤ ε) :
      y s ∈ boundedScore (fun q => l q) (fun q => u q) a c := by
    refine ⟨?_, fun j => ?_⟩
    · intro q
      by_cases hqi : q = i
      · subst q
        change (l i : ℝ) ≤ x (some i) + s * v i ∧ x (some i) + s * v i ≤ (u i : ℝ)
        have h₁ := hs.trans ((min_le_left _ _ : ε ≤ _).trans (min_le_left _ _))
        have h₂ := hs.trans ((min_le_left _ _ : ε ≤ _).trans (min_le_right _ _))
        simp only [v, ite_eq_left rfl, mul_one]
        constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂]
      · by_cases hqk : q = k
        · subst q
          change (l k : ℝ) ≤ x (some k) + s * v k ∧ x (some k) + s * v k ≤ (u k : ℝ)
          have h₁ := abs_le.mp (hs.trans ((min_le_right _ _ : ε ≤ _).trans (min_le_left _ _)))
          have h₂ := abs_le.mp (hs.trans ((min_le_right _ _ : ε ≤ _).trans (min_le_right _ _)))
          cases b <;> simp [v, hik.symm, sign] <;> constructor <;> linarith
        · simpa [y, v, hqi, hqk] using hxlaw.1.1 q
    · have hrow : ∑ q, a j q * (x (some q) + s * v q) =
          (∑ q, a j q * x (some q)) + s * ∑ q, a j q * v q := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun q _ => by ring
      change x none ≤ c j + ∑ q, a j q * (x (some q) + s * v q)
      rw [hrow, hsum, mul_zero, add_zero]
      exact hxlaw.1.2 j
  have hmid : midpoint ℝ (y ε) (y (-ε)) = x := by
    ext q
    cases q <;> simp [y, midpoint_eq_smul_add, invOf_eq_inv] <;> ring
  have he := hxlaw.2 _ (hfeas ε (by simp [abs_of_pos hε])) _
    (hfeas (-ε) (by simp [abs_of_pos hε]))
    (hmid ▸ midpoint_mem_openSegment (𝕜 := ℝ) (y ε) (y (-ε)))
  have hv := congrFun he (some i)
  change x (some i) + ε * v i = x (some i) at hv
  simp only [v, ite_eq_left rfl, mul_one] at hv
  linarith

private theorem bracket_of_error (l u z d : ℤ) (t e : ℝ) (hd : d = 1 ∨ d = -1)
    (he : 0 < e) (he' : e ≤ 1)
    (hz : parityOK l u z) (hw : parityOK l u (z - 2 * d)) (hn : (z : ℝ) - t = d * e) :
    ∃ w : ℤ, parityOK l u w ∧ parityOK l u (w + 2) ∧ (w : ℝ) < t ∧ t < (w : ℝ) + 2 := by
  rcases hd with rfl | rfl
  · refine ⟨z - 2, ?_, ?_, ?_, ?_⟩
    · simpa using hw
    · simpa using hz
    · push_cast
      norm_num at hn
      linarith
    · push_cast
      norm_num at hn
      linarith
  · refine ⟨z, hz, ?_, ?_, ?_⟩
    · convert hw using 1
      ring
    · norm_num at hn
      linarith
    · norm_num at hn
      linarith

private theorem bracket_off_grid {l u w : ℤ} {t : ℝ} (hw : parityOK l u w)
    (hl : (w : ℝ) < t) (hu : t < (w : ℝ) + 2) :
    ¬ ∃ v : ℤ, parityOK l u v ∧ (v : ℝ) = t := by
  rintro ⟨v, hv, rfl⟩
  have h₁ : w < v := by exact_mod_cast hl
  have h₂ : v < w + 2 := by exact_mod_cast hu
  have hm₁ := hw.2.2
  have hm₂ := hv.2.2
  omega

/-- If every legal parity vector loses at least two on some row at an extreme
point, the two off-grid coordinates are adjacent parity midpoints. All four rows
are tight, and their signs on those coordinates run through all four pairs. -/
theorem four_row_parity_equality (l u : ι → ℤ) (a : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ)
    (hp : ∀ i, (u i - l i) % 2 = 0) (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ)
    (hloss : ∀ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) →
      ∃ j, c j + ∑ i, a j i * (z i : ℝ) ≤ x none - 2) :
    ∃ i k : ι, i ≠ k ∧
      (∀ q, (¬ ∃ z : ℤ, parityOK (l q) (u q) z ∧ (z : ℝ) = x (some q)) ↔
        q = i ∨ q = k) ∧
      (∀ q, q = i ∨ q = k → ∃ w : ℤ, parityOK (l q) (u q) w ∧
        parityOK (l q) (u q) (w + 2) ∧ x (some q) = (w : ℝ) + 1) ∧
      (∀ j, c j + ∑ q, a j q * x (some q) = x none) ∧
      (∀ b₁ b₂ : Bool, ∃ j, a j i = (if b₁ then -1 else 1) ∧
        a j k = (if b₂ then -1 else 1)) := by
  classical
  obtain ⟨hbox, hscore⟩ := (mem_extremePoints_iff_left.mp hx).1
  choose z d e hd he he' hzlo hzhi hzpar hn hf using
    fun i => neighboring_parity_points (l i) (u i) (hp i)
      (x (some i)) (hbox i).1 (hbox i).2
  let I := Finset.univ.filter fun i => 0 < e i
  have hbracket (i : I) : ∃ w : ℤ, parityOK (l i) (u i) w ∧ parityOK (l i) (u i) (w + 2) ∧
      (w : ℝ) < x (some i.val) ∧ x (some i.val) < (w : ℝ) + 2 := by
    have hi := (mem_filter.mp i.property).2
    obtain ⟨hl, hu, hh, _⟩ := hf i hi
    exact bracket_of_error _ _ _ _ _ _ (hd i) hi (he' i)
      ⟨hzlo i, hzhi i, hzpar i⟩ ⟨hl, hu, hh⟩ (hn i)
  choose w hwlo hwhi hwlt hwgt using hbracket
  have hinterior (i : I) : x (some i.val) ∈ Set.Ioo (l i : ℝ) (u i : ℝ) := by
    have hlo : (l i : ℝ) ≤ (w i : ℝ) := by exact_mod_cast (hwlo i).1
    have hhi : ((w i + 2 : ℤ) : ℝ) ≤ (u i : ℝ) := by exact_mod_cast (hwhi i).2.1
    push_cast at hhi
    exact ⟨hlo.trans_lt (hwlt i), (hwgt i).trans_le hhi⟩
  have hfixed (i : ι) (hi : i ∉ I) : (z i : ℝ) = x (some i) := by
    have hzero : e i = 0 := le_antisymm (by simpa [I] using hi) (he i)
    exact sub_eq_zero.mp (by rw [hn i, hzero, mul_zero])
  have hoff (i : ι) : (¬ ∃ v : ℤ, parityOK (l i) (u i) v ∧ (v : ℝ) = x (some i)) ↔ i ∈ I := by
    exact ⟨fun h => by
      by_contra hi
      exact h ⟨z i, ⟨hzlo i, hzhi i, hzpar i⟩, hfixed i hi⟩,
      fun hi => bracket_off_grid (hwlo ⟨i, hi⟩) (hwlt ⟨i, hi⟩) (hwgt ⟨i, hi⟩)⟩
  have hcard : I.card ≤ 3 := by
    have hv := vertex_interior_card (fun i => l i) (fun i => u i) a c x hx
    have hc : Fintype.card I ≤ Fintype.card (interiorAxes (fun i => l i) (fun i => u i) x) :=
      Fintype.card_le_of_injective
        (fun i : I => ⟨i.val, hinterior i⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun q => q.val) h))
    rw [Fintype.card_coe] at hc
    simp only [Fintype.card_fin] at hv
    omega
  have hminCard : 2 ≤ I.card := by
    obtain ⟨j, hj⟩ := hloss z (fun i => ⟨hzlo i, hzhi i, hzpar i⟩)
    have hchange (i : ι) : -e i ≤ a j i * (z i : ℝ) - a j i * x (some i) := by
      rw [← mul_sub, hn i]
      rcases ha j i with h | h <;> rcases hd i with hd' | hd' <;>
        rw [h, hd'] <;> push_cast <;> linarith [he i]
    have hsum := sum_le_sum (s := Finset.univ) (fun i _ => hchange i)
    rw [sum_neg_distrib, sum_sub_distrib] at hsum
    have htotal : ∑ i, e i ≤ (I.card : ℝ) := by
      rw [← sum_subset (subset_univ I) (fun i _ hi => le_antisymm
        (by simpa [I] using hi) (he i))]
      simpa using (sum_le_sum (s := I) fun i _ => he' i)
    exact_mod_cast (show (2 : ℝ) ≤ (I.card : ℝ) by linarith [hscore j])
  let slack (j : Fin 4) := (c j + ∑ i, a j i * x (some i)) - x none
  have hslack (j : Fin 4) : 0 ≤ slack j := sub_nonneg.mpr (hscore j)
  have hcubical (n : ℕ) (f : Fin n ≃ I) :
      let t (k : Fin n) := x (some (f k).val) - ((w (f k) : ℝ) + 1)
      let p (j : Fin 4) (k : Fin n) := decide (a j (f k).val = -1)
      (∀ k, |t k| < 1) ∧
      (∀ j k, a j (f k).val = sign (p j k)) ∧
      (∀ q : Corner n, ∃ j, 2 + slack j ≤ worst t (p j) - 2 * (hammingDist (p j) q : ℝ)) := by
    intro t p
    have ht (k : Fin n) : |t k| < 1 := by
      apply abs_lt.mpr
      dsimp [t]
      constructor <;> linarith [hwlt (f k), hwgt (f k)]
    have hsign (j : Fin 4) (k : Fin n) : a j (f k).val = sign (p j k) := by
      rcases ha j (f k).val with h | h <;> norm_num [p, sign, h]
    refine ⟨ht, hsign, fun q => ?_⟩
    let v (i : ι) : ℤ :=
      if hi : i ∈ I then w ⟨i, hi⟩ + (if q (f.symm ⟨i, hi⟩) then 2 else 0) else z i
    have hv (i : ι) : parityOK (l i) (u i) (v i) := by
      by_cases hi : i ∈ I
      · cases hq : q (f.symm ⟨i, hi⟩)
        · simpa [v, hi, hq] using hwlo ⟨i, hi⟩
        · simpa [v, hi, hq] using hwhi ⟨i, hi⟩
      · simpa [v, hi] using (show parityOK (l i) (u i) (z i) from ⟨hzlo i, hzhi i, hzpar i⟩)
    obtain ⟨j, hj⟩ := hloss v hv
    let loss (i : ι) := a j i * x (some i) - a j i * (v i : ℝ)
    have hsum : ∑ i, loss i = ∑ k : Fin n, loss (f k).val := by
      calc
        _ = ∑ i ∈ I, loss i := (sum_subset (subset_univ I) fun i _ hi => by
          simp [loss, v, hi, hfixed i hi]).symm
        _ = ∑ i : I, loss i.val := (sum_attach I loss).symm
        _ = _ := (f.sum_comp fun i : I => loss i.val).symm
    have hpoint (k : Fin n) : loss (f k).val =
        (1 + sign (p j k) * t k) - 2 * (if p j k = q k then 0 else 1) := by
      unfold loss
      rw [hsign j k]
      have hval : v (f k).val = w (f k) + (if q k then 2 else 0) := by
        have hk := (f k).property
        simp [v, hk]
      rw [hval]
      cases p j k <;> cases q k <;> simp [sign, t] <;> ring
    have hread : ∑ i, loss i = worst t (p j) - 2 * (hammingDist (p j) q : ℝ) := by
      rw [hsum]
      simp only [hpoint, sum_sub_distrib, worst, hammingDist_indicator, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_zero, Nat.cast_one, mul_sum]
    refine ⟨j, ?_⟩
    rw [← hread]
    dsimp only [slack, loss]
    rw [sum_sub_distrib]
    linarith
  have htwo : I.card = 2 := by
    rcases (show I.card = 2 ∨ I.card = 3 by omega) with h | h
    · exact h
    · let f := (I.equivFinOfCardEq h).symm
      obtain ⟨ht, hsign, hcov⟩ := hcubical 3 f
      obtain ⟨i, k, b, hik, hrel⟩ := cube_three _ _ ht slack hslack hcov
      have hne : (f i).val ≠ (f k).val := fun heq => hik (f.injective (Subtype.ext heq))
      exfalso
      apply proportional_columns_impossible l u a c x hx hne (hinterior (f i)) (hinterior (f k)) b
      intro j
      rw [hsign j i, hsign j k]
      dsimp only
      rw [hrel j]
      cases b <;> cases decide (a j (f k).val = -1) <;> norm_num [sign]
  let f := (I.equivFinOfCardEq htwo).symm
  obtain ⟨ht, hs, hcov⟩ := hcubical 2 f
  obtain ⟨hsurj, htight, hmid⟩ := cube_two _ _ ht slack hslack hcov
  have hne : (f 0).val ≠ (f 1).val := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (f.injective (Subtype.ext h))
  refine ⟨(f 0).val, (f 1).val, hne, ?_, ?_, fun j => sub_eq_zero.mp (htight j), ?_⟩
  · intro q
    rw [hoff q]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := f.surjective ⟨q, h⟩
      fin_cases k
      · exact Or.inl (congrArg Subtype.val hk).symm
      · exact Or.inr (congrArg Subtype.val hk).symm
    · rintro (rfl | rfl)
      · exact (f 0).property
      · exact (f 1).property
  · intro q hq
    have hBracket (k : Fin 2) :
        ∃ v : ℤ, parityOK (l (f k)) (u (f k)) v ∧
          parityOK (l (f k)) (u (f k)) (v + 2) ∧ x (some (f k).val) = (v : ℝ) + 1 :=
      ⟨w (f k), hwlo (f k), hwhi (f k), sub_eq_zero.mp (hmid k)⟩
    rcases hq with rfl | rfl
    · exact hBracket 0
    · exact hBracket 1
  · intro b₁ b₂
    obtain ⟨j, hj⟩ := hsurj ![b₁, b₂]
    refine ⟨j, ?_, ?_⟩
    · rw [hs j 0]
      exact congrArg sign (congrFun hj 0)
    · rw [hs j 1]
      exact congrArg sign (congrFun hj 1)

end D5.S3.Combinatorics.Polycubes.FourRowParityEquality
