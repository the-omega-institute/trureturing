/- GID: D5/S3/Geometry/AngularReadouts/PairOnlyPolarization
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairOnlyPolarization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp clipped pair recovery without axes and with a missing pair label. -/

import D5.S3.Geometry.AngularReadouts.ThresholdedPolarization

/-! Omega original.

Recovery from labeled clipped coordinate pairs, with either all axes
deleted or one pair label deleted. -/

namespace D5.S3.Geometry.AngularReadouts.PairOnlyPolarization

open ThresholdedPolarization
open scoped BigOperators

/-- Agreement on both labels of each distinct coordinate pair. -/
def SamePairs {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j →
    clip t ((x i + x j)^2 / 2) = clip t ((y i + y j)^2 / 2) ∧
    clip t ((x i - x j)^2 / 2) = clip t ((y i - y j)^2 / 2)

/-- Recovery using the pairs alone. -/
def RecoversPairs (n : ℕ) (t : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, UnitVector x → UnitVector y → SamePairs t x y →
    x = y ∨ x = -y

private noncomputable def cutoff (t : ℝ) : ℝ := Real.sqrt (max 0 (2*t))

private theorem cutoff_sq (t : ℝ) : cutoff t ^ 2 = max 0 (2*t) :=
  Real.sq_sqrt (le_max_left _ _)

private theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := Real.sqrt_nonneg _

private theorem cutoff_budget {n : ℕ} {t : ℝ}
    (ht : 2 * ((n : ℝ) - 1) * t ≤ 1) : ((n : ℝ) - 1) * cutoff t ^ 2 ≤ 1 := by
  rw [cutoff_sq]
  by_cases h : 0 ≤ 2*t
  · rw [max_eq_right h]
    linarith
  · simp [max_eq_left (le_of_not_ge h)]

private theorem clipped_square {t r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    clip t (r^2 / 2) = clip t (s^2 / 2) ↔
      max (cutoff t) r = max (cutoff t) s := by
  have formula (a : ℝ) (ha : 0 ≤ a) :
      max (cutoff t) a ^ 2 = 2 * clip t (a^2 / 2) + 2*t := by
    unfold clip
    by_cases h : cutoff t ≤ a
    · rw [max_eq_right h]
      have hsq := (sq_le_sq₀ (cutoff_nonneg t) ha).2 h
      rw [cutoff_sq] at hsq
      have hta := (le_max_right (0 : ℝ) (2*t)).trans hsq
      rw [max_eq_right (by linarith)]
      ring
    · have hlt := (sq_lt_sq₀ ha (cutoff_nonneg t)).2 (lt_of_not_ge h)
      rw [cutoff_sq] at hlt
      have hta : 0 ≤ 2*t := by
        by_contra! hh
        rw [max_eq_left hh.le] at hlt
        linarith [sq_nonneg a]
      rw [max_eq_left (lt_of_not_ge h).le, cutoff_sq, max_eq_right hta]
      rw [max_eq_right hta] at hlt
      rw [max_eq_left (by linarith)]
      ring
  have hl := formula r hr
  have hu := formula s hs
  constructor
  · intro h
    apply (sq_eq_sq₀ ((cutoff_nonneg t).trans (le_max_left _ _))
      ((cutoff_nonneg t).trans (le_max_left _ _))).1
    linarith
  · intro h
    rw [h] at hl
    linarith

private theorem pair_bounds (h a b : ℝ) :
    max (max h |a+b|) (max h |a-b|) =
      max h (|a| + |b|) ∧
    min (max h |a+b|) (max h |a-b|) =
      max h (|(|a| - |b|)|) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    have hle : |a-b| ≤ a+b := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨max_eq_left (max_le_max_left _ hle), min_eq_right (max_le_max_left _ hle)⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos (le_of_not_ge hb),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    have hle : |a+b| ≤ a-b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show a + -b = a-b by ring, show a - -b = a+b by ring]
    exact ⟨max_eq_right (max_le_max_left _ hle), min_eq_left (max_le_max_left _ hle)⟩
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonneg hb,
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    have hle : |a+b| ≤ -(a-b) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show -a + b = -(a-b) by ring, show -a-b = -(a+b) by ring, abs_neg]
    exact ⟨max_eq_right (max_le_max_left _ hle), min_eq_left (max_le_max_left _ hle)⟩
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonpos (le_of_not_ge hb),
      abs_of_nonpos (by linarith : a+b ≤ 0)]
    have hle : |a-b| ≤ -(a+b) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show -a + -b = -(a+b) by ring, show -a - -b = -(a-b) by ring, abs_neg]
    exact ⟨max_eq_left (max_le_max_left _ hle), min_eq_right (max_le_max_left _ hle)⟩

private theorem pair_profile {n : ℕ} {t : ℝ} {x y : Fin n → ℝ} {i j : Fin n}
    (hp : clip t ((x i+x j)^2/2) = clip t ((y i+y j)^2/2))
    (hm : clip t ((x i-x j)^2/2) = clip t ((y i-y j)^2/2)) :
    max (cutoff t) (|x i| + |x j|) = max (cutoff t) (|y i| + |y j|) ∧
    max (cutoff t) (|(|x i| - |x j|)|) = max (cutoff t) (|(|y i| - |y j|)|) := by
  have plus := (clipped_square (abs_nonneg (x i+x j)) (abs_nonneg (y i+y j))).1
    (by simpa only [sq_abs] using hp)
  have minus := (clipped_square (abs_nonneg (x i-x j)) (abs_nonneg (y i-y j))).1
    (by simpa only [sq_abs] using hm)
  have hx := pair_bounds (cutoff t) (x i) (x j)
  have hy := pair_bounds (cutoff t) (y i) (y j)
  rw [plus, minus, hy.1] at hx
  rw [hy.2] at hx
  exact ⟨hx.1.symm, hx.2.symm⟩

private theorem erase_card {n : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).card = n-1 := by simp

private theorem coordinates_nonempty {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).Nonempty := by
  rw [← Finset.card_pos, erase_card]
  omega

private theorem double_erase_card {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (((Finset.univ : Finset (Fin n)).erase i).erase j).card = n-2 := by
  rw [Finset.card_erase_of_mem (by simp [h]), erase_card]
  omega

private theorem third_index {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (h : j ≠ i) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hne : (((Finset.univ : Finset (Fin n)).erase i).erase j).Nonempty := by
    rw [← Finset.card_pos, double_erase_card h]
    omega
  obtain ⟨k, hk⟩ := hne
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact ⟨k, hk.2, hk.1⟩

private theorem magnitude_sum {n : ℕ} {x : Fin n → ℝ} (hx : UnitVector x) :
    ∑ i, |x i| ^ 2 = 1 := by simpa only [sq_abs] using (show ∑ i, x i ^ 2 = 1 from hx)

private theorem anchor_sum_bound {n : ℕ} {t : ℝ} {a : Fin n → ℝ}
    (hn : 2 ≤ n) (ht : ((n : ℝ)-1) * cutoff t ^ 2 ≤ 1)
    (ha : ∀ k, 0 ≤ a k) (hunit : ∑ k, a k^2 = 1)
    {i : Fin n} (hmax : ∀ k, a k ≤ a i) (j : Fin n) :
    cutoff t ≤ a i + a j ∧ (0 < a j → cutoff t < a i + a j) := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hbound : ∑ k ∈ Finset.univ.erase j, a k^2 ≤ ((n : ℝ)-1) * a i^2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase j, a i^2 :=
        Finset.sum_le_sum (fun k _ => (sq_le_sq₀ (ha k) (ha i)).2 (hmax k))
      _ = _ := by simp [nsmul_eq_mul, hn1]
  have he := Finset.sum_erase_add (s := Finset.univ) (f := fun k => a k^2)
    (Finset.mem_univ j)
  rw [hunit] at he
  have hAi : 0 < a i := by
    by_contra! hh
    have hn0 : ∀ k, a k = 0 := fun k => le_antisymm ((hmax k).trans hh) (ha k)
    simp [hn0] at hunit
  have hsum : 1 ≤ ((n : ℝ)-1) * a i^2 + a j^2 := by linarith
  have hmore : ((n : ℝ)-1) * a i^2 + a j^2 ≤
      ((n : ℝ)-1) * (a i + a j)^2 := by
    have hh := mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) (sq_nonneg (a j))
    have hcross := mul_nonneg (show 0 ≤ (n : ℝ)-1 by linarith)
      (mul_nonneg (ha i) (ha j))
    nlinarith only [hh, hcross]
  have hK : 0 < (n : ℝ)-1 := by linarith
  refine ⟨(sq_le_sq₀ (cutoff_nonneg t) (add_nonneg (ha i) (ha j))).1
    (le_of_mul_le_mul_left (ht.trans (hsum.trans hmore)) hK), fun hj => ?_⟩
  have hh := mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) (sq_nonneg (a j))
  have hcross := mul_pos hK (mul_pos hAi hj)
  have hmore' : ((n : ℝ)-1) * a i^2 + a j^2 <
      ((n : ℝ)-1) * (a i + a j)^2 := by nlinarith only [hh, hcross]
  exact (sq_lt_sq₀ (cutoff_nonneg t) (add_nonneg (ha i) (ha j))).1
    (lt_of_mul_lt_mul_left (ht.trans_lt (hsum.trans_lt hmore')) hK.le)

private theorem shared_maximum {n : ℕ} {t : ℝ} {a b : Fin n → ℝ}
    (hn : 3 ≤ n) (ht : ((n : ℝ)-1) * cutoff t ^ 2 ≤ 1)
    (hb : ∀ k, 0 ≤ b k) (hunit : ∑ k, b k^2 = 1)
    (hp : ∀ i j, i ≠ j → max (cutoff t) (a i+a j) = max (cutoff t) (b i+b j))
    {i : Fin n} (hmx : ∀ k, a k ≤ a i) : ∀ k, b k ≤ b i := by
  intro k
  by_contra! hki
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ b ⟨k, Finset.mem_univ _⟩
  simp only [Finset.mem_univ, true_implies] at hj
  have hji : b i < b j := hki.trans_le (hj k)
  have hne : j ≠ i := by intro h; subst j; exact (lt_irrefl _) hji
  have hthird : ∃ l : Fin n, l ≠ i ∧ l ≠ j ∧ cutoff t < b j+b l := by
    by_contra! no
    obtain ⟨l, hli, hlj⟩ := third_index hn hne
    have hbpos (m : Fin n) (hmi : m ≠ i) (hmj : m ≠ j) : b m = 0 := by
      apply le_antisymm _ (hb m)
      by_contra! h
      exact (not_lt_of_ge (no m hmi hmj)) ((anchor_sum_bound (by omega) ht hb hunit hj m).2 h)
    have htop : b j ≤ cutoff t := by simpa [hbpos l hli hlj] using no l hli hlj
    have hzero : ∑ m ∈ (Finset.univ.erase i).erase j, b m^2 = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      rw [hbpos m hm.2 hm.1, zero_pow (by decide : (2:ℕ) ≠ 0)]
    have hjmem : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hne]
    have hrest := Finset.sum_erase_add (s := Finset.univ.erase i) (f := fun m => b m^2) hjmem
    have hall := Finset.sum_erase_add (s := Finset.univ) (f := fun m => b m^2) (Finset.mem_univ i)
    rw [hzero, zero_add] at hrest
    rw [hrest.symm, hunit] at hall
    have hJ := (sq_le_sq₀ (hb j) (cutoff_nonneg t)).2 htop
    have hI := (sq_lt_sq₀ (hb i) (hb j)).2 hji
    have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL := mul_nonneg (show 0 ≤ (n : ℝ)-3 by linarith) (sq_nonneg (cutoff t))
    nlinarith only [hall, hI, hJ, ht, hL]
  obtain ⟨l, hli, hlj, hl⟩ := hthird
  have hlt : max (cutoff t) (b i+b l) < max (cutoff t) (b j+b l) := by
    rw [max_eq_right hl.le, max_lt_iff]
    exact ⟨hl, add_lt_add_left hji _⟩
  rw [← hp i l hli.symm, ← hp j l hlj.symm] at hlt
  exact (not_lt_of_ge (max_le_max_left _ (add_le_add_left (hmx j) _))) hlt

private theorem max_cancel {h r s : ℝ} (hr : h ≤ r) (hs : h ≤ s)
    (eq : max h r = max h s) : r = s := by
  rwa [max_eq_right hr, max_eq_right hs] at eq

private theorem clipped_strict_contradiction {h r s : ℝ} (hr : h < r) (hs : s < r)
    (eq : max h r = max h s) : False := by
  rw [max_eq_right hr.le] at eq
  exact (ne_of_gt (max_lt_iff.mpr ⟨hr, hs⟩)) eq

private theorem max_level_le {n : ℕ} {h : ℝ} {a b : Fin n → ℝ}
    (hn : 3 ≤ n) (hh : 0 ≤ h) (ht : ((n : ℝ)-1) * h^2 ≤ 1)
    (ha : ∀ j, 0 ≤ a j) (hunit : ∑ j, a j^2 = 1) (hunit' : ∑ j, b j^2 = 1)
    {i : Fin n}
    (hs : ∀ j, j ≠ i → a i+a j = b i+b j)
    (hp : ∀ j k, j ≠ k → max h (a j+a k) = max h (b j+b k))
    (hd : ∀ j, j ≠ i → max h (a i-a j) = max h (b i-b j)) :
    b i ≤ a i := by
  by_contra! hlt
  let δ := b i-a i
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hshift (j : Fin n) (hj : j ≠ i) : b j = a j-δ := by
    have := hs j hj
    dsimp [δ]
    linarith
  have hpair (j k : Fin n) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
      a j+a k ≤ h := by
    by_contra! hh'
    apply clipped_strict_contradiction hh' _ (hp j k hjk)
    rw [hshift j hj, hshift k hk]
    linarith
  have hcap (j : Fin n) (hj : j ≠ i) : a i < h+a j := by
    have he : b i-b j = a i-a j+2*δ := by rw [hshift j hj]; dsimp [δ]; ring
    have hb : b i-b j ≤ h := by
      by_contra! hh'
      apply clipped_strict_contradiction hh' _ (hd j hj).symm
      linarith
    linarith
  have hsum := Finset.sum_erase_add (s := Finset.univ) (f := fun j => a j^2)
    (Finset.mem_univ i)
  change (∑ j ∈ Finset.univ.erase i, a j^2) + a i^2 = _ at hsum
  rw [hunit] at hsum
  by_cases hn3 : n = 3
  · obtain ⟨j, k, hjk, htwo⟩ := Finset.card_eq_two.mp
      (show ((Finset.univ : Finset (Fin n)).erase i).card = 2 by rw [erase_card, hn3])
    have hj : j ≠ i := by
      have : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [htwo]
      exact (Finset.mem_erase.mp this).1
    have hk : k ≠ i := by
      have : k ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [htwo]
      exact (Finset.mem_erase.mp this).1
    have hsum' := Finset.sum_erase_add (s := Finset.univ) (f := fun j => b j^2)
      (Finset.mem_univ i)
    rw [htwo, Finset.sum_insert (by simpa using hjk), Finset.sum_singleton] at hsum hsum'
    rw [hunit', hshift j hj, hshift k hk] at hsum'
    have hi : b i = a i+δ := by dsimp [δ]; ring
    rw [hi] at hsum'
    have he : δ * (2*(a i-a j-a k)+3*δ) = 0 := by nlinarith only [hsum, hsum']
    have hz := (mul_eq_zero.mp he).resolve_left hδ.ne'
    have hjk_le := hpair j k hj hk hjk
    have hlt' : a i < h := by linarith
    have hii := (sq_lt_sq₀ (ha i) hh).2 hlt'
    have hjk_sq := (sq_le_sq₀ (add_nonneg (ha j) (ha k)) hh).2 hjk_le
    have hnonneg := mul_nonneg (ha j) (ha k)
    have hN : (n : ℝ) = 3 := by exact_mod_cast hn3
    rw [hN] at ht
    nlinarith only [hii, hjk_sq, hnonneg, hsum, ht]
  · have hN : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    obtain ⟨j, hjmem, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) a
      (coordinates_nonempty (by omega) i)
    have hj := (Finset.mem_erase.mp hjmem).1
    have hmiddle :
        a i^2 + (∑ k ∈ Finset.univ.erase i, a k^2) <
          (((n : ℝ)-1)+9) * h^2/4 := by
      by_cases hv : a j ≤ h/2
      · have hsq : a i^2 < (3*h/2)^2 :=
          (sq_lt_sq₀ (ha i) (by positivity)).2 (by linarith [hcap j hj])
        have hle : (∑ k ∈ Finset.univ.erase i, a k^2) ≤
            ((n : ℝ)-1)*(h/2)^2 := by
          calc
            _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin n)).erase i, (h/2)^2 :=
              Finset.sum_le_sum fun k hk =>
                (sq_le_sq₀ (ha k) (by positivity)).2 ((hjmax k hk).trans hv)
            _ = _ := by simp [nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega)]
        nlinarith only [hsq, hle]
      · have hc : ∀ k, k ∈ (Finset.univ.erase i).erase j → a k ≤ h-a j := by
          intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          linarith [hpair j k hj hk.2 hk.1.symm]
        obtain ⟨l, hli, hlj⟩ := third_index hn hj
        have hhj : 0 ≤ h-a j := (ha l).trans (hc l (by simp [hli, hlj]))
        have hi : a i < 2*h-a j := by linarith [hcap l hli, hc l (by simp [hli, hlj])]
        have hsq := (sq_lt_sq₀ (ha i) (by linarith : 0 ≤ 2*h-a j)).2 hi
        have hle : (∑ k ∈ (Finset.univ.erase i).erase j, a k^2) ≤
            ((n : ℝ)-2)*(h-a j)^2 := by
          calc
            _ ≤ ∑ _k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, (h-a j)^2 :=
              Finset.sum_le_sum fun k hk => (sq_le_sq₀ (ha k) hhj).2 (hc k hk)
            _ = _ := by simp [double_erase_card hj, nsmul_eq_mul,
              Nat.cast_sub (show 2 ≤ n by omega)]
        have hcomp := mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hhj (by positivity : 0 ≤ h/2)).2 (by linarith : h-a j ≤ h/2))
          (by positivity : 0 ≤ (n : ℝ))
        have he := Finset.sum_erase_add (s := Finset.univ.erase i) (f := fun k => a k^2) hjmem
        nlinarith only [he, hle, hsq, hcomp]
    have hfinal := mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith) (sq_nonneg h)
    nlinarith only [hsum, hmiddle, ht, hfinal]

private theorem pair_magnitudes {n : ℕ} {t : ℝ} {x y : Fin n → ℝ} (hn : 3 ≤ n)
    (ht : 2*((n : ℝ)-1)*t ≤ 1) (hx : UnitVector x) (hy : UnitVector y)
    (hr : SamePairs t x y) : ∀ j, |x j| = |y j| := by
  let a : Fin n → ℝ := fun j => |x j|
  let b : Fin n → ℝ := fun j => |y j|
  have hn0 : 0 < n := by omega
  let j0 : Fin n := ⟨0, hn0⟩
  obtain ⟨i, _, hmx⟩ := Finset.exists_max_image Finset.univ a ⟨j0, Finset.mem_univ _⟩
  simp only [Finset.mem_univ, true_implies] at hmx
  have hb := cutoff_budget ht
  have hp (j k : Fin n) (h : j ≠ k) :
      max (cutoff t) (a j+a k) = max (cutoff t) (b j+b k) := (pair_profile (hr j k h).1 (hr j k h).2).1
  have hmy := shared_maximum hn hb (fun j => abs_nonneg (y j))
    (magnitude_sum hy) hp hmx
  have hs (j : Fin n) (hj : j ≠ i) : a i+a j = b i+b j :=
    max_cancel ((anchor_sum_bound (by omega) hb (fun k => abs_nonneg (x k))
      (magnitude_sum hx) hmx j).1)
      ((anchor_sum_bound (by omega) hb (fun k => abs_nonneg (y k))
        (magnitude_sum hy) hmy j).1) (hp i j hj.symm)
  have hd (j : Fin n) (hj : j ≠ i) :
      max (cutoff t) (a i-a j) = max (cutoff t) (b i-b j) := by
    have he := (pair_profile (hr i j hj.symm).1 (hr i j hj.symm).2).2
    rwa [abs_of_nonneg (sub_nonneg.mpr (hmx j)), abs_of_nonneg (sub_nonneg.mpr (hmy j))] at he
  have hi := le_antisymm
    (max_level_le hn (cutoff_nonneg t) hb (fun j => abs_nonneg (y j))
      (magnitude_sum hy) (magnitude_sum hx)
      (fun j hj => (hs j hj).symm) (fun j k hjk => (hp j k hjk).symm) (fun j hj => (hd j hj).symm))
    (max_level_le hn (cutoff_nonneg t) hb (fun j => abs_nonneg (x j))
      (magnitude_sum hx) (magnitude_sum hy) hs hp hd)
  intro j
  change a j = b j
  by_cases h : j = i
  · simpa [h] using hi
  · linarith [hs j h]

/-- Both clipped pair labels, with the axes omitted, have the same sharp threshold
as the full readout in every dimension at least three. -/
theorem sharp_pairs (n : ℕ) (hn : 3 ≤ n) (t : ℝ) :
    RecoversPairs n t ↔ 2*((n : ℝ)-1)*t ≤ 1 := by
  have hn' : 2 ≤ n := by omega
  constructor
  · intro h
    apply (sharp_threshold n hn' t).1
    exact fun x y hx hy hr => h x y hx hy hr.2
  · intro ht x y hx hy hr
    apply (sharp_threshold n hn' t).2 ht x y hx hy
    refine ⟨fun i => ?_, hr⟩
    have h := congrArg (fun z : ℝ => z^2) (pair_magnitudes hn ht hx hy hr i)
    rw [sq_abs, sq_abs] at h
    rw [h]

private def onPair {n : ℕ} (p q i j : Fin n) : Prop :=
  (i = p ∧ j = q) ∨ (i = q ∧ j = p)

private noncomputable def pairReadout {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (plus : Bool) : ℝ :=
  if plus then clip t ((x i + x j)^2/2) else clip t ((x i - x j)^2/2)

/-- Agreement on axes and on all pairs except for one label at the
unordered pair `{p,q}`. The label `true` denotes the sum. -/
def SameExcept {n : ℕ} (t : ℝ) (p q : Fin n) (label : Bool) (x y : Fin n → ℝ) : Prop :=
  (∀ i, clip t (x i^2) = clip t (y i^2)) ∧
  ∀ i j, i ≠ j → ∀ s : Bool, ¬ (onPair p q i j ∧ s = label) →
    pairReadout t x i j s = pairReadout t y i j s

/-- Recovery using the axes with a single pair label removed. -/
def RecoversExcept {n : ℕ} (p q : Fin n) (label : Bool) (t : ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, UnitVector x → UnitVector y → SameExcept t p q label x y →
    x = y ∨ x = -y

private theorem clip_add (t v : ℝ) : clip t v + t = max t v := by
  unfold clip
  rw [← max_add_add_right]
  simp

private theorem sq_of_abs_eq {a b : ℝ} (h : |a| = |b|) : a^2 = b^2 := by
  have hs : |a|^2 = |b|^2 := congrArg (fun w : ℝ => w^2) h
  rwa [sq_abs, sq_abs] at hs

private theorem axis_maximum {n : ℕ} {t : ℝ} {x y : Fin n → ℝ}
    (hn : 2 ≤ n) (hb : 2*((n : ℝ)-1)*t ≤ 1)
    (hx : UnitVector x) (hy : UnitVector y)
    (hra : ∀ i, clip t (x i^2) = clip t (y i^2)) :
    ∃ i, (∀ j, |x j| ≤ |x i|) ∧ (∀ j, |y j| ≤ |y i|) ∧ |x i| = |y i| := by
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨z, Finset.mem_univ _⟩
  simp only [Finset.mem_univ, true_implies] at hi
  have he (j : Fin n) : max t (x j^2) = max t (y j^2) := by
    rw [← clip_add t (x j^2), ← clip_add t (y j^2), hra j]
  refine ⟨i, hi, ?_⟩
  by_cases hv : t < x i^2
  · have hvi : x i^2 = y i^2 := by
      have h := he i
      rw [max_eq_right hv.le] at h
      have hty : t < y i^2 := by
        by_contra! hn
        rw [max_eq_left hn] at h
        linarith
      rwa [max_eq_right hty.le] at h
    have hyi : ∀ j, (y j)^2 ≤ (y i)^2 := by
      intro j
      have hxj : x j^2 ≤ x i^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x j)) (abs_nonneg (x i))).2 (hi j)
      calc
        y j^2 ≤ max t (y j^2) := le_max_right _ _
        _ = max t (x j^2) := (he j).symm
        _ ≤ x i^2 := max_le hv.le hxj
        _ = y i^2 := hvi
    exact ⟨fun j => (sq_le_sq₀ (abs_nonneg (y j)) (abs_nonneg (y i))).1
        (by simpa only [sq_abs] using hyi j),
      (sq_eq_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).1
        (by simpa only [sq_abs] using hvi)⟩
  · have htx (j : Fin n) : x j^2 ≤ t := by
      have hh := (sq_le_sq₀ (abs_nonneg (x j)) (abs_nonneg (x i))).2 (hi j)
      rw [sq_abs, sq_abs] at hh
      exact hh.trans (le_of_not_gt hv)
    have hty (j : Fin n) : y j^2 ≤ t := by
      have e := he j
      rw [max_eq_left (htx j)] at e
      exact (le_max_right t (y j^2)).trans e.symm.le
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have ht₀ : 0 ≤ t := (sq_nonneg _).trans (htx i)
    have cap : (n : ℝ)*t ≤ 1 := by
      have hh := mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) ht₀
      nlinarith only [hb, hh]
    have tight (u : Fin n → ℝ) (hu : UnitVector u) (h : ∀ j, u j^2 ≤ t)
        (j : Fin n) : u j^2 = t := by
      apply le_antisymm (h j)
      by_contra! hlt
      have hsum : ∑ k, u k^2 < ∑ _k : Fin n, t :=
        Finset.sum_lt_sum (fun k _ => h k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      change ∑ k, u k^2 = 1 at hu
      linarith
    exact ⟨fun j => (sq_le_sq₀ (abs_nonneg (y j)) (abs_nonneg (y i))).1
        (by simp only [sq_abs, tight y hy hty, le_rfl]),
      (sq_eq_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).1
        (by simp only [sq_abs, tight x hx htx, tight y hy hty])⟩

private theorem except_product {t a b c d : ℝ} (label : Bool)
    (ha : |a| = |c|) (hb : |b| = |d|) (hv : cutoff t < |a|+|b|)
    (hre : (if label then clip t ((a+b)^2/2) else clip t ((a-b)^2/2)) =
      (if label then clip t ((c+d)^2/2) else clip t ((c-d)^2/2))) :
    a*b = c*d := by
  have ha2 : a^2 = c^2 := sq_of_abs_eq ha
  have hb2 : b^2 = d^2 := sq_of_abs_eq hb
  have hp2 : (a*b)^2 = (c*d)^2 := by rw [mul_pow, mul_pow, ha2, hb2]
  obtain hp | hp := sq_eq_sq_iff_eq_or_eq_neg.mp hp2
  · exact hp
  have hvis : t < (|a|+|b|)^2/2 := by
    have hh := (sq_lt_sq₀ (cutoff_nonneg t) (by positivity)).2 hv
    rw [cutoff_sq] at hh
    linarith [le_max_right (0 : ℝ) (2*t)]
  have helper (r s : ℝ) (hrs : max r s = (|a|+|b|)^2/2)
      (hclip : clip t r = clip t s) : r = s := by
    have hh : max t r = max t s := by rw [← clip_add t r, ← clip_add t s, hclip]
    rcases le_total r s with h|h
    · rw [max_eq_right h] at hrs
      by_contra! hne
      exact clipped_strict_contradiction (by linarith : t < s)
        (lt_of_le_of_ne h hne) hh.symm
    · rw [max_eq_left h] at hrs
      by_contra! hne
      exact clipped_strict_contradiction (by linarith : t < r)
        (lt_of_le_of_ne h (Ne.symm hne)) hh
  have hm : max ((a+b)^2/2) ((a-b)^2/2) = (|a|+|b|)^2/2 := by
    have h : max |a+b| |a-b| = |a|+|b| := by
      simpa only [max_eq_right (abs_nonneg (a+b)), max_eq_right (abs_nonneg (a-b)),
        max_eq_right (add_nonneg (abs_nonneg a) (abs_nonneg b))] using (pair_bounds 0 a b).1
    have hmax : (|a|+|b|)^2 = max ((a+b)^2) ((a-b)^2) := by
      rw [← h]
      rcases le_total |a+b| |a-b| with hle | hle
      · have hh := (sq_le_sq₀ (abs_nonneg (a+b)) (abs_nonneg (a-b))).2 hle
        rw [sq_abs, sq_abs] at hh
        rw [max_eq_right hle, sq_abs, max_eq_right hh]
      · have hh := (sq_le_sq₀ (abs_nonneg (a-b)) (abs_nonneg (a+b))).2 hle
        rw [sq_abs, sq_abs] at hh
        rw [max_eq_left hle, sq_abs, max_eq_left hh]
    have hdiv := max_mul_of_nonneg ((a+b)^2) ((a-b)^2) (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    simp only [div_eq_mul_inv]
    rw [hmax, ← hdiv]
  have hplus : (c+d)^2/2 = (a-b)^2/2 := by nlinarith only [ha2, hb2, hp]
  have hminus : (c-d)^2/2 = (a+b)^2/2 := by nlinarith only [ha2, hb2, hp]
  cases label
  · simp only [Bool.false_eq_true, ite_false, hminus] at hre
    have h := helper _ _ (by rwa [max_comm]) hre
    nlinarith only [h, hp]
  · simp only [ite_true, hplus] at hre
    have h := helper _ _ hm hre
    nlinarith only [h, hp]

private theorem fill_missing {n : ℕ} {t : ℝ} {p q : Fin n} {label : Bool}
    {x y : Fin n → ℝ} (hn : 2 ≤ n) (ht : 2*((n : ℝ)-1)*t ≤ 1)
    (hx : UnitVector x) (hy : UnitVector y) (hr : SameExcept t p q label x y) :
    SameReadout t x y := by
  obtain ⟨i, himx, himy, hie⟩ := axis_maximum hn ht hx hy hr.1
  have hunitx := magnitude_sum hx
  have hunity := magnitude_sum hy
  have hb := cutoff_budget ht
  have hvis (j : Fin n) :=
    anchor_sum_bound hn hb (fun k => abs_nonneg (x k)) hunitx himx j
  have hnorm (j : Fin n) (hij : i ≠ j) (hpair : ¬ onPair p q i j) : |x j| = |y j| := by
    have hrp := hr.2 i j hij true (fun h => hpair h.1)
    have hrm := hr.2 i j hij false (fun h => hpair h.1)
    have hp : max (cutoff t) (|x i|+|x j|) = max (cutoff t) (|y i|+|y j|) := by
      have hrp' : clip t ((x i+x j)^2/2) = clip t ((y i+y j)^2/2) := hrp
      have hrm' : clip t ((x i-x j)^2/2) = clip t ((y i-y j)^2/2) := hrm
      exact (pair_profile hrp' hrm').1
    have he := max_cancel (hvis j).1
      (anchor_sum_bound hn hb (fun k => abs_nonneg (y k)) hunity himy j).1 hp
    linarith
  have hall (j : Fin n) : |x j| = |y j| := by
    by_cases hj : j = i
    · simpa [hj] using hie
    by_cases hpair : onPair p q i j
    · have heq : ∑ k ∈ Finset.univ.erase j, |x k|^2 =
          ∑ k ∈ Finset.univ.erase j, |y k|^2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkj := (Finset.mem_erase.mp hk).1
        congr 1
        by_cases hki : k = i
        · simpa [hki] using hie
        apply hnorm k (Ne.symm hki)
        unfold onPair at hpair ⊢
        rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> rcases hpair with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
        · exact hkj (h₂.trans h₄.symm)
        · exact hki (h₂.trans h₃.symm)
        · exact hki (h₂.trans h₃.symm)
        · exact hkj (h₂.trans h₄.symm)
      have he₁ := Finset.sum_erase_add (s := Finset.univ) (f := fun k => |x k|^2)
        (Finset.mem_univ j)
      have he₂ := Finset.sum_erase_add (s := Finset.univ) (f := fun k => |y k|^2)
        (Finset.mem_univ j)
      rw [hunitx, heq] at he₁
      rw [hunity] at he₂
      exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).1 (by linarith)
    · exact hnorm j (Ne.symm hj) hpair
  have hai : x i^2 = y i^2 := sq_of_abs_eq hie
  have hnz : x i ≠ 0 := by
    intro h
    have hx0 (j : Fin n) : |x j| = 0 :=
      le_antisymm (by simpa [h] using himx j) (abs_nonneg _)
    simp [hx0] at hunitx
  have hprod (j : Fin n) : x i*x j = y i*y j := by
    by_cases hji : j = i
    · subst j
      nlinarith only [hai]
    by_cases hxj : x j = 0
    · have hyj : y j = 0 := abs_eq_zero.mp (by simpa [hxj] using (hall j).symm)
      simp [hxj, hyj]
    exact except_product (!label) hie (hall j)
      ((hvis j).2 (abs_pos.mpr hxj))
      (hr.2 i j (Ne.symm hji) (!label) (fun h => Bool.not_ne_self label h.2))
  refine ⟨hr.1, fun j k _ => ?_⟩
  have hJK : x j*x k = y j*y k := by
    have e := congrArg₂ (· * ·) (hprod j) (hprod k)
    have he : x i^2 * (x j*x k) = y i^2 * (y j*y k) := by nlinarith only [e]
    rw [← hai] at he
    exact mul_left_cancel₀ (pow_ne_zero _ hnz) he
  have hs (j : Fin n) : x j^2 = y j^2 := sq_of_abs_eq (hall j)
  exact ⟨congrArg (clip t) (by nlinarith only [hs j, hs k, hJK]),
    congrArg (clip t) (by nlinarith only [hs j, hs k, hJK])⟩

/-- With all axes present, omitting either label at one distinct pair
does not change the sharp threshold. -/
theorem sharp_except {n : ℕ} (hn : 2 ≤ n) (p q : Fin n)
    (label : Bool) (t : ℝ) :
    RecoversExcept p q label t ↔ 2*((n : ℝ)-1)*t ≤ 1 := by
  constructor
  · intro h
    apply (sharp_threshold n hn t).1
    intro x y hx hy hr
    apply h x y hx hy
    refine ⟨hr.1, fun i j hij s _ => ?_⟩
    cases s
    · exact (hr.2 i j hij).2
    · exact (hr.2 i j hij).1
  · intro hb x y hx hy hr
    exact (sharp_threshold n hn t).2 hb x y hx hy (fill_missing hn hb hx hy hr)

end D5.S3.Geometry.AngularReadouts.PairOnlyPolarization
