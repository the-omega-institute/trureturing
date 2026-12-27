/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionFirstRadius
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionFirstRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-point gap radii are empty or exactly the odd multiples of two. -/

import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
import D5.S3.Analytic.Convexity.FarkasAlternative

/-! Half-turn pairing and compatibility of tight scores determine the first gap radius. -/

set_option autoImplicit false

open Finset
open scoped Matrix
open D5.S3.Analytic.Convexity.FarkasAlternative
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

open private actual_even real_scale from
  D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
open private evenScale twoPointGap from
  D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius

private noncomputable def halfTurn (t : ℝ) : ℝ := if t < 1 / 2 then t + 1 / 2 else t - 1 / 2

private theorem halfTurn_bounds (t : ℝ) (lo : 0 ≤ t) (hi : t < 1) :
    0 ≤ halfTurn t ∧ halfTurn t < 1 := by
  unfold halfTurn
  split <;> constructor <;> linarith

private theorem halfTurn_complement (t u : ℝ) (lo : 0 ≤ t) (hi : t < 1)
    (ulo : 0 ≤ u) (uhi : u + 1 / 2 ≤ 1) :
    (u ≤ halfTurn t ∧ halfTurn t < u + 1 / 2) ↔ ¬ (u ≤ t ∧ t < u + 1 / 2) := by
  unfold halfTurn
  split_ifs with h
  · constructor
    · intro ht ht'
      linarith [ht.2, ht'.1]
    · intro hn
      have htu : t < u := by by_contra! htu; exact hn ⟨htu, by linarith⟩
      exact ⟨by linarith, by linarith⟩
  · push Not at h
    constructor
    · intro ht ht'
      linarith [ht.1, ht'.2]
    · intro hn
      have htu : u + 1 / 2 ≤ t := by by_contra! htu; exact hn ⟨by linarith, htu⟩
      exact ⟨by linarith, by linarith⟩

section

variable {n : ℕ}

private noncomputable def leftMass (w : Fin n → ℝ) (i : Fin n) := ∑ j ∈ Iio i, w j
private noncomputable def rightMass (w : Fin n → ℝ) (i : Fin n) := ∑ j ∈ Iic i, w j

private theorem rightMass_eq (w : Fin n → ℝ) (i : Fin n) : rightMass w i = leftMass w i + w i := by
  classical
  unfold leftMass rightMass
  rw [← Iio_insert, sum_insert (by simp)]
  ring

private theorem right_le_left (w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i) {i j : Fin n} (h : i < j) :
    rightMass w i ≤ leftMass w j := by
  exact sum_le_sum_of_subset_of_nonneg
    (fun l hl => mem_Iio.mpr ((mem_Iic.mp hl).trans_lt h)) (fun i _ _ => nonneg i)

private theorem left_nonneg (w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i) (i : Fin n) : 0 ≤ leftMass w i :=
  sum_nonneg fun j _ => nonneg j

private theorem right_le_total (w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i) (i : Fin n) :
    rightMass w i ≤ ∑ j, w j :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => nonneg j

private theorem row_at_mass (w : Fin n → ℝ)
    (total : ∑ j, w j = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ i, leftMass w i ≤ t ∧ t < rightMass w i := by
  classical
  let after := univ.filter fun i => t < rightMass w i
  have allne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! empty
    have h : (univ : Finset (Fin n)) = ∅ := empty
    rw [h, sum_empty] at total
    norm_num at total
  let last := (univ : Finset (Fin n)).max' allne
  have last_full : Iic last = univ := by
    ext i
    simpa using le_max' univ i (mem_univ i)
  have after_ne : after.Nonempty := ⟨last, mem_filter.mpr ⟨mem_univ _, by
    simpa [rightMass,last_full,total] using ht1⟩⟩
  let i := after.min' after_ne
  have hi : t < rightMass w i := (mem_filter.mp (show i ∈ after from min'_mem after after_ne)).2
  refine ⟨i, ?_, hi⟩
  by_cases prior : (Iio i).Nonempty
  · let j := (Iio i).max' prior
    have hji : j < i := mem_Iio.mp (max'_mem _ _)
    have prev_full : Iic j = Iio i := by
      ext k
      exact ⟨fun hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt hji),
        fun hk => mem_Iic.mpr (le_max' _ _ hk)⟩
    have no : j ∉ after := fun hj => (not_le_of_gt hji) (min'_le _ _ hj)
    have less : rightMass w j ≤ t := by
      by_contra! h
      exact no (mem_filter.mpr ⟨mem_univ _,h⟩)
    simpa only [leftMass, rightMass, prev_full] using less
  · have empty := not_nonempty_iff_eq_empty.mp prior
    simpa only [leftMass, empty, sum_empty] using ht0

private theorem half_mass_block (w : Fin n → ℝ) (lo hi : Fin n) (hle : lo ≤ hi)
    (mass : ∑ j ∈ Icc lo hi, w j = 1 / 2) :
    rightMass w hi = leftMass w lo + 1 / 2 := by
  classical
  have union : Iio lo ∪ Icc lo hi = Iic hi := by
    ext j
    simp only [mem_union, mem_Iic, mem_Icc, mem_Iio]
    exact ⟨fun h => h.elim (fun a => a.le.trans hle) And.right,
      fun jh => (lt_or_ge j lo).imp id (fun h => ⟨h,jh⟩)⟩
  have disj : Disjoint (Iio lo) (Icc lo hi) := disjoint_left.mpr fun _ hl hr =>
    (not_le_of_gt (mem_Iio.mp hl)) (mem_Icc.mp hr).1
  unfold rightMass leftMass
  rw [← union, sum_union disj, mass]

private theorem selected_of_cell (w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (lo hi i : Fin n) (t : ℝ) (hl : leftMass w i ≤ t) (hr : t < rightMass w i) :
    (lo ≤ i ∧ i ≤ hi) ↔ leftMass w lo ≤ t ∧ t < rightMass w hi := by
  constructor
  · rintro ⟨hlo,hhi⟩
    exact ⟨(sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_Iio.mpr ((mem_Iio.mp hj).trans_le hlo)) (fun j _ _ => nonneg j)).trans hl,
      hr.trans_le (sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_Iic.mpr ((mem_Iic.mp hj).trans hhi)) (fun j _ _ => nonneg j))⟩
  · rintro ⟨hlo,hhi⟩
    constructor
    · by_contra! ht
      exact (not_lt_of_ge ((right_le_left w nonneg ht).trans hlo)) hr
    · by_contra! ht
      exact (not_lt_of_ge ((right_le_left w nonneg ht).trans hl)) hhi

private theorem half_turn_rows (w : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (total : ∑ j, w j = 1) (i : Fin n) (hi : 0 < w i) :
    ∃ j, 0 < w j ∧ ∀ (a b : Fin n), a ≤ b → (∑ k ∈ Icc a b, w k = 1 / 2) →
      (a ≤ j ∧ j ≤ b ↔ ¬ (a ≤ i ∧ i ≤ b)) := by
  let t := leftMass w i
  have htri : t < rightMass w i := by rw [rightMass_eq]; dsimp [t]; linarith
  have t0 : 0 ≤ t := left_nonneg w nonneg i
  have t1 : t < 1 := htri.trans_le (total ▸ right_le_total w nonneg i)
  have ht := halfTurn_bounds t t0 t1
  obtain ⟨j,hj₀,hj₁⟩ := row_at_mass w total _ ht.1 ht.2
  refine ⟨j, ?_, ?_⟩
  · rw [rightMass_eq] at hj₁
    linarith
  · intro a b hab hmass
    have hEq := half_mass_block w a b hab hmass
    have htu : leftMass w a + 1 / 2 ≤ 1 := by rw [← hEq]; exact total ▸ right_le_total w nonneg b
    rw [selected_of_cell w nonneg a b j _ hj₀ hj₁,
      selected_of_cell w nonneg a b i t le_rfl htri, hEq]
    exact halfTurn_complement t _ t0 t1 (left_nonneg w nonneg a) htu

end

private theorem direction_or_weights {I G : Type*} [Fintype I] [Fintype G]
    (C : I → G → ℝ) (d : I → ℝ) :
    (∃ u : G → ℝ, ∀ i, d i ≤ ∑ g, C i g * u g) ∨
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
        (∀ g, ∑ i, C i g * w i = 0) ∧ 0 < ∑ i, d i * w i := by
  classical
  let A : Matrix I (G ⊕ G) ℝ := fun i => Sum.elim (fun g => -C i g) (C i)
  let b : I → ℝ := fun i => -d i
  by_cases h : ∃ x : G ⊕ G → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b
  · obtain ⟨x, _, hx⟩ := h
    left
    refine ⟨fun g => x (.inl g) - x (.inr g), fun i => ?_⟩
    have hi := hx i
    change (∑ j, A i j * x j) ≤ -d i at hi
    simp only [Fintype.sum_sum_type, A, Sum.elim_inl, Sum.elim_inr, neg_mul,
      sum_neg_distrib] at hi
    simp only [mul_sub, sum_sub_distrib]
    linarith only [hi]
  · right
    have cert : ∃ w : I → ℝ, 0 ≤ w ∧ 0 ≤ Aᵀ *ᵥ w ∧ b ⬝ᵥ w < 0 := by
      by_contra hn
      exact inequality_farkas A b (propext ⟨fun hp => (h hp).elim, fun hd => (hn hd).elim⟩)
    obtain ⟨w, hw, hA, hb⟩ := cert
    refine ⟨w, hw, fun g => ?_, ?_⟩
    · have hl := hA (.inl g)
      have hr := hA (.inr g)
      change 0 ≤ ∑ i, -C i g * w i at hl
      change 0 ≤ ∑ i, C i g * w i at hr
      simp only [neg_mul, sum_neg_distrib] at hl
      linarith only [hl, hr]
    · change (∑ i, -d i * w i) < 0 at hb
      simp only [neg_mul, sum_neg_distrib] at hb
      linarith only [hb]

private theorem small_step {I : Type*} [Fintype I] (a b : I → ℝ)
    (hn : ∀ i, 0 ≤ a i) (hd : ∀ i, a i = 0 → 0 ≤ b i) :
    ∃ e : ℝ, 0 < e ∧ (∀ i, 0 ≤ a i + e * b i) ∧
      (∀ i, 0 < a i ∨ 0 < b i → 0 < a i + e * b i) := by
  classical
  let allowance (i : I) := if 0 < a i then a i / (2 * (|b i| + 1)) else 1
  have apos (i : I) : 0 < allowance i := by
    dsimp [allowance]
    split_ifs with h
    · exact div_pos h (by positivity)
    · norm_num
  obtain ⟨e, ep, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ i, e ≤ allowance i := by
    by_cases empty : IsEmpty I
    · exact ⟨1, zero_lt_one, fun i => (empty.false i).elim⟩
    · have : Nonempty I := not_isEmpty_iff.mp empty
      obtain ⟨i, _, hi⟩ := exists_min_image (univ : Finset I) allowance univ_nonempty
      exact ⟨allowance i, apos i, fun j => hi j (mem_univ j)⟩
  have strict (i : I) (hi : 0 < a i) : 0 < a i + e * b i := by
    have denom : 0 < 2 * (|b i| + 1) := by positivity
    have hb := (le_div_iff₀ denom).mp (by simpa [allowance, hi] using he i)
    have ha := mul_le_mul_of_nonneg_left (neg_abs_le (b i)) ep.le
    have hnon := mul_nonneg ep.le (abs_nonneg (b i))
    nlinarith only [hb, ha, ep, hnon]
  refine ⟨e, ep, fun i => ?_, fun i hi => ?_⟩
  · rcases (hn i).eq_or_lt with hz | hp
    · rw [← hz, zero_add]
      exact mul_nonneg ep.le (hd i hz.symm)
    · exact (strict i hp).le
  · rcases hi with hp | hp
    · exact strict i hp
    · exact add_pos_of_nonneg_of_pos (hn i) (mul_pos ep hp)

private theorem tight_weights {I G : Type*} [Fintype I] [Fintype G]
    (C : I → G → ℝ) (cap x : G → ℝ) (s : ℝ) (bad : I → Prop)
    (box : ∀ g, 0 ≤ x g ∧ x g ≤ cap g)
    (rows : ∀ i, s ≤ ∑ g, C i g * x g)
    (forced : ∀ y : G → ℝ, (∀ g, 0 ≤ y g ∧ y g ≤ cap g) →
      (∀ i, s ≤ ∑ g, C i g * y g) → ∃ i, bad i ∧ (∑ g, C i g * y g) = s) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, 0 < w i → (∑ g, C i g * x g) = s) ∧
      (∀ g, 0 < x g → x g < cap g → ∑ i, C i g * w i = 0) ∧
      ∃ i, bad i ∧ 0 < w i := by
  classical
  let T := {i : I // (∑ g, C i g * x g) = s}
  let J := {g : G // 0 < x g ∧ x g < cap g}
  let d (i : T) : ℝ := if bad i then 1 else 0
  rcases direction_or_weights (fun (i : T) (g : J) => C i g) d with ⟨u, hu⟩ |
    ⟨v, hv, hvzero, hvbad⟩
  · exfalso
    let u' (g : G) : ℝ := if hj : 0 < x g ∧ x g < cap g then u ⟨g, hj⟩ else 0
    have extend (i : I) : ∑ g, C i g * u' g = ∑ g : J, C i g * u g := by
      have h : (∑ g, C i g * u' g) =
          ∑ g, if hg : 0 < x g ∧ x g < cap g then C i g * u ⟨g, hg⟩ else 0 := by
        apply sum_congr rfl
        intro g _
        by_cases hg : 0 < x g ∧ x g < cap g <;> simp [u', hg]
      rw [h, sum_dite]
      simp only [univ_eq_attach, sum_const_zero, add_zero]
      have hset : (univ.filter fun g => 0 < x g ∧ x g < cap g).attach =
          (univ : Finset {g // g ∈ univ.filter fun g => 0 < x g ∧ x g < cap g}) := by
        exact eq_univ_of_forall fun g => mem_attach _ g
      rw [hset]
      let e : {g // g ∈ univ.filter fun g => 0 < x g ∧ x g < cap g} ≃ J :=
        Equiv.subtypeEquivRight (fun _ => by simp)
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    let slip (i : I ⊕ (G ⊕ G)) : ℝ :=
      Sum.elim (fun i => (∑ g, C i g * x g) - s) (Sum.elim x (fun g => cap g - x g)) i
    let delta (i : I ⊕ (G ⊕ G)) : ℝ :=
      Sum.elim (fun i => ∑ g, C i g * u' g) (Sum.elim u' (fun g => -u' g)) i
    have hn : ∀ i, 0 ≤ slip i := by
      rintro (i | g | g)
      · exact sub_nonneg.mpr (rows i)
      · exact (box g).1
      · exact sub_nonneg.mpr (box g).2
    have hd : ∀ i, slip i = 0 → 0 ≤ delta i := by
      rintro (i | g | g) hz
      · change (∑ g, C i g * x g) - s = 0 at hz
        change 0 ≤ ∑ g, C i g * u' g
        rw [extend]
        have hh := hu ⟨i, sub_eq_zero.mp hz⟩
        exact le_trans (by dsimp [d]; split <;> norm_num) hh
      · change x g = 0 at hz
        simp [delta, u', hz]
      · change cap g - x g = 0 at hz
        simp [delta, u', (sub_eq_zero.mp hz)]
    obtain ⟨e, _, he, hepos⟩ := small_step slip delta hn hd
    let y (g : G) := x g + e * u' g
    have hy (i : I) : (∑ g, C i g * y g) - s = slip (.inl i) + e * delta (.inl i) := by
      simp only [y, slip, delta, Sum.elim_inl, mul_add, sum_add_distrib,
        mul_left_comm (C i _) e, ← mul_sum]
      ring
    obtain ⟨i, hib, hie⟩ := forced y (fun g => ⟨he (.inr (.inl g)), by
      have h := he (.inr (.inr g))
      change 0 ≤ cap g - x g + e * -u' g at h
      dsimp [y]
      linarith only [h]⟩) (fun i => sub_nonneg.mp (hy i ▸ he (.inl i)))
    have hj : 0 < slip (.inl i) ∨ 0 < delta (.inl i) := by
      rcases (rows i).eq_or_lt with h | h
      · right
        change 0 < ∑ g, C i g * u' g
        rw [extend]
        have h' := hu ⟨i, h.symm⟩
        simp only [d, hib, ite_true] at h'
        linarith only [h']
      · left
        exact sub_pos.mpr h
    have h := hepos (.inl i) hj
    rw [← hy, hie, sub_self] at h
    exact (lt_irrefl 0) h
  · have existsBad : ∃ i : T, bad i ∧ 0 < v i := by
      by_contra! h
      have nn (i : T) : d i * v i ≤ 0 := by
        by_cases hb : bad i
        · simpa [d, hb] using h i hb
        · simp [d, hb]
      exact (not_lt_of_ge (sum_nonpos fun i _ => nn i)) hvbad
    obtain ⟨i, hib, hiv⟩ := existsBad
    let mass := ∑ i : T, v i
    have hm : 0 < mass := hiv.trans_le (single_le_sum (fun j _ => hv j) (mem_univ i))
    let w (j : I) : ℝ := if ht : (∑ g, C j g * x g) = s then v ⟨j, ht⟩ / mass else 0
    have evaluate (f : I → ℝ) : (∑ j, f j * w j) = (∑ j : T, f j * v j) / mass := by
      have h : (∑ j, f j * w j) =
          ∑ j, if ht : (∑ g, C j g * x g) = s then f j * v ⟨j, ht⟩ / mass else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases ht : (∑ g, C j g * x g) = s <;> simp [w, ht, mul_div_assoc]
      rw [h, sum_dite, sum_div]
      simp only [univ_eq_attach, sum_const_zero, add_zero]
      have hset : (univ.filter fun j => (∑ g, C j g * x g) = s).attach =
          (univ : Finset {j // j ∈ univ.filter fun j => (∑ g, C j g * x g) = s}) := by
        exact eq_univ_of_forall fun j => mem_attach _ j
      rw [hset]
      let e : {j // j ∈ univ.filter fun j => (∑ g, C j g * x g) = s} ≃ T :=
        Equiv.subtypeEquivRight (fun _ => by simp)
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    refine ⟨w, ?_, ?_, ?_, ?_, ⟨i, hib, ?_⟩⟩
    · intro j
      by_cases h : (∑ g, C j g * x g) = s
      · simpa [w, h] using div_nonneg (hv ⟨j,h⟩) hm.le
      · simp [w, h]
    · simpa [one_mul, mass, ne_of_gt hm] using evaluate (fun _ => 1)
    · intro j hj
      by_contra h
      simp [w, h] at hj
    · intro g gl gh
      rw [evaluate, hvzero ⟨g, gl, gh⟩, zero_div]
    · simpa [w, i.property] using div_pos hiv hm


private theorem balanced_complement {G : Type*} {m : ℕ}
    (member : Fin (m + 1) → G → Bool) (w : Fin (m + 1) → ℝ)
    (wn : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1) (i : Fin (m + 1)) (wi : 0 < w i) :
    ∃ j, 0 < w j ∧ ∀ g, (changes member g).card ≤ 2 →
      (∑ k, (coeff (member k g) : ℝ) * w k) = 0 → member i g ≠ member j g := by
  classical
  obtain ⟨j, wj, pair⟩ := half_turn_rows w wn wm i wi
  refine ⟨j, wj, fun g hg hbal => ?_⟩
  let S := univ.filter (fun k => member k g ≠ member 0 g)
  have part : ∑ k ∈ S, w k = 1 / 2 := by
    by_cases root : member 0 g = true
    · have hC (k : Fin (m + 1)) :
          (coeff (member k g) : ℝ) * w k =
            w k - 2 * (if member k g ≠ member 0 g then w k else 0) := by
        cases member k g <;> (simp [root, coeff]; try ring)
      simp_rw [hC, sum_sub_distrib, ← mul_sum, ← sum_filter, wm] at hbal
      linarith
    · have hC (k : Fin (m + 1)) :
          (coeff (member k g) : ℝ) * w k =
            2 * (if member k g ≠ member 0 g then w k else 0) - w k := by
        cases member k g <;> (simp [root, coeff]; try ring)
      simp_rw [hC, sum_sub_distrib, ← mul_sum, ← sum_filter, wm] at hbal
      linarith
  have sne : S.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at part
    norm_num at part
  let a := S.min' sne
  let b := S.max' sne
  have aS : a ∈ S := min'_mem S sne
  have bS : b ∈ S := max'_mem S sne
  have ab : a ≤ b := min'_le _ _ bS
  have interval : S = Icc a b := by
    ext k
    constructor
    · intro h
      exact mem_Icc.mpr ⟨min'_le _ _ h, le_max' _ _ h⟩
    · intro h
      obtain ⟨hak,hkb⟩ := mem_Icc.mp h
      let col := fun k (_ : Unit) => member k g
      have ends (l : Fin (m + 1)) (hl : l ∈ S) : opposedCol col l () = 1 := by
        have h' : member l g ≠ member 0 g := (mem_filter.mp hl).2
        simp [opposedCol, col, h']
      have h' := opposedCol_interval col (fun ⟨⟩ => hg) a k b () hak hkb (ends a aS) (ends b bS)
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      by_contra he
      simp [opposedCol, col, he] at h'
  rw [interval] at part
  have opposite : j ∈ S ↔ i ∉ S := by
    simpa only [interval, mem_Icc] using pair a b ab part
  intro same
  have hmem : j ∈ S ↔ i ∈ S := by simp [S, same]
  by_cases hi : i ∈ S
  · exact (opposite.mp (hmem.mpr hi)) hi
  · exact hi (hmem.mp (opposite.mpr hi))

private theorem pair_residue (a b c d : Bool) (A B h q s : ℤ)
    (hA : A % 2 = 1) (hB : B % 2 = 1) (hs : s % 2 = 0)
    (score : 2 * s = 4 * (h * q) + (coeff a + coeff c) * A + (coeff b + coeff d) * B) :
    s = 2 * (h * q) ∨ s = 2 * (h * q) + coeff a * A + coeff b * B := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [coeff] at score ⊢ <;> omega

private theorem cancel_residues (A B h s q₀ q₁ q₂ : ℤ)
    (hA : A % 2 = 1) (hs : s % 2 = 0)
    (row₀ : s = 2 * (h * q₀) + A + B)
    (row₁ : s = 2 * (h * q₁) + A - B)
    (row₂ : s = 2 * (h * q₂) - A + B) :
    2 * h ∣ s := by
  have ha : A = h * (q₂ - q₀) := by
    rw [mul_sub]
    omega
  have hb : B = h * (q₁ - q₀) := by
    rw [mul_sub]
    omega
  have hh : h % 2 = 1 := by
    rw [ha, Int.mul_emod] at hA
    by_contra! notOdd
    have zero : h % 2 = 0 := by omega
    simp [zero] at hA
  have eq : s = h * (q₁ + q₂) := by
    rw [row₀, ha, hb]
    ring
  have he : (q₁ + q₂) % 2 = 0 := by
    rw [eq, Int.mul_emod, hh, one_mul, Int.emod_emod] at hs
    exact hs
  refine ⟨(q₁ + q₂) / 2, ?_⟩
  have decomp : q₁ + q₂ = 2 * ((q₁ + q₂) / 2) := by omega
  rw [eq]
  conv_lhs => rw [decomp]
  ring

private theorem paired_score_divisor {G : Type*} [Fintype G]
    (A B z : G → ℤ) (a b : G) (ab : a ≠ b) (divisor : ℤ)
    (regular : ∀ g, g ≠ a → g ≠ b → divisor ∣ (A g + B g) * z g) :
    ∃ q : ℤ, (∑ g, A g * z g) + (∑ g, B g * z g) =
      divisor * q + (A a + B a) * z a + (A b + B b) * z b := by
  classical
  let R := (univ : Finset G).erase a |>.erase b
  have hr (g : G) (hg : g ∈ R) : divisor ∣ (A g + B g) * z g := by
    have hgb := (mem_erase.mp hg).1
    have hga := (mem_erase.mp (mem_erase.mp hg).2).1
    exact regular g hga hgb
  obtain ⟨q, hq⟩ := dvd_sum hr
  refine ⟨q, ?_⟩
  rw [← sum_add_distrib]
  simp_rw [← add_mul]
  rw [← hq]
  have hb : b ∈ (univ : Finset G).erase a := by simp [ab.symm]
  have splitB := sum_erase_add ((univ : Finset G).erase a)
    (fun g => (A g + B g) * z g) hb
  have splitA := sum_erase_add (univ : Finset G) (fun g => (A g + B g) * z g) (mem_univ a)
  dsimp [R]
  linarith


private theorem score_divisible {k m h : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (p : ℤ) (grid : groupedBest M (2 * h) rows = some p)
    (feasible : (p : ℝ) + 2 ∈ realScores M (2 * h) rows) :
    2 * (h : ℤ) ∣ p + 2 := by
  classical
  let r := 2 * h
  let s := p + 2
  have scast : (s : ℝ) = (p : ℝ) + 2 := by simp [s]
  have even : r % 2 = 0 := by dsimp [r]; omega
  have se : s % 2 = 0 := by
    dsimp [s]
    have he := actual_even M rows onto even p grid
    omega
  let C (i : Fin (m + 1)) (g : ↥(groups M)) : ℝ := 2 * (coeff (groupMember rows i g) : ℝ)
  let cap (g : ↥(groups M)) : ℝ := groupCapacity r g
  let off := rowOffset M r (fun j => (rows j).val)
  have offZero (i : Fin (m + 1)) : off i = 0 := by simp [off, rowOffset, low, even]
  have score (x : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
      originalRows (groupMember rows) off x i = ∑ g, C i g * x g := by
    simp only [originalRows, offZero, Int.cast_zero, zero_add, C, mul_sum, mul_assoc]
  obtain ⟨midpoint, z, hz, hscore⟩ :=
    GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap
      M rows onto a b ab regular even p grid (s : ℝ) (scast.symm ▸ feasible) (by rw [scast])
  let x (g : ↥(groups M)) : ℝ := (z g : ℝ) / 2
  have hx (g : ↥(groups M)) : 0 ≤ x g ∧ x g ≤ cap g := by
    have h₀ : (0 : ℝ) ≤ (z g : ℝ) := by exact_mod_cast (hz g).1
    have h₁ : (z g : ℝ) ≤ 2 * (groupCapacity r g : ℝ) := by exact_mod_cast (hz g).2
    exact ⟨by dsimp [x]; linarith, by dsimp [x, cap]; linarith⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := midpoint x hx hscore
  have za : z a % 2 = 1 := by
    have h : (z a : ℝ) = ((2 * u + 1 : ℤ) : ℝ) := by push_cast; dsimp [x] at hu; linarith
    have hZ := Int.cast_injective (α := ℝ) h
    omega
  have zb : z b % 2 = 1 := by
    have h : (z b : ℝ) = ((2 * v + 1 : ℤ) : ℝ) := by push_cast; dsimp [x] at hv; linarith
    have hZ := Int.cast_injective (α := ℝ) h
    omega
  have boundZ (g : ↥(groups M)) : 2 * (h : ℤ) ∣ 2 * groupCapacity r g := by
    refine ⟨((axesAt M g.val).card : ℤ), ?_⟩
    simp [groupCapacity, r, Nat.mul_comm 2]
    ring
  by_contra! notDiv
  have obtainPair (ea eb : Bool) :
      ∃ q : ℤ, s = 2 * ((h : ℤ) * q) + coeff ea * z a + coeff eb * z b := by
    let bad (i : Fin (m + 1)) := groupMember rows i a = ea ∧ groupMember rows i b = eb
    have forced (y : ↥(groups M) → ℝ) (hy : ∀ g, 0 ≤ y g ∧ y g ≤ cap g)
        (hyrows : ∀ i, (s : ℝ) ≤ ∑ g, C i g * y g) :
        ∃ i, bad i ∧ (∑ g, C i g * y g) = (s : ℝ) := by
      have hf (i : Fin (m + 1)) : (s : ℝ) ≤ originalRows (groupMember rows) off y i :=
        (hyrows i).trans_eq (score y i).symm
      obtain ⟨i, ha, hb, ht⟩ := GroupedTwoExceptionTightRows.tight_exception_rows
        M rows onto a b ab regular even p grid (s : ℝ) (by rw [scast]) y hy hf ea eb
      exact ⟨i, ⟨ha, hb⟩, (score y i).symm.trans ht⟩
    obtain ⟨w, wn, wm, wt, balance, i, hiBad, wi⟩ :=
      tight_weights C cap x (s : ℝ) bad hx
        (fun i => (hscore i).trans_eq (score x i)) forced
    obtain ⟨j, wj, complement⟩ := balanced_complement (groupMember rows) w wn wm i wi
    have regularTerm (g : ↥(groups M)) (ga : g ≠ a) (gb : g ≠ b) :
        4 * (h : ℤ) ∣ (coeff (groupMember rows i g) + coeff (groupMember rows j g)) * z g := by
      by_cases interior : 0 < x g ∧ x g < cap g
      · have hbal := balance g interior.1 interior.2
        simp only [C, mul_assoc, ← mul_sum, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hbal
        have opposite := complement g (regular g ga gb) hbal
        have zero : coeff (groupMember rows i g) + coeff (groupMember rows j g) = 0 := by
          cases hi : groupMember rows i g <;> cases hj : groupMember rows j g <;>
            simp_all [coeff]
        rw [zero, zero_mul]
        exact dvd_zero _
      · have edge : z g = 0 ∨ z g = 2 * groupCapacity r g := by
          by_cases zh : z g = 0
          · exact Or.inl zh
          · right
            by_contra! hz'
            have h₀ : (0 : ℝ) < (z g : ℝ) := by exact_mod_cast lt_of_le_of_ne (hz g).1 (Ne.symm zh)
            have h₁ : (z g : ℝ) < 2 * (groupCapacity r g : ℝ) := by
              exact_mod_cast lt_of_le_of_ne (hz g).2 hz'
            exact interior ⟨by dsimp [x]; linarith, by dsimp [x, cap]; linarith⟩
        rcases edge with e | e
        · rw [e, mul_zero]
          exact dvd_zero _
        · obtain ⟨q, hq⟩ := boundZ g
          refine ⟨((coeff (groupMember rows i g) + coeff (groupMember rows j g)) / 2) * q, ?_⟩
          rw [e, hq]
          cases hi : groupMember rows i g <;> cases hj : groupMember rows j g <;>
            norm_num [coeff]
          all_goals ring
    have tight (l : Fin (m + 1)) (wl : 0 < w l) :
        (∑ g, coeff (groupMember rows l g) * z g) = s := by
      have ht := wt l wl
      have eq : (∑ g, C l g * x g) = ((∑ g, coeff (groupMember rows l g) * z g : ℤ) : ℝ) := by
        push_cast
        exact sum_congr rfl fun g _ => by dsimp [C, x]; ring
      rw [eq] at ht
      exact_mod_cast ht
    obtain ⟨q, hq⟩ := paired_score_divisor (fun g => coeff (groupMember rows i g))
      (fun g => coeff (groupMember rows j g)) z a b ab (4 * (h : ℤ)) regularTerm
    rw [tight i wi, tight j wj, ← two_mul, show (4 * (h : ℤ)) * q = 4 * ((h : ℤ) * q) by ring] at hq
    have output := pair_residue _ _ _ _ (z a) (z b) (h : ℤ) q s za zb se hq
    refine ⟨q, ?_⟩
    rcases output with zero | out
    · exact (notDiv ⟨q, by change s = _; rw [zero]; ring⟩).elim
    · simpa only [hiBad.1, hiBad.2] using out
  obtain ⟨q₀, h₀⟩ := obtainPair true true
  obtain ⟨q₁, h₁⟩ := obtainPair true false
  obtain ⟨q₂, h₂⟩ := obtainPair false true
  simp only [coeff, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] at h₀ h₁ h₂
  exact notDiv (cancel_residues (z a) (z b) (h : ℤ) s q₀ q₁ q₂ za se h₀
    (by linarith) (by linarith))


private theorem gap_at_two_and_odd_half_radius_of_gap {k m h : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (positive : 0 < h) (p : ℤ) (grid : groupedBest M (2 * h) rows = some p)
    (feasible : (p : ℝ) + 2 ∈ realScores M (2 * h) rows) :
    h % 2 = 1 ∧ ∃ q : ℤ, groupedBest M 2 rows = some q ∧
      IsGreatest (realScores M 2 rows) ((q : ℝ) + 2) := by
  have even : (2 * h) % 2 = 0 := by omega
  have optimum : IsGreatest (realScores M (2 * h) rows) ((p : ℝ) + 2) := by
    refine ⟨feasible, ?_⟩
    intro t ht
    obtain ⟨x, hx, hrow⟩ := ht
    by_contra! hlt
    obtain ⟨i, _, _, eq⟩ := GroupedTwoExceptionTightRows.tight_exception_rows
      M rows onto a b ab regular even p grid ((p : ℝ) + 2) le_rfl x hx
      (fun i => hlt.le.trans (hrow i)) false false
    exact (not_lt_of_ge (hrow i)) (eq.symm ▸ hlt)
  obtain ⟨u, hu⟩ := score_divisible M rows onto a b ab regular p grid feasible
  let base := 2 * (u : ℝ)
  have hpos : 0 < (h : ℝ) := by exact_mod_cast positive
  have hbase : (h : ℝ) * base = (p : ℝ) + 2 := by
    have hcast := congrArg (fun x : ℤ => (x : ℝ)) hu
    push_cast at hcast
    dsimp [base]
    linarith only [hcast]
  have scale (s : ℝ) : (h : ℝ) * s ∈ realScores M (2 * h) rows ↔ s ∈ realScores M 2 rows := by
    simpa using real_scale M rows 1 h positive s
  have best : IsGreatest (realScores M 2 rows) base := by
    refine ⟨(scale _).1 (hbase.symm ▸ feasible), ?_⟩
    intro s hs
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    rw [hbase]
    exact optimum.2 ((scale _).2 hs)
  have occurs : twoPointGap M rows base h := ⟨p, grid, hbase⟩
  rcases GroupedTwoExceptionRadiusClass.gap_period M rows onto a b ab regular base best with
    empty | ⟨d, least, period⟩
  · exact (empty h positive occurs).elim
  have hd : d = 1 := by
    have d_le := least.2 (show 1 ∈ {j : ℕ | 0 < j ∧ evenScale base j} from
      ⟨by decide, ⟨u, by simp [base]⟩⟩)
    have dp := least.1.1
    omega
  obtain ⟨n, hn, odd⟩ := (period h positive).mp occurs
  have hodd : h % 2 = 1 := by simpa [hn, hd] using odd
  obtain ⟨q, qgrid, qgap⟩ := (period 1 (by decide)).mpr ⟨1, by simp [hd], by decide⟩
  have bq : base = (q : ℝ) + 2 := by simpa using qgap
  exact ⟨hodd, q, qgrid, bq ▸ best⟩


/-- At a positive even radius, a two-point gap occurs exactly at odd multiples of
two when the fixed cover already has a gap at radius two. -/
theorem gap_iff_odd_half_radius_and_gap_at_two {k m h : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (positive : 0 < h) :
    (∃ p : ℤ, groupedBest M (2 * h) rows = some p ∧
      (p : ℝ) + 2 ∈ realScores M (2 * h) rows) ↔
      h % 2 = 1 ∧ ∃ q : ℤ, groupedBest M 2 rows = some q ∧
        IsGreatest (realScores M 2 rows) ((q : ℝ) + 2) := by
  constructor
  · rintro ⟨p, grid, feasible⟩
    exact gap_at_two_and_odd_half_radius_of_gap M rows onto a b ab regular positive
      p grid feasible
  · rintro ⟨odd, q, grid, best⟩
    have firstGrid : groupedBest M (2 * 1) rows = some q := by simpa using grid
    have firstBest : IsGreatest (realScores M (2 * 1) rows) ((q : ℝ) + 2) := by
      simpa using best
    obtain ⟨scaledGrid, scaledBest⟩ :=
      GroupedTwoExceptionRadiusMultiples.grouped_gap_at_radius_multiples
        M rows onto a b ab regular q firstGrid firstBest h positive
    refine ⟨(h : ℤ) * (q + 2) - 2, ?_, ?_⟩
    · simpa [odd] using scaledGrid
    · have hs : (((h : ℤ) * (q + 2) - 2 : ℤ) : ℝ) + 2 = (h : ℝ) * ((q : ℝ) + 2) := by
        push_cast
        ring
      rw [hs]
      simpa using scaledBest.1

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionFirstRadius
