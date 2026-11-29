/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SeidelProduct
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A small quadratic loss on enough eigenvalues contradicts the integral spectral product bound. -/
import OmegaBuild.Commands
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

compile_only_with_mathlib

namespace KLLChordalGap

open Finset

private theorem product_lt_pow_of_square_sum {I : Type*} {s : Finset I}
    {f : I → ℝ} {a : ℝ} (ha : 0 < a) (hs : s.Nonempty)
    (henergy : (∑ i ∈ s, (f i)^2) < (s.card : ℝ) * a^2) :
    (∏ i ∈ s, f i) < a^s.card := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hgm := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) (fun i => (f i)^2)
    (fun _ _ => zero_le_one) (by simpa using hc) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, prod_pow] at hgm
  have hgm' : ((∏ i ∈ s, f i)^2)^((s.card : ℝ)⁻¹) < a^2 :=
    hgm.trans_lt ((div_lt_iff₀ hc).2 (by simpa [mul_comm] using henergy))
  have hpow := pow_lt_pow_left₀ hgm' (Real.rpow_nonneg (sq_nonneg _) _) hs.card_ne_zero
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) hs.card_ne_zero, ← pow_mul, mul_comm 2, pow_mul]
    at hpow
  by_contra! h
  exact (not_le_of_gt hpow) (pow_le_pow_left₀ (by positivity) h 2)

private theorem large_product_contradiction {I : Type*} [Fintype I] [DecidableEq I]
    (near : Finset I) (f : I → ℝ) {a R : ℝ} {L d : ℕ}
    (hpos : ∀ i, 0 ≤ f i) (hR : 1 ≤ R) (ha : 0 < a) (ha1 : a ≤ 1)
    (hLR : a^L * R ≤ 1)
    (hm : ∀ i, f i ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => f i ≠ 0), f i)
    (hnear : (near.filter fun i => f i ≠ 0).Nonempty)
    (hcard : L*d ≤ (near.filter fun i => f i ≠ 0).card)
    (hfar : ((univ.filter fun i => f i ≠ 0) \ near).card ≤ d)
    (henergy : (∑ i ∈ near, (f i)^2) <
      ((near.filter fun i => f i ≠ 0).card : ℝ) * a^2) : False := by
  classical
  let nz := univ.filter (fun i => f i ≠ 0)
  let s := near.filter (fun i => f i ≠ 0)
  let t := nz \ near
  have hs (i : I) : i ∈ s ↔ i ∈ near ∧ f i ≠ 0 := mem_filter
  have hnz (i : I) : i ∈ nz ↔ f i ≠ 0 := by simp [nz]
  have hsSub : s ⊆ nz := fun i hi => (hnz i).2 ((hs i).1 hi).2
  have ht : nz \ s = t := by
    ext i
    simp only [mem_sdiff, hs, hnz, t]
    tauto
  have hsum : ∑ i ∈ s, (f i)^2 ≤ ∑ i ∈ near, (f i)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have hsm := product_lt_pow_of_square_sum ha hnear (hsum.trans_lt henergy)
  have htm : (∏ i ∈ t, f i) ≤ R^d := by
    calc
      _ ≤ R^t.card := by
        calc
          _ ≤ ∏ _i ∈ t, R := prod_le_prod₀ (fun i _ => hpos i) (fun i _ => hm i)
          _ = _ := prod_const _
      _ ≤ _ := pow_le_pow_right₀ hR hfar
  have hcollapse : a^s.card * R^d ≤ 1 := by
    calc
      _ ≤ a^(L*d) * R^d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha1 hcard)
          (pow_nonneg (zero_le_one.trans hR) _)
      _ = (a^L*R)^d := by rw [pow_mul, mul_pow]
      _ ≤ _ := pow_le_one₀ (mul_nonneg (pow_nonneg ha.le _) (zero_le_one.trans hR)) hLR
  have hfpos : 0 < ∏ i ∈ t, f i := by
    apply prod_pos
    intro i hi
    exact lt_of_le_of_ne (hpos i) (Ne.symm ((hnz i).1 (mem_sdiff.mp hi).1))
  have hall : (∏ i ∈ nz, f i) < 1 := by
    calc
      _ = (∏ i ∈ t, f i) * (∏ i ∈ s, f i) := by rw [← ht, prod_sdiff hsSub]
      _ < (∏ i ∈ t, f i) * a^s.card := mul_lt_mul_of_pos_left hsm hfpos
      _ ≤ R^d * a^s.card := mul_le_mul_of_nonneg_right htm (pow_nonneg ha.le _)
      _ ≤ _ := by rw [mul_comm]; exact hcollapse
  exact (not_lt_of_ge hprod) hall

private theorem pointwise_product_contradiction {I : Type*} [Fintype I] [DecidableEq I]
    (near : Finset I) (f : I → ℝ) {R : ℝ}
    (hpos : ∀ i, 0 ≤ f i) (hR : 1 ≤ R) (hm : ∀ i, f i ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => f i ≠ 0), f i)
    (hnear : (near.filter fun i => f i ≠ 0).Nonempty)
    (hcard : ((univ.filter fun i => f i ≠ 0) \ near).card ≤
      (near.filter fun i => f i ≠ 0).card)
    (hbound : ∀ i ∈ near, f i < R⁻¹) : False := by
  classical
  let s := near.filter (fun i => f i ≠ 0)
  have ha : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hsum_s : (∑ i ∈ s, (f i)^2) < (s.card : ℝ) * (R⁻¹)^2 := by
    calc
      _ < ∑ _i ∈ s, (R⁻¹)^2 := by
        apply sum_lt_sum_of_nonempty hnear
        intro i hi
        exact pow_lt_pow_left₀ (hbound i (mem_filter.mp hi).1) (hpos i) (by decide)
      _ = _ := by simp
  have hsum : (∑ i ∈ near, (f i)^2) = ∑ i ∈ s, (f i)^2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases he : f i = 0 <;> simp [he]
  have hR' : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hLR : (R⁻¹)^1 * R ≤ 1 := by simp [ne_of_gt (zero_lt_one.trans_le hR)]
  exact large_product_contradiction near f hpos hR ha hR' hLR hm hprod hnear
    (by simpa using hcard) (by rfl) (hsum.trans_lt hsum_s)

private theorem near_nonzero_card_ge {I : Type*} [DecidableEq I]
    (near : Finset I) (f : I → ℝ) (zeroSet : Finset I)
    (hz : ∀ i ∈ near, f i = 0 → i ∈ zeroSet) :
    near.card - zeroSet.card ≤ (near.filter fun i => f i ≠ 0).card := by
  classical
  have hzero : (near.filter fun i => f i = 0).card ≤ zeroSet.card :=
    card_le_card fun i hi => hz i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hpart := card_filter_add_card_filter_not (s := near) (p := fun i => f i = 0)
  change _ + (near.filter fun i => f i ≠ 0).card = _ at hpart
  omega

private theorem far_nonzero_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (near : Finset I) (f : I → ℝ) (zeroSet : Finset I)
    (hz : ∀ i ∈ zeroSet, i ∉ near ∧ f i = 0) :
    ((univ.filter fun i => f i ≠ 0) \ near).card ≤ Fintype.card I - near.card - zeroSet.card := by
  classical
  let t := univ \ near
  have hzsub : zeroSet ⊆ t := fun i hi => mem_sdiff.mpr ⟨mem_univ _, (hz i hi).1⟩
  have hfarsub : ((univ.filter fun i => f i ≠ 0) \ near) ⊆ t \ zeroSet := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hni⟩,
      fun hzi => (mem_filter.mp hi).2 (hz i hzi).2⟩
  have hc := card_le_card hfarsub
  rwa [card_sdiff_of_subset hzsub, show t.card = Fintype.card I - near.card by
    simp [t, card_sdiff_of_subset (subset_univ near)]] at hc

private theorem square_nonzero_sets {n : ℕ} (near : Finset (Fin n)) (ell : Fin n → ℝ)
    (q : ℝ) (hexclude : ∀ i ∈ near, ell i ≠ q) :
    let f := fun i => |ell i ^ 2 - q^2|
    let negative := univ.filter (fun i => ell i = -q)
    let positive := univ.filter (fun i => ell i = q)
    (∀ i ∈ near, f i = 0 → i ∈ negative) ∧
      ∀ i ∈ positive, i ∉ near ∧ f i = 0 := by
  dsimp
  constructor
  · intro i hi h0
    have he := sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hf : (ell i - q) * (ell i + q) = 0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hf with h | h
    · exact (hexclude i hi (sub_eq_zero.mp h)).elim
    · exact mem_filter.mpr ⟨mem_univ _, eq_neg_of_add_eq_zero_left h⟩
  · intro i hi
    have he := (mem_filter.mp hi).2
    exact ⟨fun h => hexclude i h he, by rw [he, sub_self, abs_zero]⟩

/-- Many small nonzero quadratic spectral factors force the integral product below one. -/
theorem nonsquare_product_contradiction {n d L : ℕ}
    (ell : Fin n → ℝ) (near : Finset (Fin n)) {q R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 < a) (ha1 : a ≤ 1) (hLR : a^L * R ≤ 1)
    (hsize : near.card = n-d) (hnd : 2*d+1 ≤ n) (hLd : L*d ≤ n-2*d)
    (hmult : (univ.filter fun i => ell i = -q).card =
      (univ.filter fun i => ell i = q).card)
    (hexclude : ∀ i ∈ near, ell i ≠ q)
    (hm : ∀ i, |ell i ^ 2 - q^2| ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => ell i ^ 2 - q^2 ≠ 0), |ell i ^ 2 - q^2|)
    (henergy : (∑ i ∈ near, |ell i ^ 2 - q^2|^2) < ((n-2*d : ℕ) : ℝ)*a^2) : False := by
  classical
  let f := fun i => |ell i ^ 2 - q^2|
  let negative := univ.filter (fun i => ell i = -q)
  let positive := univ.filter (fun i => ell i = q)
  obtain ⟨hzNear, hzFar⟩ := square_nonzero_sets near ell q hexclude
  have hposCard : positive.card ≤ d := by
    have hsub : positive ⊆ univ \ near := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _, (hzFar i hi).1⟩
    have hc := card_le_card hsub
    simp [card_sdiff_of_subset (subset_univ near), hsize] at hc
    omega
  have hnc := near_nonzero_card_ge near f negative hzNear
  have hfc := far_nonzero_card_le near f positive hzFar
  rw [Fintype.card_fin, hsize] at hfc
  have hc : n-2*d ≤ (near.filter fun i => f i ≠ 0).card := by
    change negative.card = positive.card at hmult
    omega
  have hn : (near.filter fun i => f i ≠ 0).Nonempty := card_pos.mp (by omega)
  have hf : ((univ.filter fun i => f i ≠ 0) \ near).card ≤ d := by omega
  refine large_product_contradiction near f (fun _ => abs_nonneg _) hR ha ha1 hLR hm ?_ hn
    (hLd.trans hc) hf (henergy.trans_le ?_)
  · simpa [f] using hprod
  · gcongr

/-- Pointwise proximity gives the quadratic factor obstruction for smaller cliques. -/
theorem nonsquare_product_contradiction_pointwise {n d : ℕ}
    (ell : Fin n → ℝ) (near : Finset (Fin n)) {q R : ℝ}
    (hR : 1 ≤ R) (hsize : near.card = n-d) (hnd : 2*d+1 ≤ n)
    (hmult : (univ.filter fun i => ell i = -q).card =
      (univ.filter fun i => ell i = q).card)
    (hexclude : ∀ i ∈ near, ell i ≠ q)
    (hm : ∀ i, |ell i ^ 2 - q^2| ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => ell i ^ 2 - q^2 ≠ 0), |ell i ^ 2 - q^2|)
    (hbound : ∀ i ∈ near, |ell i ^ 2 - q^2| < R⁻¹) : False := by
  classical
  let f := fun i => |ell i ^ 2 - q^2|
  let negative := univ.filter (fun i => ell i = -q)
  let positive := univ.filter (fun i => ell i = q)
  obtain ⟨hzNear, hzFar⟩ := square_nonzero_sets near ell q hexclude
  have hposCard : positive.card ≤ d := by
    have hsub : positive ⊆ univ \ near := fun i hi =>
      mem_sdiff.mpr ⟨mem_univ _, (hzFar i hi).1⟩
    have hc := card_le_card hsub
    simp [card_sdiff_of_subset (subset_univ near), hsize] at hc
    omega
  have hnc := near_nonzero_card_ge near f negative hzNear
  have hfc := far_nonzero_card_le near f positive hzFar
  rw [Fintype.card_fin, hsize] at hfc
  change negative.card = positive.card at hmult
  exact pointwise_product_contradiction near f (fun _ => abs_nonneg _) hR hm
    (by simpa [f] using hprod) (card_pos.mp (by omega)) (by omega) hbound

private theorem linear_nonzero_card {n d : ℕ} (ell : Fin n → ℝ) (near : Finset (Fin n))
    (q : ℝ) (hsize : near.card = n-d)
    (hmult : (univ.filter fun i => ell i = -q).card ≤ 1) :
    let f := fun i => |ell i + q|
    n-d-1 ≤ (near.filter fun i => f i ≠ 0).card ∧
      ((univ.filter fun i => f i ≠ 0) \ near).card ≤ d := by
  classical
  dsimp
  have hnc := near_nonzero_card_ge near (fun i => |ell i + q|)
    (univ.filter fun i => ell i = -q) (by
      intro i _ hi
      exact mem_filter.mpr ⟨mem_univ _, eq_neg_of_add_eq_zero_left (abs_eq_zero.mp hi)⟩)
  have hfc := far_nonzero_card_le near (fun i => |ell i+q|) ∅ (by simp)
  rw [Fintype.card_fin, hsize, card_empty, Nat.sub_zero] at hfc
  constructor
  · rw [hsize] at hnc
    exact (Nat.sub_le_sub_left hmult (n-d)).trans hnc
  · exact hfc.trans (by omega)

/-- Many small nonzero factors of an even shift force the integral product below one. -/
theorem even_product_contradiction {n d L : ℕ}
    (ell : Fin n → ℝ) (near : Finset (Fin n)) {q R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 < a) (ha1 : a ≤ 1) (hLR : a^L * R ≤ 1)
    (hsize : near.card = n-d) (hnd : d+2 ≤ n) (hLd : L*d ≤ n-d-1)
    (hmult : (univ.filter fun i => ell i = -q).card ≤ 1)
    (hm : ∀ i, |ell i + q| ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => ell i + q ≠ 0), |ell i + q|)
    (henergy : (∑ i ∈ near, (ell i + q)^2) < ((n-d-1 : ℕ) : ℝ)*a^2) : False := by
  classical
  let f := fun i => |ell i + q|
  obtain ⟨hn,hf⟩ := linear_nonzero_card ell near q hsize hmult
  have hne : (near.filter fun i => f i ≠ 0).Nonempty := card_pos.mp ((by omega : 0 < n-d-1).trans_le hn)
  refine large_product_contradiction near f (fun _ => abs_nonneg _) hR ha ha1 hLR hm
    (by simpa [f] using hprod) hne (hLd.trans hn) hf ?_
  simp only [f, sq_abs]
  exact henergy.trans_le (by gcongr)

/-- Pointwise proximity gives the linear factor obstruction for smaller cliques. -/
theorem even_product_contradiction_pointwise {n d : ℕ}
    (ell : Fin n → ℝ) (near : Finset (Fin n)) {q R : ℝ}
    (hR : 1 ≤ R) (hsize : near.card = n-d) (hnd : 2*d+1 ≤ n) (hn0 : d+2 ≤ n)
    (hmult : (univ.filter fun i => ell i = -q).card ≤ 1)
    (hm : ∀ i, |ell i + q| ≤ R)
    (hprod : 1 ≤ ∏ i ∈ univ.filter (fun i => ell i + q ≠ 0), |ell i + q|)
    (hbound : ∀ i ∈ near, |ell i + q| < R⁻¹) : False := by
  classical
  let f := fun i => |ell i + q|
  obtain ⟨hn,hf⟩ := linear_nonzero_card ell near q hsize hmult
  have hne : (near.filter fun i => f i ≠ 0).Nonempty := card_pos.mp ((by omega : 0 < n-d-1).trans_le hn)
  have hdf : d ≤ (near.filter fun i => f i ≠ 0).card :=
    (by omega : d ≤ n-d-1).trans hn
  exact pointwise_product_contradiction near f (fun _ => abs_nonneg _) hR hm
    (by simpa [f] using hprod) hne (hf.trans hdf) hbound

end KLLChordalGap
