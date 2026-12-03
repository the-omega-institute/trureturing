/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/EvenDimCubeGap
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Small-shore deficit comparison gives uniform cubic savings in even dimension. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.BalancedReduction
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.TwoGroupClamping
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.EvenDimArithmetic

/-! # Uniform cubic improvements for odd half-dimension -/

namespace SimpleGraph.L1JungGap

open LpHullGap (signDot)
open scoped BigOperators

/-- The Jung cap in dimension twice `h` with cubic saving coefficient `κ`. -/
noncomputable def evenJungCap (h : ℕ) (κ : ℝ) : ℝ :=
  1 - ((h : ℝ) - 1) / (2 * ((h : ℝ) ^ 2 - h - 1)) - κ / (h : ℝ) ^ 3

private theorem covered_contradiction {h : ℕ} {R κ : ℝ} (C : Contacts (2 * h) (2 * h + 1) R)
    (hh : 7 ≤ h) (hodd : Odd h) (hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4)
    (hR : evenJungCap h κ < R)
    (hshore : ∀ k, (C.shore k true).card = h)
    (hcover : ∀ i, ∃ k, i ∈ C.shore k true) : False := by
  classical
  let x : ℝ := h
  let H := x ^ 2 - x - 1
  let u₀ := (x - 1) / (2 * H)
  let u := 1 - R
  let lam := x * u - 1 / 2
  let t := u - lam
  let ε (i : Fin (2 * h + 1)) := u - C.weight i
  have hx : 7 ≤ x := by dsimp [x]; exact_mod_cast hh
  have hH : 0 < H := by dsimp [H]; nlinarith
  have hu : u ≤ u₀ + κ / x ^ 3 := by dsimp [evenJungCap, x, u₀, H, u] at *; linarith
  have hε (i : Fin (2 * h + 1)) : 0 ≤ ε i := sub_nonneg.mpr (C.weight_le_deficit i)
  have hsum (k : Fin (2 * h)) : ∑ i ∈ C.shore k true, ε i = lam :=
    C.shore_deficit_sum k true (hshore k)
  have htotal : ∑ i, ε i = (2 * x + 1) * u - 1 := by
    simp only [ε, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, C.weight_sum, x]
  have hεlam (i : Fin (2 * h + 1)) : ε i ≤ lam := by
    obtain ⟨k, hk⟩ := hcover i
    rw [← hsum k]
    exact Finset.single_le_sum (fun j _ => hε j) hk
  let k₀ : Fin (2 * h) := ⟨0, by omega⟩
  have hlam : 0 < lam := by
    by_contra! hnlam
    have hz (i : Fin (2 * h + 1)) : ε i = 0 := le_antisymm ((hεlam i).trans hnlam) (hε i)
    have hzero : lam = 0 := by rw [← hsum k₀]; simp [hz]
    have hsumzero : (2 * x + 1) * u - 1 = 0 := by rw [← htotal]; simp [hz]
    dsimp [lam] at hzero
    have hu0 : 0 < u := by
      by_contra! hnu
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x) hnu]
    linarith
  obtain ⟨ht, ρ, hρ, hcomp, hbad⟩ := even_dim_clamping_arithmetic hh hodd hκ hu hlam
  let A := C.shore k₀ true
  have hA : A.card = h := hshore k₀
  have hsumA : ∑ i ∈ A, ε i = lam := hsum k₀
  have hweight (i : Fin (2 * h + 1)) : t ≤ C.weight i := by
    have := hεlam i
    dsimp [t, ε] at *
    linarith
  have hslack (j : Fin (2 * h + 1)) : ∑ i ∈ Finset.univ.erase j,
      C.weight i * (1 - signDot (C.sign i) (fun k => C.site i k - C.site j k)) = ε j :=
    C.slack_identity j
  have hcap (k : Fin (2 * h)) :
      let B := C.shore k false
      let m := ((A.filter fun i => C.sign i k = false).card : ℝ)
      m * lam ≤ 2 * lam + H * (u - u₀) := by
    dsimp only
    let B := C.shore k false
    have hB : B.card = h + 1 := by
      have := C.shore_card_add k
      have := hshore k
      change (C.shore k true).card + B.card = 2 * h + 1 at *
      omega
    let I := A ∩ B
    have hI : I = A.filter (fun i => C.sign i k = false) := by
      ext i
      simp [I, B, Contacts.shore]
    have hs : (∑ i ∈ B, ε i) ≤ lam + (x + 1 - (I.card : ℝ)) * lam := by
      have hsumI : (∑ i ∈ I, ε i) ≤ lam := by
        rw [← hsumA]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ => hε i
      have hI' : I ⊆ B := Finset.inter_subset_right
      have hsumB : (∑ i ∈ B \ I, ε i) ≤ (x + 1 - (I.card : ℝ)) * lam := by
        calc
          _ ≤ ∑ _i ∈ B \ I, lam := Finset.sum_le_sum fun i _ => hεlam i
          _ = _ := by
            have hcardb := Finset.card_sdiff_add_card_eq_card hI'
            have hcardb' : ((B \ I).card : ℝ) + (I.card : ℝ) = x + 1 := by
              rw [hB] at hcardb
              dsimp [x]
              exact_mod_cast hcardb
            rw [Finset.sum_const, nsmul_eq_mul, show ((B \ I).card : ℝ) = x + 1 - I.card by linarith]
      have hsum := Finset.sum_sdiff hI' (f := ε)
      linarith
    have hBsum : (∑ i ∈ B, ε i) = (x + 1) * u - 1 / 2 := by
      have he := C.shore_deficit_sum k false hB
      simpa only [B, ε, u, x, Nat.cast_add, Nat.cast_one] using he
    have hid : H * u₀ = (x - 1) / 2 := by dsimp [u₀]; field_simp
    rw [hI] at hs
    dsimp [lam] at hs ⊢
    rw [hBsum] at hs
    have hhh : H = x ^ 2 - x - 1 := rfl
    nlinarith only [hs, hid, congrArg (fun z : ℝ => z * u) hhh]
  have hc := two_group_clamping (h := h) C.site C.sign C.weight ε A (t := t) (ρ := ρ)
    (by simp) hshore C.sign_agrees C.diameter ht hweight hslack hρ (by
      intro k
      dsimp only
      rw [hA]
      intro _ _
      let m := (A.filter fun i => C.sign i k = false).card
      have he := hcomp m (hcap k)
      simpa only [show (h : ℝ) - h + (m : ℝ) = m by ring, pow_two, x, m] using he)
  dsimp only at hc
  rw [hA, hsumA] at hc
  have he : 2 * x + 1 - x = x + 1 := by ring
  have hc' : x * (x + 1) ≥
      ρ * (x * (x - 1) / 2 - lam / (2 * t)) - (x - 1) * (lam / (2 * t)) := by
    change x * (2 * x + 1 - x) ≥ _ at hc
    simpa only [he] using hc
  exact hc'.not_gt hbad

/-- Both cubic deficit bounds hold for finite diameter-one clouds. -/
theorem finiteJungBound_even_of_coefficient {h : ℕ} {κ : ℝ} (hh : 7 ≤ h) (hodd : Odd h)
    (hκ : κ = 1 / 10 ∨ 13 ≤ h ∧ κ = 1 / 4) :
    FiniteJungBound (2 * h) (evenJungCap h κ) := by
  intro s hs hdiam
  obtain ⟨c, n, hn, hcard, ⟨C⟩⟩ := exists_contacts s hs hdiam
  refine ⟨c, (finiteRadius_le_iff s hs c _).mp ?_⟩
  by_contra! hR
  let R := finiteRadius s hs c
  let x : ℝ := h
  let H := x ^ 2 - x - 1
  let c₀ := 1 + (x ^ 2 - 1) / (2 * x)
  have hx : 7 ≤ x := by dsimp [x]; exact_mod_cast hh
  have hx0 : 0 < x := by linarith
  have hk : κ ≤ 1 / 4 := by rcases hκ with h | ⟨_, h⟩ <;> norm_num [h]
  have hu : 1 - R ≤ (x - 1) / (2 * H) + 1 / (4 * x ^ 3) := by
    have he : κ / x ^ 3 ≤ 1 / (4 * x ^ 3) := by
      have he := div_le_div_of_nonneg_right hk (by positivity : 0 ≤ x ^ 3)
      convert he using 1
      ring
    change 1 - (x - 1) / (2 * H) - κ / x ^ 3 < R at hR
    linarith
  have hSh : ∀ k b, h ≤ (C.shore k b).card := by
    intro k b
    exact C.shore_card_ge (even_dim_shore_size_arithmetic hh hu) hn k b
  let k₀ : Fin (2 * h) := ⟨0, by omega⟩
  have hmin : 2 * h ≤ n := by
    have h := C.shore_card_add k₀
    have h1 := hSh k₀ true
    have h2 := hSh k₀ false
    omega
  have hc₀ : c₀ ≤ x := by
    dsimp only [c₀]
    have he := (div_le_iff₀ (by positivity : 0 < 2 * x)).mpr
      (show x ^ 2 - 1 ≤ (x - 1) * (2 * x) by nlinarith [sq_nonneg (x - 1)])
    linarith
  have hcap : x ^ 2 / (x ^ 2 + c₀) ≤ evenJungCap h κ := by
    have hg := equal_cardinality_even_gap (h := h) (by omega)
    change 1 / (4 * x ^ 2) ≤ 1 - (x - 1) / (2 * H) - x ^ 2 / (x ^ 2 + c₀) at hg
    have hpow : 1 / (4 * x ^ 3) ≤ 1 / (4 * x ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ x - 1 by linarith)]
    have he : κ / x ^ 3 ≤ 1 / (4 * x ^ 3) := by
      have he := div_le_div_of_nonneg_right hk (by positivity : 0 ≤ x ^ 3)
      convert he using 1
      ring
    change x ^ 2 / (x ^ 2 + c₀) ≤ 1 - (x - 1) / (2 * H) - κ / x ^ 3
    linarith
  have hc₀' : 1 + ((h : ℝ)^2 - 1) / ((2 * h : ℕ) : ℝ) ≤ h := by
    simpa only [x, c₀, Nat.cast_mul, Nat.cast_ofNat] using hc₀
  have hex : n = 2 * h ∨ n = 2 * h + 1 := by omega
  rcases hex with hn' | hn'
  · have hbal (k : Fin (2 * h)) : (C.shore k true).card = h := by
      have h := C.shore_card_add k
      have h1 := hSh k true
      have h2 := hSh k false
      omega
    have hb := C.radius_le_balanced hodd (by omega) hc₀' hn' hbal
    have hb' : R ≤ x ^ 2 / (x ^ 2 + c₀) := by
      simpa only [x, c₀, Nat.cast_mul, Nat.cast_ofNat] using hb
    exact (hb'.trans hcap).not_gt hR
  · obtain ⟨C', hsmall⟩ := C.exists_small_positive_shores hn' hSh
    by_cases hcv : ∀ i, ∃ k, i ∈ C'.shore k true
    · subst n
      exact covered_contradiction C' hh hodd hκ hR hsmall hcv
    · push Not at hcv
      obtain ⟨i, hi⟩ := hcv
      have hb := C'.radius_le_balanced_after_erase hodd (by omega) hc₀' hn' hsmall i hi
      have hb' : R ≤ x ^ 2 / (x ^ 2 + c₀) := by
        simpa only [x, c₀, Nat.cast_mul, Nat.cast_ofNat] using hb
      exact (hb'.trans hcap).not_gt hR

end SimpleGraph.L1JungGap
