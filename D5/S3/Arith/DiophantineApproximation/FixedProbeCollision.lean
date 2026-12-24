/- GID: D5/S3/Arith/DiophantineApproximation/FixedProbeCollision
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/FixedProbeCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed list of k probes at most N cannot separate all moduli up to N by remainders once N reaches 27^(2^(k+1)). -/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Arith.DiophantineApproximation.FixedProbeCollision

open Finset

/-- Dirichlet approximation with a separate box size `M i` in each coordinate. -/
private theorem weighted_dirichlet {k : ℕ} (θ : Fin k → ℝ) (M : Fin k → ℕ)
    (hM : ∀ i, 0 < M i) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ ∏ i, M i ∧ ∀ i, ∃ m : ℤ, |(q : ℝ) * θ i - m| < 1 / (M i : ℝ) := by
  classical
  have hMR (i : Fin k) : (0 : ℝ) < M i := by exact_mod_cast hM i
  let box (u : ℕ) : (i : Fin k) → Fin (M i) := fun i =>
    ⟨⌊(M i : ℝ) * Int.fract ((u : ℝ) * θ i)⌋₊,
      (Nat.floor_lt' (hM i).ne').2 <| by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((u : ℝ) * θ i)) (hMR i)⟩
  obtain ⟨u, hu, v, hv, huv, hbox⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range (∏ i, M i + 1)) (t := (univ : Finset ((i : Fin k) → Fin (M i))))
      (f := box) (by simp) (fun _ _ => mem_univ _)
  wlog h : u < v generalizing u v
  · exact this v hv u hu huv.symm hbox.symm (by omega)
  have hv' := mem_range.mp hv
  refine ⟨v - u, by omega, by omega, fun i =>
    ⟨⌊(v : ℝ) * θ i⌋ - ⌊(u : ℝ) * θ i⌋, ?_⟩⟩
  have hi : ⌊(M i : ℝ) * Int.fract ((u : ℝ) * θ i)⌋₊ =
      ⌊(M i : ℝ) * Int.fract ((v : ℝ) * θ i)⌋₊ := congrArg Fin.val (congrFun hbox i)
  have hu0 := mul_nonneg (hMR i).le (Int.fract_nonneg ((u : ℝ) * θ i))
  have hv0 := mul_nonneg (hMR i).le (Int.fract_nonneg ((v : ℝ) * θ i))
  have h1 := Nat.floor_le hu0
  have h2 := Nat.floor_le hv0
  have h3 := Nat.lt_floor_add_one ((M i : ℝ) * Int.fract ((u : ℝ) * θ i))
  have h4 := Nat.lt_floor_add_one ((M i : ℝ) * Int.fract ((v : ℝ) * θ i))
  rw [hi] at h1 h3
  have hident : ((v - u : ℕ) : ℝ) * θ i - ((⌊(v : ℝ) * θ i⌋ - ⌊(u : ℝ) * θ i⌋ : ℤ) : ℝ) =
      Int.fract ((v : ℝ) * θ i) - Int.fract ((u : ℝ) * θ i) := by
    simp only [Int.fract]
    rw [Nat.cast_sub h.le]
    push_cast
    ring
  rw [hident, abs_lt, ← neg_div, div_lt_iff₀ (hMR i), lt_div_iff₀ (hMR i)]
  constructor <;> linarith

/-- A set of large coordinates whose box count is at most `27 ^ (2 ^ #L - 1)`, all other
coordinates being below a third of the inverse box count. -/
private theorem exists_large_coordinates {k : ℕ} (θ : Fin k → ℝ) :
    ∃ L : Finset (Fin k), (∀ i ∈ L, 0 < θ i) ∧
      27 * ∏ i ∈ L, 9 / θ i ≤ (27 : ℝ) ^ 2 ^ #L ∧
      ∀ i ∉ L, 3 * (∏ j ∈ L, 9 / θ j) * θ i ≤ 1 := by
  classical
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset (Fin k))).filter fun L => (∀ i ∈ L, 0 < θ i) ∧
      27 * ∏ i ∈ L, 9 / θ i ≤ (27 : ℝ) ^ 2 ^ #L) card ⟨∅, by simp⟩
  obtain ⟨hpos, hR⟩ := (mem_filter.mp hL).2
  refine ⟨L, hpos, hR, fun i hi => ?_⟩
  by_contra! hlt
  set R := ∏ j ∈ L, 9 / θ j with hRdef
  have hR0 : 0 < R := prod_pos fun j hj => div_pos (by norm_num) (hpos j hj)
  have hθ : 0 < θ i := pos_of_mul_pos_right (one_pos.trans hlt) (by positivity)
  have hstep : 9 / θ i ≤ 27 * R := by
    rw [div_le_iff₀ hθ]
    linarith
  have hmem := hmax (insert i L) (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
  · rw [card_insert_of_notMem hi] at hmem
    omega
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    exacts [hθ, hpos j hj]
  · rw [prod_insert hi, card_insert_of_notMem hi, ← hRdef, pow_succ 2, pow_mul]
    calc 27 * (9 / θ i * R) ≤ 27 * (27 * R * R) := by gcongr
      _ = (27 * R) ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- A scale `z` at which every `θ i * z` lies at most `5 / 12` above an integer. -/
private theorem exists_scale {k : ℕ} (θ : Fin k → ℝ) (h0 : ∀ i, 0 ≤ θ i) (h1 : ∀ i, θ i ≤ 1) :
    ∃ z : ℝ, 1 ≤ z ∧ 27 * z ≤ (27 : ℝ) ^ 2 ^ k + 27 / 4 ∧
      ∀ i, ∃ m : ℤ, (m : ℝ) ≤ θ i * z ∧ θ i * z ≤ m + 5 / 12 := by
  classical
  obtain ⟨L, hpos, hR, hoff⟩ := exists_large_coordinates θ
  set R := ∏ j ∈ L, 9 / θ j with hRdef
  let M : Fin k → ℕ := fun i => if i ∈ L then ⌈8 / θ i⌉₊ else 1
  have hM (i : Fin k) : 0 < M i := by
    by_cases hi : i ∈ L
    · have := hpos i hi
      simp only [M, hi, ite_true, Nat.ceil_pos]
      positivity
    · simp [M, hi]
  obtain ⟨q, hq, hqM, happrox⟩ := weighted_dirichlet θ M hM
  have hMR : ((∏ i, M i : ℕ) : ℝ) ≤ R := by
    have : ∏ i, M i = ∏ i ∈ L, ⌈8 / θ i⌉₊ := by simp [M, prod_ite_mem]
    rw [this, Nat.cast_prod]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i hi => ?_
    have hθ := hpos i hi
    have hceil := Nat.ceil_lt_add_one (a := 8 / θ i) (by positivity)
    have : 1 ≤ 1 / θ i := by rw [le_div_iff₀ hθ]; linarith [h1 i]
    have : 9 / θ i = 8 / θ i + 1 / θ i := by ring
    linarith
  have hqR : (q : ℝ) ≤ R := le_trans (by exact_mod_cast hqM) hMR
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hcard : (27 : ℝ) ^ 2 ^ #L ≤ 27 ^ 2 ^ k := by
    have : #L ≤ k := by simpa using card_le_univ L
    gcongr
    · norm_num
  refine ⟨q + 1 / 4, by linarith, by linarith, fun i => ?_⟩
  by_cases hi : i ∈ L
  · obtain ⟨m, hm⟩ := happrox i
    have hθ := hpos i hi
    have hbound : 1 / (M i : ℝ) ≤ θ i / 8 := by
      have hc : 8 / θ i ≤ M i := by simpa [M, hi] using Nat.le_ceil (8 / θ i)
      have : (0 : ℝ) < M i := by exact_mod_cast hM i
      rw [div_le_iff₀ hθ] at hc
      rw [div_le_iff₀ this]
      linarith
    obtain ⟨hl, hr⟩ := abs_lt.mp hm
    exact ⟨m, by linarith, by linarith [h1 i]⟩
  · refine ⟨0, ?_, ?_⟩
    · simpa using mul_nonneg (h0 i) (by linarith : (0 : ℝ) ≤ q + 1 / 4)
    · have := hoff i hi
      have : θ i * (q + 1 / 4) ≤ θ i * (5 / 4 * R) := by
        gcongr
        · exact h0 i
        · linarith
      push_cast
      linarith

/-- **Fixed remainder probes need a growing budget.** For probes `a 1, …, a k ≤ N`: if
`27 ^ 2 ^ (k + 1) ≤ N`, some modulus `d` and its double `2 * d ≤ N` leave the same remainders on
every probe. Hence probes that separate the moduli `1, …, N` satisfy `N < 27 ^ 2 ^ (k + 1)`, that
is, `log₂ (log₂₇ N) - 1 < k` when `2 ≤ N`. -/
theorem fixed_probe_collision {k N : ℕ} (a : Fin k → ℕ) (ha : ∀ i, a i ≤ N) :
    (27 ^ 2 ^ (k + 1) ≤ N → ∃ d, 1 ≤ d ∧ 2 * d ≤ N ∧ ∀ i, a i % d = a i % (2 * d)) ∧
    (Set.InjOn (fun d i => a i % d) (Set.Icc 1 N) →
      N < 27 ^ 2 ^ (k + 1) ∧ (2 ≤ N → Real.logb 2 (Real.logb 27 N) - 1 < k)) := by
  have collision : 27 ^ 2 ^ (k + 1) ≤ N →
      ∃ d, 1 ≤ d ∧ 2 * d ≤ N ∧ ∀ i, a i % d = a i % (2 * d) := by
    intro hN
    set T : ℝ := 27 ^ 2 ^ k with hT
    have hT27 : 27 ≤ T := le_self_pow₀ (by norm_num) (by positivity)
    have hTN : T ^ 2 ≤ N := by
      rw [hT, ← pow_mul, ← pow_succ]
      exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by nlinarith
    obtain ⟨z, hz1, hzT, hz⟩ := exists_scale (fun i => (a i : ℝ) / N) (fun i => by positivity)
      (fun i => by rw [div_le_one hN0]; exact_mod_cast ha i)
    have hz0 : 0 < z := by linarith
    have hzN : 26 * z ^ 2 ≤ N := by nlinarith
    let d := ⌊(N : ℝ) / (2 * z)⌋₊
    have hdle : (d : ℝ) * (2 * z) ≤ N := by
      rw [← le_div_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    have hdlt : (N : ℝ) < (d + 1) * (2 * z) := by
      rw [← div_lt_iff₀ (by positivity)]
      exact Nat.lt_floor_add_one _
    have hd : 12 * z < d := by
      by_contra! h
      nlinarith
    have hd1 : 1 ≤ d := by
      have : (1 : ℝ) ≤ d := by linarith
      exact_mod_cast this
    refine ⟨d, hd1, ?_, fun i => ?_⟩
    · have : (2 : ℝ) * d ≤ N := by nlinarith
      exact_mod_cast this
    obtain ⟨m, hm1, hm2⟩ := hz i
    set θ : ℝ := (a i : ℝ) / N with hθ
    have haθ : (a i : ℝ) = θ * N := by rw [hθ]; field_simp
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hN0]; exact_mod_cast ha i
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hm0 : 0 ≤ m := by
      have h : (-1 : ℝ) < m := by nlinarith [mul_nonneg hθ0 hz0.le]
      have h' : -1 < m := by exact_mod_cast h
      omega
    lift m to ℕ using hm0
    simp only [Int.cast_natCast] at hm1 hm2
    have hlow : 2 * m * d ≤ a i := by
      have : (2 * m * d : ℝ) ≤ a i := by
        rw [haθ]
        calc (2 * m * d : ℝ) ≤ 2 * (θ * z) * d := by gcongr
          _ = θ * (d * (2 * z)) := by ring
          _ ≤ θ * N := by gcongr
      exact_mod_cast this
    have hupp : a i < (2 * m + 1) * d := by
      have h1 : θ * N ≤ θ * ((d + 1) * (2 * z)) := by gcongr
      have h2 : (2 * (θ * z) + 1 / 6) * d ≤ (2 * m + 1) * d :=
        mul_le_mul_of_nonneg_right (by linarith) hd0.le
      have h3 : θ * z ≤ z := mul_le_of_le_one_left hz0.le hθ1
      have : (a i : ℝ) < (2 * m + 1) * d := by
        rw [haθ]
        linarith
      exact_mod_cast this
    have hdiv : a i / d = 2 * m := Nat.div_eq_of_lt_le hlow hupp
    rw [mul_comm 2 d, Nat.mod_mul, hdiv]
    simp
  refine ⟨collision, fun hsep => ?_⟩
  have hlt : N < 27 ^ 2 ^ (k + 1) := by
    by_contra! hN
    obtain ⟨d, hd1, hd2, hd⟩ := collision hN
    have := hsep (Set.mem_Icc.mpr ⟨hd1, by omega⟩) (Set.mem_Icc.mpr ⟨by omega, hd2⟩) (funext hd)
    omega
  refine ⟨hlt, fun hN2 => ?_⟩
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog : Real.logb 27 N < 2 ^ (k + 1) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    exact_mod_cast hlt
  have hlog2 : Real.logb 2 (Real.logb 27 N) < k + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (Real.logb_pos (by norm_num) hN1)]
    exact_mod_cast hlog
  linarith

end D5.S3.Arith.DiophantineApproximation.FixedProbeCollision
