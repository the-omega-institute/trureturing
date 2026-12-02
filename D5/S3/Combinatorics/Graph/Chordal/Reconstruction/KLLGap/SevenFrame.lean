/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenFrame
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A unit-diagonal scaled Hermitian projection yields a seven-dimensional tight frame. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import Mathlib.Analysis.Matrix.Spectrum

/-! A scaled orthogonal projection of trace 28 gives the Gram data for a frame in dimension seven. -/

namespace KLLChordalGap

open Matrix Finset Unitary
open scoped BigOperators

/-- Realize a scaled orthogonal projection with unit diagonal as the Gram of a tight frame. -/
theorem exists_seven_frame_of_gram {H : Matrix (Fin 28) (Fin 28) ℝ}
    (hH : H.IsHermitian) (hH2 : H * H = (4 : ℝ) • H) (hdiag : ∀ i, H i i = 1) :
    ∃ v : Fin 28 → Fin 7 → ℝ, (∀ i j, dot (v i) (v j) = H i j) ∧
      ∀ a b, (∑ i, v i a * v i b) = if a = b then 4 else 0 := by
  classical
  let U := hH.eigenvectorUnitary
  let F := conjStarAlgAut ℝ _ U
  let ell := hH.eigenvalues
  have hspec : H = F (diagonal ell) := hH.spectral_theorem
  have hp : diagonal ell * diagonal ell = (4 : ℝ) • diagonal ell := by
    apply F.injective
    calc
      _ = F (diagonal ell) * F (diagonal ell) := map_mul F _ _
      _ = (4 : ℝ) • F (diagonal ell) := by rw [← hspec]; exact hH2
      _ = _ := (map_smul F (4 : ℝ) (diagonal ell)).symm
  have hell (i : Fin 28) : ell i = 0 ∨ ell i = 4 := by
    have hp' := congrArg (fun A : Matrix (Fin 28) (Fin 28) ℝ => A i i) hp
    change (diagonal ell * diagonal ell) i i = ((4:ℝ) • diagonal ell) i i at hp'
    rw [diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, diagonal_apply_eq] at hp'
    change ell i * ell i = (4:ℝ) * ell i at hp'
    have hz : ell i * (ell i - 4) = 0 := by nlinarith only [hp']
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let s : Finset (Fin 28) := univ.filter fun i => ell i = 4
  have heq (i : Fin 28) : ell i = if i ∈ s then 4 else 0 := by
    rcases hell i with hi | hi <;> simp [s, hi]
  have htrace : H.trace = (28 : ℝ) := by simp [Matrix.trace, hdiag]
  have hsum : (∑ i, ell i) = 4 * (s.card : ℝ) := by
    simp_rw [heq]
    rw [← Finset.sum_filter]
    simp [s, mul_comm]
  have htrace' : H.trace = ∑ i, ell i := hH.trace_eq_sum_eigenvalues
  have hs : s.card = 7 := by
    have h : (s.card : ℝ) = 7 := by linarith only [htrace,htrace',hsum]
    exact_mod_cast h
  let E := Fintype.equivOfCardEq (show Fintype.card (Fin 7) = Fintype.card ↥s by
    simp [Fintype.card_coe, hs])
  let v : Fin 28 → Fin 7 → ℝ := fun i a => 2 * U i (E a).val
  refine ⟨v, ?_, ?_⟩
  · intro i j
    have hij : H i j = ∑ k, U i k * ell k * U j k := by
      nth_rw 1 [hspec]
      change ((conjStarAlgAut ℝ _ U) (diagonal ell)) i j = _
      rw [conjStarAlgAut_apply, Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    rw [hij]
    have hs' : (∑ k, U i k * ell k * U j k) =
        ∑ k ∈ s, U i k * 4 * U j k := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      rw [heq k]
      split <;> simp_all
    rw [hs']
    unfold dot
    calc
      _ = ∑ a : Fin 7, U i (E a).val * 4 * U j (E a).val := by
        apply sum_congr rfl
        intro a _
        dsimp [v]
        ring
      _ = ∑ a : ↥s, U i a.val * 4 * U j a.val :=
        E.sum_comp (fun a : ↥s => U i a.val * 4 * U j a.val)
      _ = _ := by
        change ∑ a ∈ s.attach, U i a.val * 4 * U j a.val = _
        exact Finset.sum_attach s (fun k => U i k * 4 * U j k)
  · intro a b
    have hU : (star (U : Matrix (Fin 28) (Fin 28) ℝ)) * U = 1 :=
      coe_star_mul_self U
    have he : (∑ i, U i (E a).val * U i (E b).val) =
        if a = b then 1 else 0 := by
      have h := congrArg (fun A : Matrix (Fin 28) (Fin 28) ℝ => A (E a).val (E b).val) hU
      have hab : ((E a).val = (E b).val) = (a = b) :=
        propext ⟨fun e => E.injective (Subtype.ext e), fun e => congrArg (fun x => (E x).val) e⟩
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hab] using h
    calc
      _ = 4 * ∑ i, U i (E a).val * U i (E b).val := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        dsimp [v]
        ring
      _ = _ := by rw [he]; split <;> norm_num

private theorem dot_square (z w : Fin 7 → ℝ) :
    dot z w ^ 2 = ∑ a, ∑ b, (z a * z b) * (w a * w b) := by
  unfold dot
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

private noncomputable def frameEntries (v : Fin 28 → Fin 7 → ℝ) (a b : Fin 7) : ℝ :=
  ∑ i, v i a * v i b

private noncomputable def frameError (v : Fin 28 → Fin 7 → ℝ) (a b : Fin 7) : ℝ :=
  frameEntries v a b - if a = b then 4 else 0

private theorem frame_second (v : Fin 28 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    (∑ i, dot (v i) x ^ 2) = ∑ a, ∑ b, frameEntries v a b * (x a*x b) := by
  simp_rw [dot_square, frameEntries, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

private theorem frame_entries_trace (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) :
    (∑ a, frameEntries v a a) = 28 := by
  unfold frameEntries
  rw [sum_comm]
  change (∑ i, dot (v i) (v i)) = _
  simp [hv]

private theorem frame_pair_second (v : Fin 28 → Fin 7 → ℝ) :
    (∑ i, ∑ j, dot (v i) (v j) ^ 2) = ∑ a, ∑ b, frameEntries v a b ^ 2 := by
  calc
    _ = ∑ j, ∑ i, dot (v i) (v j)^2 := sum_comm
    _ = ∑ j, ∑ a, ∑ b, frameEntries v a b * (v j a*v j b) := by
      exact sum_congr rfl fun j _ => frame_second v (v j)
    _ = ∑ a, ∑ b, ∑ j, frameEntries v a b * (v j a*v j b) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      simp only [← mul_sum, pow_two]
      rfl

private theorem diag_weight {f : Fin 7 → Fin 7 → ℝ} :
    (∑ a, ∑ b, f a b * (if a = b then 4 else 0)) = 4 * ∑ a, f a a := by
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, ← sum_mul, mul_comm]

private theorem diag_square :
    (∑ a : Fin 7, ∑ b : Fin 7, (if a = b then (4 : ℝ) else 0)^2) = 112 := by
  simp only [ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0), sum_ite_eq, mem_univ, ite_true]
  norm_num

private theorem frame_pair_second_lower (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) :
    112 ≤ ∑ i, ∑ j, dot (v i) (v j)^2 := by
  have he : 0 ≤ ∑ a, ∑ b, frameError v a b ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg (frameError v a b)
  unfold frameError at he
  simp_rw [sub_sq] at he
  simp only [sum_add_distrib, sum_sub_distrib] at he
  have hh : (∑ a, ∑ b, 2 * frameEntries v a b * (if a = b then 4 else 0)) =
      2 * ∑ a, ∑ b, frameEntries v a b * (if a = b then 4 else 0) := by
    simp only [mul_assoc, ← mul_sum]
  rw [hh, diag_weight, frame_entries_trace v hv, diag_square] at he
  rw [frame_pair_second]
  linarith

private theorem frame_pair_harmonic_upper (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1) :
    (∑ i, ∑ j, H4 7 (dot (v i) (v j))) ≤
      ∑ i, ∑ j, (dot (v i) (v j)^2 - if i = j then 1 else 1/9)^2 := by
  have hH (i j : Fin 28) :
      H4 7 (dot (v i) (v j)) =
        (dot (v i) (v j)^2 - (if i = j then 1 else 1/9))^2 -
          (32/99:ℝ) * (dot (v i) (v j)^2 - (if i = j then 1 else 1/9)) +
        (if i = j then 16/33 else -16/891) := by
    by_cases h : i = j
    · subst j
      norm_num [H4, hv]
    · norm_num [H4, h]
      ring
  have hrow (i : Fin 28) :
      (∑ j : Fin 28, if i = j then (1:ℝ) else 1/9) = 4 ∧
      (∑ j : Fin 28, if i = j then (16/33:ℝ) else -16/891) = 0 := by
    constructor
    · rw [← sum_erase_add univ _ (mem_univ i)]
      simp only [ite_true]
      rw [sum_congr rfl (fun j hj => ite_eq_right (Ne.symm (ne_of_mem_erase hj)))]
      norm_num [card_erase_of_mem (mem_univ i)]
    · rw [← sum_erase_add univ _ (mem_univ i)]
      simp only [ite_true]
      rw [sum_congr rfl (fun j hj => ite_eq_right (Ne.symm (ne_of_mem_erase hj)))]
      norm_num [card_erase_of_mem (mem_univ i)]
  have htarget : (∑ i : Fin 28, ∑ j : Fin 28,
      if i = j then (1:ℝ) else 1/9) = 112 := by simp_rw [(hrow _).1]; norm_num
  have hconst : (∑ i : Fin 28, ∑ j : Fin 28,
      if i = j then (16/33:ℝ) else -16/891) = 0 := by simp_rw [(hrow _).2]; simp
  simp_rw [hH]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hconst, htarget, add_zero]
  linarith [frame_pair_second_lower v hv]

private theorem frame_second_error (v : Fin 28 → Fin 7 → ℝ) (x : Fin 7 → ℝ)
    (hx : dot x x = 1) {e : ℝ} (he : 0 ≤ e)
    (hframe : (∑ a, ∑ b, frameError v a b ^ 2) ≤ e^2) :
    |(∑ i, dot (v i) x ^ 2) - 4| ≤ e := by
  have houter : (∑ a, ∑ b, (x a*x b)^2) = 1 := by
    simp_rw [mul_pow, ← mul_sum]
    rw [← sum_mul]
    have hh : (∑ a, x a^2) = 1 := by simpa only [dot, pow_two] using hx
    simp [hh]
  have hc : (∑ a, ∑ b, frameError v a b * (x a*x b))^2 ≤
      (∑ a, ∑ b, frameError v a b^2) * (∑ a, ∑ b, (x a*x b)^2) := by
    simpa only [Fintype.sum_prod_type] using sum_mul_sq_le_sq_mul_sq
      (univ : Finset (Fin 7 × Fin 7))
      (fun ab => frameError v ab.1 ab.2) (fun ab => x ab.1*x ab.2)
  rw [houter, mul_one] at hc
  have hcontract :
      (∑ a, ∑ b, frameError v a b * (x a*x b)) = (∑ i, dot (v i) x^2) - 4 := by
    rw [frame_second]
    simp only [frameError, sub_mul, sum_sub_distrib]
    have heq : (∑ a, ∑ b, (if a = b then 4 else 0) * (x a*x b)) = 4 := by
      simp_rw [mul_comm (if _ then _ else _) (x _ * x _)]
      rw [diag_weight]
      change 4 * dot x x = 4
      rw [hx, mul_one]
    rw [heq]
  rw [hcontract] at hc
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) he (by decide : (2:ℕ) ≠ 0)).mp
    (by rw [sq_abs]; exact hc.trans hframe)

private theorem frame_fourth (v : Fin 28 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
    (∑ i, dot (v i) x^4) =
      (∑ i, H4 7 (dot (v i) x)) + (6/11:ℝ) * (∑ i, dot (v i) x^2) - (28/33:ℝ) := by
  simp only [H4, Nat.cast_ofNat, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem max_square_ge {r : Fin 28 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : c^2 * ∑ i, r i^2 ≤ ∑ i, r i^4) (hpos : 0 < ∑ i, r i^2) :
    ∃ i, c ≤ |r i| := by
  by_contra! hn
  obtain ⟨i,hi,hip⟩ := sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (r i)) |>.mp hpos
  have hstrict : (∑ i, r i^4) < ∑ i, c^2 * r i^2 := by
    apply sum_lt_sum
    · intro j _
      have hj := (pow_le_pow_iff_left₀ (abs_nonneg (r j)) hc (by decide : (2:ℕ) ≠ 0)).2
        (hn j).le
      rw [sq_abs] at hj
      exact (show r j^4 = r j^2 * r j^2 by ring).trans_le
        (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
    · refine ⟨i,hi,?_⟩
      have hj := pow_lt_pow_left₀ (hn i) (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
      rw [sq_abs] at hj
      exact (show r i^4 = r i^2 * r i^2 by ring).trans_lt
        (mul_lt_mul_of_pos_right hj hip)
  rw [← mul_sum] at hstrict
  linarith

private theorem dot_smul_right (x y : Fin 7 → ℝ) (r : ℝ) :
    dot x (r • y) = r * dot x y := by
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem dot_smul_left (x y : Fin 7 → ℝ) (r : ℝ) :
    dot (r • x) y = r * dot x y := by
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A tight frame of 28 equiangular lines covers each direction at correlation one over square root three. -/
theorem seven_exact_frame_cover (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i j, i ≠ j → |dot (v i) (v j)| = 1/3)
    (htight : ∀ a b, (∑ i, v i a*v i b) = if a = b then 4 else 0)
    (x : Fin 7 → ℝ) :
    ∃ i, Real.sqrt (dot x x) ≤ Real.sqrt 3 * |dot (v i) x| := by
  have hPair := frame_pair_harmonic_upper v hv
  have hzero (i j : Fin 28) :
      (dot (v i) (v j)^2 - (if i = j then 1 else 1/9))^2 = 0 := by
    by_cases h : i = j
    · subst j
      simp [hv]
    · rw [ite_eq_right h, ← sq_abs (dot (v i) (v j)), hoff i j h]
      norm_num
  simp_rw [hzero, sum_const_zero] at hPair
  have hunit (y : Fin 7 → ℝ) (hy : dot y y = 1) :
      ∃ i, (Real.sqrt 3)⁻¹ ≤ |dot (v i) y| := by
    have hH := harmonic_directional_cauchy v (fun _ => 1) hv y hy
    simp only [one_mul] at hH
    have hH4 : 0 ≤ H4 7 1 := by norm_num [H4]
    have hH0 : ∑ i, H4 7 (dot (v i) y) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm
        (hH.trans (mul_nonpos_of_nonneg_of_nonpos hH4 hPair)) (sq_nonneg _))
    have hs : (∑ i, dot (v i) y^2) = 4 := by
      have he : (∑ a, ∑ b, frameError v a b ^ 2) ≤ 0^2 := by
        simp [frameError, frameEntries, htight]
      have heq := frame_second_error v y hy (show (0:ℝ) ≤ 0 by norm_num) he
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm heq (abs_nonneg _)))
    have hf := frame_fourth v y
    rw [hH0, hs] at hf
    have hsqrt : 0 < Real.sqrt 3 := by positivity
    have hq : ((Real.sqrt 3)⁻¹)^2 = 1/3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    refine max_square_ge (inv_nonneg.mpr hsqrt.le) ?_ (by rw [hs]; norm_num)
    rw [hq, hs]
    linarith
  have hxx : 0 ≤ dot x x := by
    simp only [dot, ← pow_two]
    exact sum_nonneg fun a _ => sq_nonneg (x a)
  let r := Real.sqrt (dot x x)
  by_cases hr : r = 0
  · exact ⟨0, by change r ≤ _; rw [hr]; positivity⟩
  have hr0 : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
  let y := r⁻¹ • x
  have hy : dot y y = 1 := by
    change dot (r⁻¹ • x) (r⁻¹ • x) = 1
    rw [dot_smul_right, dot_smul_left, ← mul_assoc, ← pow_two,
      inv_pow, show r^2 = dot x x from Real.sq_sqrt hxx]
    exact inv_mul_cancel₀ (by intro he; exact hr (by simp [r, he]))
  obtain ⟨i,hi⟩ := hunit y hy
  refine ⟨i, ?_⟩
  change r ≤ _
  have hri : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  change (Real.sqrt 3)⁻¹ ≤ |dot (v i) (r⁻¹ • x)| at hi
  rw [dot_smul_right, abs_mul, abs_of_nonneg hri] at hi
  have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ Real.sqrt 3 * r by positivity)
  have hS : (Real.sqrt 3) ≠ 0 := by positivity
  field_simp [hS, hr] at hm
  linarith

/-- The rounded Gram error and the frame operator error ensure a half-correlation cover. -/
theorem seven_rough_frame_cover (v : Fin 28 → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (H : Matrix (Fin 28) (Fin 28) ℝ)
    (hoff : ∀ i j, i ≠ j → |H i j| = 1/3)
    (hGram : (∑ i, ∑ j, (dot (v i) (v j)-H i j)^2) ≤ (3/400:ℝ)^2)
    (hFrame : (∑ a, ∑ b,
      (∑ i, v i a*v i b - (if a = b then 4 else 0))^2) ≤ (27/800:ℝ)^2)
    (x : Fin 7 → ℝ) (hx : dot x x = 1) :
    ∃ i, (1/2:ℝ) ≤ |dot (v i) x| := by
  let err (i j : Fin 28) := dot (v i) (v j) - H i j
  have hpair (i j : Fin 28) :
      (dot (v i) (v j)^2 - (if i = j then 1 else 1/9))^2 ≤
        (3/4:ℝ)^2 * (err i j)^2 := by
    by_cases he : i = j
    · subst j
      simp [hv]
      positivity
    rw [ite_eq_right he]
    let t := dot (v i) (v j)
    let s := H i j
    have hsi : |s| = 1/3 := hoff i j he
    have hs : s^2 = 1/9 := by rw [← sq_abs, hsi]; norm_num
    have hsingle : (err i j)^2 ≤ (3/400:ℝ)^2 :=
      ((single_le_sum (fun b _ => sq_nonneg (err i b)) (mem_univ j)).trans
        (single_le_sum (fun a _ => sum_nonneg fun b _ => sq_nonneg (err a b)) (mem_univ i))).trans
        hGram
    have ht : |err i j| ≤ 3/400 :=
      (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
        (by simpa only [sq_abs] using hsingle)
    have ht' : |t| ≤ 1/3 + 3/400 := by
      simpa [t,s,hsi,add_comm] using (abs_sub_abs_le_abs_sub t s).trans ht
    have hts : |t+s| ≤ 3/4 := (abs_add_le t s).trans (by linarith)
    change (t^2-1/9)^2 ≤ (3/4:ℝ)^2*(t-s)^2
    rw [← hs, show t^2-s^2 = (t+s)*(t-s) by ring, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := pow_le_pow_left₀ (abs_nonneg _) hts 2
    simpa only [sq_abs] using h
  have henergy : (∑ i, ∑ j, H4 7 (dot (v i) (v j))) ≤ ((3/4:ℝ)*(3/400))^2 := by
    refine (frame_pair_harmonic_upper v hv).trans ?_
    calc
      _ ≤ ∑ i, ∑ j, (3/4:ℝ)^2 * (err i j)^2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
      _ ≤ _ := by
        simp only [← mul_sum, mul_pow]
        exact mul_le_mul_of_nonneg_left hGram (by positivity)
  have hH := harmonic_directional_cauchy v (fun _ => 1) hv x hx
  simp only [one_mul] at hH
  have hH4 : 0 ≤ H4 7 1 := by norm_num [H4]
  have hH4' : H4 7 1 ≤ 1 := by norm_num [H4]
  have hH' : (∑ i, H4 7 (dot (v i) x))^2 ≤ ((3/4:ℝ)*(3/400))^2 :=
    hH.trans ((mul_le_mul_of_nonneg_left henergy hH4).trans
      ((mul_le_mul_of_nonneg_right hH4' (sq_nonneg _)).trans_eq (one_mul _)))
  have hHabs : |∑ i, H4 7 (dot (v i) x)| ≤ (3/4:ℝ)*(3/400) :=
    (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
      (by simpa only [sq_abs] using hH')
  have hs := abs_le.mp (frame_second_error v x hx (by norm_num : (0:ℝ) ≤ 27/800) hFrame)
  have hHlow := (abs_le.mp hHabs).1
  have hf := frame_fourth v x
  refine max_square_ge (by norm_num) ?_ ?_ <;> linarith only [hf, hs.1, hs.2, hHlow]

end KLLChordalGap
