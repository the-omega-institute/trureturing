/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenRounding
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer parity forces a sufficiently accurate signed Gram matrix to be tight. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenAnchorRank
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SevenAnchors
import Mathlib.Analysis.Matrix.PosDef

/-! # Parity rounding in dimension seven -/

namespace KLLChordalGap

open Matrix Finset
open scoped BigOperators

private noncomputable def signedGram (u : Fin 28 → Fin 7 → ℝ) : Matrix (Fin 28) (Fin 28) ℤ :=
  of fun i j => if i = j then 3 else if 0 ≤ dot (u i) (u j) then 1 else -1

private theorem signedGram_diag (u : Fin 28 → Fin 7 → ℝ) (i : Fin 28) :
    signedGram u i i = 3 := by simp [signedGram]

private theorem signedGram_symm (u : Fin 28 → Fin 7 → ℝ) (i j : Fin 28) :
    signedGram u i j = signedGram u j i := by
  have h : dot (u i) (u j) = dot (u j) (u i) := by simp only [dot, mul_comm]
  simp [signedGram, h, eq_comm]

private theorem signedGram_off (u : Fin 28 → Fin 7 → ℝ) {i j : Fin 28} (h : i ≠ j) :
    signedGram u i j = 1 ∨ signedGram u i j = -1 := by
  simp only [signedGram, of_apply, ite_eq_right h]
  split <;> simp

private theorem signedGram_parity (u : Fin 28 → Fin 7 → ℝ) (i j : Fin 28) :
    Even ((signedGram u * signedGram u - 12 • signedGram u) i j) := by
  let S := signedGram u
  have hS (a b : Fin 28) : Odd (S a b) := by
    by_cases h : a = b
    · subst b
      have he : S a a = 3 := signedGram_diag u a
      rw [he]
      exact ⟨1, by norm_num⟩
    · rcases signedGram_off u h with h' | h'
      · change S a b = 1 at h'
        rw [h']
        exact ⟨0, by norm_num⟩
      · change S a b = -1 at h'
        rw [h']
        exact ⟨-1, by norm_num⟩
  change Even ((S * S - 12 • S) i j)
  change Even ((∑ k, S i k * S k j) - (12 : ℕ) • S i j)
  have he : Even (∑ k, S i k * S k j) := by
    let h (k : Fin 28) := ((hS i k).mul (hS k j)).choose
    have hpoint (k : Fin 28) : S i k * S k j = 2 * h k + 1 :=
      ((hS i k).mul (hS k j)).choose_spec
    refine ⟨(∑ k, h k) + 14, ?_⟩
    simp only [hpoint, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  exact he.sub (by rw [nsmul_eq_mul]; exact (show Even (12 : ℤ) from ⟨6, by norm_num⟩).mul_right _)

private theorem signedGram_diag_product (u : Fin 28 → Fin 7 → ℝ) (i : Fin 28) :
    (signedGram u * signedGram u - 12 • signedGram u) i i = 0 := by
  let S := signedGram u
  have hpoint (k : Fin 28) : S i k * S k i = if k = i then 9 else 1 := by
    by_cases h : k = i
    · subst k
      norm_num [S, signedGram_diag]
    · rw [show S k i = S i k from signedGram_symm u k i, ite_eq_right h]
      rcases signedGram_off u (Ne.symm h) with h' | h' <;>
        change signedGram u i k * signedGram u i k = 1 <;> rw [h'] <;> norm_num
  change (∑ k, S i k * S k i) - (12 : ℕ) • S i i = 0
  simp_rw [hpoint]
  have h := sum_erase_add univ (fun k : Fin 28 => if k = i then (9 : ℤ) else 1) (mem_univ i)
  rw [if_pos rfl] at h
  rw [← h]
  have hs : (∑ k ∈ (univ : Finset (Fin 28)).erase i, if k = i then (9 : ℤ) else 1) =
      ∑ _k ∈ (univ : Finset (Fin 28)).erase i, (1 : ℤ) :=
    sum_congr rfl fun k hk => ite_eq_right (ne_of_mem_erase hk)
  rw [hs, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  norm_num [S, signedGram_diag, nsmul_eq_mul]

/-- The integral signed Gram matrix of 28 anchor vectors rounds to an exact
tight Gram matrix when the off-diagonal quadratic defects are smaller than
the parity spacing. -/
theorem seven_parity_round_of_defect (u : Fin 28 → Fin 7 → ℝ)
    (hdef : ∀ i j, i ≠ j →
      |(((signedGram u * signedGram u - 12 • signedGram u) i j : ℤ) : ℝ)| < 2) :
    (signedGram u) * (signedGram u) = 12 • signedGram u := by
  classical
  have hzero : signedGram u * signedGram u - 12 • signedGram u = 0 := by
    ext i j
    by_cases h : i = j
    · subst j
      exact signedGram_diag_product u i
    · have hb := hdef i j h
      rw [← Int.cast_abs, ← Int.cast_ofNat (R := ℝ), Int.cast_lt] at hb
      have he := signedGram_parity u i j
      obtain ⟨z, hz⟩ := he
      rw [hz, abs_lt] at hb
      change (signedGram u * signedGram u - 12 • signedGram u) i j = 0
      omega
  exact sub_eq_zero.mp hzero

private theorem dot_comm_seven (v w : Fin 7 → ℝ) : dot v w = dot w v := by
  unfold dot
  exact sum_congr rfl fun k _ => mul_comm _ _

private theorem gram_dev (u : Fin 28 → Fin 7 → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (i j : Fin 28) :
    |dot (u i) (u j) - (signedGram u i j : ℝ) / 3| =
      if i = j then 0 else abs (|dot (u i) (u j)| - 1 / 3) := by
  by_cases hij : i = j
  · subst j
    norm_num [hu, signedGram_diag]
  · simp only [signedGram, of_apply, if_neg hij]
    by_cases hs : 0 ≤ dot (u i) (u j)
    · simp [hs, abs_of_nonneg hs]
    · simp only [hs, if_false, Int.cast_neg, Int.cast_one, abs_of_neg (lt_of_not_ge hs)]
      rw [← abs_neg (dot (u i) (u j) - -(1 : ℝ) / 3)]
      congr 1
      ring

private theorem rounded_abs (u : Fin 28 → Fin 7 → ℝ) (i j : Fin 28) (hij : i ≠ j) :
    |(signedGram u i j : ℝ) / 3| = 1 / 3 := by
  rcases signedGram_off u hij with h | h <;> norm_num [h]

/-- A small total squared band deviation forces exact rounding of the dimension-seven
anchors. The squared deviation includes ordered pairs. -/
theorem seven_rounded_anchor_identity (u : Fin 28 → Fin 7 → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (hb : ∀ i j, i ≠ j → abs (|dot (u i) (u j)| - 1 / 3) ≤ (11 / 250 : ℝ))
    (hE : (∑ i, ∑ j, (dot (u i) (u j) - (signedGram u i j : ℝ) / 3)^2) ≤
      (3 / 400 : ℝ)^2) :
    signedGram u * signedGram u = 12 • signedGram u := by
  classical
  let G (i j : Fin 28) := dot (u i) (u j)
  let H (i j : Fin 28) := (signedGram u i j : ℝ) / 3
  let E (i j : Fin 28) := G i j - H i j
  let F (a b : Fin 7) := (∑ k, u k a * u k b) - if a = b then 4 else 0
  have hdG (i : Fin 28) : G i i = 1 := hu i
  have hdH (i : Fin 28) : H i i = 1 := by norm_num [H, signedGram_diag]
  have hGabs (i j : Fin 28) (hij : i ≠ j) : |G i j| ≤ 2 / 5 := by
    have h := (abs_le.mp (hb i j hij)).2
    change |G i j| - 1/3 ≤ _ at h
    linarith
  have hHabs (i j : Fin 28) (hij : i ≠ j) : |H i j| = 1 / 3 := rounded_abs u i j hij
  have hElocal (i j : Fin 28) : |E i j| ≤ 3 / 400 := by
    have heq : (E i j)^2 ≤ ∑ a, ∑ b, (E a b)^2 :=
      (single_le_sum (f := fun b => (E i b)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun a => ∑ b, (E a b)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by rw [← pow_two, ← pow_two, sq_abs]; exact heq.trans hE)
  have hsq (i j : Fin 28) :
      (G i j ^ 2 - (if i = j then 1 else 1 / 9))^2 ≤ (3 / 4 : ℝ)^2 * (E i j)^2 := by
    by_cases hij : i = j
    · subst j
      simp [hdG]
      positivity
    · have hsum : |G i j + H i j| ≤ 3 / 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [hHabs _ _ hij]
        linarith [hGabs i j hij]
      have hH2 : H i j ^ 2 = 1 / 9 := by rw [← sq_abs, hHabs _ _ hij]; norm_num
      rw [if_neg hij, ← hH2, show G i j ^ 2 - H i j ^ 2 = E i j * (G i j + H i j) by
        unfold E; ring, mul_pow]
      have hh : (G i j + H i j)^2 ≤ (3 / 4 : ℝ)^2 := by
        rw [← sq_abs]
        gcongr
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (E i j))]
  have hsqsum : (∑ i, ∑ j, (G i j ^ 2 - (if i = j then 1 else 1 / 9))^2) ≤
      (9 / 1600 : ℝ)^2 := by
    calc
      _ ≤ ∑ i, ∑ j, (3 / 4 : ℝ)^2 * (E i j)^2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hsq i j
      _ = (3 / 4 : ℝ)^2 * (∑ i, ∑ j, (E i j)^2) := by simp only [mul_sum]
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ (3 / 4)^2 by norm_num)
        change (3 / 4 : ℝ)^2 * (∑ i, ∑ j, (E i j)^2) ≤ _ at hm
        norm_num at hm ⊢
        linarith only [hm]
  have hF : (∑ a, ∑ b, (F a b)^2) ≤ (27 / 800 : ℝ)^2 := by
    convert seven_frame_operator_error u hu hb (e := 9 / 1600) (by norm_num)
      (by norm_num) hsqsum using 1
    norm_num
  have hframe_pair (i j : Fin 28) :
      |(∑ k, G i k * G k j) - 4 * G i j| ≤ 27 / 800 := by
    have he :
        (∑ k, G i k * G k j) - 4 * G i j = ∑ a, ∑ b, u i a * u j b * F a b := by
      unfold G F dot
      simp_rw [mul_sub, sum_sub_distrib]
      congr 1
      · simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        exact sum_congr rfl fun k _ => by ring
      · trans ∑ a, 4 * (u i a * u j a)
        · rw [mul_sum]
        · apply sum_congr rfl
          intro a _
          simp_rw [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
          ring
    rw [he]
    have hUnit (k : Fin 28) : (∑ a, (u k a)^2) = 1 := by
      simpa only [dot, pow_two] using hu k
    have houter : (∑ a, ∑ b, (u i a * u j b)^2) = 1 := by
      simp_rw [mul_pow, ← mul_sum, hUnit, mul_one]
      exact hUnit i
    have hs : (∑ a, ∑ b, u i a * u j b * F a b)^2 ≤
        (∑ a, ∑ b, (u i a * u j b)^2) * (∑ a, ∑ b, (F a b)^2) := by
      simpa only [Fintype.sum_prod_type] using
        sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 7 × Fin 7))
          (fun z => u i z.1 * u j z.2) (fun z => F z.1 z.2)
    rw [houter, one_mul] at hs
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by rw [← pow_two, ← pow_two, sq_abs]; exact hs.trans hF)
  apply seven_parity_round_of_defect
  intro i j hij
  let T : Finset (Fin 28) := (univ.erase i).erase j
  have hj : j ∈ (univ : Finset (Fin 28)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hcard : T.card = 26 := by
    unfold T
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hsplit (f : Fin 28 → ℝ) : (∑ k, f k) = (∑ k ∈ T, f k) + f i + f j := by
    have hi := sum_erase_add univ f (mem_univ i)
    have hj' := sum_erase_add (univ.erase i) f hj
    change (∑ k ∈ T, f k) + f j = _ at hj'
    linarith only [hi, hj']
  have hlocal (k : Fin 28) (hk : k ∈ T) :
      |H i k * H k j - G i k * G k j| ≤ 3 / 500 := by
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hik : i ≠ k := Ne.symm (mem_erase.mp (mem_erase.mp hk).2).1
    rw [show H i k * H k j - G i k * G k j =
      -(E i k * H k j + G i k * E k j) by unfold E; ring, abs_neg]
    calc
      _ ≤ |E i k * H k j| + |G i k * E k j| := abs_add_le _ _
      _ = |E i k| * |H k j| + |G i k| * |E k j| := by simp only [abs_mul]
      _ ≤ (3 / 400 : ℝ) * (1 / 3) + (2 / 5) * (3 / 400) := by
        rw [hHabs _ _ hkj]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hElocal i k) (by norm_num))
          (mul_le_mul (hGabs i k hik) (hElocal k j) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  have hdiff : |(∑ k, H i k * H k j) - 4 * H i j -
      ((∑ k, G i k * G k j) - 4 * G i j)| ≤ 171 / 1000 := by
    rw [hsplit (fun k => H i k * H k j), hsplit (fun k => G i k * G k j),
      hdH, hdH, hdG, hdG]
    have he : (∑ k ∈ T, H i k * H k j) + 1 * H i j + H i j * 1 - 4 * H i j -
        ((∑ k ∈ T, G i k * G k j) + 1 * G i j + G i j * 1 - 4 * G i j) =
          (∑ k ∈ T, (H i k * H k j - G i k * G k j)) + 2 * E i j := by
      rw [sum_sub_distrib]
      unfold E
      ring
    rw [he]
    calc
      _ ≤ |(∑ k ∈ T, (H i k * H k j - G i k * G k j))| + |2 * E i j| :=
        abs_add_le _ _
      _ ≤ (∑ _k ∈ T, (3 / 500 : ℝ)) + 2 * (3 / 400) := by
        apply add_le_add
        · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hlocal)
        · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (hElocal i j) (by norm_num)
      _ = _ := by rw [sum_const, hcard]; norm_num
  have hround : |(∑ k, H i k * H k j) - 4 * H i j| < 2 / 9 := by
    have h := abs_add_le ((∑ k, H i k * H k j) - 4 * H i j -
      ((∑ k, G i k * G k j) - 4 * G i j)) ((∑ k, G i k * G k j) - 4 * G i j)
    rw [sub_add_cancel] at h
    linarith only [h, hdiff, hframe_pair i j]
  have hr : (((signedGram u * signedGram u - 12 • signedGram u) i j : ℤ) : ℝ) =
      9 * ((∑ k, H i k * H k j) - 4 * H i j) := by
    change (((∑ k, signedGram u i k * signedGram u k j) -
      (12 : ℕ) • signedGram u i j : ℤ) : ℝ) = _
    push_cast
    simp only [H, nsmul_eq_mul, Nat.cast_ofNat]
    rw [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · push_cast
      ring
  rw [hr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
  linarith


/-- In the near-equality regime, the selected anchor Gram matrix has a tight rounded
matrix with unit diagonal and off-diagonal magnitude one third. -/
theorem exists_seven_rounded_anchors {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → Fin 7 → ℝ) (ν : I → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hu : ∀ i, dot (u i) (u i) = 1)
    (h0 : (∑ i, ν i)^2 ≤ 7)
    (h2 : (∑ i, ∑ j, ν i * ν j * (dot (u i) (u j))^2) ≤ 1)
    (hnear : kllBound 7 - 1 / (4800 : ℝ)^2 ≤
      ∑ i, ∑ j, ν i * ν j * |dot (u i) (u j)|) :
    ∃ (a : Fin 28 ↪ I) (H : Matrix (Fin 28) (Fin 28) ℝ),
      H.IsHermitian ∧ H * H = (4 : ℕ) • H ∧
      (∀ i, H i i = 1) ∧ (∀ i j, i ≠ j → |H i j| = 1 / 3) ∧
      (∑ i, ∑ j, (dot (u (a i)) (u (a j)) - H i j)^2) ≤ (3 / 400 : ℝ)^2 ∧
      (∑ i, ∑ j, (ν j / (∑ k, ν k)) * kllQ 7 |dot (u (a i)) (u j)|) ≤
        (1 / 2850000 : ℝ) := by
  classical
  obtain ⟨U, p, hcard, -, -, hp, hb, hsum⟩ := exists_seven_anchors u ν hν hu h0 h2 hnear
  let F := (Finset.equivFinOfCardEq hcard).symm
  let a : Fin 28 ↪ I := F.toEmbedding.trans (Function.Embedding.subtype _)
  let A (i : Fin 28) := u (a i)
  let H : Matrix (Fin 28) (Fin 28) ℝ := of fun i j => (signedGram A i j : ℝ) / 3
  let t (i j : I) := |dot (u i) (u j)|
  let E (i : I) := ∑ j, (ν j / (∑ k, ν k)) * kllQ 7 (t i j)
  have ha (i : Fin 28) : a i ∈ U := (F i).2
  have hE0 (i : I) : 0 ≤ E i := sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (hν j) (sum_nonneg fun k _ => hν k))
      (kllQ_nonneg 7 (abs_nonneg _) (dot_abs_le_one _ _ (hu i) (hu j)))
  let K (i j : I) := if i = j then 0 else (t i j - 1/3)^2
  have hK (i j : I) : 0 ≤ K i j := by unfold K; split <;> positivity
  have hs (i : I) (hi : i ∈ U) :
      (∑ j ∈ U, p i * p j * K i j) =
        ∑ j ∈ U.erase i, p i * p j * (t i j - 1/3)^2 := by
    simp only [K, mul_ite, mul_zero]
    rw [← sum_erase_add U (fun j => if i = j then 0 else
      p i * p j * (t i j - 1/3)^2) hi, if_pos rfl, add_zero]
    exact sum_congr rfl fun j hj => if_neg (Ne.symm (ne_of_mem_erase hj))
  change (250 / 11 : ℝ)^2 * (∑ i ∈ U, ∑ j ∈ U.erase i,
      p i * p j * (t i j - 1/3)^2) + 2450 * (∑ i ∈ U, p i * E i) ≤ _ at hsum
  rw [show (∑ i ∈ U, ∑ j ∈ U.erase i, p i * p j * (t i j - 1/3)^2) =
      ∑ i ∈ U, ∑ j ∈ U, p i * p j * K i j from
    sum_congr rfl fun i hi => (hs i hi).symm] at hsum
  have hKlow :
      (3 / 100 : ℝ)^2 * (∑ i ∈ U, ∑ j ∈ U, K i j) ≤
      ∑ i ∈ U, ∑ j ∈ U, p i * p j * K i j := by
    simp only [mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right
        (by rw [pow_two]; exact mul_le_mul (hp i hi) (hp j hj) (by norm_num) (by linarith [hp i hi]))
        (hK i j)
  have hElow : (3 / 100 : ℝ) * (∑ i ∈ U, E i) ≤ ∑ i ∈ U, p i * E i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hp i hi) (hE0 i)
  have hKnon : 0 ≤ ∑ i ∈ U, ∑ j ∈ U, K i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hK i j
  have hEnon : 0 ≤ ∑ i ∈ U, E i := sum_nonneg fun i _ => hE0 i
  have hKtotal : (∑ i ∈ U, ∑ j ∈ U, K i j) ≤ (3 / 400 : ℝ)^2 := by
    linarith only [hsum, hKlow, hElow, hEnon]
  have hEtotal : (∑ i ∈ U, E i) ≤ (1 / 2850000 : ℝ) := by
    linarith only [hsum, hKlow, hElow, hKnon]
  have hindex (f : I → ℝ) : (∑ i, f (a i)) = ∑ j ∈ U, f j := by
    calc
      _ = ∑ j : U, f j := F.sum_comp fun j => f j
      _ = _ := sum_attach U f
  have hdiag (i : Fin 28) : H i i = 1 := by
    change (signedGram A i i : ℝ) / 3 = 1
    norm_num [signedGram_diag]
  have hdef : (∑ i, ∑ j, (dot (A i) (A j) - H i j)^2) ≤ (3 / 400 : ℝ)^2 := by
    have hpoint (i j : Fin 28) : (dot (A i) (A j) - H i j)^2 = K (a i) (a j) := by
      change (dot (A i) (A j) - (signedGram A i j : ℝ) / 3)^2 = _
      rw [← sq_abs, gram_dev A (fun i => hu (a i))]
      by_cases hij : i = j
      · subst j
        simp [K]
      · simp only [if_neg hij, K, if_neg (fun h => hij (a.injective h)), sq_abs]
        rfl
    simp_rw [hpoint]
    calc
      (∑ i : Fin 28, ∑ j : Fin 28, K (a i) (a j)) =
          ∑ i : Fin 28, ∑ j ∈ U, K (a i) j :=
        sum_congr rfl fun i _ => hindex (K (a i))
      _ = ∑ i ∈ U, ∑ j ∈ U, K i j := hindex (fun i => ∑ j ∈ U, K i j)
      _ ≤ _ := hKtotal
  refine ⟨a, H, ?_, ?_, hdiag, ?_, hdef, ?_⟩
  · ext i j
    change (signedGram A j i : ℝ) / 3 = (signedGram A i j : ℝ) / 3
    rw [signedGram_symm A j i]
  · have hR := seven_rounded_anchor_identity A (fun i => hu (a i))
      (fun i j hij => hb _ (ha i) _ (ha j) (fun h => hij (a.injective h))) hdef
    ext i j
    have hentry := congrArg (fun (S : Matrix (Fin 28) (Fin 28) ℤ) => S i j) hR
    change (∑ k, signedGram A i k * signedGram A k j) = (12 : ℕ) • signedGram A i j at hentry
    have hr := congrArg (fun z : ℤ => (z : ℝ)) hentry
    push_cast at hr
    change (∑ k, (signedGram A i k : ℝ) / 3 * ((signedGram A k j : ℝ) / 3)) =
      (4 : ℕ) • ((signedGram A i j : ℝ) / 3)
    have he : (∑ k, (signedGram A i k : ℝ) / 3 * ((signedGram A k j : ℝ) / 3)) =
        (∑ k, (signedGram A i k : ℝ) * (signedGram A k j : ℝ)) / 9 := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => by ring
    rw [he, hr]
    norm_num [nsmul_eq_mul]
    ring
  · exact rounded_abs A
  · change (∑ i, E (a i)) ≤ _
    simpa only [hindex] using hEtotal

end KLLChordalGap
