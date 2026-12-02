/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SevenAnchorRank
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Diagonal dominance of the squared Gram matrix limits the band to 28 anchors. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical

/-! # Dimension-seven projector rank -/

namespace KLLChordalGap

open Finset
open scoped BigOperators

private abbrev Upper := {ab : Fin 7 × Fin 7 // ab.1 ≤ ab.2}

private theorem upper_card : Fintype.card Upper = 28 := by decide

private def pack (z : Fin 7 → ℝ) (ab : Upper) : ℝ :=
  z ab.val.1 * z ab.val.2

private theorem dot_sq (z w : Fin 7 → ℝ) :
    dot z w ^ 2 = ∑ a, ∑ b, (z a * z b) * (w a * w b) := by
  unfold dot
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

private theorem projectors_independent {n : ℕ} (hn : n ≤ 29) (u : Fin n → Fin 7 → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (hb : ∀ i j, i ≠ j → abs (|dot (u i) (u j)| - 1 / 3) ≤ (11 / 250 : ℝ)) :
    LinearIndependent ℝ (fun i => pack (u i)) := by
  classical
  have hdev (i j : Fin n) (hij : i ≠ j) :
      |dot (u i) (u j) ^ 2 - 1 / 9| ≤ (11 / 250 : ℝ) * (2 / 3 + 11 / 250) := by
    let t := |dot (u i) (u j)|
    have ht := abs_nonneg (dot (u i) (u j))
    have hsum : 0 ≤ t + 1 / 3 := by dsimp [t]; positivity
    have hhigh : t + 1 / 3 ≤ 2 / 3 + 11 / 250 := by
      have hh := (abs_le.mp (hb i j hij)).2
      change t - 1/3 ≤ _ at hh
      linarith
    rw [← sq_abs, show t ^ 2 - 1 / 9 = (t - 1 / 3) * (t + 1 / 3) by ring,
      abs_mul, abs_of_nonneg hsum]
    exact mul_le_mul (hb i j hij) hhigh hsum (by norm_num)
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  have hupper (a b : Fin 7) (hab : a ≤ b) : ∑ j, z j * (u j a * u j b) = 0 := by
    have h := congrFun hz (⟨(a,b), hab⟩ : Upper)
    simpa [pack, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcoord (a b : Fin 7) : ∑ j, z j * (u j a * u j b) = 0 := by
    rcases le_total a b with hab | hba
    · exact hupper a b hab
    · simpa only [mul_comm (u _ a) (u _ b)] using hupper b a hba
  have hsum (k : Fin n) : (∑ j, dot (u k) (u j) ^ 2 * z j) = 0 := by
    simp_rw [dot_sq, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    calc
      _ = (u k a * u k b) * ∑ j, z j * (u j a * u j b) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hcoord, mul_zero]
  have hmass : (∑ j, z j) = 0 := by
    have h := sum_congr (s₁ := (univ : Finset (Fin 7))) rfl
      (fun a _ => hcoord a a)
    rw [sum_comm] at h
    simp only [← mul_sum, sum_const_zero] at h
    change (∑ j, z j * dot (u j) (u j)) = 0 at h
    simpa only [hu, mul_one] using h
  have hcenter (k : Fin n) :
      (∑ j, (dot (u k) (u j)^2 - 1 / 9) * z j) = 0 := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, hmass, mul_zero, sub_zero]
  obtain ⟨k, _, hmax⟩ := exists_max_image univ (fun k : Fin n => |z k|)
    ⟨i, mem_univ _⟩
  have hk (j : Fin n) : |z j| ≤ |z k| := hmax j (mem_univ _)
  have hs := sum_erase_add univ (fun j => (dot (u k) (u j)^2 - 1 / 9) * z j) (mem_univ k)
  rw [hcenter, hu, show (1 : ℝ)^2 - 1 / 9 = 8 / 9 by norm_num] at hs
  have hrew : (8 / 9 : ℝ) * z k =
      -(∑ j ∈ univ.erase k, (dot (u k) (u j)^2 - 1 / 9) * z j) := by linarith
  have hcardErase : ((univ : Finset (Fin n)).erase k).card ≤ 28 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    omega
  have habs : (8 / 9 : ℝ) * |z k| ≤
      28 * ((11 / 250 : ℝ) * (2 / 3 + 11 / 250)) * |z k| := by
    calc
      _ = |(8 / 9 : ℝ) * z k| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 9)]
      _ ≤ ∑ j ∈ univ.erase k, |(dot (u k) (u j)^2 - 1 / 9) * z j| := by
        rw [hrew, abs_neg]
        exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ (univ : Finset (Fin n)).erase k,
          ((11 / 250 : ℝ) * (2 / 3 + 11 / 250)) * |z k| := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul (hdev k j (Ne.symm (ne_of_mem_erase hj))) (hk j)
          (abs_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hc : (((univ : Finset (Fin n)).erase k).card : ℝ) ≤ 28 := by exact_mod_cast hcardErase
        convert mul_le_mul_of_nonneg_right hc (show 0 ≤
          (11 / 250 : ℝ) * (2 / 3 + 11 / 250) * |z k| by positivity) using 1
        ring
  have hkzero : |z k| = 0 := by linarith [abs_nonneg (z k)]
  exact abs_eq_zero.mp (le_antisymm ((hk i).trans hkzero.le) (abs_nonneg _))

/-- A band of width 11/250 about 1/3 can contain at most 28 lines in rank seven. -/
theorem seven_anchor_card_le {I : Type*} [Fintype I] (v : I → Fin 7 → ℝ)
    (hv : ∀ i, dot (v i) (v i) = 1)
    (hoff : ∀ i j, i ≠ j → abs (|dot (v i) (v j)| - 1 / 3) ≤ (11 / 250 : ℝ)) :
    Fintype.card I ≤ 28 := by
  classical
  by_contra! hcard
  obtain ⟨I₀, -, hsize⟩ := exists_subset_card_eq
    (show 29 ≤ (univ : Finset I).card by simpa using Nat.succ_le_of_lt hcard)
  let e := (Finset.equivFinOfCardEq hsize).symm
  let u : Fin 29 → Fin 7 → ℝ := fun i => v (e i)
  have hu (i : Fin 29) : dot (u i) (u i) = 1 := hv _
  have hb (i j : Fin 29) (hij : i ≠ j) :
      abs (|dot (u i) (u j)| - 1 / 3) ≤ (11 / 250 : ℝ) :=
    hoff _ _ (fun h => hij (e.injective (Subtype.ext h)))
  have hli := projectors_independent (by decide : 29 ≤ 29) u hu hb
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, upper_card, Fintype.card_fin] at hle
  omega


private def sqFrob {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, (f i j)^2

private def entryPair {I J : Type*} [Fintype I] [Fintype J]
    (f g : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, f i j * g i j

private theorem entryPair_cauchy {I J : Type*} [Fintype I] [Fintype J]
    (f g : I → J → ℝ) : (entryPair f g)^2 ≤ sqFrob f * sqFrob g := by
  simpa only [entryPair, sqFrob, Fintype.sum_prod_type] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset (I × J)) (fun a => f a.1 a.2) (fun a => g a.1 a.2)

private theorem outer_sqFrob {I : Type*} [Fintype I] (x : I → ℝ) :
    sqFrob (fun i j => x i * x j) = (∑ i, x i ^ 2)^2 := by
  unfold sqFrob
  simp_rw [mul_pow, ← mul_sum]
  rw [← sum_mul, pow_two]

private theorem entryPair_upper {I J : Type*} [Fintype I] [Fintype J]
    (f g : I → J → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : sqFrob f ≤ a^2) (hg : sqFrob g ≤ b^2) :
    |entryPair f g| ≤ a*b := by
  have hF : 0 ≤ sqFrob f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ sqFrob g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ht : (entryPair f g)^2 ≤ (a*b)^2 :=
    (entryPair_cauchy f g).trans
      ((mul_le_mul hf hg hG (sq_nonneg a)).trans_eq (mul_pow a b 2).symm)
  rw [← sq_abs] at ht
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg ha hb) (by simpa only [pow_two] using ht)

/-- The deviation of the dimension-seven frame operator is controlled by the
Frobenius error of the squared Gram matrix. -/
theorem seven_frame_operator_error (u : Fin 28 → Fin 7 → ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1)
    (hb : ∀ i j, i ≠ j → abs (|dot (u i) (u j)| - 1 / 3) ≤ (11 / 250 : ℝ))
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/10)
    (herr : (∑ i, ∑ j, (dot (u i) (u j)^2 -
      (if i = j then 1 else 1/9))^2) ≤ e^2) :
    (∑ a, ∑ b, (∑ i, u i a * u i b - (if a = b then 4 else 0))^2) ≤ (6*e)^2 := by
  classical
  let A (a b : Fin 7) := (∑ i, u i a * u i b) - if a = b then 4 else 0
  let B (i j : Fin 28) := dot (u i) (u j)^2 - if i = j then 1 else 1/9
  let P (i : Fin 28) (a b : Fin 7) := u i a * u i b
  have hsym (a b : Fin 7) : A a b = A b a := by simp [A, mul_comm, eq_comm]
  have hli := projectors_independent (by decide : 28 ≤ 29) u hu hb
  let basis := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Module.finrank_fintype_fun_eq_card, upper_card, Fintype.card_fin])
  let x := basis.repr (fun ab : Upper => A ab.val.1 ab.val.2)
  have hx (a b : Fin 7) : ∑ i, x i * P i a b = A a b := by
    have hle (a b : Fin 7) (hab : a ≤ b) : ∑ i, x i * P i a b = A a b := by
      have h := congrFun (basis.sum_repr (fun ab : Upper => A ab.val.1 ab.val.2)) ⟨(a,b),hab⟩
      simpa [basis, x, P, pack, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        coe_basisOfLinearIndependentOfCardEqFinrank] using h
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · simpa only [hsym b a, P, mul_comm (u _ b) (u _ a)] using hle b a hba
  have hP (i j : Fin 28) : entryPair (P i) (P j) = dot (u i) (u j)^2 := (dot_sq _ _).symm
  have hpart (i : Fin 28) : entryPair (P i) A = ∑ j, B i j := by
    unfold entryPair A P B
    have hmul : (∑ a, ∑ b, u i a * u i b * ∑ j, u j a*u j b) =
        ∑ j, dot (u i) (u j)^2 := by
      simp_rw [dot_sq, mul_sum]
      calc
        _ = ∑ ab : Fin 7 × Fin 7, ∑ j, u i ab.1 * u i ab.2 * (u j ab.1 * u j ab.2) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ j, ∑ ab : Fin 7 × Fin 7, u i ab.1 * u i ab.2 * (u j ab.1 * u j ab.2) :=
          sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    have hdiag : (∑ a, ∑ b, u i a * u i b * (if a = b then 4 else 0)) = 4 := by
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [← sum_mul]
      change dot (u i) (u i) * 4 = 4
      rw [hu i, one_mul]
    simp only [mul_sub, sum_sub_distrib, hmul, hdiag]
    have hconst : (∑ j : Fin 28, if i = j then (1 : ℝ) else 1/9) = 4 := by
      have he := sum_erase_add univ (fun j : Fin 28 => if i = j then (1 : ℝ) else 1/9)
        (mem_univ i)
      rw [ite_eq_left rfl] at he
      rw [← he]
      simp only [sum_congr rfl (fun j hj => ite_eq_right (Ne.symm (ne_of_mem_erase hj))),
        sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      norm_num
    rw [hconst]
  let F := sqFrob A
  let T : ℝ := ∑ i, (x i)^2
  have hF : 0 ≤ F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hcomb : F = ∑ i, x i * entryPair (P i) A := by
    have hpoint (a b : Fin 7) : (A a b)^2 = ∑ i, x i * (P i a b * A a b) := by
      calc
        _ = (∑ i, x i * P i a b) * A a b := by rw [hx, pow_two]
        _ = _ := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    unfold F sqFrob entryPair
    simp_rw [hpoint, mul_sum]
    calc
      _ = ∑ ab : Fin 7 × Fin 7, ∑ i, x i * (P i ab.1 ab.2 * A ab.1 ab.2) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ i, ∑ ab : Fin 7 × Fin 7, x i * (P i ab.1 ab.2 * A ab.1 ab.2) := sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hgram : F = ∑ i, ∑ j, x i * x j * dot (u i) (u j)^2 := by
    rw [hcomb]
    apply sum_congr rfl
    intro i _
    have hpoint (a b : Fin 7) : P i a b * A a b =
        ∑ j, x j * (P i a b * P j a b) := by
      rw [← hx a b, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hrow : entryPair (P i) A = ∑ j, x j * dot (u i) (u j)^2 := by
      unfold entryPair
      simp_rw [hpoint, ← hP, entryPair, mul_sum]
      calc
        _ = ∑ ab : Fin 7 × Fin 7, ∑ j, x j * (P i ab.1 ab.2 * P j ab.1 ab.2) := by
          rw [Fintype.sum_prod_type]
        _ = ∑ j, ∑ ab : Fin 7 × Fin 7, x j * (P i ab.1 ab.2 * P j ab.1 ab.2) := sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    rw [hrow, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hc : F = entryPair (fun i j => x i*x j) B + (8/9:ℝ)*T +
      (1/9:ℝ)*(∑ i, x i)^2 := by
    have hpoint (i j : Fin 28) : x i * x j * dot (u i) (u j)^2 =
        x i * x j * B i j + (if i = j then (8/9:ℝ)*x i^2 else 0) +
          (1/9:ℝ)*(x i*x j) := by
      by_cases hij : i = j
      · subst j
        simp only [B, ite_true]
        ring
      · simp only [B, ite_eq_right hij]
        ring
    rw [hgram]
    simp only [hpoint, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
      ← mul_sum, ← sum_mul, entryPair, T]
    rw [pow_two]
  have hB : sqFrob B ≤ e^2 := herr
  have hE := entryPair_upper (fun i j => x i*x j) B hT he
    (show sqFrob (fun i j => x i*x j) ≤ T^2 by rw [outer_sqFrob]) hB
  have hLower : (7/9:ℝ)*T ≤ F := by
    have hbabs := neg_abs_le (entryPair (fun i j => x i*x j) B)
    linarith only [hc, hE, hbabs, sq_nonneg (∑ i, x i),
      mul_le_mul_of_nonneg_left (show e ≤ 1/9 by linarith) hT]
  have hrow : (∑ i, (entryPair (P i) A)^2) ≤ 28*e^2 := by
    simp_rw [hpart]
    calc
      _ ≤ ∑ i : Fin 28, (28:ℝ) * ∑ j, (B i j)^2 := by
        apply sum_le_sum
        intro i _
        have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 28)) (fun _ => (1:ℝ)) (B i)
        simpa [sum_const, nsmul_eq_mul] using hh
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hUpper : F^2 ≤ T * (28*e^2) := by
    rw [hcomb]
    exact (sum_mul_sq_le_sq_mul_sq univ x _).trans (mul_le_mul_of_nonneg_left hrow hT)
  have hFinal : F ≤ (6*e)^2 := by
    by_contra! hh
    have hfpos : 0 < F := lt_of_le_of_lt (sq_nonneg _) hh
    have hrel : T ≤ (9/7:ℝ)*F := by linarith
    have hff : F^2 ≤ F*(36*e^2) := hUpper.trans (by
      have h := mul_le_mul_of_nonneg_right hrel (show 0 ≤ 28*e^2 by positivity)
      nlinarith only [h])
    have hterm := mul_lt_mul_of_pos_left hh hfpos
    nlinarith only [hff, hterm]
  exact hFinal

end KLLChordalGap
