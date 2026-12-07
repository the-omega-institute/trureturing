/- GID: D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSixPartPositivity
   mirror-E: none(waiver:polynomial-coefficient-inequality)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergSixPartRuns]
   utility: none
   digest: Reduction of corrected Gaussian quotient positivity to upper-rank first differences. -/

import D5.S3.Combinatorics.Compositions.PrellbergSixPartRuns
import Mathlib.Algebra.Polynomial.Reverse

/-! Center the correction and reduce positivity to Gaussian first differences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergSixPartPositivity

open PrellbergSevenPart (Point)
open PrellbergFourPart (series series_mul_step)
open PrellbergSixPartRuns (ResidualQuotientPositive residual_divisibility)
open CylindricPartition.LiUncuDefs (gauss)
open Polynomial

private theorem reflect_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, reflect_add, ih, Finset.sum_insert hi]

private theorem series_degree_le (r d : ℕ) : (series r d).natDegree ≤ (r - 1) * d := by
  unfold series
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)

private theorem reflect_series_succ (r d : ℕ) : (series (r + 1) d).reflect (r * d) =
    series (r + 1) d := by
  unfold series
  rw [reflect_sum_finset]
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (r + 1)))
    (fun i : Fin (r + 1) => (X : ℤ[X]) ^ (i.val * d))]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ r := by have := i.isLt; omega
  rw [reflect_monomial, revAt_le (Nat.mul_le_mul_right _ hi), ← Nat.sub_mul]
  congr 1
  simp [Fin.val_rev]

private theorem series_coeff_nonneg (r d t : ℕ) : 0 ≤ (series r d).coeff t := by
  rw [series, finsetSum_coeff]
  exact Finset.sum_nonneg (fun i _ => by simp [coeff_X_pow]; split <;> decide)

private theorem coeff_mul_nonneg {P Q : ℤ[X]} (hP : ∀ t, 0 ≤ P.coeff t)
    (hQ : ∀ t, 0 ≤ Q.coeff t) (t : ℕ) : 0 ≤ (P * Q).coeff t := by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hP ij.1) (hQ ij.2))

private theorem series_six_degree : (series 6 1).natDegree = 5 := by
  apply le_antisymm (series_degree_le 6 1)
  exact le_natDegree_of_ne_zero (by
    norm_num [series, finsetSum_coeff, Fin.sum_univ_succ, coeff_X_pow, coeff_X, coeff_one])

private theorem coeff_nonneg_of_centered_series_six {P J : ℤ[X]} {T : ℕ} (hT : 5 ≤ T)
    (hPJ : P = J * series 6 1) (hdeg : P.natDegree ≤ T) (hP : P.reflect T = P)
    (hΔ : ∀ t, 2 * t ≤ T - 5 → 0 ≤ (P * (1 - X)).coeff t) :
    ∀ t, 0 ≤ J.coeff t := by
  by_cases h0 : J = 0
  · simp [h0]
  have hS : series 6 1 ≠ 0 := by
    intro hz
    have h := series_six_degree
    rw [hz, natDegree_zero] at h
    omega
  have hJdeg : J.natDegree ≤ T - 5 := by
    rw [hPJ, natDegree_mul h0 hS, series_six_degree] at hdeg
    omega
  have hr : J.reflect (T - 5) = J := by
    have h := hP
    rw [hPJ, ← show T - 5 + 5 = T by omega, reflect_mul _ _ hJdeg series_six_degree.le,
      show (series 6 1).reflect 5 = series 6 1 from reflect_series_succ 5 1] at h
    exact mul_right_cancel₀ hS h
  have hstep : P * (1 - X) = J - J * X ^ 6 := by
    have hs := series_mul_step 6 1
    simp only [pow_one, Nat.mul_one] at hs
    rw [hPJ, mul_assoc]
    linear_combination -J * hs
  have hlower (t : ℕ) (ht : 2 * t ≤ T - 5) : 0 ≤ J.coeff t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have h := hΔ t ht
      rw [hstep, coeff_sub, coeff_mul_X_pow'] at h
      split at h
      · rename_i hle
        have := ih (t - 6) (by omega) (by omega)
        omega
      · omega
  intro t
  by_cases ht : 2 * t ≤ T - 5
  · exact hlower t ht
  by_cases hu : t ≤ T - 5
  · have h := congrArg (fun f : ℤ[X] => f.coeff t) hr
    rw [coeff_reflect, revAt_le hu] at h
    rw [← h]
    exact hlower _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hJdeg (Nat.lt_of_not_ge hu))]

private def reverseCut {a : ℕ} (p : Point 5 a) :
    Point 5 a :=
  ⟨fun i => a - p.val i.rev, ⟨fun _ _ hij =>
    Nat.sub_le_sub_left (p.property.1 (Fin.rev_le_rev.mpr hij)) _,
    fun _ => Nat.sub_le _ _⟩⟩

private def reverseCutEquiv (a : ℕ) : Equiv.Perm (Point 5 a) where
  toFun := reverseCut
  invFun := reverseCut
  left_inv p := Subtype.ext (funext fun i => by
    change a - (a - p.val i.rev.rev) = p.val i
    rw [Fin.rev_rev]
    have := p.property.2 i
    omega)
  right_inv p := Subtype.ext (funext fun i => by
    change a - (a - p.val i.rev.rev) = p.val i
    rw [Fin.rev_rev]
    have := p.property.2 i
    omega)

private theorem cut_rank_le {a : ℕ} (p : Point 5 a) :
    (∑ i, p.val i) ≤ 5 * a := by
  calc
    _ ≤ ∑ _i : Fin 5, a := Finset.sum_le_sum (fun i _ => p.property.2 i)
    _ = _ := by simp

private theorem cut_rank_reverse {a : ℕ} (p : Point 5 a) :
    (∑ i, (reverseCut p).val i) = 5 * a - ∑ i, p.val i := by
  change (∑ i : Fin 5, (a - p.val i.rev)) = _
  rw [Finset.sum_tsub_distrib _ (fun i _ => p.property.2 i.rev)]
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 5)) p.val
  change (∑ i : Fin 5, p.val i.rev) = _ at h
  rw [h]
  simp

private theorem gauss_five_degree (a : ℕ) : (gauss (a + 5) 5).natDegree ≤ 5 * a := by
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).natDegree ≤ _
  apply natDegree_sum_le_of_forall_le
  intro p _
  rw [natDegree_X_pow]
  exact cut_rank_le p

private theorem gauss_five_reflect (a : ℕ) : (gauss (a + 5) 5).reflect (5 * a) =
    gauss (a + 5) 5 := by
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).reflect _ = _
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).reflect _ =
    ∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)
  rw [reflect_sum_finset]
  rw [← Equiv.sum_comp (reverseCutEquiv a)
    (fun p : Point 5 a => (X : ℤ[X]) ^ (∑ i, p.val i))]
  apply Finset.sum_congr rfl
  intro p _
  rw [reflect_monomial, revAt_le (cut_rank_le p)]
  congr 1
  exact (cut_rank_reverse p).symm

private theorem reflected_correction (a k : ℕ) (hak : a = 6 * k + 3) :
    series (2 * k + 2) 3 * series (4 * a + 1) 1 =
      series (2 * k + 2) 3 * series (a + 7) 1 +
        (X ^ (a + 7) * (series (k + 1) 6 * series (a - 2) 3)) * series 6 1 := by
  let A := series (2 * k + 2) 3
  let W := series (k + 1) 6 * series (a - 2) 3
  change A * series (4 * a + 1) 1 = A * series (a + 7) 1 + (X ^ (a + 7) * W) * series 6 1
  have hX : (X : ℤ[X]) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using X_ne_C (1 : ℤ))
  have hA : A * (X ^ 3 - 1) = series (k + 1) 6 * (X ^ 6 - 1) := by
    change series (2 * k + 2) 3 * (X ^ 3 - 1) = _
    rw [series_mul_step, series_mul_step, show (2 * k + 2) * 3 = (k + 1) * 6 by omega]
  have hW : W * (X ^ 6 - 1) = A * (X ^ ((a - 2) * 3) - 1) := by
    calc
      _ = (series (k + 1) 6 * (X ^ 6 - 1)) * series (a - 2) 3 := by
        dsimp only [W]
        exact mul_right_comm _ _ _
      _ = _ := by rw [← hA, mul_assoc, mul_comm (X ^ 3 - 1), series_mul_step]
  have hstep (m : ℕ) : series m 1 * (X - 1) = X ^ m - 1 := by
    simpa only [pow_one, Nat.mul_one] using series_mul_step m 1
  have hfactor : (X ^ (a + 7) * W * series 6 1) * (X - 1) =
      X ^ (a + 7) * (A * (X ^ ((a - 2) * 3) - 1)) := by
    rw [mul_assoc (X ^ (a + 7) * W), hstep, mul_assoc (X ^ (a + 7)), hW]
  apply mul_right_cancel₀ hX
  rw [add_mul, hfactor, mul_assoc A, hstep, mul_assoc A, hstep]
  have hp : (X : ℤ[X]) ^ (4 * a + 1) = X ^ (a + 7) * X ^ ((a - 2) * 3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  ring

private theorem residual_positive_of_first_differences_aux (k : ℕ)
    (hΔ : ∀ t, 2 * t ≤ 5 * (6 * k + 3) - 5 →
      (series (2 * k + 2) 3).coeff t ≤
        (gauss (6 * k + 3 + 5) 5 * (1 - X)).coeff t) :
    ∃ H : ℤ[X], gauss (6 * k + 3 + 5) 5 =
      series (2 * k + 2) 3 * series (6 * k + 3 + 7) 1 + H * series 6 1 ∧
      ∀ t, 0 ≤ H.coeff t := by
  let a := 6 * k + 3
  let G := gauss (a + 5) 5
  let A := series (2 * k + 2) 3
  let B := series (4 * a + 1) 1
  let W : ℤ[X] := X ^ (a + 7) * (series (k + 1) 6 * series (a - 2) 3)
  let P := G - A * B
  have ha : 3 ≤ a := by dsimp [a]; omega
  change ∃ H : ℤ[X], G = A * series (a + 7) 1 + H * series 6 1 ∧ ∀ t, 0 ≤ H.coeff t
  have hd : series 6 1 ∣ G - A * series (a + 7) 1 := by
    have hg : Nat.gcd (6 * k + 9) 6 = 3 := by
      rw [Nat.gcd_comm, show 6 * k + 9 = 9 + k * 6 by omega, Nat.gcd_add_mul_right_right]
      decide
    have h := residual_divisibility (by omega : 9 ≤ 6 * k + 9) hg
    rwa [show 6 * k + 9 - 1 = a + 5 by omega,
      show (6 * k + 9 - 6) / 3 + 1 = 2 * k + 2 by omega,
      show 6 * k + 9 + 1 = a + 7 by omega] at h
  obtain ⟨H, hH⟩ := hd
  rw [mul_comm (series 6 1) H] at hH
  refine ⟨H, by linear_combination hH, ?_⟩
  let J := H - W
  have hP : P = J * series 6 1 := by
    have hw : A * B = A * series (a + 7) 1 + W * series 6 1 := reflected_correction a k rfl
    dsimp only [P, J]
    linear_combination hH - hw
  have hAd : A.natDegree ≤ a := by
    exact (series_degree_le _ _).trans (by dsimp [a]; omega)
  have hBd : B.natDegree ≤ 4 * a := by
    exact (series_degree_le _ _).trans (by omega)
  have hPd : P.natDegree ≤ 5 * a := by
    refine (natDegree_sub_le _ _).trans (max_le (gauss_five_degree a) ?_)
    exact natDegree_mul_le.trans (by omega)
  have hPr : P.reflect (5 * a) = P := by
    dsimp only [P]
    rw [reflect_sub, gauss_five_reflect, show 5 * a = a + 4 * a by omega,
      reflect_mul _ _ hAd hBd]
    have hAr : A.reflect a = A := by
      dsimp only [a, A]
      rw [show 6 * k + 3 = (2 * k + 1) * 3 by omega]
      exact reflect_series_succ (2 * k + 1) 3
    have hBr : B.reflect (4 * a) = B := by
      simpa only [Nat.mul_one] using reflect_series_succ (4 * a) 1
    rw [hAr, hBr]
  have hPΔ (t : ℕ) (ht : 2 * t ≤ 5 * a - 5) : 0 ≤ (P * (1 - X)).coeff t := by
    have hb : B * (1 - X) = 1 - X ^ (4 * a + 1) := by
      have h := series_mul_step (4 * a + 1) 1
      simp only [pow_one, Nat.mul_one] at h
      change series (4 * a + 1) 1 * (1 - X) = _
      linear_combination -h
    have he : P * (1 - X) = G * (1 - X) - (A - A * X ^ (4 * a + 1)) := by
      dsimp only [P]
      rw [sub_mul, mul_assoc A B, hb, mul_sub A, mul_one A]
    rw [he, coeff_sub, coeff_sub, coeff_mul_X_pow',
      ite_eq_right (by omega : ¬4 * a + 1 ≤ t), sub_zero]
    exact sub_nonneg.mpr (hΔ t ht)
  have hJ := coeff_nonneg_of_centered_series_six (T := 5 * a) (by omega) hP hPd hPr hPΔ
  have hW (t : ℕ) : 0 ≤ W.coeff t := by
    apply coeff_mul_nonneg _ (coeff_mul_nonneg (series_coeff_nonneg _ _) (series_coeff_nonneg _ _))
    intro i
    simp only [coeff_X_pow]
    split <;> decide
  intro t
  have h := hJ t
  dsimp only [J] at h
  rw [coeff_sub] at h
  have := hW t
  omega

private abbrev RankFiber (a t : ℕ) := {p : Point 5 a // (∑ i, p.val i) = t}

private theorem gaussian_coeff_card (a t : ℕ) :
    (gauss (a + 5) 5).coeff t = (Fintype.card (RankFiber a t) : ℤ) := by
  classical
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).coeff t = _
  rw [finsetSum_coeff, Fintype.card_subtype]
  have h (s : Finset (Point 5 a)) : (s.card : ℤ) = ∑ _ ∈ s, (1 : ℤ) := by simp
  rw [h, Finset.sum_filter]
  simp only [coeff_X_pow]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : t = ∑ i, p.val i
  · rw [ite_eq_left hp, ite_eq_left hp.symm]
  · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp)]

private def addLastCut {a t : ℕ} (ht : t + 1 ≤ a) (p : RankFiber a t) :
    RankFiber a (t + 1) := by
  let cut := Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1)
  have hlast : p.val.val 4 ≤ t := by
    calc
      _ ≤ ∑ i, p.val.val i := Finset.single_le_sum
        (f := p.val.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (4 : Fin 5))
      _ = t := p.property
  have hcut : Monotone cut ∧ ∀ i, cut i ≤ a := by
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i <;> simp [cut, Fin.snoc]
      all_goals first | exact p.val.property.1 (by decide) | exact (p.val.property.1 (by decide)).trans (Nat.le_succ _)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show cut (Fin.last 4) = p.val.val 4 + 1 from Fin.snoc_last _ _]
        omega
      · rw [show cut j.castSucc = Fin.init p.val.val j from Fin.snoc_castSucc _ _ j]
        exact p.val.property.2 j.castSucc
  refine ⟨⟨cut, hcut⟩, ?_⟩
  have hp := p.property
  rw [Fin.sum_univ_castSucc] at hp ⊢
  simp only [cut, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  change (∑ i : Fin 4, p.val.val i.castSucc) + p.val.val 4 = t at hp
  omega

private theorem addLastCut_injective {a t : ℕ} (ht : t + 1 ≤ a) :
    Function.Injective (addLastCut ht) := by
  intro p q heq
  have h (i : Fin 5) := congrArg (fun r : RankFiber a (t + 1) => r.val.val i) heq
  apply Subtype.ext
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hl := h (Fin.last 4)
    change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) (Fin.last 4) =
      Fin.snoc (Fin.init q.val.val) (q.val.val 4 + 1) (Fin.last 4) at hl
    rw [Fin.snoc_last, Fin.snoc_last] at hl
    exact Nat.add_right_cancel hl
  · have hl := h j.castSucc
    change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) j.castSucc =
      Fin.snoc (Fin.init q.val.val) (q.val.val 4 + 1) j.castSucc at hl
    simpa only [Fin.snoc_castSucc, Fin.init] using hl

private def tripleCut {a t : ℕ} (h : t ≤ a) (ht : t % 3 = 0) : RankFiber a t := by
  let s := t / 3
  have hs : s ≤ a := by dsimp [s]; omega
  let cut : Fin 5 → ℕ := ![0, 0, s, s, s]
  have hcut : Monotone cut ∧ ∀ i, cut i ≤ a := by
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i <;> simp [cut]
    · intro i
      fin_cases i <;> simp [cut, hs]
  refine ⟨⟨cut, hcut⟩, ?_⟩
  change (∑ i, cut i) = t
  simp [cut, Fin.sum_univ_succ]
  dsimp [s]
  omega

private theorem addLastCut_not_surjective {a t : ℕ} (ht : t + 1 ≤ a) (hm : (t + 1) % 3 = 0) :
    ¬ Function.Surjective (addLastCut ht) := by
  intro hf
  obtain ⟨p, h⟩ := hf (tripleCut ht hm)
  have h₃ := congrArg (fun r : RankFiber a (t + 1) => r.val.val 3) h
  have h₄ := congrArg (fun r : RankFiber a (t + 1) => r.val.val 4) h
  change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) ((3 : Fin 4).castSucc) =
    (t + 1) / 3 at h₃
  change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) (Fin.last 4) =
    (t + 1) / 3 at h₄
  simp only [Fin.snoc_castSucc, Fin.init, Fin.snoc_last] at h₃ h₄
  have hl := p.val.property.1 (show (3 : Fin 5) ≤ 4 by decide)
  change p.val.val 3 = (t + 1) / 3 at h₃
  omega

private theorem coeff_stride_three (r t : ℕ) :
    (series r 3).coeff t = if t % 3 = 0 ∧ t / 3 < r then 1 else 0 := by
  classical
  rw [series, finsetSum_coeff]
  simp only [coeff_X_pow]
  split
  · rename_i h
    let j : Fin r := ⟨t / 3, h.2⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show t = j.val * 3 by dsimp [j]; omega)]
    · intro i _ hi
      rw [ite_eq_right]
      intro he
      apply hi
      apply Fin.ext
      change i.val = t / 3
      omega
    · intro hn
      exact (hn (Finset.mem_univ j)).elim
  · rename_i h
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro he
    apply h
    have := i.isLt
    omega

private theorem gauss_low_first_differences (a r t : ℕ) (ht : t ≤ a) :
    (series r 3).coeff t ≤ (gauss (a + 5) 5 * (1 - X)).coeff t := by
  rw [coeff_stride_three, mul_sub, mul_one, coeff_sub]
  cases t with
  | zero =>
    have h : 0 < Fintype.card (RankFiber a 0) :=
      Fintype.card_pos_iff.mpr ⟨tripleCut (Nat.zero_le _) rfl⟩
    rw [gaussian_coeff_card, coeff_mul_X_zero, sub_zero]
    split <;> omega
  | succ t =>
    rw [coeff_mul_X, gaussian_coeff_card, gaussian_coeff_card]
    split
    · rename_i h
      have hc := Fintype.card_lt_of_injective_not_surjective (addLastCut ht)
        (addLastCut_injective ht) (addLastCut_not_surjective ht h.1)
      omega
    · have hc := Fintype.card_le_of_injective (addLastCut ht) (addLastCut_injective ht)
      omega


private theorem total_eq_six_mul_add_nine {n : ℕ} (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    ∃ k, n = 6 * k + 9 := by
  have h₃ : 3 ∣ n := hg ▸ Nat.gcd_dvd_left n 6
  have h₂ : ¬ 2 ∣ n := by
    intro h
    have hd := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [hg] at hd
    omega
  exact ⟨(n - 9) / 6, by omega⟩

/-- Integral divisibility, reflection and the low-rank cut injection reduce residual
positivity to monotonicity of the Gaussian coefficients above the rectangle width
through the lower half of the centered quotient. -/
theorem residual_positive_of_gaussian_first_differences {n : ℕ}
    (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3)
    (hΔ : ∀ t, n - 6 < t → 2 * t ≤ 5 * (n - 6) - 5 →
      0 ≤ (gauss (n - 1) 5 * (1 - X)).coeff t) :
    ResidualQuotientPositive n := by
  obtain ⟨k, rfl⟩ := total_eq_six_mul_add_nine hn hg
  have ha : 6 * k + 9 - 6 = 6 * k + 3 := by omega
  have hG : 6 * k + 9 - 1 = 6 * k + 3 + 5 := by omega
  rw [ha, hG] at hΔ
  unfold ResidualQuotientPositive
  rw [ha, hG, show (6 * k + 3) / 3 + 1 = 2 * k + 2 by omega,
    show 6 * k + 9 + 1 = 6 * k + 3 + 7 by omega]
  apply residual_positive_of_first_differences_aux
  intro t ht
  by_cases hlow : t ≤ 6 * k + 3
  · exact gauss_low_first_differences _ _ _ hlow
  · rw [coeff_stride_three, ite_eq_right (by omega)]
    exact hΔ t (by omega) ht

/-- The corrected Gaussian quotient is integral and coefficientwise nonnegative
for every admissible total of six positive parts. -/
theorem residual_quotient_positive {n : ℕ} (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    ResidualQuotientPositive n := by
  apply residual_positive_of_gaussian_first_differences hn hg
  intro t _ ht
  have h : n - 1 = (n - 6) + 5 := by omega
  rw [h]
  exact PrellbergFiveRowGaussian.gauss_five_first_differences (n - 6) t (by omega)

#print axioms residual_positive_of_gaussian_first_differences
#print axioms residual_quotient_positive

end D5.S3.Combinatorics.Compositions.PrellbergSixPartPositivity
