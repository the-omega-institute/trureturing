/- GID: D5/S3/Combinatorics/Polycubes/ComplementaryMarginOnset
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ComplementaryMarginOnset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One complementary margin family has an exact odd score and unbounded first widths. -/
import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

private def left (m : ℕ) : Fin (m+1) → ℕ := fun _ => 1
private def right (m : ℕ) : Fin (m+1) → ℕ := Fin.cons (m+1) (fun _ => 2)

private theorem axes (m : ℕ) : bilateralAxes (left m) (right m) = Finset.univ := by
  ext i
  have hi : 0 < right m i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [right]
  simp [bilateralAxes, left, hi]

private theorem feasible_iff {m : ℕ} (σ : Fin (m+1) → Bool) :
    feasible (left m) (right m) (2*m+1) σ ↔ σ 0 = true ∨ ∀ i : Fin m, σ i.succ = true := by
  classical
  simp only [feasible, orientedCapacity, axes, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp only [left, right, Fin.cons_zero, Fin.cons_succ]
  let P := Finset.univ.filter (fun i : Fin m => σ i.succ = true)
  have hs : (∑ i : Fin m, if σ i.succ then (2:ℕ) else 1) = m + P.card := by
    have he : (fun i : Fin m => if σ i.succ then (2:ℕ) else 1) =
        fun i => 1 + if σ i.succ then 1 else 0 := by
      funext i
      by_cases hi : σ i.succ = true <;> simp [hi]
    rw [he, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [P]
  rw [hs]
  by_cases h : σ 0 = true
  · simp only [h, ite_true, true_or, iff_true]
    omega
  · have hfalse : σ 0 = false := Bool.eq_false_iff.mpr h
    simp only [hfalse, Bool.false_eq_true, ite_false, false_or]
    constructor
    · intro hbound i
      have hcard : (Finset.univ : Finset (Fin m)).card ≤ P.card := by simp; omega
      have hP : P = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
      exact (Finset.mem_filter.mp (hP.symm ▸ Finset.mem_univ i : i ∈ P)).2
    · intro hall
      have hP : P = Finset.univ := by ext i; simp [P, hall i]
      simp [hP]
      omega

private theorem complementary (m : ℕ) : Complementary (left m) (right m) (2*m+1) := by
  let σ : Fin (m+1) → Bool := Fin.cons true (fun _ => false)
  exact ⟨σ, (feasible_iff σ).2 (Or.inl rfl), (feasible_iff _).2 (Or.inr fun _ => rfl)⟩

private def score {m : ℕ} (z : ℤ) (y : Fin m → ℤ) : ℤ :=
  min (z - ∑ i, |y i|) (-z + ∑ i, y i)

private def deficit (m : ℕ) (r : ℤ) : ℤ := max ((m : ℤ) - r) (1 - (m : ℤ) % 2)

private theorem odd_score_bound {m : ℕ} {r z : ℤ} (y : Fin m → ℤ)
    (hz : Odd z) (hzr : z ≤ r) (hy : ∀ i, Odd (y i)) : score z y ≤ -deficit m r := by
  have hyone (i : Fin m) : 1 ≤ |y i| := by
    obtain ⟨a, ha⟩ := hy i
    rw [abs_eq_max_neg]
    omega
  have hsum : (m : ℤ) ≤ ∑ i, |y i| := by
    calc
      (m : ℤ) = ∑ _i : Fin m, (1 : ℤ) := by simp
      _ ≤ ∑ i, |y i| := Finset.sum_le_sum fun i _ => hyone i
  have hsumle : (∑ i, y i) ≤ ∑ i, |y i| := Finset.sum_le_sum fun i _ => le_abs_self _
  have haux : score z y ≤ z - ∑ i, |y i| := min_le_left _ _
  have haux' : score z y ≤ -z + ∑ i, y i := min_le_right _ _
  have hparity : (∑ i, y i) % 2 = (m : ℤ) % 2 := by
    choose c hc using hy
    simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  obtain ⟨a, ha⟩ := hz
  unfold deficit
  omega

private theorem odd_score_attained {m : ℕ} {r : ℤ} (hm : 0 < m) (hr : Odd r) (hrpos : 1 ≤ r) :
    ∃ z : ℤ, Odd z ∧ |z| ≤ r ∧ score z (fun _ : Fin m => 1) = -deficit m r := by
  let M := (m : ℤ) - (1 - (m : ℤ) % 2)
  have hM : Odd M := by
    refine ⟨((m : ℤ)-1)/2, ?_⟩
    dsimp [M]
    omega
  have hMp : 1 ≤ M := by
    dsimp [M]
    have h := (show (0 : ℤ) < m by exact_mod_cast hm)
    omega
  refine ⟨min r M, ?_, ?_, ?_⟩
  · rcases le_total r M with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rw [abs_of_nonneg (le_min (by omega) (by omega))]
    exact min_le_left _ _
  · have hMle : M ≤ (m : ℤ) := by dsimp [M]; omega
    have hmin : min r M ≤ (m : ℤ) := (min_le_right _ _).trans hMle
    simp only [score, abs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    unfold deficit
    dsimp [M] at *
    omega

private theorem score_through_feasible_signs {m : ℕ} (z : ℤ) (y : Fin m → ℤ) :
    let sign : Bool → ℤ := fun b => if b then 1 else -1
    (∀ σ : Fin (m+1) → Bool, feasible (left m) (right m) (2*m+1) σ →
      score z y ≤ sign (σ 0) * z + ∑ i : Fin m, sign (σ i.succ) * y i) ∧
    ∃ σ : Fin (m+1) → Bool, feasible (left m) (right m) (2*m+1) σ ∧
      score z y = sign (σ 0) * z + ∑ i : Fin m, sign (σ i.succ) * y i := by
  let sign : Bool → ℤ := fun b => if b then 1 else -1
  have hpos (σ : Fin (m+1) → Bool) (hσ : σ 0 = true) :
      z - (∑ i, |y i|) ≤ sign (σ 0) * z + ∑ i : Fin m, sign (σ i.succ) * y i := by
    simp only [sign, hσ, ite_true, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add le_rfl ?_
    apply Finset.sum_le_sum
    intro i _
    cases σ i.succ
    · simp
      exact le_abs_self _
    · simp
      exact neg_abs_le _
  have hneg (σ : Fin (m+1) → Bool) (hf : σ 0 = false) (hσ : ∀ i : Fin m, σ i.succ = true) :
      -z + ∑ i, y i = sign (σ 0) * z + ∑ i : Fin m, sign (σ i.succ) * y i := by
    simp [sign, hf, hσ]
  constructor
  · intro σ hf
    by_cases hs : σ 0 = true
    · exact (min_le_left _ _).trans (hpos σ hs)
    · have hfalse := Bool.eq_false_iff.mpr hs
      have hall := (feasible_iff σ).1 hf |>.resolve_left hs
      exact (min_le_right _ _).trans_eq (hneg σ hfalse hall)
  · by_cases h : z - ∑ i, |y i| ≤ -z + ∑ i, y i
    · let σ : Fin (m+1) → Bool := Fin.cons true (fun i : Fin m => decide (y i < 0))
      refine ⟨σ, (feasible_iff σ).2 (Or.inl rfl), ?_⟩
      have he (i : Fin m) : sign (σ i.succ) * y i = -|y i| := by
        by_cases hi : y i < 0
        · simp [sign, σ, hi, abs_of_neg hi]
        · simp [sign, σ, hi, abs_of_nonneg (le_of_not_gt hi)]
      change score z y = sign (σ 0) * z + ∑ i : Fin m, sign (σ i.succ) * y i
      have hz : sign (σ 0) = 1 := rfl
      rw [score, min_eq_left h, hz, one_mul]
      simp only [he, Finset.sum_neg_distrib, sub_eq_add_neg]
    · let σ : Fin (m+1) → Bool := Fin.cons false (fun _ => true)
      exact ⟨σ, (feasible_iff σ).2 (Or.inr fun _ => rfl),
        (min_eq_right (le_of_not_ge h)).trans (hneg σ rfl fun _ => rfl)⟩

private def axisEquiv (m : ℕ) : Axis (left m) (right m) ≃ Fin (m+1) where
  toFun := Subtype.val
  invFun i := ⟨i, by simp [axes]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem actual_probe_score {m r : ℕ}
    (hA : (signFamily (left m) (right m) (2*m+1)).Nonempty)
    (t : Axis (left m) (right m) → Fin (r+1)) :
    let y (i : Fin (m+1)) : ℤ := r - 2 * (t ((axisEquiv m).symm i)).val
    probeMin (signFamily (left m) (right m) (2*m+1)) hA t =
      score (y 0) (fun i : Fin m => y i.succ) := by
  classical
  let y (i : Fin (m+1)) : ℤ := r - 2 * (t ((axisEquiv m).symm i)).val
  let sign : Bool → ℤ := fun b => if b then 1 else -1
  have he (σ : Fin (m+1) → Bool) :
      probeDot t (reversedSign (left m) (right m) σ) =
        sign (σ 0) * y 0 + ∑ i : Fin m, sign (σ i.succ) * y i.succ := by
    unfold probeDot
    rw [← Fin.sum_univ_succ (fun i : Fin (m+1) => sign (σ i) * y i)]
    apply Fintype.sum_equiv (axisEquiv m)
    intro i
    change (if σ i.val then (-1 : ℤ) else 1) * (2 * (t i).val - (r : ℤ)) =
      sign (σ i.val) * ((r : ℤ) - 2 * (t i).val)
    cases σ i.val <;> simp [sign]
  obtain ⟨hLower, σ, hσ, hs⟩ := score_through_feasible_signs (y 0) (fun i : Fin m => y i.succ)
  refine le_antisymm ?_ ?_
  · have hm : reversedSign (left m) (right m) σ ∈ signFamily (left m) (right m) (2*m+1) :=
      mem_signFamily.mpr ⟨σ, hσ, rfl⟩
    exact (probeMin_le_dot _ hA t hm).trans_eq ((he σ).trans hs.symm)
  · obtain ⟨u, hu, hv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t)))
    obtain ⟨τ, hτ, rfl⟩ := mem_signFamily.mp hu
    change probeDot t (reversedSign (left m) (right m) τ) = probeMin _ hA t at hv
    rw [← hv, he]
    exact hLower τ hτ

private theorem odd_grid_value {m r : ℕ} (hm : 0 < m) (hr : Odd r)
    (hA : (signFamily (left m) (right m) (2*m+1)).Nonempty) :
    gridLevel (signFamily (left m) (right m) (2*m+1)) hA r = -deficit m r := by
  classical
  let A := signFamily (left m) (right m) (2*m+1)
  have hrZ : Odd (r : ℤ) := by exact_mod_cast hr
  have hrpos : 0 < r := by obtain ⟨j,hj⟩ := hr; omega
  have upper (t : Axis (left m) (right m) → Fin (r+1)) :
      probeMin A hA t ≤ -deficit m r := by
    rw [actual_probe_score hA t]
    have hodd (i : Fin (m+1)) : Odd ((r : ℤ) - 2 * (t ((axisEquiv m).symm i)).val) := by
      obtain ⟨j,hj⟩ := hrZ
      refine ⟨j - (t ((axisEquiv m).symm i)).val, ?_⟩
      omega
    refine odd_score_bound _ (hodd 0) ?_ (fun i => hodd i.succ)
    change (r : ℤ) - 2 * (t ((axisEquiv m).symm 0)).val ≤ r
    omega
  have hmax := Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r)))
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmax
  change probeMin A hA t = gridLevel A hA r at ht
  refine le_antisymm (ht ▸ upper t) ?_
  obtain ⟨z, hz, hzb, hscore⟩ := odd_score_attained hm hrZ (by exact_mod_cast hrpos)
  let y : Fin (m+1) → ℤ := Fin.cons z (fun _ => 1)
  have hy (i : Fin (m+1)) : Odd (y i) := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa [y] using hz
    · simp [y]
  have hyb (i : Fin (m+1)) : |y i| ≤ (r : ℤ) := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa [y] using hzb
    · simpa [y] using (show (1 : ℤ) ≤ r by exact_mod_cast hrpos)
  obtain ⟨u, hu⟩ := exists_parity_probe r (fun i : Axis (left m) (right m) => -y i.val)
    (fun i => by simpa using hyb i.val)
    (fun i => by
      exact (hy i.val).neg.add_odd hrZ)
  have he (i : Fin (m+1)) :
      (r : ℤ) - 2 * (u ((axisEquiv m).symm i)).val = y i := by
    have h := hu ((axisEquiv m).symm i)
    change -y i = 2 * (u ((axisEquiv m).symm i)).val - (r : ℤ) at h
    omega
  have hmin := Finset.le_max' (Finset.univ.image (probeMin A hA (r := r))) (probeMin A hA u)
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  change probeMin A hA u ≤ gridLevel A hA r at hmin
  rw [actual_probe_score hA u] at hmin
  simp only [he, y, Fin.cons_zero, Fin.cons_succ] at hmin
  exact hscore ▸ hmin

private def firstWidth (m : ℕ) : ℕ := m - (1 - m%2)

/-- In the family with right margins (m + 1, 2, …, 2), the exact odd-grid deficit
determines the least shift and first width by the parity of m. -/
theorem explicit_family_profile {m : ℕ} (hm : 0 < m) :
    let L := left m
    let U := right m
    let D := 2*m+1
    let k := m+1
    let A := signFamily L U D
    let p := if Odd m then 1 else 2
    ∃ hA : A.Nonempty, ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy L U w D (N w) ∧
        ∀ n, AttainableBy L U w D n → N w ≤ n) ∧
      (∀ r : ℕ, gridLevel A hA r = if Even r then 0 else -deficit m r) ∧
      (∀ r : ℕ, 2*(N (r+1) : ℤ) =
        2*(r+1)*D-(k : ℤ)*r+(if Even r then 0 else -deficit m r)) ∧
      ∀ s B a, 0 < s → 0 < B →
        ((∀ b ≥ B, N (b+s) = N b+a) ↔ p ∣ s ∧ firstWidth m ≤ B ∧ 2*a = (2*D-k)*s) := by
  classical
  let L := left m
  let U := right m
  let D := 2*m+1
  let k := m+1
  let A := signFamily L U D
  let p := if Odd m then 1 else 2
  let K := firstWidth m
  have hk : (bilateralAxes L U).card = k := by simp [L, U, k, axes]
  have hkD : (bilateralAxes L U).card ≤ D := by rw [hk]; dsimp [k, D]; omega
  obtain ⟨hA, N, R, q, hN, hTick, hEven, hR, hq, hOdd, hCone, hClass⟩ :=
    complementary_fill_shift_classifier L U D hkD (complementary m)
  have hKZ : (K : ℤ) = (m : ℤ) - (1 - (m : ℤ)%2) := by
    dsimp [K, firstWidth]
    have ha : 1 - m%2 ≤ m := by omega
    have hb : m%2 ≤ 1 := by omega
    rw [Nat.cast_sub ha, Nat.cast_sub hb]
    push_cast
    simp
  have hKOdd : Odd K := by
    refine ⟨(K-1)/2, ?_⟩
    dsimp [K, firstWidth]
    omega
  have hoddScore (r : ℕ) (hr : Odd r) :
      gridLevel A hA r = -deficit m r := odd_grid_value hm hr hA
  have hKScore : gridLevel A hA K = - (1 - (m : ℤ)%2) := by
    rw [hoddScore _ hKOdd]
    unfold deficit
    rw [hKZ]
    omega
  have hReq : R = K := by
    have hbest := (hOdd K hKOdd).1
    have hval : gridLevel A hA R = gridLevel A hA K := by
      rw [hoddScore R hR, hKScore] at hbest ⊢
      unfold deficit at *
      omega
    have hRK := (hOdd K hKOdd).2.1 hval.symm
    have hKR : K ≤ R := by
      rw [hoddScore _ hR, hKScore] at hval
      unfold deficit at hval
      omega
    exact le_antisymm hRK hKR
  have hprofile (r : ℕ) :
      gridLevel A hA r = if Even r then 0 else -deficit m r := by
    by_cases h : Even r
    · rw [ite_eq_left h]
      exact hEven r h
    · simp [h, hoddScore r (Nat.not_even_iff_odd.mp h)]
  have hidentity (r : ℕ) : 2*(N (r+1) : ℤ) =
      2*(r+1)*D-(k : ℤ)*r+(if Even r then 0 else -deficit m r) := by
    have hh := hTick r
    change 2 * (N (r+1) : ℤ) = 2*(r+1)*D-((bilateralAxes L U).card : ℤ)*r+gridLevel A hA r at hh
    rw [hk, hprofile] at hh
    exact hh
  have hOpp : ∃ σ ∈ A, -σ ∈ A := by
    obtain ⟨τ, hτ, hτ'⟩ := complementary m
    let σ := reversedSign L U τ
    have hv : reversedSign L U (opposite τ) = -σ := by
      ext i
      change (if !(τ i.val) then (-1 : ℤ) else 1) = -(if τ i.val then -1 else 1)
      cases τ i.val <;> decide
    refine ⟨σ, mem_signFamily.mpr ⟨τ, hτ, rfl⟩, ?_⟩
    rw [← hv]
    exact mem_signFamily.mpr ⟨opposite τ, hτ', rfl⟩
  have hqOne : q = 1 ↔ Odd m := by
    rw [hCone, ← odd_grid_zero_iff A hA hOpp]
    constructor
    · rintro ⟨r, hr, hz⟩
      rw [hoddScore r hr] at hz
      unfold deficit at hz
      refine ⟨m/2, ?_⟩
      omega
    · intro ho
      refine ⟨K, hKOdd, ?_⟩
      rw [hKScore]
      obtain ⟨j,hj⟩ := ho
      omega
  have hqeq : q = p := by
    rcases hq with hq | hq
    · simp [p, hq, hqOne.1 hq]
    · have hn : ¬ Odd m := fun h => (by decide : (2 : ℕ) ≠ 1) (hq ▸ hqOne.2 h)
      simp [p, hq, hn]
  refine ⟨hA, N, hN, hprofile, hidentity, ?_⟩
  intro s B a hs hB
  simpa only [hqeq, hReq, hk, K] using hClass s B a hs hB

end D5.S3.Combinatorics.Polycubes.ComplementaryMarginOnset
