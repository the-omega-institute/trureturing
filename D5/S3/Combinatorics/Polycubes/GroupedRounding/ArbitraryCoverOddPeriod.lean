/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/ArbitraryCoverOddPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The odd-radius physical floor discrepancy is eventually periodic for every fixed exact cover. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

open Finset Matrix
open scoped Matrix
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift

private def unitRhs {I : Type*} (A : Finset (I → ℤ)) (B : ℕ) : ScoreConstraint A → ℤ
  | .inl (false, some _) => 0
  | j => scoreRhs A B j

private theorem unit_constraints {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (B : ℕ) (x : Option I → ℝ) :
    x ∈ halfspaces (scoreMatrix A) (unitRhs A B) ↔
      |x none| ≤ B ∧ (∀ i, 0 ≤ x (some i) ∧ x (some i) ≤ 1) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i) := by
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have box (s : Bool) (i : Option I) :
      (M *ᵥ x) (.inl (s,i)) = if s then x i else -x i := by
    cases s <;> simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, apply_ite]
  have row (σ : ↥A) : (M *ᵥ x) (.inr σ) = x none - ∑ i, (σ.val i : ℝ) * x (some i) := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_option,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  change (∀ j, (M *ᵥ x) j ≤ (unitRhs A B j : ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · have lower := h (.inl (false, none))
      rw [box] at lower
      simpa [unitRhs, scoreRhs, scoreBound] using neg_le_neg lower
    · have upper := h (.inl (true, none))
      simpa [box, unitRhs, scoreRhs, scoreBound] using upper
    · have lower := h (.inl (false, some i))
      simpa [box, unitRhs] using lower
    · have upper := h (.inl (true, some i))
      simpa [box, unitRhs, scoreRhs, scoreBound] using upper
    · have bound := h (.inr ⟨σ, hσ⟩)
      simpa [row, unitRhs, scoreRhs, sub_nonpos] using bound
  · rintro ⟨obj, enter, below⟩ (⟨s, i⟩ | σ)
    · rw [box]
      cases i with
      | none =>
        obtain ⟨lo, hi⟩ := abs_le.mp obj
        cases s
        · simpa [unitRhs, scoreRhs, scoreBound] using neg_le_neg lo
        · simpa [unitRhs, scoreRhs, scoreBound] using hi
      | some i =>
        cases s <;> simp_all [unitRhs, scoreRhs, scoreBound, (enter i).1, (enter i).2]
    · rw [row]
      simpa [unitRhs, scoreRhs, sub_nonpos] using below σ.val σ.property

private theorem rational_box_witness {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ s : ℤ, 0 ≤ s ∧ ∃ u : I → ℤ,
      (∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ)) ∧
      (∀ σ ∈ A, s ≤ ∑ i, σ i * u i) ∧
      (∀ (n : ℕ) (y : I → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ A, z ≤ ∑ i, (σ i : ℝ) * y i) →
        z ≤ n * Fintype.card I →
        (q : ℝ) * z ≤ n * (s : ℝ)) := by
  classical
  let B := Fintype.card I
  let C := halfspaces (scoreMatrix A) (unitRhs A B)
  have contained : C ⊆ halfspaces (scoreMatrix A) (scoreRhs A B) := by
    intro x hx
    obtain ⟨hobj, hbox, rows⟩ := (unit_constraints A B x).mp hx
    apply (score_constraints A B x).mpr
    refine ⟨fun i => ?_, rows⟩
    cases i with
    | none => exact hobj
    | some i => simpa [scoreBound, abs_of_nonneg (hbox i).1] using (hbox i).2
  have closed : IsClosed C := by
    let bounds (j : ScoreConstraint A) :=
      (LinearMap.proj j).comp (((scoreMatrix A).map (Int.castRingHom ℝ)).mulVecLin)
    have eq : C = ⋂ j : ScoreConstraint A,
        {x | bounds j x ≤ (unitRhs A B j : ℝ)} := by
      ext x
      simp [C, halfspaces, bounds]
    rw [eq]
    exact isClosed_iInter fun j =>
      isClosed_le (LinearMap.continuous_of_finiteDimensional _) continuous_const
  have compact : IsCompact C := (score_polytope A B).1.of_isClosed_subset closed contained
  have nonempty : C.Nonempty := by
    refine ⟨0, (unit_constraints A B 0).mpr ?_⟩
    simp
  obtain ⟨x, hx, optimum, d, hd, v, integer⟩ :=
    rational_max_coordinate _ _ none compact nonempty
  have h := (unit_constraints A B x).mp hx
  have positive : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hreal : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast hdcast
  have s0 : 0 ≤ x none := optimum 0 ((unit_constraints A B 0).mpr (by simp))
  have scaledNonnegative : 0 ≤ (v none : ℝ) := by rw [← integer]; positivity
  refine ⟨d.toNat, by omega, v none, by exact_mod_cast scaledNonnegative,
    fun i => v (some i), ?_, ?_, ?_⟩
  · intro i
    constructor
    · have lower := mul_nonneg positive.le (h.2.1 i).1
      rw [integer] at lower
      exact_mod_cast lower
    · have upper := mul_le_mul_of_nonneg_left (h.2.1 i).2 positive.le
      rw [integer, mul_one, ← hreal] at upper
      exact_mod_cast upper
  · intro σ hσ
    have le := mul_le_mul_of_nonneg_left (h.2.2 σ hσ) positive.le
    rw [integer, Finset.mul_sum] at le
    have coeff (i : I) : (d : ℝ) * ((σ i : ℝ) * x (some i)) = (σ i : ℝ) * v (some i) := by
      rw [mul_left_comm, integer]
    simp only [coeff] at le
    exact_mod_cast le
  · intro n y z box rows upper
    by_cases hz : z ≤ 0
    · have s0 : 0 ≤ x none := optimum 0 ((unit_constraints A B 0).mpr (by simp))
      have v0 : (0 : ℝ) ≤ (v none : ℝ) := by
        rw [← integer]
        positivity
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).trans (by positivity)
    · have hn : 0 < (n : ℝ) := by
        by_contra! hzero
        have : n = 0 := by exact_mod_cast (le_antisymm hzero (by positivity) : (n : ℝ) = 0)
        simp_all
      let Y : Option I → ℝ := fun i => i.elim (z / n) (fun a => y a / n)
      have admissible : Y ∈ C := by
        apply (unit_constraints A B Y).mpr
        refine ⟨?_, fun i => ?_, fun σ hσ => ?_⟩
        · change |z / (n : ℝ)| ≤ (B : ℝ)
          rw [abs_of_nonneg (div_nonneg (le_of_not_ge hz) hn.le), div_le_iff₀ hn]
          simpa [B, mul_comm] using upper
        · refine ⟨div_nonneg (box i).1 hn.le, ?_⟩
          change y i / (n : ℝ) ≤ 1
          rw [div_le_iff₀ hn, one_mul]
          exact (box i).2
        · change z / (n : ℝ) ≤ ∑ i, (σ i : ℝ) * (y i / (n : ℝ))
          simpa [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right (rows σ hσ) hn.le
      have opt : z ≤ x none * n := (div_le_iff₀ hn).mp (optimum Y admissible)
      rw [hreal]
      calc
        (d : ℝ) * z ≤ (d : ℝ) * (x none * n) := mul_le_mul_of_nonneg_left opt positive.le
        _ = (n : ℝ) * v none := by rw [← mul_assoc, integer, mul_comm]



open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OddRadiusOneExceptionEventual

private def rowCoefficients {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ℤ :=
  if i ∈ S then 1 else -1

private theorem row_cone_witness {k : ℕ} (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) :
    ∃ q : ℕ, 0 < q ∧ ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (q : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (q : ℝ) * z ≤ n * (s : ℝ)) := by
  let A := M.image rowCoefficients
  obtain ⟨q, positive, s, sPos, u, box, lower, upper⟩ := rational_box_witness A
  refine ⟨q, positive, s, u, sPos, box, ?_, ?_⟩
  · intro S hS
    simpa [rowCoefficients, signedAxisScore] using lower _ (mem_image_of_mem _ hS)
  · intro n y z allowed bound
    apply upper n y z allowed
    · rintro _ hy
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hy
      simpa [rowCoefficients, signedAxisScore, apply_ite] using bound S hS
    obtain ⟨S, hS⟩ := inhabited
    refine (bound S hS).trans ?_
    unfold signedAxisScore
    calc
      _ ≤ ∑ _ : Fin k, (n : ℝ) := by
        apply sum_le_sum
        intro i _
        by_cases inRow : i ∈ S
        · simpa [inRow] using (allowed i).2
        · simp [inRow]
          linarith [(allowed i).1]
      _ = (n : ℝ) * Fintype.card (Fin k) := by simp [mul_comm]

private theorem signed_add {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k)) (x y : Fin k → R) :
    signedAxisScore S (x + y) = signedAxisScore S x + signedAxisScore S y := by
  simp only [signedAxisScore, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem signed_sub {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k)) (x y : Fin k → R) :
    signedAxisScore S (x - y) = signedAxisScore S x - signedAxisScore S y := by
  simp only [signedAxisScore, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem signed_smul {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin k)) (a : R) (x : Fin k → R) :
    signedAxisScore S (fun i => a * x i) = a * signedAxisScore S x := by
  simp only [signedAxisScore, Finset.mul_sum, mul_left_comm]
  
private theorem signed_cast {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ℤ) :
    ((signedAxisScore S x : ℤ) : ℝ) = signedAxisScore S (fun i => (x i : ℝ)) := by
  simp [signedAxisScore, Int.cast_sum, apply_ite]

private theorem real_interval_scores {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (r : ℕ) :
    (realScores M r rows).Nonempty ∧ BddAbove (realScores M r rows) := by
  constructor
  · refine ⟨-(k : ℝ), (real_score_iff_axis_labels M r rows complete _).mpr ?_⟩
    refine ⟨fun _ => (r % 2 : ℕ), fun _ => ⟨le_rfl, by change ((r % 2 : ℕ) : ℝ) ≤ (r : ℝ); exact_mod_cast Nat.mod_le r 2⟩, ?_⟩
    intro S _
    unfold signedAxisScore
    calc
      -(k : ℝ) = ∑ _ : Fin k, (-1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hr : (r % 2 : ℕ) ≤ 1 := by omega
        have hrR : ((r % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hr
        by_cases h : i ∈ S <;> simp [h] <;> linarith
  · refine ⟨(k : ℝ) * r, fun z hz => ?_⟩
    obtain ⟨x, box, scores⟩ := (real_score_iff_axis_labels M r rows complete _).mp hz
    refine (scores _ (rows 0).property).trans ?_
    unfold signedAxisScore
    calc
      _ ≤ ∑ _ : Fin k, (r : ℝ) := by
        apply sum_le_sum
        intro i _
        have lower : 0 ≤ x i := (by positivity : (0 : ℝ) ≤ ((r % 2 : ℕ) : ℝ)).trans (box i).1
        by_cases h : i ∈ (rows 0).val
        · simpa [h] using (box i).2
        · simp [h]
          linarith
      _ = _ := by simp

private theorem real_score_shift {k m : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (n q : ℕ) (u : Fin k → ℤ) (s : ℤ)
    (box : ∀ i, 0 ≤ u i ∧ u i ≤ q) (score : ∀ S ∈ M, s ≤ signedAxisScore S u) :
    sSup (realScores M (2*n+1) rows) + 2*(s : ℝ) ≤ sSup (realScores M (2*(n+q)+1) rows) := by
  have left := real_interval_scores M rows complete (2*n+1)
  have right := real_interval_scores M rows complete (2*(n+q)+1)
  rw [← le_sub_iff_add_le]
  apply csSup_le left.1
  intro z hz
  rw [le_sub_iff_add_le]
  apply le_csSup right.2
  obtain ⟨x, fit, proves⟩ := (real_score_iff_axis_labels M (2*n+1) rows complete _).mp hz
  refine (real_score_iff_axis_labels M (2*(n+q)+1) rows complete _).mpr
    ⟨x + (fun i => 2*(u i : ℝ)), fun i => ?_, fun S hS => ?_⟩
  · have lo := (fit i).1
    have hi := (fit i).2
    have low : 0 ≤ (u i : ℝ) := by exact_mod_cast (box i).1
    have high : (u i : ℝ) ≤ (q : ℝ) := by exact_mod_cast (box i).2
    have p (a : ℕ) : (2*a+1)%2=1 := by omega
    simp only [Pi.add_apply, p, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at lo hi ⊢
    constructor <;> linarith
  · rw [signed_add, signed_smul, ← signed_cast]
    have bound : (s : ℝ) ≤ ((signedAxisScore S u : ℤ) : ℝ) := by exact_mod_cast score S hS
    linarith [proves S hS]



private theorem grid_score_exists {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n : ℕ) :
    ∃ G, groupedBest M (2*n+1) rows = some G := by
  have rOdd : (2*n+1)%2=1 := by omega
  have lower := grouped_grid_score_of_axis_labels M (2*n+1) rows complete (-(k : ℤ)) (fun _ => 1)
  apply Exists.imp (fun _ h => h.1) (lower (fun _ => by rw [rOdd]; simp [parityOK]) ?_)
  intro S _
  unfold signedAxisScore
  calc
    -(k : ℤ) = ∑ _ : Fin k, (-1 : ℤ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ S <;> simp [h]

private theorem grid_score_shift {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n q : ℕ)
    (u : Fin k → ℤ) (s : ℤ) (box : ∀ i, 0 ≤ u i ∧ u i ≤ q)
    (score : ∀ S ∈ M, s ≤ signedAxisScore S u) :
    (groupedBest M (2*n+1) rows).getD 0 + 2*s ≤ (groupedBest M (2*(n+q)+1) rows).getD 0 := by
  obtain ⟨G, hG⟩ := grid_score_exists M rows complete n
  rw [hG]
  obtain ⟨y, fit, good⟩ := (groupedBest_correct M (2*n+1) rows complete G).mp ⟨G, hG, le_rfl⟩
  let shift (W : Finset (Finset (Fin k))) := 2 * ∑ i ∈ axesAt M W, u i
  have atLeast : achieves (groupedBest M (2*(n+q)+1) rows) (G + 2*s) := by
    apply (groupedBest_correct _ _ _ complete _).mpr
    refine ⟨fun W => y W + shift W, fun W hW => ?_, fun S hS => ?_⟩
    · have p (j : ℕ) : (2*j+1)%2=1 := by omega
      have goodBox := fit W hW
      simp only [low, high, p, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at goodBox ⊢
      have nonneg : 0 ≤ ∑ i ∈ axesAt M W, u i := sum_nonneg fun i _ => (box i).1
      have upper : ∑ i ∈ axesAt M W, u i ≤ (axesAt M W).card * (q : ℤ) := by
        simpa using (sum_le_sum (s := axesAt M W) fun i _ => (box i).2)
      have cap : ((axesAt M W).card : ℤ) * (2 * ((n : ℤ) + q) + 1) =
          (axesAt M W).card * (2 * (n : ℤ) + 1) + 2 * ((axesAt M W).card * (q : ℤ)) := by ring
      rw [cap]
      dsimp only [shift]
      omega
    · let sign (W : Finset (Finset (Fin k))) : ℤ := if S ∈ W then 1 else -1
      change G + 2*s ≤ ∑ W ∈ groups M, sign W * (y W + shift W)
      have row : signedAxisScore S u = ∑ W ∈ groups M, sign W * ∑ i ∈ axesAt M W, u i :=
        axis_score_by_groups M S hS u
      have moved : ∑ W ∈ groups M, sign W * shift W = 2 * signedAxisScore S u := by
        rw [row, mul_sum]
        apply sum_congr rfl
        intro W _
        unfold shift
        ring
      simp only [mul_add, Finset.sum_add_distrib]
      rw [moved]
      have bound := score S hS
      exact add_le_add (good S hS) (by omega : 2*s ≤ 2 * signedAxisScore S u)
  obtain ⟨H, hH, le⟩ := atLeast
  simpa [hH] using le

private theorem real_score_upper {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (complete : Function.Surjective rows) (q : ℕ) (qPos : 0 < q)
    (s : ℤ) (upper : ∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ S ∈ M, z ≤ signedAxisScore S y) →
        (q : ℝ) * z ≤ n * (s : ℝ)) (n : ℕ) :
    (q : ℝ) * (sSup (realScores M (2*n+1) rows) - k) ≤ 2*(n : ℝ)*s := by
  have posR : 0 < (q : ℝ) := by exact_mod_cast qPos
  have all : ∀ z ∈ realScores M (2*n+1) rows, z ≤ k + (2*(n : ℝ)*s)/(q : ℝ) := by
    intro z hz
    obtain ⟨x, fit, rowsBound⟩ := (real_score_iff_axis_labels M (2*n+1) rows complete z).mp hz
    let y (i : Fin k) := (x i - 1)/2
    have bounds (i : Fin k) : 0 ≤ y i ∧ y i ≤ n := by
      have odd : (2*n+1)%2=1 := by omega
      have f := fit i
      simp only [odd, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at f
      dsimp [y]
      constructor <;> linarith
    have score (A : Finset (Fin k)) (hA : A ∈ M) :
        (z - (k : ℝ))/2 ≤ signedAxisScore A y := by
      have offset : signedAxisScore A (fun _ => (1 : ℝ)) ≤ (k : ℝ) := by
        unfold signedAxisScore
        calc
          _ ≤ ∑ _ : Fin k, (1 : ℝ) := by
            apply sum_le_sum
            intro i _
            by_cases h : i ∈ A <;> simp [h]
          _ = _ := by simp
      let shifted : Fin k → ℝ := x - (fun _ => 1)
      have read : y = (fun i => (1/2 : ℝ) * shifted i) := by
        funext i
        simp only [y, shifted, Pi.sub_apply]
        ring
      rw [read, signed_smul]
      unfold shifted
      rw [signed_sub]
      linarith [rowsBound A hA]
    have bound := upper n y ((z - (k : ℝ))/2) bounds score
    rw [← sub_le_iff_le_add', le_div_iff₀ posR]
    nlinarith only [bound]
  have sup := csSup_le (real_interval_scores M rows complete (2*n+1)).1 all
  have bound : sSup (realScores M (2*n+1) rows) - k ≤ (2*(n : ℝ)*s)/(q : ℝ) := by linarith
  rw [le_div_iff₀ posR] at bound
  simpa [mul_comm] using bound



theorem floor_gap_eventual_odd_period {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℕ, ∀ n ≥ K,
      floorGap M rows (2*(n+q)+1) = floorGap M rows (2*n+1) := by
  obtain ⟨q, qPos, s, u, _, box, rowBound, upper⟩ :=
    row_cone_witness M ⟨(rows 0).val, (rows 0).property⟩
  let realValue (n : ℕ) := sSup (realScores M (2*n+1) rows)
  let gridValue (n : ℕ) := (groupedBest M (2*n+1) rows).getD 0
  let realShifted (n : ℕ) := ⌊realValue n⌋ - (k : ℤ)
  let gridShifted (n : ℕ) := gridValue n - (k : ℤ)
  have qNonneg : 0 ≤ (q : ℝ) := by positivity
  have realUpper (n : ℕ) : (q : ℤ) * realShifted n ≤ (n : ℤ) * (2*s) := by
    have le := Int.floor_le (realValue n)
    have transit := (mul_le_mul_of_nonneg_left (sub_le_sub_right le (k : ℝ)) qNonneg).trans
      (real_score_upper M rows complete q qPos s upper n)
    have casted : (q : ℝ) * (realShifted n : ℝ) ≤ (n : ℝ) * ((2*s : ℤ) : ℝ) := by
      push_cast [realShifted]
      convert transit using 1; ring
    exact_mod_cast casted
  have gridUpper (n : ℕ) : (q : ℤ) * gridShifted n ≤ (n : ℤ) * (2*s) := by
    obtain ⟨G, hG⟩ := grid_score_exists M rows complete n
    have grid_le : (gridValue n : ℝ) ≤ realValue n := by
      have feasible := grid_threshold_real M rows (2*n+1) complete G ⟨G, hG, le_rfl⟩
      have upperR := (real_interval_scores M rows complete (2*n+1)).2
      simpa only [realValue, gridValue, hG, Option.getD] using le_csSup upperR feasible
    have integer_le : gridValue n ≤ ⌊realValue n⌋ := Int.le_floor.mpr grid_le
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right integer_le (k : ℤ)) (by positivity)).trans
      (realUpper n)
  have realAdvance (n : ℕ) : realShifted n + 2*s ≤ realShifted (n+q) := by
    have shift := real_score_shift M rows complete n q u s box rowBound
    have intShift : ⌊realValue n⌋ + 2*s ≤ ⌊realValue (n+q)⌋ := by
      rw [← Int.floor_add_intCast]
      apply Int.floor_mono
      simpa [realValue] using shift
    dsimp only [realShifted]
    omega
  have gridAdvance (n : ℕ) : gridShifted n + 2*s ≤ gridShifted (n+q) := by
    have shift := grid_score_shift M rows complete n q u s box rowBound
    dsimp only [gridShifted, gridValue]
    omega
  obtain ⟨Kr, nextR⟩ := eventual_integer_increment realShifted q (2*s) qPos realUpper realAdvance
  obtain ⟨Kg, nextG⟩ := eventual_integer_increment gridShifted q (2*s) qPos gridUpper gridAdvance
  refine ⟨q, qPos, max Kr Kg, fun n hn => ?_⟩
  have score (p : ℕ) : floorGap M rows (2*p+1) = (realShifted p - gridShifted p)/2 := by
    change ⌊(realValue p - (gridValue p : ℝ)) / (2 : ℝ)⌋ = _
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Int.floor_div_natCast,
      Int.floor_sub_intCast]
    congr 1
    dsimp [realShifted, gridShifted]
    ring
  rw [score, score, nextR n ((le_max_left _ _).trans hn), nextG n ((le_max_right _ _).trans hn)]
  congr 1
  ring



open CooperativeFillTime ConvexFillRate FillTimePeriodicity
open OddBoundaryCapacity OrderedFillProbe
open FiniteOddRadiusOnset.ExactCoverReadout


theorem physical_gap_eventual_odd_period {d k m : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))) (rows : Fin (m+1) → ↥M)
    (reachable : (feasibleVectors L R D).Nonempty) (distance : k ≤ D)
    (cover : ExactCover L R D e M) (complete : Function.Surjective rows) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℕ,
      ∀ n ≥ K, ∀ first next,
        IsLeast {t | AttainableBy L R (2*n+1+1) D t} first →
        IsLeast {t | AttainableBy L R (2*(n+q)+1+1) D t} next →
        physicalGap D M rows (2*(n+q)+1) next = physicalGap D M rows (2*n+1) first := by
  obtain ⟨q, positive, K, repeats⟩ := floor_gap_eventual_odd_period M rows complete
  refine ⟨q, positive, K, fun n hn first next hFirst hNext => ?_⟩
  rw [physicalGap_eq_floorGap L R D e reachable distance M rows complete cover _ _ hNext,
    physicalGap_eq_floorGap L R D e reachable distance M rows complete cover _ _ hFirst]
  exact repeats n hn


end D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
