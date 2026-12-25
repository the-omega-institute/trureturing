/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationInverse
   mirror-E: none(waiver:literal-fixed-excess-mark-inversion)
   anchors: []
   utility: none
   digest: Exact physical fixed-excess subset inverse and conditional inverse second moments. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open scoped BigOperators Matrix

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open ActualDiamondDecoder Polynomial
noncomputable section

/-- The interval property of the physical likelihood's feasible masks.
This is the explicit positivity criterion needed by inclusion inversion,
not a presupposed inverse or an abstract noise channel. -/
private def IntervalPositive {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) : Prop :=
  ∀ (T S : Cols R δ) (B : Finset (Fin (n+2))),
    T.val ⊆ B → B ⊆ S.val → 0 < positiveCoeff B.card δ

private theorem totalCoeff_step_pos (d δ : ℕ) (h : 0 < totalCoeff d δ) :
    0 < totalCoeff (d+1) δ := by
  unfold totalCoeff at h ⊢
  rw [pow_succ,Polynomial.coeff_mul]
  have hz : (noncapPoly false).coeff 0 = 14 := by
    norm_num [noncapPoly]
  have hm : (δ,0) ∈ Finset.antidiagonal δ := by simp
  have hle := Finset.single_le_sum
    (f := fun x : ℕ×ℕ => ((noncapPoly false)^d).coeff x.1 * (noncapPoly false).coeff x.2)
    (fun _ _ => Nat.zero_le _) hm
  exact lt_of_lt_of_le (Nat.mul_pos h (by rw [hz]; decide)) hle

private theorem totalCoeff_pos_mono (a b δ : ℕ) (hab : a≤b)
    (h : 0<totalCoeff a δ) : 0<totalCoeff b δ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.add_assoc] using totalCoeff_step_pos (a+k) δ (ih (by omega))

private theorem interval_of_support {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hSupport : ∀ S : Cols R δ, 0<positiveCoeff S.val.card δ) :
    IntervalPositive R δ := by
  intro T S B hTB hBS
  have hd := Finset.disjoint_of_subset_right hBS S.property.1
  have hp := totalCoeff_pos_mono T.val.card B.card δ (Finset.card_le_card hTB) T.property.2
  exact hSupport ⟨B,hd,hp⟩

/-- Candidate signed inverse of the literal fixed-excess support matrix.
The raw flag polynomial has constant 14, not rounded probabilities. -/
def signedInverse {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :
    Matrix (Cols R δ) (Rows R δ) ℚ :=
  fun T B => if T.val ⊆ B.val then
    (-1 : ℚ)^(B.val.card-T.val.card) * (14 : ℚ)^(B.val.card-T.val.card) *
      (totalCoeff T.val.card δ : ℚ) / (positiveCoeff B.val.card δ : ℚ)
  else 0

private def intervalRows {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (T S : Cols R δ) : Finset (Rows R δ) :=
  Finset.univ.filter fun B => T.val ⊆ B.val ∧ B.val ⊆ S.val

private theorem interval_sum {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hI : IntervalPositive R δ) (T S : Cols R δ)
    (hTS : T.val ⊆ S.val) (f : ℕ → ℚ) :
    (∑ B ∈ intervalRows R δ T S, f (B.val.card-T.val.card)) =
      ∑ C ∈ (S.val \ T.val).powerset, f C.card := by
  classical
  have hb (B : Rows R δ) (hB : B ∈ intervalRows R δ T S) :
      T.val ⊆ B.val ∧ B.val ⊆ S.val := (Finset.mem_filter.mp hB).2
  apply Finset.sum_bij (fun B _ => B.val \ T.val)
  · intro B hB
    rw [Finset.mem_powerset]
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiB,hiT⟩
    exact Finset.mem_sdiff.mpr ⟨(hb B hB).2 hiB,hiT⟩
  · intro B hB C hC h
    apply Subtype.ext
    ext i
    have htB := (hb B hB).1
    have htC := (hb C hC).1
    by_cases hi : i ∈ T.val
    · exact iff_of_true (htB hi) (htC hi)
    · have he : i ∈ B.val \ T.val ↔ i ∈ C.val \ T.val := by rw [h]
      simpa [hi] using he
  · intro C hC
    have hCsub := Finset.mem_powerset.mp hC
    have hU : T.val ∪ C ⊆ S.val := by
      intro i hi
      rcases Finset.mem_union.mp hi with hT|hC'
      · exact hTS hT
      · exact (Finset.mem_sdiff.mp (hCsub hC')).1
    have hTU : T.val ⊆ T.val ∪ C := Finset.subset_union_left
    have hDis : Disjoint R (T.val ∪ C) :=
      Finset.disjoint_of_subset_right hU S.property.1
    let B : Rows R δ := ⟨T.val ∪ C,hDis,hI T S _ hTU hU⟩
    refine ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTU,hU⟩,?_⟩
    change (T.val ∪ C) \ T.val = C
    ext i
    constructor
    · intro hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiU,hn⟩
      rcases Finset.mem_union.mp hiU with hiT|hiC
      · exact False.elim (hn hiT)
      · exact hiC
    · intro hiC
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hiC),
        (Finset.mem_sdiff.mp (hCsub hiC)).2⟩
  · intro B hB
    rw [Finset.card_sdiff_of_subset (hb B hB).1]

private theorem alternating_interval {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hI : IntervalPositive R δ) (T S : Cols R δ)
    (hTS : T.val ⊆ S.val) :
    (∑ B ∈ intervalRows R δ T S, (-1 : ℚ)^(B.val.card-T.val.card)) =
      if T = S then 1 else 0 := by
  classical
  rw [interval_sum R δ hI T S hTS (fun k => (-1:ℚ)^k)]
  have hi := @Finset.sum_powerset_neg_one_pow_card (Fin (n+2)) _ (S.val \ T.val)
  have hq : (∑ C ∈ (S.val \ T.val).powerset, (-1:ℚ)^C.card) =
      (if S.val \ T.val = ∅ then 1 else 0) := by
    exact_mod_cast hi
  rw [hq]
  have he : S.val \ T.val = ∅ ↔ T = S := by
    constructor
    · intro h
      apply Subtype.ext
      apply Finset.Subset.antisymm hTS
      intro i hi
      by_contra hn
      have hm := Finset.mem_sdiff.mpr ⟨hi,hn⟩
      rw [h] at hm
      exact Finset.notMem_empty _ hm
    · intro h
      subst S
      simp
  simp only [he]

private theorem inverse_mul_entry {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2 ≤ R.card) (T S : Cols R δ) (B : Rows R δ) :
    signedInverse R δ T B * actualMatrix R δ B S =
      if T.val⊆B.val ∧ B.val⊆S.val then
        (14:ℚ)^(S.val.card-T.val.card) *
          (totalCoeff T.val.card δ:ℚ)/(totalCoeff S.val.card δ:ℚ) *
          (-1:ℚ)^(B.val.card-T.val.card)
      else 0 := by
  rw [actual_matrix_coefficient R δ hR]
  unfold signedInverse
  by_cases hTB : T.val⊆B.val
  · by_cases hBS : B.val⊆S.val
    · simp only [hTB,hBS,and_self,if_true]
      have hB : (positiveCoeff B.val.card δ:ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.ne_of_gt B.property.2)
      have hS : (totalCoeff S.val.card δ:ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.ne_of_gt S.property.2)
      have hcard : S.val.card-T.val.card =
          (B.val.card-T.val.card)+(S.val.card-B.val.card) := by
        have h₁ := Finset.card_le_card hTB
        have h₂ := Finset.card_le_card hBS
        omega
      rw [hcard,pow_add]
      field_simp [hB,hS]
      <;> ring
    · simp [hTB,hBS]
  · simp [hTB]

/-- Exact *actual* left inverse on every physical interval-positive
column space. The proof uses alternating subset cancellation and the
checked literal count likelihood, not a given inverse premise. -/
theorem actual_left_inverse {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hSupport : ∀ S : Cols R δ, 0<positiveCoeff S.val.card δ) :
    signedInverse R δ * actualMatrix R δ = 1 := by
  classical
  have hI := interval_of_support R δ hSupport
  ext T S
  rw [Matrix.mul_apply]
  simp_rw [inverse_mul_entry R δ hR]
  rw [←Finset.sum_filter]
  change (∑ B ∈ intervalRows R δ T S,
      (14:ℚ)^(S.val.card-T.val.card) *
      (totalCoeff T.val.card δ:ℚ)/(totalCoeff S.val.card δ:ℚ) *
      (-1:ℚ)^(B.val.card-T.val.card)) = _
  by_cases hTS : T.val ⊆ S.val
  · rw [←Finset.mul_sum,alternating_interval R δ hI T S hTS]
    by_cases h : T=S
    · subst S
      have hT : (totalCoeff T.val.card δ:ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.ne_of_gt T.property.2)
      simp [Matrix.one_apply,hT]
    · simp [Matrix.one_apply,h]
  · have hz : intervalRows R δ T S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      have h := (Finset.mem_filter.mp hB).2
      exact hTS (h.1.trans h.2)
    have hne : T ≠ S := by
      intro he
      subst S
      exact hTS Finset.Subset.rfl
    simp [hz,Matrix.one_apply,hne]

private theorem inverse_square_entry {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (T S : Cols R δ) (B : Rows R δ) :
    actualMatrix R δ B S * (signedInverse R δ T B)^2 =
      if T.val⊆B.val ∧ B.val⊆S.val then
        (totalCoeff T.val.card δ:ℚ)^2/(totalCoeff S.val.card δ:ℚ) *
          ((14:ℚ)^((S.val.card-T.val.card)+(B.val.card-T.val.card)) /
            (positiveCoeff B.val.card δ:ℚ))
      else 0 := by
  rw [actual_matrix_coefficient R δ hR]
  unfold signedInverse
  by_cases hTB : T.val⊆B.val
  · by_cases hBS : B.val⊆S.val
    · simp only [hTB,hBS,and_self,if_true]
      have hB : (positiveCoeff B.val.card δ:ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.ne_of_gt B.property.2)
      have hS : (totalCoeff S.val.card δ:ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.ne_of_gt S.property.2)
      have hcard : (S.val.card-T.val.card)+(B.val.card-T.val.card) =
          (S.val.card-B.val.card)+(B.val.card-T.val.card)*2 := by
        have h₁ := Finset.card_le_card hTB
        have h₂ := Finset.card_le_card hBS
        omega
      have hsign : ((-1:ℚ)^(B.val.card-T.val.card))^2 = 1 := by
        rw [←pow_mul,mul_comm, pow_mul]
        norm_num
      simp only [div_pow,mul_pow,hsign,one_mul]
      rw [hcard,pow_add,pow_mul]
      field_simp [hB,hS]
      <;> ring
    · simp [hTB,hBS]
  · simp [hTB]

/-- The exact second moment of the signed physical inverse for an actual
conditional through mask S. This is the finite variance input to
statistics on the full physical mark observation, not an empirical
estimate. -/
theorem actual_inverse_second_moment {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hSupport : ∀ S : Cols R δ, 0<positiveCoeff S.val.card δ)
    (T S : Cols R δ) :
    (∑ B : Rows R δ,actualMatrix R δ B S * (signedInverse R δ T B)^2) =
      if T.val⊆S.val then
        (totalCoeff T.val.card δ:ℚ)^2/(totalCoeff S.val.card δ:ℚ) *
          ∑ j ∈ Finset.range (S.val.card-T.val.card+1),
            ((S.val.card-T.val.card).choose j:ℚ) *
             ((14:ℚ)^((S.val.card-T.val.card)+j) /
               (positiveCoeff (T.val.card+j) δ:ℚ))
      else 0 := by
  classical
  have hI := interval_of_support R δ hSupport
  simp_rw [inverse_square_entry R δ hR]
  rw [←Finset.sum_filter]
  change (∑ B ∈ intervalRows R δ T S,
    (totalCoeff T.val.card δ:ℚ)^2/(totalCoeff S.val.card δ:ℚ) *
      ((14:ℚ)^((S.val.card-T.val.card)+(B.val.card-T.val.card)) /
        (positiveCoeff B.val.card δ:ℚ))) = _
  by_cases hTS : T.val ⊆ S.val
  · rw [if_pos hTS,←Finset.mul_sum]
    congr 1
    have hcard :
        ∀ B ∈ intervalRows R δ T S,
          B.val.card = T.val.card+(B.val.card-T.val.card) := by
      intro B hB
      have h := Finset.card_le_card (Finset.mem_filter.mp hB).2.1
      omega
    calc
      _ = ∑ B ∈ intervalRows R δ T S,
          (14:ℚ)^((S.val.card-T.val.card)+(B.val.card-T.val.card)) /
            (positiveCoeff (T.val.card+(B.val.card-T.val.card)) δ:ℚ) := by
            apply Finset.sum_congr rfl
            intro B hB
            rw [←hcard B hB]
            <;> rfl
      _ = _ := by
        rw [interval_sum R δ hI T S hTS
          (fun j => (14:ℚ)^((S.val.card-T.val.card)+j) /
            (positiveCoeff (T.val.card+j) δ:ℚ)),Finset.sum_powerset_apply_card
          (fun j => (14:ℚ)^((S.val.card-T.val.card)+j) /
            (positiveCoeff (T.val.card+j) δ:ℚ)),
          Finset.card_sdiff_of_subset hTS]
        simp [nsmul_eq_mul]
  · rw [if_neg hTS]
    have hz : intervalRows R δ T S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      have h := (Finset.mem_filter.mp hB).2
      exact hTS (h.1.trans h.2)
    simp [hz]

#print axioms actual_left_inverse
#print axioms actual_inverse_second_moment
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse

