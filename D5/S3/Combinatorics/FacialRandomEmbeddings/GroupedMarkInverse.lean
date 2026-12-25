/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkInverse
   mirror-E: none(waiver:grouped-fixed-excess-mark-inversion)
   anchors: []
   utility: none
   digest: Signed actual grouped union inverse, stochastic normalization, exact column norm and adjacent-cardinality sharp separation. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators Matrix
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkInverse
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse (totalCoeff_pos_mono)
noncomputable section

/-- Actual repeated union probability on the square feasible-mask carrier.
Under full grouped support its rows are exactly the observed union carrier. -/
def groupedMatrix {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ) :
    Matrix (Cols R δ) (Cols R δ) ℚ := fun U S=>unionLaw r U.val S

def groupedInverse {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ) :
    Matrix (Cols R δ) (Cols R δ) ℚ := fun T U =>
  if T.val⊆U.val then
    (-1:ℚ)^(U.val.card-T.val.card)*(trueWeight T)^r/
      unionWeight (R:=R) (δ:=δ) r U.val else 0

private def intervalCols {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (T S : Cols R δ) : Finset (Cols R δ) :=
  Finset.univ.filter fun B=>T.val⊆B.val ∧ B.val⊆S.val

private theorem intervalCols_sum {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (T S : Cols R δ) (hTS : T.val⊆S.val) (f : ℕ→ℚ) :
    (∑ B∈intervalCols R δ T S,f (B.val.card-T.val.card)) =
      ∑ C∈(S.val \ T.val).powerset,f C.card := by
  classical
  have hb (B : Cols R δ) (hB : B∈intervalCols R δ T S) :
      T.val⊆B.val ∧ B.val⊆S.val := (Finset.mem_filter.mp hB).2
  apply Finset.sum_bij (fun B _=>B.val \ T.val)
  · intro B hB
    rw [Finset.mem_powerset]
    intro i hi
    obtain ⟨hiB,hiT⟩:=Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(hb B hB).2 hiB,hiT⟩
  · intro B hB C hC h
    apply Subtype.ext
    ext i
    by_cases hi : i∈T.val
    · exact iff_of_true ((hb B hB).1 hi) ((hb C hC).1 hi)
    · have he : i∈B.val \ T.val ↔ i∈C.val \ T.val := by rw [h]
      simpa [hi] using he
  · intro C hC
    have hc:=Finset.mem_powerset.mp hC
    have hU : T.val∪C⊆S.val := by
      intro i hi
      rcases Finset.mem_union.mp hi with hT|hC'
      · exact hTS hT
      · exact (Finset.mem_sdiff.mp (hc hC')).1
    have hTU : T.val⊆T.val∪C := Finset.subset_union_left
    let B : Cols R δ := ⟨T.val∪C,Finset.disjoint_of_subset_right hU S.property.1,
      totalCoeff_pos_mono T.val.card (T.val∪C).card δ (Finset.card_le_card hTU) T.property.2⟩
    refine ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTU,hU⟩,?_⟩
    change (T.val∪C) \ T.val=C
    ext i
    constructor
    · intro hi
      obtain ⟨hiU,hn⟩:=Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp hiU with hiT|hiC
      · exact False.elim (hn hiT)
      · exact hiC
    · intro hiC
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hiC),
        (Finset.mem_sdiff.mp (hc hiC)).2⟩
  · intro B hB
    rw [Finset.card_sdiff_of_subset (hb B hB).1]

private theorem grouped_alternating {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (T S : Cols R δ) (hTS : T.val⊆S.val) :
    (∑ B∈intervalCols R δ T S,(-1:ℚ)^(B.val.card-T.val.card)) =
      if T=S then 1 else 0 := by
  classical
  rw [intervalCols_sum R δ T S hTS (fun j=>(-1:ℚ)^j)]
  have hi := @Finset.sum_powerset_neg_one_pow_card (Fin (n+2)) _ (S.val \ T.val)
  have hq : (∑ C∈(S.val \ T.val).powerset,(-1:ℚ)^C.card) =
      (if S.val \ T.val=∅ then 1 else 0) := by exact_mod_cast hi
  rw [hq]
  have he : S.val \ T.val=∅ ↔ T=S := by
    constructor
    · intro h
      apply Subtype.ext
      apply Finset.Subset.antisymm hTS
      intro i hi
      by_contra hn
      have hm:=Finset.mem_sdiff.mpr ⟨hi,hn⟩
      rw [h] at hm
      exact Finset.notMem_empty _ hm
    · rintro rfl
      simp
  simp only [he]

private theorem weighted_inverse_entry {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ)
    (hR : 2≤R.card) (hU : ∀ B : Cols R δ,0<unionWeight (R:=R) (δ:=δ) r B.val)
    (T B S : Cols R δ) :
    groupedInverse R δ r T B * groupedMatrix R δ r B S =
      if T.val⊆B.val ∧ B.val⊆S.val then
        (trueWeight T)^r/(trueWeight S)^r*(-1:ℚ)^(B.val.card-T.val.card) else 0 := by
  classical
  unfold groupedInverse groupedMatrix
  rw [actual_grouped_union_likelihood hR]
  by_cases hTB : T.val⊆B.val <;> by_cases hBS : B.val⊆S.val
  · simp only [hTB,hBS,and_self,if_true]
    have hS : trueWeight S≠0 := by
      unfold trueWeight
      exact div_ne_zero (by exact_mod_cast S.property.2.ne') (by positivity)
    field_simp [(hU B).ne',pow_ne_zero _ hS] <;> ring
  · simp [hTB,hBS]
  · simp [hTB,hBS]
  · simp [hTB,hBS]

/-- Exact signed Möbius recovery of the actual conditional group law.
The hypothesis is precisely positive observation of every feasible
union, not positivity of every one-draw support. -/
theorem actual_grouped_left_inverse {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ)
    (hR : 2≤R.card) (hU : ∀ B : Cols R δ,0<unionWeight (R:=R) (δ:=δ) r B.val) :
    groupedInverse R δ r * groupedMatrix R δ r = 1 := by
  classical
  ext T S
  rw [Matrix.mul_apply]
  simp_rw [weighted_inverse_entry R δ r hR hU]
  rw [←Finset.sum_filter]
  change (∑ B∈intervalCols R δ T S,
    (trueWeight T)^r/(trueWeight S)^r*(-1:ℚ)^(B.val.card-T.val.card))=_
  by_cases hTS : T.val⊆S.val
  · rw [←Finset.mul_sum,grouped_alternating R δ T S hTS]
    by_cases h : T=S
    · subst S
      have hT : trueWeight T≠0 := by
        unfold trueWeight
        exact div_ne_zero (by exact_mod_cast T.property.2.ne') (by positivity)
      simp [Matrix.one_apply,pow_ne_zero _ hT]
    · simp [Matrix.one_apply,h]
  · have hz : intervalCols R δ T S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      have h:=(Finset.mem_filter.mp hB).2
      exact hTS (h.1.trans h.2)
    have hne : T≠S := by
      intro h
      subst S
      exact hTS Finset.Subset.rfl
    simp [hz,Matrix.one_apply,hne]

/-- A shared group of positive length cannot place mass on an
infeasible union. Hence the square feasible-mask matrix is stochastic. -/
theorem actual_grouped_square_column_sum {n : ℕ} (R : Finset (Fin (n+2)))
    (δ r : ℕ) (hR : 2≤R.card) (hr : 0<r) (S : Cols R δ) :
    (∑ U,groupedMatrix R δ r U S)=1 := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin (n+2)))).filter
    (fun U=>Disjoint R U ∧ 0<totalCoeff U.card δ)
  have hz (U : Finset (Fin (n+2))) (hU : U∉F) :
      unionLaw r U S=0 := by
    unfold unionLaw
    apply Finset.sum_eq_zero
    intro z hz
    have he : groupUnion z=U := (Finset.mem_filter.mp hz).2
    rw [actual_grouped_history_likelihood hR,he]
    have hn : ¬U⊆S.val := by
      intro h
      apply hU
      let j : Fin r := ⟨0,hr⟩
      have hj : (z j).val⊆U := by
        rw [←he]
        intro i hi
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
      have hp : 0<totalCoeff (z j).val.card δ :=
        (rowColumn R δ (z j)).property.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_of_subset_right h S.property.1,
        totalCoeff_pos_mono _ _ δ (Finset.card_le_card hj) hp⟩
    simp [hn]
  change (∑ U : Cols R δ,unionLaw r U.val S)=1
  rw [←Finset.sum_subtype F (fun U=>by simp [F]) (fun U=>unionLaw r U S)]
  have he : (∑ U∈F,unionLaw r U S)=∑ U : Finset (Fin (n+2)),unionLaw r U S :=
    Finset.sum_subset (Finset.subset_univ _) (fun U _ hn=>hz U hn)
  rw [he,actual_grouped_union_column_sum hR]

/-- The actual signed inverse also preserves total mass: every
column sum is one, allowing normalized Jordan differences. -/
theorem actual_grouped_inverse_column_sum {n : ℕ} (R : Finset (Fin (n+2)))
    (δ r : ℕ) (hR : 2≤R.card) (hr : 0<r)
    (hU : ∀ B : Cols R δ,0<unionWeight (R:=R) (δ:=δ) r B.val)
    (U : Cols R δ) :
    (∑ T,groupedInverse R δ r T U)=1 := by
  classical
  have hh : groupedMatrix R δ r * groupedInverse R δ r=1 :=
    mul_eq_one_comm.mp (actual_grouped_left_inverse R δ r hR hU)
  calc
    _ = ∑ T,∑ V : Cols R δ,groupedMatrix R δ r V T * groupedInverse R δ r T U := by
      apply Finset.sum_congr rfl
      intro T _
      rw [←Finset.sum_mul,actual_grouped_square_column_sum R δ r hR hr T,one_mul]
    _ = ∑ V : Cols R δ,(groupedMatrix R δ r * groupedInverse R δ r) V U := by
      rw [Finset.sum_comm]
      rfl
    _ = 1 := by
      rw [hh]
      simp [Matrix.one_apply]

def columnMass {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ) (U : Cols R δ) : ℚ :=
  ∑ T : Cols R δ,if T.val⊆U.val then (trueWeight T)^r else 0

private theorem grouped_abs_entry {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ)
    (T U : Cols R δ) (hU : 0<unionWeight (R:=R) (δ:=δ) r U.val) :
    |groupedInverse R δ r T U| =
      if T.val⊆U.val then
        (trueWeight T)^r/unionWeight (R:=R) (δ:=δ) r U.val else 0 := by
  unfold groupedInverse
  by_cases h : T.val⊆U.val
  · simp only [h,if_true,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hT : 0≤trueWeight T := by unfold trueWeight; positivity
    rw [abs_of_nonneg hT,abs_of_nonneg hU.le]
  · simp [h]

/-- Exact absolute inverse column norm on the physical grouped law.
This gives the numerator of the finite inverse condition number with
arbitrary observable union weight, without a single-draw approximation. -/
theorem actual_grouped_inverse_column_norm {n : ℕ} (R : Finset (Fin (n+2))) (δ r : ℕ)
    (U : Cols R δ) (hU : 0<unionWeight (R:=R) (δ:=δ) r U.val) :
    (∑ T,|groupedInverse R δ r T U|)=
      columnMass R δ r U/unionWeight (R:=R) (δ:=δ) r U.val := by
  classical
  simp_rw [grouped_abs_entry R δ r _ U hU]
  unfold columnMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  split <;> simp

/-- Adjacent-cardinality inverse columns have opposite signs on
every shared positive support, giving an exact absolute separation. -/
theorem actual_grouped_adjacent_column_distance {n : ℕ}
    (R : Finset (Fin (n+2))) (δ r : ℕ) (U V : Cols R δ)
    (hU : 0<unionWeight (R:=R) (δ:=δ) r U.val)
    (hV : 0<unionWeight (R:=R) (δ:=δ) r V.val)
    (hc : V.val.card=U.val.card+1) :
    (∑ T,|groupedInverse R δ r T U-groupedInverse R δ r T V|)=
      columnMass R δ r U/unionWeight (R:=R) (δ:=δ) r U.val +
      columnMass R δ r V/unionWeight (R:=R) (δ:=δ) r V.val := by
  classical
  rw [←actual_grouped_inverse_column_norm R δ r U hU,
    ←actual_grouped_inverse_column_norm R δ r V hV,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  unfold groupedInverse
  by_cases hTU : T.val⊆U.val <;> by_cases hTV : T.val⊆V.val
  · simp only [hTU,hTV,if_true]
    have hcard : V.val.card-T.val.card=(U.val.card-T.val.card)+1 := by
      have hle:=Finset.card_le_card hTU
      omega
    rw [hcard,pow_succ]
    let a := (trueWeight T)^r/unionWeight (R:=R) (δ:=δ) r U.val
    let b := (trueWeight T)^r/unionWeight (R:=R) (δ:=δ) r V.val
    have ha : 0≤a := by unfold a trueWeight; positivity
    have hb : 0≤b := by unfold b trueWeight; positivity
    let z := (-1:ℚ)^(U.val.card-T.val.card)
    have hcalc : |z*a-z*(-1)*b|=|z*a|+|z*(-1)*b| := by
      rw [show z*a-z*(-1)*b=z*(a+b) by ring,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
      rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_one,mul_one,
        abs_of_nonneg ha,abs_of_nonneg hb]
      ring
    dsimp [z,a,b] at hcalc
    convert hcalc using 1 <;> congr 1 <;> ring
  · simp [hTU,hTV]
  · simp [hTU,hTV]
  · simp [hTU,hTV]

#print axioms actual_grouped_left_inverse
#print axioms actual_grouped_square_column_sum
#print axioms actual_grouped_inverse_column_sum
#print axioms actual_grouped_inverse_column_norm
#print axioms actual_grouped_adjacent_column_distance
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkInverse
