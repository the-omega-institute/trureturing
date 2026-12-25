/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion
   mirror-E: none(waiver:shared-mask-fixed-excess-union)
   anchors: []
   utility: none
   digest: Exact shared-mask fixed-excess grouped likelihood, a common union lift, and observable-union incidence rank. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators Matrix
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
noncomputable section

/-- A group is a finite sequence of literal observed supports, with a
single fixed through set shared by all of its independent draws. -/
abbrev History {m : ℕ} (R : Finset (Fin (m+2))) (δ r : ℕ) :=
  Fin r → Rows R δ

def groupUnion {m δ r : ℕ} {R : Finset (Fin (m+2))}
    (z : History R δ r) : Finset (Fin (m+2)) := Finset.univ.biUnion fun j=> (z j).val

def supportWeight {m δ : ℕ} {R : Finset (Fin (m+2))} (B : Rows R δ) : ℚ :=
  (positiveCoeff B.val.card δ:ℚ)/(14:ℚ)^B.val.card

def trueWeight {m δ : ℕ} {R : Finset (Fin (m+2))} (S : Cols R δ) : ℚ :=
  (totalCoeff S.val.card δ:ℚ)/(14:ℚ)^S.val.card

def historyWeight {m δ r : ℕ} {R : Finset (Fin (m+2))} (z : History R δ r) : ℚ :=
  ∏ j,supportWeight (z j)

def historyLaw {m δ r : ℕ} {R : Finset (Fin (m+2))}
    (z : History R δ r) (S : Cols R δ) : ℚ :=
  ∏ j,actualMatrix R δ (z j) S

private theorem supportWeight_pos {m δ : ℕ} {R : Finset (Fin (m+2))}
    (B : Rows R δ) : 0<supportWeight B := by
  unfold supportWeight
  exact div_pos (by exact_mod_cast B.property.2) (by positivity)

private theorem trueWeight_pos {m δ : ℕ} {R : Finset (Fin (m+2))}
    (S : Cols R δ) : 0<trueWeight S := by
  unfold trueWeight
  exact div_pos (by exact_mod_cast S.property.2) (by positivity)

private theorem historyWeight_pos {m δ r : ℕ} {R : Finset (Fin (m+2))}
    (z : History R δ r) : 0<historyWeight z := by
  unfold historyWeight
  exact Finset.prod_pos (fun j _=>supportWeight_pos (z j))

private theorem entry_weight {m δ : ℕ} {R : Finset (Fin (m+2))}
    (hR : 2≤R.card) (B : Rows R δ) (S : Cols R δ) :
    actualMatrix R δ B S =
      if B.val⊆S.val then supportWeight B / trueWeight S else 0 := by
  rw [actual_matrix_coefficient R δ hR B S]
  by_cases hb : B.val⊆S.val
  · rw [if_pos hb,if_pos hb]
    have hs : (totalCoeff S.val.card δ:ℚ)≠0 := by exact_mod_cast S.property.2.ne'
    have hp : (14:ℚ)^(S.val.card-B.val.card) =
        (14:ℚ)^S.val.card/(14:ℚ)^B.val.card := by
      apply (eq_div_iff (by positivity : (14:ℚ)^B.val.card≠0)).mpr
      rw [←pow_add,Nat.sub_add_cancel (Finset.card_le_card hb)]
    rw [hp]
    unfold supportWeight trueWeight
    field_simp [hs] <;> ring
  · simp [hb]

/-- Exact grouped likelihood of the actual fixed-excess experiment on
a shared latent mask. It is diagonally weighted union incidence,
not the product of separately mixed observations. -/
theorem actual_grouped_history_likelihood {m δ r : ℕ}
    {R : Finset (Fin (m+2))} (hR : 2≤R.card)
    (z : History R δ r) (S : Cols R δ) :
    historyLaw z S =
      if groupUnion z⊆S.val then historyWeight z/(trueWeight S)^r else 0 := by
  classical
  have hb : groupUnion z⊆S.val ↔ ∀ j,(z j).val⊆S.val := by
    unfold groupUnion
    constructor
    · intro h j i hi
      exact h (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩)
    · intro h i hi
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
      exact h j hj
  unfold historyLaw
  by_cases hU : groupUnion z⊆S.val
  · rw [if_pos hU]
    have he (j : Fin r) : actualMatrix R δ (z j) S = supportWeight (z j)/trueWeight S := by
      rw [entry_weight hR,if_pos (hb.mp hU j)]
    simp_rw [he]
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    <;> rfl
  · rw [if_neg hU]
    have hn : ∃ j, ¬(z j).val⊆S.val := by
      by_contra h
      apply hU
      apply hb.mpr
      intro j
      by_contra hj
      exact h ⟨j,hj⟩
    obtain ⟨j,hj⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [entry_weight hR,if_neg hj]

def unionWeight {m δ : ℕ} {R : Finset (Fin (m+2))} (r : ℕ)
    (U : Finset (Fin (m+2))) : ℚ :=
  ∑ z ∈ Finset.univ.filter (fun z : History R δ r=>groupUnion z=U),
    historyWeight z

def unionLaw {m δ : ℕ} {R : Finset (Fin (m+2))} (r : ℕ)
    (U : Finset (Fin (m+2))) (S : Cols R δ) : ℚ :=
  ∑ z ∈ Finset.univ.filter (fun z : History R δ r=>groupUnion z=U),
    historyLaw z S

/-- The literal union probability is again a scaled inclusion row;
the union coefficient is the weight of all histories with that union. -/
theorem actual_grouped_union_likelihood {m δ : ℕ}
    {R : Finset (Fin (m+2))} (hR : 2≤R.card) (r : ℕ)
    (U : Finset (Fin (m+2))) (S : Cols R δ) :
    unionLaw r U S =
      if U⊆S.val then unionWeight (R:=R) (δ:=δ) r U/(trueWeight S)^r else 0 := by
  classical
  unfold unionLaw unionWeight
  let F := Finset.univ.filter (fun z : History R δ r=>groupUnion z=U)
  have he (z : History R δ r) (hz : z∈F) :
      historyLaw z S = if U⊆S.val then historyWeight z/(trueWeight S)^r else 0 := by
    rw [actual_grouped_history_likelihood hR,(Finset.mem_filter.mp hz).2]
  change (∑ z∈F,historyLaw z S)=_
  rw [Finset.sum_congr rfl he]
  by_cases hU : U⊆S.val
  · simp only [hU,if_true,Finset.sum_div]
    rfl
  · simp [hU]

/-- Exact conditional common lift from the union back to a support
history. Its positive normalizer depends only on the observable union. -/
theorem actual_grouped_union_common_lift {m δ r : ℕ}
    {R : Finset (Fin (m+2))} (hR : 2≤R.card) (z : History R δ r) (S : Cols R δ) :
    historyLaw z S =
      (historyWeight z / unionWeight (R:=R) (δ:=δ) r (groupUnion z)) *
        unionLaw r (groupUnion z) S := by
  classical
  let F := Finset.univ.filter (fun z' : History R δ r=>groupUnion z'=groupUnion z)
  have hz : z∈F := by simp [F]
  have hu : 0<unionWeight (R:=R) (δ:=δ) r (groupUnion z) :=
    Finset.sum_pos (fun z' _=>historyWeight_pos z') ⟨z,hz⟩
  rw [actual_grouped_history_likelihood hR,actual_grouped_union_likelihood hR]
  by_cases hs : groupUnion z⊆S.val
  · simp only [hs,if_true]
    have hv : (trueWeight S)^r≠0 := pow_ne_zero _ (trueWeight_pos S).ne'
    field_simp [hu.ne',hv] <;> ring
  · simp [hs]

/-- Summing over all unions preserves the complete conditional group
mass. It follows from the actual one-draw column normalization and
the history partition, not an assumed stochastic grouped matrix. -/
theorem actual_grouped_union_column_sum {m δ : ℕ}
    {R : Finset (Fin (m+2))} (hR : 2≤R.card) (r : ℕ)
    (S : Cols R δ) :
    (∑ U : Finset (Fin (m+2)), unionLaw r U S)=1 := by
  classical
  unfold unionLaw
  rw [Finset.sum_fiberwise Finset.univ (fun z : History R δ r=>groupUnion z)]
  change (∑ z : Fin r → Rows R δ, ∏ j : Fin r, actualMatrix R δ (z j) S)=1
  rw [←Fintype.prod_sum (fun (_ : Fin r) (B : Rows R δ) => actualMatrix R δ B S)]
  simp [actual_matrix_column_sum R δ hR S]

/-- The observable union-rows that are feasible through sets. This
matrix retains precisely the positive union coefficients indexed by
feasible physical masks; it makes no assertion at an infeasible U. -/
abbrev UnionRows {m : ℕ} (R : Finset (Fin (m+2))) (δ r : ℕ) :=
  {U : Cols R δ // 0<unionWeight (R:=R) (δ:=δ) r U.val}

def unionMatrix {m : ℕ} (R : Finset (Fin (m+2))) (δ r : ℕ) :
    Matrix (UnionRows R δ r) (Cols R δ) ℚ := fun U S=>unionLaw r U.val.val S

private theorem union_diagonal_pos {m δ r : ℕ} {R : Finset (Fin (m+2))}
    (hR : 2≤R.card) (U : UnionRows R δ r) :
    0<unionMatrix R δ r U U.val := by
  unfold unionMatrix
  rw [actual_grouped_union_likelihood hR,if_pos (Finset.Subset.rfl)]
  exact div_pos U.property (pow_pos (trueWeight_pos U.val) _)

/-- Exact rank and nullity on feasible observed unions. The feasible-union
count gives the exact rank; full-law recovery requires all feasible union
coefficients. The dimension formula follows from the actual incidence
minor, not an assumed rank or abstract noise matrix. -/
theorem actual_grouped_union_rank_nullity {m : ℕ}
    (R : Finset (Fin (m+2))) (δ r : ℕ) (hR : 2≤R.card) :
    (unionMatrix R δ r).rank = Fintype.card (UnionRows R δ r) ∧
    Module.finrank ℚ (unionMatrix R δ r).mulVecLin.ker =
      Fintype.card (Cols R δ)-Fintype.card (UnionRows R δ r) := by
  classical
  have hli : LinearIndependent ℚ (unionMatrix R δ r).row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have aux : ∀ d : ℕ, ∀ U : UnionRows R δ r, U.val.val.card=d → f U=0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro U hd
        let S := U.val
        have hsum : (∑ V : UnionRows R δ r,f V*unionMatrix R δ r V S)=0 := by
          have h := congrFun hf S
          simpa [Matrix.row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
        have hrest : (∑ V∈Finset.univ.erase U,f V*unionMatrix R δ r V S)=0 := by
          apply Finset.sum_eq_zero
          intro V hV
          by_cases hs : V.val.val⊆U.val.val
          · have hne : V.val.val≠U.val.val := fun he=>
              (Finset.ne_of_mem_erase hV) (Subtype.ext (Subtype.ext he))
            have hlt : V.val.val.card<d := by
              rw [←hd]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
            rw [ih V.val.val.card hlt V rfl,zero_mul]
          · unfold unionMatrix
            rw [actual_grouped_union_likelihood hR]
            simp [S,hs]
        rw [←Finset.add_sum_erase (s:=Finset.univ) _ (Finset.mem_univ U),hrest,add_zero] at hsum
        exact (mul_eq_zero.mp hsum).resolve_right (union_diagonal_pos hR U).ne'
    intro U
    exact aux U.val.val.card U rfl
  have hr := hli.rank_matrix
  have hd := (unionMatrix R δ r).mulVecLin.finrank_range_add_finrank_ker
  change (unionMatrix R δ r).rank+Module.finrank ℚ (unionMatrix R δ r).mulVecLin.ker=
    Module.finrank ℚ (Cols R δ→ℚ) at hd
  rw [hr,Module.finrank_fintype_fun_eq_card] at hd
  exact ⟨hr,by omega⟩

#print axioms actual_grouped_history_likelihood
#print axioms actual_grouped_union_likelihood
#print axioms actual_grouped_union_common_lift
#print axioms actual_grouped_union_column_sum
#print axioms actual_grouped_union_rank_nullity
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
