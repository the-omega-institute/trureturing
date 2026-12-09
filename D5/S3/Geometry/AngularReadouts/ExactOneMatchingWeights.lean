/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restricting the actual coordinate sum by the native Boolean mask is equivalent to zeroing forbidden matrix entries. For nonnegative rational weights, strict positivity has an exact allowed-support matching criterion. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingSupport

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingWeights
open ExactOnePermutationFormula ExactOneMatchingSupport ExactOneDisjointWeights ExactOnePermanentProjection
open scoped Classical
set_option autoImplicit false

noncomputable local instance supportedType {n : ℕ} (E : Edges n) : Fintype {σ // Supported E σ} :=
  Fintype.ofFinite _

noncomputable local instance points {n : ℕ} (E : Edges n) : Fintype {p // Feasible E p} :=
  Fintype.ofEquiv _ (supportedEquiv E)

def masked {n : ℕ} {R : Type*} [Zero R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := fun i j => if E i j then A i j else 0

noncomputable def total {n : ℕ} {R : Type*} [CommSemiring R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R) :=
  ∑ p : {p // Feasible E p}, ∏ x, if readBit (clauses n) p.val x then entry A ((varIndex n).symm x) else 1

theorem terms {n : ℕ} {R : Type*} [CommSemiring R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R) :
    total E A = ∑ σ : {σ // Supported E σ}, ∏ j, A (σ.val j) j := by
  unfold total
  rw [←(supportedEquiv E).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  change (∏ x, if readBit _ ((ExactOneDisjointCells.reduction _ (assignments n σ.val)).val) x
    then entry A ((varIndex n).symm x) else 1) = _
  simp only [bit_recovery]
  exact permutation_weight A σ.val

theorem masked_permanent {n : ℕ} {R : Type*} [CommSemiring R] (E : Edges n) (A : Matrix (Fin n) (Fin n) R) :
    total E A = (masked E A).permanent := by
  classical
  rw [terms,Matrix.permanent]
  let good := Finset.univ.filter (Supported E)
  let := supportedType E
  rw [←Finset.sum_subtype good (show ∀ σ, σ∈good ↔ Supported E σ by simp [good])
    (fun σ : Equiv.Perm (Fin n) => ∏ j, A (σ j) j)]
  apply (Finset.sum_congr rfl (g:=fun σ => ∏ j, masked E A (σ j) j) ?_).trans
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ bad
    have h : ¬ ∀ j, E (σ j) j=true := by simpa [good,Supported] using bad
    obtain ⟨j,hj⟩ := Classical.not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [masked,hj]
  · intro σ h
    have ok : Supported E σ := (Finset.mem_filter.mp h).2
    exact Finset.prod_congr rfl (fun j _ => by simp [masked,ok j])

def positiveEdges {n : ℕ} (E : Edges n) (A : Matrix (Fin n) (Fin n) ℚ) : Edges n :=
  fun i j => E i j && decide (0<A i j)

theorem positive_iff {n : ℕ} (E : Edges n) (A : Matrix (Fin n) (Fin n) ℚ)
    (nonneg : ∀ i j, E i j=true → 0≤A i j) :
    0<total E A ↔ ∃ p, Feasible (positiveEdges E A) p := by
  rw [terms,decision,Finset.sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨σ,_,pos⟩
      refine ⟨σ.val,fun j => Bool.and_eq_true_iff.mpr ⟨σ.property j,decide_eq_true ?_⟩⟩
      have nz : (∏ t, A (σ.val t) t)≠0 := ne_of_gt pos
      exact lt_of_le_of_ne (nonneg _ _ (σ.property j)) ((Finset.prod_ne_zero_iff.mp nz j (Finset.mem_univ _)).symm)
    · rintro ⟨σ,ok⟩
      have parts (j : Fin n) := Bool.and_eq_true_iff.mp (ok j)
      exact ⟨⟨σ,fun j => (parts j).1⟩,Finset.mem_univ _,
        Finset.prod_pos (fun j _ => of_decide_eq_true (parts j).2)⟩
  · exact fun σ _ => Finset.prod_nonneg fun j _ => nonneg _ _ (σ.property j)

theorem zero_iff_hall {n : ℕ} (E : Edges n) (A : Matrix (Fin n) (Fin n) ℚ)
    (nonneg : ∀ i j, E i j=true → 0≤A i j) :
    total E A=0 ↔ ∃ S : Finset (Fin n),
      (S.biUnion (fun j => Finset.univ.filter (fun i => positiveEdges E A i j))).card<S.card := by
  have nn : 0≤total E A := by
    rw [terms]
    exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun j _ => nonneg _ _ (σ.property j)
  rw [←hall,←positive_iff E A nonneg]
  exact ⟨fun h => h ▸ lt_irrefl _,fun h => le_antisymm (le_of_not_gt h) nn⟩

/-- Every perfect matching visits every row and every column once. -/
theorem scale {n : ℕ} {R : Type*} [CommSemiring R] (E : Edges n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin n → R) :
    total E (fun i j => r i*c j*A i j) = ((∏ i, r i)*(∏ j, c j))*total E A := by
  rw [terms E (fun i j => r i*c j*A i j),terms E A,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp σ.val r]

theorem scaled_nonzero_iff {n : ℕ} (E : Edges n) (A : Matrix (Fin n) (Fin n) ℚ)
    (r c : Fin n → ℚ) (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (nonneg : ∀ i j, E i j=true → 0≤A i j) :
    total E (fun i j => r i*c j*A i j) ≠ 0 ↔ ∃ p, Feasible (positiveEdges E A) p := by
  rw [scale,←positive_iff E A nonneg]
  have factors : (∏ i, r i)*(∏ j, c j) ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
    (Finset.prod_ne_zero_iff.mpr (fun j _ => hc j))
  have nn : 0 ≤ total E A := by
    rw [terms]
    exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun j _ => nonneg _ _ (σ.property j)
  rw [mul_ne_zero_iff]
  exact ⟨fun h => lt_of_le_of_ne nn h.2.symm,fun h => ⟨factors,ne_of_gt h⟩⟩

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingWeights
