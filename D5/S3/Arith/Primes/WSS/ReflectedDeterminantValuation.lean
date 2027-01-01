/- GID: D5/S3/Arith/Primes/WSS/ReflectedDeterminantValuation
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/WSS/ReflectedDeterminantValuation
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Exact finite local determinant divisibility from two-sided prime-power extraction, explicit replacement bases and the actual complementary harmonic matrix. -/
import D5.S3.Arith.Primes.WSS.ParityRankBaseline
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
open scoped BigOperators
open Matrix
namespace D5.S3.Arith.Primes.WSS.ReflectedDeterminantValuation
open D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
variable (p : ℕ) [Fact p.Prime]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem good_prod {κ : Type*} (S : Finset κ) (f : κ → ℚ)
    (h : ∀ i∈S, good p (f i)) : good p (∏ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [good]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact good_mul p (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem good_det (A : Matrix ι ι ℚ) (h : ∀ i j, good p (A i j)) :
    good p A.det := by
  classical
  rw [Matrix.det_apply']
  apply good_sum p
  intro σ hσ
  apply good_mul p
  · exact good_int p _
  · apply good_prod p
    intro i hi
    exact h _ _

theorem good_val_nonneg (q : ℚ) (h : good p q) :
    0 ≤ padicValRat p q := by
  have hd : ¬ p ∣ q.den := by
    intro hd
    exact h (ZMod.natCast_eq_zero_iff _ _ |>.mpr hd)
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hd]
  simp

def scaledMatrix (A : Matrix ι ι ℚ) (r c : ι → ℕ) : Matrix ι ι ℚ :=
  fun i j => (p:ℚ)^(r i+c j)*A i j

omit [Fact p.Prime] in
theorem scaled_det (A : Matrix ι ι ℚ) (r c : ι → ℕ) :
    (scaledMatrix p A r c).det =
      (p:ℚ)^((∑ i,r i)+(∑ i,c i))*A.det := by
  classical
  have H : scaledMatrix p A r c =
      Matrix.diagonal (fun i => (p:ℚ)^r i) * A * Matrix.diagonal (fun i => (p:ℚ)^c i) := by
    ext i j
    simp [scaledMatrix, pow_add]
    ring
  rw [H,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

theorem extracted_det_valuation (A B : Matrix ι ι ℚ) (r c : ι → ℕ)
    (hA : A.det ≠ 0) (h : A=scaledMatrix p B r c)
    (hB : ∀ i j, good p (B i j)) :
    ((∑ i,r i)+(∑ i,c i):ℕ) ≤ padicValRat p A.det := by
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd := scaled_det p B r c
  have hb : B.det ≠ 0 := by
    intro hz
    rw [h,hd,hz,mul_zero] at hA
    exact hA rfl
  rw [h,hd,padicValRat.mul (pow_ne_zero _ hp) hb,padicValRat.pow,
    padicValRat.self (Fact.out : p.Prime).one_lt,mul_one]
  exact le_add_of_nonneg_right (good_val_nonneg p _ (good_det p B hB))
theorem val_det_unit_change (A L R : Matrix ι ι ℚ)
    (hA : A.det ≠ 0) (hL : L.det ≠ 0) (hR : R.det ≠ 0)
    (vL : padicValRat p L.det = 0) (vR : padicValRat p R.det = 0) :
    padicValRat p ((L*A)*R).det = padicValRat p A.det := by
  rw [Matrix.det_mul,Matrix.det_mul,padicValRat.mul (mul_ne_zero hL hA) hR,
    padicValRat.mul hL hA,vL,vR,zero_add,add_zero]

theorem conjugation_det_valuation (A Q : Matrix ι ι ℚ)
    (hA : A.det ≠ 0) (hQ : Q.det ≠ 0)
    (vQ : padicValRat p Q.det = 0) :
    padicValRat p ((Q.transpose*A)*Q).det = padicValRat p A.det := by
  apply val_det_unit_change p A Q.transpose Q hA _ hQ _ vQ
  · simpa only [Matrix.det_transpose] using hQ
  · simpa only [Matrix.det_transpose] using vQ

theorem conjugation_det_nonzero (A Q : Matrix ι ι ℚ)
    (hA : A.det ≠ 0) (hQ : Q.det ≠ 0) :
    ((Q.transpose*A)*Q).det ≠ 0 := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hQ hA) hQ

variable {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

def selectedWeight : κ ⊕ μ → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

omit [DecidableEq κ] [DecidableEq μ] in
theorem selectedWeight_sum :
    (∑ i : κ ⊕ μ, selectedWeight i) = Fintype.card κ := by
  simp [selectedWeight, Fintype.sum_sum_type]

def doubleQuotient (A : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ) :
    Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ :=
  fun i j => A i j / (p:ℚ)^(selectedWeight i+selectedWeight j)

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
theorem doubleQuotient_exact (A : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ) :
    A = scaledMatrix p (doubleQuotient p A) selectedWeight selectedWeight := by
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  ext i j
  change A i j = (p:ℚ)^(selectedWeight i+selectedWeight j) * (A i j / (p:ℚ)^(selectedWeight i+selectedWeight j))
  rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hp)]

theorem double_block_det_valuation (A : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ)
    (hA : A.det ≠ 0)
    (h11 : ∀ i j : κ, good p (A (Sum.inl i) (Sum.inl j) / (p:ℚ)^2))
    (h12 : ∀ (i : κ) (j : μ), good p (A (Sum.inl i) (Sum.inr j) / p))
    (h21 : ∀ (i : μ) (j : κ), good p (A (Sum.inr i) (Sum.inl j) / p))
    (h22 : ∀ i j : μ, good p (A (Sum.inr i) (Sum.inr j))) :
    (2*Fintype.card κ:ℕ) ≤ padicValRat p A.det := by
  have hg : ∀ i j, good p (doubleQuotient p A i j) := by
    intro i j
    cases i <;> cases j
    · simpa [doubleQuotient,selectedWeight] using h11 _ _
    · simpa [doubleQuotient,selectedWeight] using h12 _ _
    · simpa [doubleQuotient,selectedWeight] using h21 _ _
    · simpa [doubleQuotient,selectedWeight] using h22 _ _
  have h := extracted_det_valuation p A (doubleQuotient p A) selectedWeight selectedWeight hA
    (doubleQuotient_exact p A) hg
  rw [selectedWeight_sum] at h
  simpa [two_mul] using h

theorem unit_of_num_den (q : ℚ) (hd : good p q) (hn : (q.num : ZMod p) ≠ 0) :
    q ≠ 0 ∧ padicValRat p q = 0 := by
  have hden : ¬ p ∣ q.den := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hnum : ¬ (p:ℤ) ∣ q.num := fun h => hn ((CharP.intCast_eq_zero_iff (ZMod p) p q.num).mpr h)
  constructor
  · intro hz
    simp [hz] at hn
  · rw [padicValRat_def,padicValNat.eq_zero_of_not_dvd hden,
      padicValInt.eq_zero_of_not_dvd hnum]
    rfl

theorem val_prod_units {τ : Type*} (S : Finset τ) (u : τ → ℚ)
    (h : ∀ i∈S, u i ≠ 0 ∧ padicValRat p (u i)=0) :
    (∏ i∈S,u i) ≠ 0 ∧ padicValRat p (∏ i∈S,u i)=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨h1,hv1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨h2,hv2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi]
    exact ⟨mul_ne_zero h1 h2, by rw [padicValRat.mul h1 h2,hv1,hv2,zero_add]⟩

def replacementBasis (u : κ → ℚ) (V : Matrix μ κ ℚ) :
    Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ :=
  Matrix.fromBlocks (Matrix.diagonal u) 0 V 1

omit [Fintype κ] [Fintype μ] in
theorem replacementBasis_entries_good (u : κ → ℚ) (V : Matrix μ κ ℚ)
    (hu : ∀ i, good p (u i)) (hv : ∀ i j, good p (V i j)) :
    ∀ i j, good p (replacementBasis u V i j) := by
  intro i j
  cases i <;> cases j
  · simp only [replacementBasis,Matrix.fromBlocks_apply₁₁,Matrix.diagonal_apply]
    split
    · exact hu _
    · simp [good]
  · simp [replacementBasis,good]
  · simpa [replacementBasis] using hv _ _
  · simp [replacementBasis,Matrix.one_apply]
    split <;> simp [good]

theorem replacementBasis_det (u : κ → ℚ) (V : Matrix μ κ ℚ) :
    (replacementBasis u V).det = ∏ i, u i := by
  rw [replacementBasis,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal,Matrix.det_one,mul_one]

theorem replacementBasis_unit (u : κ → ℚ) (V : Matrix μ κ ℚ)
    (hu : ∀ i, u i ≠ 0 ∧ padicValRat p (u i)=0) :
    (replacementBasis u V).det ≠ 0 ∧ padicValRat p (replacementBasis u V).det=0 := by
  rw [replacementBasis_det]
  exact val_prod_units p Finset.univ u (fun i _ => hu i)

theorem diagonal_units (u : ι → ℚ)
    (hu : ∀ i, u i ≠ 0 ∧ padicValRat p (u i)=0) :
    (Matrix.diagonal u).det ≠ 0 ∧ padicValRat p (Matrix.diagonal u).det=0 := by
  rw [Matrix.det_diagonal]
  exact val_prod_units p Finset.univ u (fun i _ => hu i)

theorem replacement_double_gain (A : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ)
    (u : κ → ℚ) (V : Matrix μ κ ℚ)
    (hu : ∀ i, u i ≠ 0 ∧ padicValRat p (u i)=0)
    (hA : A.det ≠ 0) (T : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ)
    (hT : T=(replacementBasis u V).transpose*A*replacementBasis u V)
    (h11 : ∀ i j : κ, good p (T (Sum.inl i) (Sum.inl j) / (p:ℚ)^2))
    (h12 : ∀ (i : κ) (j : μ), good p (T (Sum.inl i) (Sum.inr j) / p))
    (h21 : ∀ (i : μ) (j : κ), good p (T (Sum.inr i) (Sum.inl j) / p))
    (h22 : ∀ i j : μ, good p (T (Sum.inr i) (Sum.inr j))) :
    (2*Fintype.card κ:ℕ) ≤ padicValRat p A.det := by
  obtain ⟨hQ,vQ⟩ := replacementBasis_unit p u V hu
  have ht : T.det ≠ 0 := by
    rw [hT]
    exact conjugation_det_nonzero A _ hA hQ
  have hv := double_block_det_valuation p T ht h11 h12 h21 h22
  rw [hT,conjugation_det_valuation p A _ hA hQ vQ] at hv
  exact hv

open D5.S3.Arith.Primes.WSS.ComplementaryDeterminant

def scaledCompanion (I : Finset ℕ) : Matrix I I ℚ :=
  (p:ℚ)^2 • companionMatrix I

theorem scaledCompanion_nonsingular (I : Finset ℕ)
    (hI : ∀ a∈I, 0<a) : (scaledCompanion p I).det ≠ 0 := by
  rw [scaledCompanion,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))) (actual_companion_nonsingular I hI)

theorem actual_companion_replacement_gain (I : Finset ℕ)
    (hI : ∀ a∈I, 0<a) (e : I ≃ κ ⊕ μ)
    (L R : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ)
    (hL : L.det ≠ 0) (hR : R.det ≠ 0)
    (vL : padicValRat p L.det = 0) (vR : padicValRat p R.det = 0)
    (u : κ → ℚ) (V : Matrix μ κ ℚ)
    (hu : ∀ i, u i ≠ 0 ∧ padicValRat p (u i)=0)
    (T : Matrix (κ ⊕ μ) (κ ⊕ μ) ℚ)
    (hT : T=(replacementBasis u V).transpose *
      (L * Matrix.reindex e e (scaledCompanion p I) * R) * replacementBasis u V)
    (h11 : ∀ i j : κ, good p (T (Sum.inl i) (Sum.inl j) / (p:ℚ)^2))
    (h12 : ∀ (i : κ) (j : μ), good p (T (Sum.inl i) (Sum.inr j) / p))
    (h21 : ∀ (i : μ) (j : κ), good p (T (Sum.inr i) (Sum.inl j) / p))
    (h22 : ∀ i j : μ, good p (T (Sum.inr i) (Sum.inr j))) :
    (2*Fintype.card κ:ℕ) ≤ padicValRat p (scaledCompanion p I).det := by
  let A := Matrix.reindex e e (scaledCompanion p I)
  have ha : A.det ≠ 0 := by
    rw [show A.det=(scaledCompanion p I).det from Matrix.det_reindex_self e _]
    exact scaledCompanion_nonsingular p I hI
  have hla : (L*A*R).det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hL ha) hR
  have hv := replacement_double_gain p (L*A*R) u V hu hla T hT h11 h12 h21 h22
  rw [val_det_unit_change p A L R ha hL hR vL vR,
    show A.det=(scaledCompanion p I).det from Matrix.det_reindex_self e _] at hv
  exact hv

end D5.S3.Arith.Primes.WSS.ReflectedDeterminantValuation
