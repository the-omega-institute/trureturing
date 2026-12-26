/- GID: D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/IntegralKraus
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: Integral trace-preserving families with constant column sums -/

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus

open Matrix

private theorem column_one_slot {A : Type*} [Fintype A] (f : A → ℤ)
    (h : ∑ i, f i ^ 2 = 1) :
    ∃ i, (f i = 1 ∨ f i = -1) ∧ ∀ j, j ≠ i → f j = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    simp [hnone] at h
  have hbound (j : A) : f j ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun a => f a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hsq : f i ^ 2 = 1 := by
    have hp : 0 < f i ^ 2 := sq_pos_of_ne_zero hi
    linarith [hbound i]
  refine ⟨i, sq_eq_one_iff.mp hsq, ?_⟩
  intro j hj
  have hz : ∑ k ∈ Finset.univ.erase i, f k ^ 2 = 0 := by
    have hsplit := Finset.sum_erase_add (s := Finset.univ) (fun k => f k ^ 2) (Finset.mem_univ i)
    linarith
  have hjBound : f j ^ 2 ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (f := fun a => f a ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  by_contra hne
  exact (not_lt_of_ge hjBound) (sq_pos_of_ne_zero hne)

theorem integral_kraus_permutation {ι I : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype I] (K : I → Matrix ι ι ℤ)
    (h : ∑ j, (K j)ᵀ * K j = 1)
    (columnSums : ∃ c : I → ℤ, ∀ j x, ∑ y, K j y x = c j) :
    ∃ (j : I) (σ : Equiv.Perm ι) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      (∀ y x, K j y x = if y = σ x then sign else 0) ∧
      (∀ k, k ≠ j → K k = 0) := by
  classical
  obtain ⟨c, hc⟩ := columnSums
  have hEnergy (x : ι) : ∑ p : I × ι, K p.1 p.2 x ^ 2 = 1 := by
    have hx := congrArg (fun M : Matrix ι ι ℤ => M x x) h
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two,
      Matrix.one_apply_eq, Fintype.sum_prod_type] using hx
  choose slot hSign hOnly using fun x => column_one_slot (fun p : I × ι => K p.1 p.2 x) (hEnergy x)
  have hsum (x : ι) : c (slot x).1 = K (slot x).1 (slot x).2 x := by
    rw [← hc (slot x).1 x]
    refine Finset.sum_eq_single (slot x).2 (fun y _ hy => hOnly x ((slot x).1, y) ?_) (by simp)
    intro he
    exact hy (congrArg Prod.snd he)
  have hzero (x : ι) (k : I) (hk : k ≠ (slot x).1) : c k = 0 := by
    rw [← hc k x]
    exact Finset.sum_eq_zero (fun y _ => hOnly x (k,y) fun he => hk (congrArg Prod.fst he))
  let x0 : ι := Classical.choice inferInstance
  let j := (slot x0).1
  have hsg : c j = 1 ∨ c j = -1 := by
    rw [show c j = K (slot x0).1 (slot x0).2 x0 from hsum x0]
    exact hSign x0
  have hJ (x : ι) : (slot x).1 = j := by
    by_contra hn
    have hz := hzero x j (Ne.symm hn)
    rcases hsg with he | he <;> omega
  have hRest (k : I) (hk : k ≠ j) : K k = 0 := by
    ext y x
    have hh : (k,y) ≠ slot x := fun he => hk ((congrArg Prod.fst he).trans (hJ x))
    exact hOnly x (k,y) hh
  let σ : ι → ι := fun x => (slot x).2
  have hEntry (y x : ι) : K j y x = if y = σ x then c j else 0 := by
    by_cases hy : y = σ x
    · subst y
      rw [ite_eq_left rfl, ← hJ x, hsum x]
    · rw [ite_eq_right hy]
      exact hOnly x (j,y) (fun he => hy (congrArg Prod.snd he))
  have hσ : Function.Injective σ := by
    intro x y he
    by_contra hxy
    have hxyEntry := congrArg (fun M : Matrix ι ι ℤ => M x y) h
    simp only [Matrix.sum_apply, Matrix.one_apply_ne hxy] at hxyEntry
    have hsingle : ∑ k, ((K k)ᵀ * K k) x y = ((K j)ᵀ * K j) x y := by
      refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
      rw [hRest k hk]
      simp
    rw [hsingle, Matrix.mul_apply] at hxyEntry
    simp only [Matrix.transpose_apply, hEntry, ← he] at hxyEntry
    have hy' : ∑ a : ι, (if a = σ x then c j else 0) * (if a = σ x then c j else 0) = c j * c j := by
      simp [Finset.sum_ite_eq', ite_mul]
    rw [hy'] at hxyEntry
    rcases hsg with hs | hs <;> simp [hs] at hxyEntry
  exact ⟨j, Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.mp hσ⟩, c j, hsg, hEntry, hRest⟩


end D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
