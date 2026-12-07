/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/WernerPauliCoupling
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/WernerPauliCoupling
   mirror-E: none(waiver:kernel-checked-finite-pauli-coupling)
   anchors: []
   utility: none
   digest: A sharp Werner interval for singlet transport with fixed Pauli marginals. -/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling

noncomputable section

private abbrev Table := Matrix (Fin 4) (Fin 4) ℝ

def HasPauliMarginals (p₀ a b : ℝ) (m : Table) : Prop :=
  (∀ i j, 0 ≤ m i j) ∧
  (∀ i, (∑ j, m i j) = (![p₀,a,a,b] : Fin 4 → ℝ) i) ∧
  (∀ j, (∑ i, m i j) = (![p₀,a,a,b] : Fin 4 → ℝ) j)

private def IsWernerCoupling (p₀ a b r : ℝ) (m : Table) : Prop :=
  HasPauliMarginals p₀ a b m ∧
  m 0 1 + m 1 0 + m 2 3 + m 3 2 = r ∧
  m 0 2 + m 2 0 + m 1 3 + m 3 1 = r ∧
  m 0 3 + m 3 0 + m 1 2 + m 2 1 = r

private theorem exists_wernerCoupling_iff (p₀ a b r : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hap : a ≤ p₀) (ht : p₀ + 2*a + b = 1) :
    (∃ m, IsWernerCoupling p₀ a b r m) ↔ 0 ≤ r ∧ r ≤ 1/3 ∧ r ≤ a+b := by
  constructor
  · rintro ⟨m, ⟨hn, hr, hc⟩, hx, hy, hz⟩
    have hR0 := hr 0
    have hR1 := hr 1
    have hR2 := hr 2
    have hR3 := hr 3
    have hC2 := hc 2
    have hC3 := hc 3
    norm_num [Fin.sum_univ_four] at hR0 hR1 hR2 hR3 hC2 hC3
    refine ⟨?_, ?_, ?_⟩
    · linarith [hn 0 1, hn 1 0, hn 2 3, hn 3 2]
    · linarith [hn 0 0, hn 1 1, hn 2 2, hn 3 3]
    · linarith [hn 2 2, hn 2 3, hn 3 2, hn 3 3]
  · rintro ⟨hr, hthird, hsum⟩
    let z := max 0 (r-a)
    let x := max 0 ((r+z-b)/2)
    have hz0 : 0 ≤ z := le_max_left _ _
    have hz1 : z ≤ b := max_le hb (by linarith)
    have hz2 : z ≤ r/2 := max_le (by linarith) (by linarith)
    have hz3 : r-a ≤ z := le_max_right _ _
    have hx0 : 0 ≤ x := le_max_left _ _
    have hx1 : x ≤ r/2 := max_le (by linarith) (by linarith)
    have hx2 : (r+z-b)/2 ≤ x := le_max_right _ _
    have hbudget : 2*x+z ≤ p₀ := by
      by_cases h : r-a ≤ 0
      · have hz : z = 0 := max_eq_left h
        dsimp only [x]
        rw [hz]
        rcases le_total 0 ((r + 0 - b) / 2) with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · have hz : z = r-a := max_eq_right (by linarith)
        dsimp only [x]
        rcases le_total 0 ((r+z-b)/2) with h' | h'
        · rw [max_eq_right h', hz]
          linarith
        · rw [max_eq_left h']
          linarith
    let m : Table := !![p₀-2*x-z, x, x, z;
                         x, a-r+z, r/2-z, r/2-x;
                         x, r/2-z, a-r+z, r/2-x;
                         z, r/2-x, r/2-x, b-r-z+2*x]
    refine ⟨m, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [m] <;> linarith
    · intro i
      fin_cases i <;> norm_num [m, Fin.sum_univ_four] <;> ring
    · intro j
      fin_cases j <;> norm_num [m, Fin.sum_univ_four] <;> ring
    all_goals
      norm_num [m]
      ring

private theorem exists_hopfWerner_iff (c d t : ℝ)
    (hcd : c ≤ d) (hnd : -c ≤ d) (hcp : 2*d ≤ 1+c) :
    (∃ m, IsWernerCoupling ((1+c+2*d)/4) ((1-c)/4) ((1+c-2*d)/4) ((1-t)/4) m) ↔
      max (-(1:ℝ)/3) (2*d-1) ≤ t ∧ t ≤ 1 := by
  rw [exists_wernerCoupling_iff _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by ring)]
  rw [max_le_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

private def pauliSign : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- Singlet correlation after both Pauli conjugations, before the common rotation. -/
private def singletCorrelation (m : Table) (axis : Fin 3) : ℝ :=
  -(∑ i, ∑ j, m i j * pauliSign i axis * pauliSign j axis)

private theorem isWernerCoupling_iff_singletCorrelation {p₀ a b t : ℝ} {m : Table}
    (ht : p₀ + 2*a + b = 1) (hm : HasPauliMarginals p₀ a b m) :
    IsWernerCoupling p₀ a b ((1-t)/4) m ↔ ∀ axis, singletCorrelation m axis = -t := by
  have hr0 := hm.2.1 0
  have hr1 := hm.2.1 1
  have hr2 := hm.2.1 2
  have hr3 := hm.2.1 3
  norm_num [Fin.sum_univ_four] at hr0 hr1 hr2 hr3
  constructor
  · rintro ⟨_, hx, hy, hz⟩ axis
    fin_cases axis <;> norm_num [singletCorrelation, Fin.sum_univ_four, pauliSign] <;> linarith
  · intro hs
    have hx := hs 0
    have hy := hs 1
    have hz := hs 2
    norm_num [singletCorrelation, Fin.sum_univ_four, pauliSign] at hx hy hz
    exact ⟨hm, by linarith, by linarith, by linarith⟩

private theorem exists_hopfSingletCorrelation_iff (c d t : ℝ)
    (hcd : c ≤ d) (hnd : -c ≤ d) (hcp : 2*d ≤ 1+c) :
    (∃ m, HasPauliMarginals ((1+c+2*d)/4) ((1-c)/4) ((1+c-2*d)/4) m ∧
      ∀ axis, singletCorrelation m axis = -t) ↔
      max (-(1:ℝ)/3) (2*d-1) ≤ t ∧ t ≤ 1 := by
  rw [← exists_hopfWerner_iff _ _ _ hcd hnd hcp]
  constructor
  · rintro ⟨m, hm, ht⟩
    exact ⟨m, (isWernerCoupling_iff_singletCorrelation (by ring) hm).2 ht⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, hm.1, (isWernerCoupling_iff_singletCorrelation (by ring) hm.1).1 hm⟩

/-- The Pauli signs preserve the diagonal shape of the input singlet tensor. -/
def singletTensor (m : Table) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (singletCorrelation m)

private theorem rotateWerner_iff (m : Table) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R.transpose * R = 1) (t : ℝ) :
    R * singletTensor m * R.transpose = (-t) • 1 ↔
      ∀ axis, singletCorrelation m axis = -t := by
  have hInv : R * R.transpose = 1 := mul_eq_one_comm.mp hR
  have hd : singletTensor m = (-t) • 1 ↔ ∀ axis, singletCorrelation m axis = -t := by
    constructor
    · intro h axis
      simpa [singletTensor] using congrArg (fun C => C axis axis) h
    · intro h
      ext i j
      by_cases hij : i = j
      · subst j
        simpa [singletTensor] using h i
      · simp [singletTensor, Matrix.diagonal_apply_ne, hij]
  rw [← hd]
  constructor
  · intro h
    calc
      singletTensor m = (R.transpose * R) * singletTensor m * (R.transpose * R) := by
        rw [hR, Matrix.one_mul, Matrix.mul_one]
      _ = R.transpose * (R * singletTensor m * R.transpose) * R := by
        simp only [Matrix.mul_assoc]
      _ = (-t) • 1 := by rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR]
  · intro h
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hInv]

/-- With fixed Pauli marginals and a common rotation, the exact Werner interval. -/
theorem exists_hopfWernerTensor_iff (c d t : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hcd : c ≤ d) (hnd : -c ≤ d) (hcp : 2*d ≤ 1+c) (hR : R.transpose * R = 1) :
    (∃ m, HasPauliMarginals ((1+c+2*d)/4) ((1-c)/4) ((1+c-2*d)/4) m ∧
      R * singletTensor m * R.transpose = (-t) • 1) ↔
      max (-(1:ℝ)/3) (2*d-1) ≤ t ∧ t ≤ 1 := by
  simpa only [rotateWerner_iff _ R hR t] using exists_hopfSingletCorrelation_iff c d t hcd hnd hcp

end

end D5.S3.Quantum.AURICOmega.HopfTransport.WernerPauliCoupling
