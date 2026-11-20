/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity
   generality: G
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/PeriodicMPSBlockRigidity
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPSParentIntersection]
   utility: none
   digest: Blocking uniform traces recovers the multiplication of the bond algebra. -/
import D5.S3.Quantum.TensorNetworks.PeriodicMPSParentIntersection
import Mathlib.LinearAlgebra.Isomorphisms

/-! Blocking a uniform trace tensor into lengths two, two and at least two. -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion

open PeriodicMPSParentIntersection
open scoped BigOperators Matrix

noncomputable section

/-- Products of every exact length at least two span the bond algebra. -/
theorem wordMatrix_span (P : Fin 2 → Bond) (hP : TwoSiteSpanning P) (m : ℕ) :
    Submodule.span ℂ (Set.range (wordMatrix P (n := m + 2))) = ⊤ := by
  classical
  induction m with
  | zero =>
    apply top_unique
    rw [← hP]
    apply Submodule.span_mono
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨![i, j], by simp [wordMatrix, List.ofFn_succ]⟩
  | succ m ih =>
    let V := Submodule.span ℂ (Set.range (wordMatrix P (n := (m + 2) + 1)))
    have hmul (X : Bond) (i : Fin 2) : X * P i ∈ V := by
      have hX : X ∈ Submodule.span ℂ (Set.range (wordMatrix P (n := m + 2))) := by
        rw [ih]
        trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
      rw [← hc, Finset.sum_mul]
      apply V.sum_mem
      intro w _
      rw [smul_mul_assoc, ← wordMatrix_snoc]
      exact V.smul_mem _ (Submodule.subset_span ⟨Fin.snoc w i, rfl⟩)
    have hI : (1 : Bond) ∈ Submodule.span ℂ
        (Set.range fun p : Fin 2 × Fin 2 => P p.1 * P p.2) := by
      rw [hP]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hI
    apply top_unique
    intro X _
    change X ∈ V
    rw [← mul_one X, ← hc, Finset.mul_sum]
    apply V.sum_mem
    intro p _
    rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    exact V.smul_mem _ (hmul _ p.2)

private theorem exists_equiv_of_ker_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] Bond) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : LinearMap.ker f = LinearMap.ker g) :
    ∃ S : Bond ≃ₗ[ℂ] Bond, ∀ x, S (f x) = g x := by
  refine ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (g.quotKerEquivOfSurjective hg)), ?_⟩
  intro x
  simp [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- A trace identity for three spanning block families gives changes of coordinates on the bond
algebra. The two equal-length blocks share the same change of coordinates. -/
theorem block_equivs {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : ι → Bond) (C D : κ → Bond)
    (hA : Submodule.span ℂ (Set.range A) = ⊤) (hB : Submodule.span ℂ (Set.range B) = ⊤)
    (hC : Submodule.span ℂ (Set.range C) = ⊤) (hD : Submodule.span ℂ (Set.range D) = ⊤)
    (h : ∀ i j k, (A i * A j * C k).trace = (B i * B j * D k).trace) :
    ∃ S T : Bond ≃ₗ[ℂ] Bond, (∀ i, S (A i) = B i) ∧ (∀ k, T (C k) = D k) ∧
      ∀ X Y Z, (X * Y * Z).trace = (S X * S Y * T Z).trace := by
  classical
  let a := Fintype.linearCombination ℂ A
  let b := Fintype.linearCombination ℂ B
  let c := Fintype.linearCombination ℂ C
  let d := Fintype.linearCombination ℂ D
  have ha : Function.Surjective a := (LinearMap.range_eq_top).mp (by simpa [a] using hA)
  have hb : Function.Surjective b := (LinearMap.range_eq_top).mp (by simpa [b] using hB)
  have hc : Function.Surjective c := (LinearMap.range_eq_top).mp (by simpa [c] using hC)
  have hd : Function.Surjective d := (LinearMap.range_eq_top).mp (by simpa [d] using hD)
  have hlin (x y : ι → ℂ) (z : κ → ℂ) :
      (a x * a y * c z).trace = (b x * b y * d z).trace := by
    simp only [a, b, c, d, Fintype.linearCombination_apply, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, h]
  have hab : LinearMap.ker a = LinearMap.ker b := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro Z
      obtain ⟨y, hy⟩ := hb 1
      obtain ⟨z, hz⟩ := hd Z
      simpa [hx, hy, hz] using (hlin x y z).symm
    · intro hx
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro Z
      obtain ⟨y, hy⟩ := ha 1
      obtain ⟨z, hz⟩ := hc Z
      simpa [hx, hy, hz] using hlin x y z
  have hcd : LinearMap.ker c = LinearMap.ker d := by
    ext z
    simp only [LinearMap.mem_ker]
    constructor
    · intro hz
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro X
      obtain ⟨x, hx⟩ := hb X
      obtain ⟨y, hy⟩ := hb 1
      rw [Matrix.trace_mul_comm (d z) X]
      simpa [hz, hx, hy] using (hlin x y z).symm
    · intro hz
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro X
      obtain ⟨x, hx⟩ := ha X
      obtain ⟨y, hy⟩ := ha 1
      rw [Matrix.trace_mul_comm (c z) X]
      simpa [hz, hx, hy] using hlin x y z
  obtain ⟨S, hS⟩ := exists_equiv_of_ker_eq a b ha hb hab
  obtain ⟨T, hT⟩ := exists_equiv_of_ker_eq c d hc hd hcd
  refine ⟨S, T, ?_, ?_, ?_⟩
  · intro i
    simpa [a, b] using hS (Pi.single i 1)
  · intro k
    simpa [c, d] using hT (Pi.single k 1)
  · intro X Y Z
    obtain ⟨x, rfl⟩ := ha X
    obtain ⟨y, rfl⟩ := ha Y
    obtain ⟨z, rfl⟩ := hc Z
    simpa only [hS, hT] using hlin x y z

/-- A matrix that commutes with the entire bond algebra is scalar. -/
theorem exists_smul_one_of_commutes (M : Bond) (h : ∀ X : Bond, M * X = X * M) :
    ∃ c : ℂ, M = c • (1 : Bond) := by
  have hm : M ∈ Set.center Bond := Semigroup.mem_center_iff.mpr (fun X => (h X).symm)
  rw [Matrix.center_eq_range] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, hc.symm.trans (by simp [Matrix.scalar, Matrix.smul_one_eq_diagonal])⟩

/-- A common change of coordinates on the first two blocks of the cyclic trace form is
a nonzero scalar times an algebra automorphism. -/
theorem block_multiplication_rigidity (S T : Bond ≃ₗ[ℂ] Bond)
    (h : ∀ X Y Z, (X * Y * Z).trace = (S X * S Y * T Z).trace) :
    ∃ (c : ℂ) (φ : Bond ≃ₐ[ℂ] Bond), c ≠ 0 ∧ ∀ X, S X = c • φ X := by
  have hmul (X Y : Bond) : S (X * Y) * S 1 = S X * S Y := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro W
    obtain ⟨Z, rfl⟩ := T.surjective W
    rw [← h (X * Y) 1 Z, mul_one, h X Y Z]
  have hcommute (W : Bond) : S 1 * W = W * S 1 := by
    obtain ⟨Y, rfl⟩ := S.surjective W
    simpa only [one_mul] using (hmul 1 Y).symm
  obtain ⟨c, hc⟩ := exists_smul_one_of_commutes (S 1) hcommute
  have hc₀ : c ≠ 0 := by
    intro he
    rw [he, zero_smul, map_eq_zero_iff S S.injective] at hc
    exact one_ne_zero hc
  let L : Bond ≃ₗ[ℂ] Bond := S.trans (LinearEquiv.smulOfNeZero ℂ Bond c⁻¹ (inv_ne_zero hc₀))
  have hL (X : Bond) : L X = c⁻¹ • S X := rfl
  have hscale (X : Bond) : c • L X = S X := by
    rw [hL, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
  have hLone : L 1 = 1 := by
    rw [hL, hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have hLmul (X Y : Bond) : L (X * Y) = L X * L Y := by
    have hm : c • S (X * Y) = S X * S Y := by
      simpa only [hc, Matrix.mul_smul, mul_one] using hmul X Y
    rw [hL, hL, hL, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← hm, smul_smul]
    congr 1
    rw [mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
  exact ⟨c, AlgEquiv.ofLinearEquiv L hLone hLmul, hc₀, fun X => (hscale X).symm⟩

end

end D5.S3.Quantum.TensorNetworks.PeriodicMPSFullTraceInversion
