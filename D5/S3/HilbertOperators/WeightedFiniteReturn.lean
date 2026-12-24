/- GID: D5/S3/HilbertOperators/WeightedFiniteReturn
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/WeightedFiniteReturn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dimension of a norm-preserving subspace forces a reverse pairing bound for the weighted return. -/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open BigOperators

namespace D5.S3.HilbertOperators.WeightedFiniteReturn

private theorem simultaneous_low_coordinates {d k : ℕ}
    (F : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (S : Submodule ℂ (Fin d → ℂ)) (hS : k ≤ Module.finrank ℂ S)
    (i j : Fin d) (hij : i.val + j.val < k) :
    ∃ x : Fin d → ℂ, x ∈ S ∧ x ≠ 0 ∧
      (∀ l : Fin d, l < i → x l = 0) ∧
      (∀ l : Fin d, l < j → F x l = 0) := by
  let A : S →ₗ[ℂ] (Fin i.val → ℂ) :=
    LinearMap.pi fun a => (LinearMap.proj ⟨a.val, a.isLt.trans i.isLt⟩).comp S.subtype
  let B : S →ₗ[ℂ] (Fin j.val → ℂ) :=
    LinearMap.pi fun b => (LinearMap.proj ⟨b.val, b.isLt.trans j.isLt⟩).comp (F.comp S.subtype)
  let T := A.prod B
  have hnoninj : ¬ Function.Injective T := by
    intro ht
    have ht' := LinearMap.finrank_le_finrank_of_injective ht
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at ht'
    omega
  rw [injective_iff_map_eq_zero] at hnoninj
  push Not at hnoninj
  obtain ⟨z, hz, hzne⟩ := hnoninj
  have hzA : A z = 0 := congrArg Prod.fst hz
  have hzB : B z = 0 := congrArg Prod.snd hz
  refine ⟨(z : Fin d → ℂ), z.property, ?_, ?_, ?_⟩
  · intro h
    apply hzne
    exact Subtype.ext h
  · intro l hl
    have h := congrFun hzA ⟨l.val, hl⟩
    simpa [A] using h
  · intro l hl
    have h := congrFun hzB ⟨l.val, hl⟩
    simpa [B] using h

/-- Every pair of spectral indices whose sum is below the preserved dimension
gives a lower bound for the squared weighted return norm. -/
theorem weighted_return_lower_bound {d k : ℕ}
    (qin qout : Fin d → ℝ) (F : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (S : Submodule ℂ (Fin d → ℂ)) (C : ℝ)
    (hqin : Monotone qin) (hqout : Monotone qout)
    (hqinpos : ∀ i, 0 < qin i) (hqoutpos : ∀ i, 0 < qout i)
    (hS : k ≤ Module.finrank ℂ S)
    (hiso : ∀ x ∈ S, (∑ i, Complex.normSq (F x i)) = ∑ i, Complex.normSq (x i))
    (hC : ∀ x, (∑ i, qout i * Complex.normSq (F x i)) ≤
      C * ∑ i, (qin i)⁻¹ * Complex.normSq (x i)) :
    ∀ i j : Fin d, i.val + j.val < k → qin i * qout j ≤ C := by
  intro i j hij
  obtain ⟨x, hxS, hxne, hxlow, hFlow⟩ := simultaneous_low_coordinates F S hS i j hij
  have hweighted : qin i * (∑ l, (qin l)⁻¹ * Complex.normSq (x l)) ≤
      ∑ l, Complex.normSq (x l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l < i
    · simp [hxlow l hl]
    · have hmono := hqin (le_of_not_gt hl)
      have hratio : qin i * (qin l)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one (hqinpos l)).2 hmono
      rw [← mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hratio (Complex.normSq_nonneg (x l))
  have houtput : qout j * (∑ l, Complex.normSq (F x l)) ≤
      ∑ l, qout l * Complex.normSq (F x l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : l < j
    · simp [hFlow l hl]
    · exact mul_le_mul_of_nonneg_right (hqout (le_of_not_gt hl)) (Complex.normSq_nonneg _)
  have hpositive : 0 < ∑ l, (qin l)⁻¹ * Complex.normSq (x l) := by
    have hcoord : ∃ l, x l ≠ 0 := by
      by_contra h
      push Not at h
      exact hxne (funext h)
    obtain ⟨l, hl⟩ := hcoord
    apply Finset.sum_pos'
    · intro a _
      exact mul_nonneg (inv_nonneg.mpr (hqinpos a).le) (Complex.normSq_nonneg _)
    · exact ⟨l, Finset.mem_univ l, mul_pos (inv_pos.mpr (hqinpos l)) (Complex.normSq_pos.mpr hl)⟩
  have hbound := calc
    (qin i * qout j) * (∑ l, (qin l)⁻¹ * Complex.normSq (x l)) =
      qout j * (qin i * (∑ l, (qin l)⁻¹ * Complex.normSq (x l))) := by ring
    _ ≤ qout j * (∑ l, Complex.normSq (x l)) :=
      mul_le_mul_of_nonneg_left hweighted (hqoutpos j).le
    _ = qout j * (∑ l, Complex.normSq (F x l)) := by rw [hiso x hxS]
    _ ≤ ∑ l, qout l * Complex.normSq (F x l) := houtput
    _ ≤ C * (∑ l, (qin l)⁻¹ * Complex.normSq (x l)) := hC x
  exact le_of_mul_le_mul_right hbound hpositive

end D5.S3.HilbertOperators.WeightedFiniteReturn
