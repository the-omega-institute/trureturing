/- GID: D5/S3/Arith/CyclotomicFields/ReflectionTwoResidues
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionTwoResidues
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: An exact two-row linear criterion reads the descended golden and wild coordinates. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.ReflectionTwoResidues

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- A prescribed golden coordinate with zero wild coordinate exists exactly
when the columns supply a nonzero golden unit on the wild kernel. -/
theorem twoRowCriterion (s : Finset ι) (gold wild : ι → K) :
    (∃ c : ι → K, (∑ i ∈ s, c i * gold i) = 1 ∧
                   (∑ i ∈ s, c i * wild i) = 0) ↔
    (∃ i ∈ s, wild i = 0 ∧ gold i ≠ 0) ∨
    (∃ i ∈ s, ∃ j ∈ s, gold i * wild j - gold j * wild i ≠ 0) := by
  classical
  constructor
  · rintro ⟨c,h₁,h₂⟩
    by_contra H
    push Not at H
    by_cases H₀ : ∃ j ∈ s, wild j ≠ 0
    · obtain ⟨j,hj,hj₀⟩ := H₀
      have heq (i : ι) (hi : i ∈ s) :
          c i * gold i * wild j = c i * wild i * gold j := by
        have h : gold i * wild j = gold j * wild i :=
          sub_eq_zero.mp (H.2 i hi j hj)
        calc
          c i * gold i * wild j = c i * (gold i * wild j) := by ring
          _ = c i * (gold j * wild i) := by rw [h]
          _ = c i * wild i * gold j := by ring
      have hs := Finset.sum_congr rfl heq
      rw [← Finset.sum_mul, ← Finset.sum_mul, h₁,h₂,one_mul,zero_mul] at hs
      exact hj₀ hs
    · push Not at H₀
      have hs : (∑ i ∈ s,c i * gold i)=0 := Finset.sum_eq_zero fun i hi => by
        rw [H.1 i hi (H₀ i hi),mul_zero]
      exact zero_ne_one (hs.symm.trans h₁)
  · rintro (⟨i,hi,hw,hg⟩ | ⟨i,hi,j,hj,hD⟩)
    · refine ⟨fun k => if k=i then (gold i)⁻¹ else 0, ?_, ?_⟩
      · simp [ite_mul, Finset.sum_ite_eq', hi, hg]
      · simp [ite_mul, Finset.sum_ite_eq', hi, hw]
    · let D := gold i * wild j - gold j * wild i
      let a := D⁻¹ * wild j
      let b := -(D⁻¹ * wild i)
      refine ⟨fun k => (if k=i then a else 0)+(if k=j then b else 0), ?_, ?_⟩
      · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', hi, hj, ite_true]
        calc
          a*gold i + b*gold j = D⁻¹ * D := by dsimp [a,b,D]; ring
          _ = 1 := inv_mul_cancel₀ hD
      · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', hi, hj, ite_true]
        dsimp [a,b]
        ring

#print axioms D5.S3.Arith.CyclotomicFields.ReflectionTwoResidues.twoRowCriterion
end D5.S3.Arith.CyclotomicFields.ReflectionTwoResidues
