/- GID: D5/S3/VertexAlgebra/StateField/C48PrimaryTripleTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weight-four Zhu multiplication on grade three and the triple trace. -/

import D5.S3.VertexAlgebra.StateField.C48EvenPrimaryTrace
import D5.S3.VertexAlgebra.Lattice.NormFourZhuAlgebra.Core

/-! The weight-four primary mode restrictions make the ordinary Zhu product
act multiplicatively on grade three. Two applications reduce the ordered
triple trace to ordinary one-point traces. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48PrimaryTripleTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48EvenPrimaryTrace (kills_vacuum_descendant)
open C48MixedPrimaryTrace (primary_commutator translation_mode_of_conformal)
open BorcherdsPermutations (modesOfStateField)
open LatticeHalfFockGroundRightCurrentTransport (residueWeight)
open LatticeHalfFockGroundRightCurrentTransport.Calculus
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators VertexOperator

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {F : StateFieldVertexAlgebra V} (G : Grading F)
variable {ω : V} {form : BilinForm ℂ V}

local notation "μ" => modesOfStateField F.stateField

/-- The raising mode `e_k` from grade `k` to grade three vanishes below grade three. -/
theorem weightFour_mode_on_lower_grade {e : V} (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk₃ : k < 3) {x : V} (hx : x ∈ G.grade k) :
    μ k e x = 0 := by
  have on_span {u : V} (hx : x ∈ Submodule.span ℂ {u}) (hu : μ k e u = 0) :
      μ k e x = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
    rw [← hc, map_smul, hu, smul_zero]
  interval_cases k
  · exact on_span (grades.vacuum_span ▸ hx) (F.creativity e 0 (by decide))
  · rw [gradeOne, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · have comm := primary_commutator (translation_mode_of_conformal translate)
      (by rw [translate]) (h := 4) (by simpa using weightE) highestE
    have kill := kills_vacuum_descendant (fun m j => comm m j F.vacuum) (-2) 2
      (by decide) (by decide)
    change μ 2 e (μ (-1) ω F.vacuum) = 0 at kill
    rw [show μ (-1) ω F.vacuum = ω from F.creation ω] at kill
    exact on_span (grades.conformal_span ▸ hx) kill

/-- The lowering modes of a weight-four primary vanish on grade three by
adjointness on the lower grades and truncation in negative degrees. -/
theorem weightFour_high_mode_on_gradeThree {e : V} (he : e ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (k : ℤ) (x y : V), form (μ k e x) y = form x (μ (6 - k) e y))
    {k : ℤ} (hk : 4 ≤ k) {x : V} (hx : x ∈ G.grade 3) :
    μ k e x = 0 := by
  have mem : μ k e x ∈ G.grade (6 - k) := by
    simpa only [show (4 : ℤ) + 3 - k - 1 = 6 - k by omega] using G.mode_mem he hx k
  by_cases neg : 6 - k < 0
  · rwa [G.negative _ neg, Submodule.mem_bot] at mem
  have pair {y : V} (hy : y ∈ G.grade (6 - k)) : form (μ k e x) y = 0 := by
    rw [adjE, weightFour_mode_on_lower_grade G grades gradeOne translate weightE highestE
      (by omega) (by omega) hy, map_zero]
  have on_span {u : V} (span : G.grade (6 - k) = Submodule.span ℂ {u})
      (norm : form u u ≠ 0) : μ k e x = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (span ▸ mem)
    have hu := pair (span ▸ Submodule.mem_span_singleton_self u)
    rw [← hc, form.map_smul₂, smul_eq_mul, mul_eq_zero] at hu
    rw [← hc, hu.resolve_right norm, zero_smul]
  have hk₆ : k ≤ 6 := by omega
  interval_cases k
  · exact on_span grades.conformal_span (by rw [grades.conformal_norm]; norm_num)
  · rwa [show (6 : ℤ) - 5 = 1 by decide, gradeOne, Submodule.mem_bot] at mem
  · exact on_span grades.vacuum_span (by rw [grades.vacuum_norm]; norm_num)

private theorem stateField_fullLaw (e b : V) :
    fullLaw (F.stateField e) (F.stateField b) (fun r => F.stateField (μ r e b)) 0 := by
  have binom (p : ℤ) (i : ℕ) : integerBinomial p i = Ring.choose (p : ℂ) i :=
    Ring.map_choose (Int.castRingHom ℂ) p i
  intro p q r x
  obtain ⟨hl, hf, hs, law⟩ := F.borcherds e b x p q r
  have left : leftTerm (fun t => F.stateField (μ t e b)) 0 p q r x =
      (fun i : ℕ => integerBinomial p i • μ (p + q - i) (μ (r + i) e b) x) := by
    funext i
    simp only [leftTerm, Int.cast_zero, zero_div, add_zero, ← binom]
    rfl
  have first : firstTerm (F.stateField e) (F.stateField b) p q r x =
      (fun i : ℕ => ((-1 : ℂ) ^ i * integerBinomial r i) •
        μ (p + r - i) e (μ (q + i) b x)) := by
    funext i
    simp only [firstTerm, residueWeight, ← binom]
    rfl
  have second : secondTerm (F.stateField e) (F.stateField b) p q r x =
      (fun i : ℕ => ((-1 : ℂ) ^ i * integerBinomial r i) •
        (epsilon r • μ (q + r - i) b (μ (p + i) e x))) := by
    funext i
    simp only [secondTerm, residueWeight, ← binom, epsilon]
    rfl
  rw [left, first, second]
  simp_rw [smul_sub] at law
  rw [finsum_sub_distrib hf hs] at law
  exact ⟨hl, hf, hs, law⟩

/-- The five ordinary Zhu summands for a weight-four primary acting on an
arbitrary homogeneous state give the ordered zero-mode product on grade three. -/
theorem weightFour_zhu_gradeThree {d : ℤ} {e b : V}
    (he : e ∈ G.grade 4) (hb : b ∈ G.grade d)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (k : ℤ) (x y : V), form (μ k e x) y = form x (μ (6 - k) e y)) :
    (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) • G.iterateBlock he hb i 3) =
      G.modeProduct he hb 3 3 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let A := F.stateField e
  let B := F.stateField b
  have raw := Lattice.NormFourZhuAlgebra.Core.natural_left_residue A B
    (fun r => F.stateField (μ r e b)) (stateField_fullLaw e b) 4 (d - 1) (-1) (x : V)
  have first : (∑ᶠ j : ℕ, firstTerm A B 4 (d - 1) (-1) (x : V) j) =
      μ 3 e (μ (d - 1) b x) := by
    rw [finsum_eq_single _ 0]
    · simp [firstTerm, residueWeight, A, B, modesOfStateField]
    · intro j hj
      have mem : μ (d - 1 + j) b x ∈ G.grade (3 - j) := by
        simpa only [show d + 3 - (d - 1 + (j : ℤ)) - 1 = 3 - j by omega] using
          G.mode_mem hb x.property (d - 1 + j)
      have zero : μ (3 - j) e (μ (d - 1 + j) b x) = 0 := by
        by_cases neg : (3 : ℤ) - j < 0
        · rw [G.negative _ neg, Submodule.mem_bot] at mem
          rw [mem, map_zero]
        · exact weightFour_mode_on_lower_grade G grades gradeOne translate weightE highestE
            (by omega) (by omega) mem
      change residueWeight (-1) j • μ (3 - j) e (μ (d - 1 + j) b x) = 0
      rw [zero, smul_zero]
  have second : (∑ᶠ j : ℕ, secondTerm A B 4 (d - 1) (-1) (x : V) j) = 0 := by
    have kill (j : ℕ) : μ (4 + j) e x = 0 :=
      weightFour_high_mode_on_gradeThree G he grades gradeOne translate weightE highestE adjE
        (by omega) x.property
    change (∑ᶠ j : ℕ, residueWeight (-1) j •
      ((-1 : ℂ) ^ (-1 : ℤ) • μ (d - 1 + (-1) - j) b (μ (4 + j) e x))) = 0
    simp only [kill, map_zero, smul_zero, finsum_zero]
  rw [show (↑(4 : ℕ) : ℤ) = 4 by decide, first, second, sub_zero] at raw
  simp only [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul]
  change (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) •
      μ (4 + d - i + 3 - 3 - 1) (μ ((i : ℤ) - 1) e b) x) = μ 3 e (μ (d + 3 - 3 - 1) b x)
  change (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) •
      μ (4 + (d - 1) - i) (μ (-1 + (i : ℤ)) e b) x) = _ at raw
  have outer_index (i : ℕ) : 4 + d - (i : ℤ) + 3 - 3 - 1 = 4 + (d - 1) - i := by omega
  have inner_index (i : ℕ) : (i : ℤ) - 1 = -1 + i := by omega
  have right_index : d + 3 - 3 - 1 = d - 1 := by omega
  simp_rw [outer_index, inner_index, right_index]
  exact raw

/-- The grade-three trace of the ordered product of three weight-four zero
modes is the sum of the 25 right-nested ordinary one-point traces. The
rightmost insertion only needs to be homogeneous of weight four. -/
theorem weightFour_triple_trace [FiniteDimensional ℂ (G.grade 3)] {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (k : ℤ) (x y : V), form (μ k e x) y = form x (μ (6 - k) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (k : ℤ) (x y : V), form (μ k f x) y = form x (μ (6 - k) f y)) :
    LinearMap.trace ℂ (G.grade 3) ((G.modeBlock he 3 3).comp (G.modeProduct hf hg 3 3)) =
      ∑ j ∈ Finset.range 5, ∑ i ∈ Finset.range 5,
        ((4 : ℕ).choose i : ℂ) * ((4 : ℕ).choose j : ℂ) *
        G.zeroModeTrace (12 - (i : ℤ) - (j : ℤ)) (μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g)) := by
  have inner (j : ℕ) : μ ((j : ℤ) - 1) f g ∈ G.grade (4 + 4 - (j : ℤ)) := by
    simpa only [show (4 : ℤ) + 4 - ((j : ℤ) - 1) - 1 = 4 + 4 - j by omega] using
      G.mode_mem hf hg ((j : ℤ) - 1)
  have outer (i j : ℕ) : μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g) ∈
      G.grade (12 - (i : ℤ) - (j : ℤ)) := by
    simpa only [show (4 : ℤ) + (4 + 4 - (j : ℤ)) - ((i : ℤ) - 1) - 1 = 12 - i - j by
      omega] using G.mode_mem he (inner j) ((i : ℤ) - 1)
  rw [← weightFour_zhu_gradeThree G hf hg grades gradeOne translate weightF highestF adjF]
  change LinearMap.trace ℂ (G.grade 3)
    ((LinearMap.llcomp ℂ (G.grade 3) (G.grade 3) (G.grade 3) (G.modeBlock he 3 3))
      (∑ j ∈ Finset.range 5, ((4 : ℕ).choose j : ℂ) • G.iterateBlock hf hg j 3)) = _
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.llcomp_apply']
  apply Finset.sum_congr rfl
  intro j _
  change ((4 : ℕ).choose j : ℂ) * LinearMap.trace ℂ (G.grade 3)
    (G.modeProduct he (inner j) 3 3) = _
  rw [← weightFour_zhu_gradeThree G he (inner j) grades gradeOne translate weightE highestE adjE]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [G.zeroModeTrace_eq (outer i j),
    mul_comm ((4 : ℕ).choose i : ℂ) ((4 : ℕ).choose j : ℂ), mul_assoc]
  have idx : (4 : ℤ) + (4 + 4 - (j : ℤ)) - (i : ℤ) = 12 - i - j := by omega
  have block : G.iterateBlock he (inner j) i 3 = G.modeBlock (outer i j) 3 3 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change μ (4 + (4 + 4 - (j : ℤ)) - (i : ℤ) + 3 - 3 - 1)
      (μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g)) x = _
    rw [idx]
    rfl
  rw [block]

#print axioms weightFour_zhu_gradeThree
#print axioms weightFour_triple_trace

end

end D5.S3.VertexAlgebra.StateField.C48PrimaryTripleTrace
