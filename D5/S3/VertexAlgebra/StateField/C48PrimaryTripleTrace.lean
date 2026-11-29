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

/-- On grade four the Zhu product has six extra terms. In each ordered
correction the intermediate grade is three, two, or zero. -/
theorem weightFour_zhu_gradeFour {d : ℤ} {e b : V}
    (he : e ∈ G.grade 4) (hb : b ∈ G.grade d) (gradeOne : G.grade 1 = ⊥) :
    (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) • G.iterateBlock he hb i 4) =
      G.modeProduct he hb 4 4 +
        (∑ l ∈ ({0, 2, 3} : Finset ℤ),
          (G.modeProduct he hb 4 l + G.modeProduct hb he 4 l)) := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let A := F.stateField e
  let B := F.stateField b
  have raw := Lattice.NormFourZhuAlgebra.Core.natural_left_residue A B
    (fun r => F.stateField (μ r e b)) (stateField_fullLaw e b) 4 (d - 1) (-1) (x : V)
  have coeff (j : ℕ) : residueWeight (-1) j = 1 := by
    have h := Ring.choose_neg (1 : ℂ) j
    rw [show (1 : ℂ) + (j : ℂ) - 1 = (j : ℂ) by ring, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one] at h
    simp only [residueWeight, Int.cast_neg, Int.cast_one, h, Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow_natCast, mul_one, ← mul_pow, neg_mul_neg, one_pow]
  have first (j : ℕ) :
      firstTerm A B 4 (d - 1) (-1) (x : V) j = (G.modeProduct he hb 4 (4 - j) x : V) := by
    change residueWeight (-1) j • μ (4 + (-1) - j) e (μ (d - 1 + j) b x) =
      μ (4 + (4 - j) - 4 - 1) e (μ (d + 4 - (4 - j) - 1) b x)
    rw [coeff, one_smul, show (4 : ℤ) + (-1) - j = 4 + (4 - j) - 4 - 1 by omega,
      show d - 1 + j = d + 4 - (4 - j) - 1 by omega]
  have second (j : ℕ) :
      secondTerm A B 4 (d - 1) (-1) (x : V) j =
        -(G.modeProduct hb he 4 (4 - (j + 1 : ℕ)) x : V) := by
    change residueWeight (-1) j • ((-1 : ℂ) ^ (-1 : ℤ) •
      μ (d - 1 + (-1) - j) b (μ (4 + j) e x)) =
      -μ (d + (4 - (j + 1 : ℕ)) - 4 - 1) b (μ (4 + 4 - (4 - (j + 1 : ℕ)) - 1) e x)
    rw [coeff, one_smul, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num, neg_one_smul,
      show d - 1 + (-1) - j = d + (4 - (j + 1 : ℕ)) - 4 - 1 by omega,
      show (4 : ℤ) + j = 4 + 4 - (4 - (j + 1 : ℕ)) - 1 by omega]
  have zero {a c : V} {h k l : ℤ} (ha : a ∈ G.grade h) (hc : c ∈ G.grade k)
      (hl : l ≤ 1) (hne : l ≠ 0) : (G.modeProduct ha hc 4 l x : V) = 0 := by
    have empty : G.grade l = ⊥ := by
      by_cases hn : l < 0
      · exact G.negative l hn
      · rwa [show l = 1 by omega]
    have z : (G.modeBlock hc 4 l x : V) = 0 := by
      have mem : (G.modeBlock hc 4 l x : V) ∈ (⊥ : Submodule ℂ V) :=
        (le_of_eq empty) (G.modeBlock hc 4 l x).property
      simpa only [Submodule.mem_bot] using mem
    change μ (h + l - 4 - 1) a (G.modeBlock hc 4 l x : V) = 0
    rw [z, map_zero]
  have first_sum : (∑ᶠ j : ℕ, firstTerm A B 4 (d - 1) (-1) (x : V) j) =
      ∑ j ∈ ({0, 1, 2, 4} : Finset ℕ), (G.modeProduct he hb 4 (4 - j) x : V) := by
    simp_rw [first]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hout
    change j ∉ ({0, 1, 2, 4} : Finset ℕ) at hout
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    exact hj (zero he hb (by omega) (by omega))
  have second_sum : (∑ᶠ j : ℕ, secondTerm A B 4 (d - 1) (-1) (x : V) j) =
      ∑ j ∈ ({0, 1, 3} : Finset ℕ), -(G.modeProduct hb he 4 (4 - (j + 1 : ℕ)) x : V) := by
    simp_rw [second]
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hout
    change j ∉ ({0, 1, 3} : Finset ℕ) at hout
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    apply hj
    change -(G.modeProduct hb he 4 (4 - (j + 1 : ℕ)) x : V) = 0
    rw [zero hb he (by omega) (by omega), neg_zero]
  rw [show (↑(4 : ℕ) : ℤ) = 4 by decide, first_sum, second_sum] at raw
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_sum, Submodule.coe_smul]
  change (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) •
      μ (4 + d - (i : ℤ) + 4 - 4 - 1) (μ ((i : ℤ) - 1) e b) x) = _
  have idx (i : ℕ) : (4 : ℤ) + d - (i : ℤ) + 4 - 4 - 1 = 4 + (d - 1) - i := by omega
  have inner (i : ℕ) : (i : ℤ) - 1 = -1 + i := by omega
  simp_rw [idx, inner]
  change (∑ i ∈ Finset.range 5, ((4 : ℕ).choose i : ℂ) •
      μ (4 + (d - 1) - (i : ℤ)) (μ (-1 + (i : ℤ)) e b) x) = _ at raw ⊢
  rw [raw]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  abel

#print axioms weightFour_zhu_gradeFour

private theorem four_contraction {a b : V} (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4)
    (j : Fin 8) : μ j.val a b ∈ G.grade (↑(7 - j.val : ℕ)) := by
  have hj := j.isLt
  simpa only [show (4 : ℤ) + 4 - (j.val : ℤ) - 1 = ↑(7 - j.val : ℕ) by omega] using
    G.mode_mem ha hb j.val

private theorem four_commutator {a b : V} (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4)
    (d e t : ℤ) :
    (G.modeBlock ha e t).comp (G.modeBlock hb d e) -
      (G.modeBlock hb (d + t - e) t).comp (G.modeBlock ha d (d + t - e)) =
      ∑ j : Fin 8, integerBinomial (3 + e - t) j.val •
        G.modeBlock (four_contraction G ha hb j) d t := by
  have raw := G.modeBlock_commutator (h := 4) (k := 4) ha hb d e t
  rw [show (4 + 4 : ℕ) = 8 by decide, ← Fin.sum_univ_eq_sum_range] at raw
  rw [raw]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (↑(4 : ℕ) : ℤ) + e - t - 1 = 3 + e - t by omega]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change μ (4 + 4 - (j.val : ℤ) - 1 + d - t - 1) (μ j.val a b) x =
    μ ((↑(7 - j.val : ℕ) : ℤ) + d - t - 1) (μ j.val a b) x
  have hj := j.isLt
  rw [show (4 : ℤ) + 4 - j.val - 1 = ↑(7 - j.val : ℕ) by omega]

private theorem raising_mode_vanishes_at_lower_cut {a : V} (ha : a ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω) (weightA : μ 1 ω a = (4 : ℂ) • a)
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0) {l : ℕ}
    (hl : (l : ℤ) ∈ ({0, 2, 3} : Finset ℤ)) :
    G.modeBlock ha ((l : ℤ) + l - 4) l = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change μ (4 + ((l : ℤ) + l - 4) - l - 1) a x = 0
  rw [show (4 : ℤ) + (l + l - 4) - l - 1 = l - 1 by omega]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with h | h | h
  · have mem := x.property
    change (x : V) ∈ G.grade ((l : ℤ) + l - 4) at mem
    have hz : (x : V) = 0 := by
      simpa only [G.negative ((l : ℤ) + l - 4) (by omega), Submodule.mem_bot] using mem
    rw [hz, map_zero]
  · have mem : (x : V) ∈ Submodule.span ℂ {F.vacuum} :=
      (le_of_eq ((congrArg G.grade (show (l : ℤ) + l - 4 = 0 by omega)).trans
        grades.vacuum_span)) x.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
    have vacuum : μ ((l : ℤ) - 1) a F.vacuum = 0 := F.creativity a _ (by omega)
    rw [← hc, map_smul, vacuum, smul_zero]
  · have mem : (x : V) ∈ G.grade ((l : ℤ) - 1) := by
      simpa only [show (l : ℤ) + l - 4 = (l : ℤ) - 1 by omega] using x.property
    exact weightFour_mode_on_lower_grade G grades gradeOne translate weightA highestA
      (by omega) (by omega) mem

/-- One-point expression for a marked shift through grade `l`. The inner
state is a contraction of two weight-four states and has weight `7-j`. -/
def weightFourMarkedTrace {e a b : V}
    (he : e ∈ G.grade 4) (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4) (l : ℕ) : ℂ :=
  ∑ j : Fin 8, integerBinomial (7 - (l : ℤ)) j.val *
    (G.twoZeroModeTraceRead (h := 4) he (four_contraction G hb ha j) l +
      ∑ i ∈ Finset.range ((7 - j.val) + 4),
        integerBinomial (↑(7 - j.val : ℕ) + 3 - (l : ℤ)) i *
          G.iterateTraceAt (four_contraction G hb he j) ha (i + 1) l)

/-- The grade-four trace of the marked shift is a sum of one-point traces.
All insertions have weight at most eleven, because each contains a positive-index
contraction before the final normal product or commutator. -/
theorem weightFour_marked_trace_eq {e a b : V}
    (he : e ∈ G.grade 4) (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω) (weightA : μ 1 ω a = (4 : ℂ) • a)
    (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] {l : ℕ}
    (hl : (l : ℤ) ∈ ({0, 2, 3} : Finset ℤ)) :
    LinearMap.trace ℂ (G.grade 4) ((G.modeBlock he 4 4).comp (G.modeProduct ha hb 4 l)) =
      weightFourMarkedTrace G he ha hb l := by
  have kill := raising_mode_vanishes_at_lower_cut G ha grades gradeOne translate weightA highestA hl
  have commMark := four_commutator G hb he 4 4 l
  have commPair := four_commutator G hb ha l 4 l
  rw [show (4 : ℤ) + l - 4 = l by omega, show (3 : ℤ) + 4 - l = 7 - l by omega] at commMark
  rw [show (3 : ℤ) + 4 - l = 7 - l by omega, kill, LinearMap.zero_comp, sub_zero] at commPair
  have pairRead (j : Fin 8) :
      LinearMap.trace ℂ (G.grade (l : ℤ))
        ((G.modeBlock (four_contraction G hb he j) 4 l).comp (G.modeBlock ha l 4)) =
      ∑ i ∈ Finset.range ((7 - j.val) + 4),
        integerBinomial (↑(7 - j.val : ℕ) + 3 - (l : ℤ)) i *
          G.iterateTraceAt (four_contraction G hb he j) ha (i + 1) l := by
    have raw := G.shiftedCommutatorTrace_eq_onePoint (k := 4)
      (four_contraction G hb he j) ha l (4 - l)
    rw [GradeThreeTraceReduction.Grading.shiftedCommutatorTrace,
      show (l : ℤ) + (4 - l) = 4 by omega, show (l : ℤ) - (4 - l) = l + l - 4 by omega,
      GradeThreeTraceReduction.Grading.modeProduct, GradeThreeTraceReduction.Grading.modeProduct,
      kill, LinearMap.zero_comp, sub_zero,
      show (↑(7 - j.val : ℕ) : ℤ) - 1 + (4 - (l : ℤ)) = ↑(7 - j.val : ℕ) + 3 - l by omega]
      at raw
    exact raw
  rw [GradeThreeTraceReduction.Grading.modeProduct, G.trace_marked_shift _ (G.modeBlock he l l)]
  have readPair := congrArg
    ((LinearMap.trace ℂ (G.grade (l : ℤ))).comp
      (LinearMap.llcomp ℂ (G.grade (l : ℤ)) (G.grade (l : ℤ)) (G.grade (l : ℤ))
        (G.modeBlock he l l))) commPair
  have readMark := congrArg
    ((LinearMap.trace ℂ (G.grade (l : ℤ))).comp
      (LinearMap.lcomp ℂ (G.grade (l : ℤ)) (G.modeBlock ha l 4))) commMark
  simp only [LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, LinearMap.llcomp_apply',
    LinearMap.lcomp_apply'] at readPair readMark
  rw [readPair, readMark, weightFourMarkedTrace]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have zeroPair := G.twoZeroModeTraceRead_eq (h := 4) (by decide) he
    (four_contraction G hb ha j) l
  rw [GradeThreeTraceReduction.Grading.modeProduct] at zeroPair
  rw [pairRead, ← zeroPair, ← mul_add]

private theorem fin_sum_zhu_gradeFour {d : ℤ} {a b : V}
    (ha : a ∈ G.grade 4) (hb : b ∈ G.grade d) (gradeOne : G.grade 1 = ⊥) :
    (∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) • G.iterateBlock ha hb i.val 4) =
      G.modeProduct ha hb 4 4 +
        ∑ m ∈ ({1, 2, 4} : Finset ℕ),
          (G.modeProduct ha hb 4 (4 - m) + G.modeProduct hb ha 4 (4 - m)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ((4 : ℕ).choose i : ℂ) • G.iterateBlock ha hb i 4)]
  rw [weightFour_zhu_gradeFour G ha hb gradeOne]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  abel

private theorem zhu_inner_mem {f g : V} (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (j : Fin 5) : μ ((j.val : ℤ) - 1) f g ∈ G.grade (↑(8 - j.val : ℕ)) := by
  have hj := j.isLt
  simpa only [show (4 : ℤ) + 4 - ((j.val : ℤ) - 1) - 1 = ↑(8 - j.val : ℕ) by omega] using
    G.mode_mem hf hg ((j.val : ℤ) - 1)

private theorem zhu_outer_mem {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (i j : Fin 5) : μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f g) ∈
      G.grade (12 - (i.val : ℤ) - (j.val : ℤ)) := by
  have hj := j.isLt
  simpa only [show (4 : ℤ) + ↑(8 - j.val : ℕ) - ((i.val : ℤ) - 1) - 1 =
    12 - (i.val : ℤ) - (j.val : ℤ) by omega] using
    G.mode_mem he (zhu_inner_mem G hf hg j) ((i.val : ℤ) - 1)

/-- The lower-weight terms in the right-nested Zhu product of three weight-four states. -/
def weightFourTripleZhuLower {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4) (n : ℤ) : ℂ :=
  ∑ ji ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).erase (0, 0),
    ((4 : ℕ).choose ji.2.val : ℂ) * ((4 : ℕ).choose ji.1.val : ℂ) *
      LinearMap.trace ℂ (G.grade n) (G.modeBlock (zhu_outer_mem G he hf hg ji.2 ji.1) n n)

private theorem triple_zhu_sum {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4) (n : ℤ) :
    (∑ j : Fin 5, ∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) * ((4 : ℕ).choose j.val : ℂ) *
      G.zeroModeTraceAt n (12 - (i.val : ℤ) - (j.val : ℤ))
        (μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f g))) =
    G.zeroModeTraceAt n 12 (μ (-1) e (μ (-1) f g)) +
      weightFourTripleZhuLower G he hf hg n := by
  rw [weightFourTripleZhuLower, add_comm]
  simp_rw [← G.zeroModeTraceAt_eq n (zhu_outer_mem G he hf hg _ _)]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
  norm_num

/-- One-point corrections to the grade-four Zhu product of a weight-four state and a
homogeneous state. Each correction has a contraction with weight loss at least one. -/
def weightFourZhuShiftTrace {d : ℕ} {e b : V}
    (he : e ∈ G.grade 4) (hb : b ∈ G.grade d) : ℂ :=
  ∑ m ∈ ({1, 2, 4} : Finset ℕ), ∑ r ∈ Finset.range (4 / m), ∑ j ∈ Finset.range (4 + d),
    (integerBinomial (3 + (m : ℤ)) j - integerBinomial (3 - (m : ℤ)) j) *
      G.iterateTraceAt he hb (j + 1) (↑(4 - (r + 1) * m : ℕ))

private theorem fin_zhu_pair_trace {d : ℕ} {a b : V}
    (ha : a ∈ G.grade 4) (hb : b ∈ G.grade d) (gradeOne : G.grade 1 = ⊥)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] :
    LinearMap.trace ℂ (G.grade 4) (G.modeProduct ha hb 4 4) =
      (∑ i : Fin 5, ((4 : ℕ).choose i.val : ℂ) * G.iterateTraceAt ha hb i.val 4) -
        weightFourZhuShiftTrace G ha hb := by
  have raw := congrArg (LinearMap.trace ℂ (G.grade 4)) (fin_sum_zhu_gradeFour G ha hb gradeOne)
  simp only [map_add, map_sum, map_smul, smul_eq_mul, ← G.iterateTraceAt_eq] at raw
  apply eq_sub_of_add_eq
  rw [raw]
  congr 1
  unfold weightFourZhuShiftTrace
  apply Finset.sum_congr rfl
  intro m hm
  have pos : 0 < m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  simpa only [Nat.cast_ofNat, Int.reduceSub, map_add] using
    (G.trace_lowering_pair (h := 4) ha hb m 4 pos).symm

/-- The grade-four triple trace splits into one weight-twelve normal-product
trace and explicit one-point traces of weight at most eleven. -/
theorem weightFour_triple_trace_gradeFour {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (weightG : μ 1 ω g = (4 : ℂ) • g) (highestG : ∀ r > (0 : ℤ), μ (r + 1) ω g = 0)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] :
    LinearMap.trace ℂ (G.grade 4) ((G.modeBlock he 4 4).comp (G.modeProduct hf hg 4 4)) =
      G.zeroModeTraceAt 4 12 (μ (-1) e (μ (-1) f g)) + weightFourTripleZhuLower G he hf hg 4 -
        (∑ j : Fin 5, ((4 : ℕ).choose j.val : ℂ) *
          weightFourZhuShiftTrace G he (zhu_inner_mem G hf hg j)) -
        ∑ m ∈ ({1, 2, 4} : Finset ℕ),
          (weightFourMarkedTrace G he hf hg (4 - m) +
            weightFourMarkedTrace G he hg hf (4 - m)) := by
  let marked : Module.End ℂ (G.grade 4) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ (G.grade 4)).comp
      (LinearMap.llcomp ℂ (G.grade 4) (G.grade 4) (G.grade 4)
        (G.modeBlock he 4 4))
  have raw := congrArg marked (fin_sum_zhu_gradeFour G hf hg gradeOne)
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at raw
  change (∑ j : Fin 5, ((4 : ℕ).choose j.val : ℂ) * marked (G.iterateBlock hf hg j.val 4)) =
    marked (G.modeProduct hf hg 4 4) +
      ∑ m ∈ ({1, 2, 4} : Finset ℕ),
        (marked (G.modeProduct hf hg 4 (4 - m)) + marked (G.modeProduct hg hf 4 (4 - m))) at raw
  have pair (j : Fin 5) :
      marked (G.iterateBlock hf hg j.val 4) =
        LinearMap.trace ℂ (G.grade 4) (G.modeProduct he (zhu_inner_mem G hf hg j) 4 4) := by
    change LinearMap.trace ℂ (G.grade 4)
      ((G.modeBlock he 4 4).comp (G.iterateBlock hf hg j.val 4)) = _
    apply congrArg (LinearMap.trace ℂ (G.grade 4))
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hj := j.isLt
    change μ (4 + 4 - 4 - 1) e (μ (4 + 4 - (j.val : ℤ) + 4 - 4 - 1)
      (μ ((j.val : ℤ) - 1) f g) x) = μ (4 + 4 - 4 - 1) e
        (μ (↑(8 - j.val : ℕ) + 4 - 4 - 1) (μ ((j.val : ℤ) - 1) f g) x)
    rw [show (4 : ℤ) + 4 - (j.val : ℤ) = ↑(8 - j.val : ℕ) by omega]
  have terms (i j : Fin 5) : G.iterateTraceAt he (zhu_inner_mem G hf hg j) i.val 4 =
      G.zeroModeTraceAt 4 (12 - (i.val : ℤ) - (j.val : ℤ))
        (μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f g)) := by
    have hj := j.isLt
    unfold GradeThreeTraceReduction.Grading.iterateTraceAt
    rw [show (4 : ℤ) + ↑(8 - j.val : ℕ) - (i.val : ℤ) =
      12 - (i.val : ℤ) - (j.val : ℤ) by omega]
  simp_rw [pair, fun j => fin_zhu_pair_trace G he (zhu_inner_mem G hf hg j) gradeOne,
    terms, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at raw
  have order :
      (∑ j : Fin 5, ∑ i : Fin 5, ((4 : ℕ).choose j.val : ℂ) *
        (((4 : ℕ).choose i.val : ℂ) * G.zeroModeTraceAt 4 (12 - (i.val : ℤ) - (j.val : ℤ))
          (μ ((i.val : ℤ) - 1) e (μ ((j.val : ℤ) - 1) f g)))) =
      G.zeroModeTraceAt 4 12 (μ (-1) e (μ (-1) f g)) + weightFourTripleZhuLower G he hf hg 4 := by
    rw [← triple_zhu_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_comm ((4 : ℕ).choose j.val : ℂ) ((4 : ℕ).choose i.val : ℂ)]
  rw [order] at raw
  have mark {a b : V} (ha : a ∈ G.grade 4) (hb : b ∈ G.grade 4)
      (weightA : μ 1 ω a = (4 : ℂ) • a)
      (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
      (m : ℕ) (hm : m ∈ ({1, 2, 4} : Finset ℕ)) :
      marked (G.modeProduct ha hb 4 (4 - m)) = weightFourMarkedTrace G he ha hb (4 - m) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hm' : (↑(4 - m : ℕ) : ℤ) = 4 - (m : ℤ) := by omega
    have cut : (↑(4 - m : ℕ) : ℤ) ∈ ({0, 2, 3} : Finset ℤ) := by
      rw [hm']
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have eq := weightFour_marked_trace_eq G he ha hb grades gradeOne translate weightA highestA cut
    rw [hm'] at eq
    exact eq
  have marks :
      (∑ m ∈ ({1, 2, 4} : Finset ℕ),
        (marked (G.modeProduct hf hg 4 (4 - m)) + marked (G.modeProduct hg hf 4 (4 - m)))) =
      ∑ m ∈ ({1, 2, 4} : Finset ℕ),
        (weightFourMarkedTrace G he hf hg (4 - m) + weightFourMarkedTrace G he hg hf (4 - m)) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mark hf hg weightF highestF m hm, mark hg hf weightG highestG m hm]
  rw [marks] at raw
  exact eq_sub_of_add_eq raw.symm

#print axioms weightFour_marked_trace_eq
#print axioms weightFour_triple_trace_gradeFour

/-- The grade-three trace of the ordered product of two weight-four zero
modes and one homogeneous zero mode is the sum of the 25 right-nested
one-point traces. -/
theorem weightFour_weightFour_triple_trace [FiniteDimensional ℂ (G.grade 3)] {d : ℤ} {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade d)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (k : ℤ) (x y : V), form (μ k e x) y = form x (μ (6 - k) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (k : ℤ) (x y : V), form (μ k f x) y = form x (μ (6 - k) f y)) :
    LinearMap.trace ℂ (G.grade 3) ((G.modeBlock he 3 3).comp (G.modeProduct hf hg 3 3)) =
      ∑ j ∈ Finset.range 5, ∑ i ∈ Finset.range 5,
        ((4 : ℕ).choose i : ℂ) * ((4 : ℕ).choose j : ℂ) *
        G.zeroModeTrace (8 + d - (i : ℤ) - (j : ℤ)) (μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g)) := by
  have inner (j : ℕ) : μ ((j : ℤ) - 1) f g ∈ G.grade (4 + d - (j : ℤ)) := by
    simpa only [show (4 : ℤ) + d - ((j : ℤ) - 1) - 1 = 4 + d - j by omega] using
      G.mode_mem hf hg ((j : ℤ) - 1)
  have outer (i j : ℕ) : μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g) ∈
      G.grade (8 + d - (i : ℤ) - (j : ℤ)) := by
    simpa only [show (4 : ℤ) + (4 + d - (j : ℤ)) - ((i : ℤ) - 1) - 1 = 8 + d - i - j by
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
  have idx : (4 : ℤ) + (4 + d - (j : ℤ)) - (i : ℤ) = 8 + d - i - j := by omega
  have block : G.iterateBlock he (inner j) i 3 = G.modeBlock (outer i j) 3 3 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change μ (4 + (4 + d - (j : ℤ)) - (i : ℤ) + 3 - 3 - 1)
      (μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g)) x = _
    rw [idx]
    rfl
  rw [block]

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
        G.zeroModeTrace (12 - (i : ℤ) - (j : ℤ)) (μ ((i : ℤ) - 1) e (μ ((j : ℤ) - 1) f g)) :=
  weightFour_weightFour_triple_trace G he hf hg grades gradeOne translate weightE highestE adjE
    weightF highestF adjF

/-- In the weighted grade-four and grade-three comparison the same weight-twelve
state occurs on both grades. Every remaining term is a lower-weight one-point trace. -/
theorem weightFour_triple_trace_comparison {e f g : V}
    (he : e ∈ G.grade 4) (hf : f ∈ G.grade 4) (hg : g ∈ G.grade 4)
    (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (translate : F.translation = μ 0 ω)
    (weightE : μ 1 ω e = (4 : ℂ) • e) (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjE : ∀ (k : ℤ) (x y : V), form (μ k e x) y = form x (μ (6 - k) e y))
    (weightF : μ 1 ω f = (4 : ℂ) • f) (highestF : ∀ r > (0 : ℤ), μ (r + 1) ω f = 0)
    (adjF : ∀ (k : ℤ) (x y : V), form (μ k f x) y = form x (μ (6 - k) f y))
    (weightG : μ 1 ω g = (4 : ℂ) • g) (highestG : ∀ r > (0 : ℤ), μ (r + 1) ω g = 0)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)] :
    LinearMap.trace ℂ (G.grade 4) ((G.modeBlock he 4 4).comp (G.modeProduct hf hg 4 4)) +
        24 * LinearMap.trace ℂ (G.grade 3) ((G.modeBlock he 3 3).comp (G.modeProduct hf hg 3 3)) =
      (G.zeroModeTraceAt 4 12 + 24 • G.zeroModeTraceAt 3 12) (μ (-1) e (μ (-1) f g)) +
        weightFourTripleZhuLower G he hf hg 4 + 24 * weightFourTripleZhuLower G he hf hg 3 -
        (∑ j : Fin 5, ((4 : ℕ).choose j.val : ℂ) *
          weightFourZhuShiftTrace G he (zhu_inner_mem G hf hg j)) -
        ∑ m ∈ ({1, 2, 4} : Finset ℕ),
          (weightFourMarkedTrace G he hf hg (4 - m) +
            weightFourMarkedTrace G he hg hf (4 - m)) := by
  have third := weightFour_triple_trace G he hf hg grades gradeOne translate
    weightE highestE adjE weightF highestF adjF
  rw [← Fin.sum_univ_eq_sum_range] at third
  simp_rw [← Fin.sum_univ_eq_sum_range, GradeThreeTraceReduction.Grading.zeroModeTrace] at third
  rw [triple_zhu_sum G he hf hg] at third
  rw [weightFour_triple_trace_gradeFour G he hf hg grades gradeOne translate
    weightF highestF weightG highestG, third]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

#print axioms weightFour_triple_trace_comparison

#print axioms weightFour_zhu_gradeThree
open C48VacuumWard (positiveWord)

private def rightNestedWardTop (d q : ℤ) : ℤ :=
  ((6 - q).toNat.choose (7 - d).toNat : ℤ)

private def nestedWardFactor (h d p q : ℤ) : List ℤ → ℤ
  | [] => rightNestedWardTop d q
  | r :: rs =>
      ((h - 1) * (r + 1) - p) * nestedWardFactor h d (p + r) q rs +
      (3 * (r + 1) - q) * nestedWardFactor h d p (q + r) rs

/-- Positive Virasoro modes commute through the two weight-four primaries.
The last insertion has weight `d`; `p` and `q` are the outer and inner modes. -/
abbrev rightNestedWardFactor (d : ℤ) := nestedWardFactor 4 d

/-- The unsigned Ward factor for outer weight three, inner weight four and
final weight three. The outer odd adjoint contributes a separate minus sign. -/
abbrev oddOuterWardFactor := nestedWardFactor 3 4

/-- The Ward factor with three weight-four insertions. -/
abbrev tripleWardFactor := rightNestedWardFactor 4

variable
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))
    {e f g : V}
    (weightE : modesOfStateField F.stateField 1 ω e = (4 : ℂ) • e)
    (highestE : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω e = 0)
    (weightF : modesOfStateField F.stateField 1 ω f = (4 : ℂ) • f)
    (highestF : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω f = 0)
    (highestG : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω g = 0)
    (adjE : ∀ (j : ℤ) (x y : V), form (modesOfStateField F.stateField j e x) y =
      form x (modesOfStateField F.stateField (6 - j) e y))
    (adjF : ∀ (j : ℤ) (x y : V), form (modesOfStateField F.stateField j f x) y =
      form x (modesOfStateField F.stateField (6 - j) f y))

include translate virAdj in
private theorem primary_skew_pair (symm : form.IsSymm) {a b z : V}
    (highestZ : ∀ r > (0 : ℤ), μ (r + 1) ω z = 0) (n : ℤ) :
    form (μ n a b) z = (-1 : ℂ) ^ (n + 1) * form (μ n b a) z := by
  let term (j : ℕ) : V := (((-1 : ℂ) ^ (n + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
    (F.translation ^ j) (μ (n + j) b a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a b).1 n
  change Function.HasFiniteSupport term at finite
  change μ n a b = ∑ᶠ j, term j at skew
  rw [symm.eq _ z, skew, map_finsum _ finite, finsum_eq_single _ 0]
  · rw [symm.eq z]
    simp [term, smul_eq_mul, Module.End.one_apply]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [symm.eq z]
    change form (term (k + 1)) z = 0
    dsimp only [term]
    rw [form.map_smul₂, pow_succ', Module.End.mul_apply, translate,
      show (0 : ℤ) = 1 - 1 by decide, virAdj 1, highestZ 1 (by decide), map_zero, smul_zero]

set_option maxHeartbeats 600000 in
-- The vacuum creation pairing is computed by finite induction on the inner mode.
include translate virAdj weightF highestF highestG in
private theorem rightNested_ward_top (symm : form.IsSymm) {h d : ℤ} (hd : d = 3 ∨ d = 4)
    {sign : ℂ}
    (weight : μ 1 ω e = (h : ℂ) • e)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjoint : ∀ (j : ℤ) (x y : V), form (μ j e x) y =
      sign * form x (μ (2 * h - 2 - j) e y))
    (q : ℤ) (hq : -1 ≤ q) :
    form F.vacuum (μ (2 * h - 2 + d - q) e (μ q f g)) =
      (rightNestedWardTop d q : ℂ) * (sign * form (μ (d - 1) f g) e) := by
  let read (t : ℤ) := form (μ t f g) (μ (t - d) e F.vacuum)
  let C := form (μ (d - 1) f g) e
  have base : read (d - 1) = C := by
    change form (μ (d - 1) f g) (μ (d - 1 - d) e F.vacuum) = _
    rw [show d - 1 - d = -1 by omega, show μ (-1) e F.vacuum = e from F.creation e]
  have step (t : ℤ) :
      ((d - 1 - t : ℤ) : ℂ) * read t = ((6 - t : ℤ) : ℂ) * read (t + 1) := by
    have ce := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω e = F.translation e by rw [translate])
      weight highest (-1) (t + 1 - d) F.vacuum
    have cf := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω f = F.translation f by rw [translate])
      (h := 4) (by simpa using weightF) highestF 1 t g
    have vacZero : μ 0 ω F.vacuum = 0 := F.creativity ω 0 (by decide)
    rw [show (-1 : ℤ) + 1 = 0 by decide, vacZero, map_zero, sub_zero,
      show (-1 : ℤ) + (t + 1 - d) = t - d by omega,
      show 0 * (h - 1) - (t + 1 - d) = d - 1 - t by omega] at ce
    rw [highestG 1 (by decide), map_zero, sub_zero,
      show (1 : ℤ) + t = t + 1 by omega,
      show (1 + 1) * (4 - 1) - t = 6 - t by ring] at cf
    dsimp only [read]
    rw [← smul_eq_mul, ← (form (μ t f g)).map_smul, ← ce, symm.eq (μ t f g),
      show (0 : ℤ) = 1 - 1 by decide, virAdj 1, cf, map_smul, smul_eq_mul,
      symm.eq (μ (t + 1 - d) e F.vacuum)]
  rw [symm.eq F.vacuum, adjoint, show 2 * h - 2 - (2 * h - 2 + d - q) = q - d by omega]
  suffices read q = (rightNestedWardTop d q : ℂ) * C by
    change sign * read q = (rightNestedWardTop d q : ℂ) * (sign * C)
    rw [this, mul_left_comm]
  by_cases hq' : d - 1 < q
  · have hz : rightNestedWardTop d q = 0 :=
      congrArg Int.ofNat (Nat.choose_eq_zero_of_lt (show (6 - q).toNat < (7 - d).toNat by
        omega))
    have vacZero : μ (q - d) e F.vacuum = 0 := F.creativity e (q - d) (by omega)
    simp only [read, vacZero, map_zero, hz, Int.cast_zero, zero_mul]
  · have evaluate (n : ℕ) (t : ℤ) (lo : -1 ≤ t) (hn : (n : ℤ) = d - 1 - t) :
        read t = (rightNestedWardTop d t : ℂ) * C := by
      induction n generalizing t with
      | zero =>
        have ht : t = d - 1 := by omega
        subst t
        rw [base, show rightNestedWardTop d (d - 1) = 1 by
          rcases hd with rfl | rfl <;> decide, Int.cast_one, one_mul]
      | succ n ih =>
        have hnz : ((d - 1 - t : ℤ) : ℂ) ≠ 0 := by
          exact_mod_cast (show d - 1 - t ≠ 0 by omega)
        apply mul_left_cancel₀ hnz
        rw [step, ih (t + 1) (by omega) (by omega), ← mul_assoc, ← mul_assoc]
        congr 1
        have row : (6 - t) * rightNestedWardTop d (t + 1) =
            (d - 1 - t) * rightNestedWardTop d t := by
          have upper : t < d - 1 := by omega
          rcases hd with rfl | rfl <;> interval_cases t <;> decide
        exact_mod_cast row
    exact evaluate (d - 1 - q).toNat q hq (by omega)

include translate virAdj weightF highestF highestG in
private theorem nested_vacuum_ward (symm : form.IsSymm) {h d : ℤ} (hd : d = 3 ∨ d = 4)
    {sign : ℂ}
    (weight : μ 1 ω e = (h : ℂ) • e)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjoint : ∀ (j : ℤ) (x y : V), form (μ j e x) y =
      sign * form x (μ (2 * h - 2 - j) e y))
    (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r) (p q : ℤ) (hq : -1 ≤ q)
    (total : rs.sum + p + q = 2 * h - 2 + d) :
    form F.vacuum (positiveWord F ω rs (μ p e (μ q f g))) =
      (nestedWardFactor h d p q rs : ℂ) * (sign * form (μ (d - 1) f g) e) := by
  induction rs generalizing p q with
  | nil =>
    simp only [positiveWord, LinearMap.id_apply, nestedWardFactor, List.sum_nil, zero_add]
      at total ⊢
    rw [show p = 2 * h - 2 + d - q by omega]
    exact rightNested_ward_top translate virAdj weightF highestF highestG
      symm hd weight highest adjoint q hq
  | cons r rs ih =>
    have ce := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω e = F.translation e by rw [translate])
      weight highest r p (μ q f g)
    have cf := primary_commutator (translation_mode_of_conformal translate)
      (show μ 0 ω f = F.translation f by rw [translate])
      (h := 4) (by simpa using weightF) highestF r q g
    rw [highestG r (positive r (by simp)), map_zero, sub_zero] at cf
    have tail (t : ℤ) (ht : t ∈ rs) : 0 < t := positive t (by simp [ht])
    rw [List.sum_cons] at total
    rw [positiveWord, LinearMap.comp_apply, sub_eq_iff_eq_add.mp ce, cf]
    simp only [map_add, map_smul, smul_eq_mul, nestedWardFactor, Int.cast_add, Int.cast_mul,
      show (4 : ℤ) - 1 = 3 by decide, mul_comm (r + 1) (h - 1), mul_comm (r + 1) (3 : ℤ),
      add_comm r p, add_comm r q]
    rw [ih tail p (q + r) (by have := positive r (by simp); omega) (by omega),
      ih tail (p + r) q hq (by omega)]
    ring

include translate virAdj weightE highestE weightF highestF highestG adjE in
/-- Positive vacuum words of complementary weight evaluate the right-nested
insertion with two weight-four primaries and a last primary of weight three or four. -/
theorem rightNested_vacuum_ward_of_weight (symm : form.IsSymm) {d : ℤ} (hd : d = 3 ∨ d = 4)
    (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r) (p q : ℤ) (hq : -1 ≤ q)
    (total : rs.sum + p + q = 6 + d) :
    form F.vacuum (positiveWord F ω rs (μ p e (μ q f g))) =
      (rightNestedWardFactor d p q rs : ℂ) * form (μ (d - 1) f g) e := by
  have adjoint (j : ℤ) (x y : V) :
      form (μ j e x) y = (1 : ℂ) * form x (μ (2 * 4 - 2 - j) e y) := by
    simpa only [one_mul, show (2 * 4 - 2 : ℤ) = 6 by decide] using adjE j x y
  simpa only [one_mul] using nested_vacuum_ward translate virAdj weightF highestF highestG
    symm hd (h := 4) weightE highestE adjoint rs positive p q hq total

include translate virAdj weightF highestF highestG in
/-- The vacuum readout for the ordered weight-three, weight-four, weight-three
insertion includes the negative adjoint sign of the outer state. -/
theorem odd_outer_vacuum_ward (symm : form.IsSymm)
    (weightA : μ 1 ω e = (3 : ℂ) • e) (highestA : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjA : ∀ (j : ℤ) (x y : V), form (μ j e x) y = -form x (μ (4 - j) e y))
    (rs : List ℤ) (positive : ∀ r ∈ rs, 0 < r) (p q : ℤ) (hq : -1 ≤ q)
    (total : rs.sum + p + q = 8) :
    form F.vacuum (positiveWord F ω rs (μ p e (μ q f g))) =
      (oddOuterWardFactor p q rs : ℂ) * (-form e (μ 3 f g)) := by
  have adjoint (j : ℤ) (x y : V) :
      form (μ j e x) y = (-1 : ℂ) * form x (μ (2 * 3 - 2 - j) e y) := by
    simpa only [neg_one_mul, show (2 * 3 - 2 : ℤ) = 4 by decide] using adjA j x y
  simpa only [neg_one_mul, show (4 : ℤ) - 1 = 3 by decide, symm.eq (μ 3 f g) e] using
    nested_vacuum_ward translate virAdj weightF highestF highestG symm (Or.inr rfl)
      (h := 3) weightA highestA adjoint rs positive p q hq total

include translate virAdj weightE highestE weightF highestF highestG adjE adjF in
/-- Every positive vacuum word of the complementary weight contracts the
right-nested triple insertion to the weight-four cubic pairing. -/
theorem rightNested_vacuum_ward (symm : form.IsSymm) (rs : List ℤ)
    (positive : ∀ r ∈ rs, 0 < r) (p q : ℤ) (hq : -1 ≤ q)
    (total : rs.sum + p + q = 10) :
    form F.vacuum (positiveWord F ω rs (μ p e (μ q f g))) =
      (tripleWardFactor p q rs : ℂ) * form (μ 3 e f) g := by
  rw [rightNested_vacuum_ward_of_weight translate virAdj weightE highestE weightF highestF
    highestG adjE symm (d := 4) (Or.inr rfl) rs positive p q hq (by exact total)]
  have pair := primary_skew_pair translate virAdj symm (a := f) (b := e) highestG 3
  norm_num at pair
  rw [show (4 : ℤ) - 1 = 3 by decide, adjF, show (6 : ℤ) - 3 = 3 by decide, symm.eq g, pair]

include translate virAdj in
/-- The top pairing for a weight-three last insertion, with its odd adjoint sign. -/
theorem mixed_triple_pair (symm : form.IsSymm)
    (highestE : ∀ r > (0 : ℤ), μ (r + 1) ω e = 0)
    (adjG : ∀ (j : ℤ) (x y : V), form (μ j g x) y = -form x (μ (4 - j) g y)) :
    form (μ 2 f g) e = form (μ 2 g e) f := by
  have pair := primary_skew_pair translate virAdj symm (a := f) (b := g) highestE 2
  norm_num at pair
  rw [pair, adjG, show (4 : ℤ) - 2 = 2 by decide, neg_neg, symm.eq f]

#print axioms rightNested_vacuum_ward

#print axioms weightFour_triple_trace

end

end D5.S3.VertexAlgebra.StateField.C48PrimaryTripleTrace
