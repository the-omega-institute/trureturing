/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirTrace
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weight-eight primary Casimir pairs with the compressed grade-three trace. -/

import D5.S3.VertexAlgebra.StateField.C48PrimaryGradeThree
import D5.S3.VertexAlgebra.StateField.SkewSymmetry

/-! The weight-eight Casimir pairing used in the Tuite–Van generation argument. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirTrace

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff splitOfRange)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (F) in
/-- The ordinary weight-eight Casimir built from a primary basis and its dual. -/
def casimirEight (iP : P →ₗ[ℂ] V) (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) : V :=
  ∑ i, μ (-3) (iP (b i)) (iP (s.dualBasis hs b i))

/-- The weight-eight zero mode on grade three, compressed to the primary summand. -/
def projectedZeroMode (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3) {v : V} (hv : v ∈ G.grade 8) :
    Module.End ℂ P :=
  (LinearMap.fst ℂ P ℂ).comp ((e.symm.conj (G.modeBlock hv 3 3)).comp (LinearMap.inl ℂ P ℂ))

private theorem skew_pair_seven (symm : form.IsSymm) {a v z : V}
    (translation_pair : ∀ x, form (F.translation x) z = 0) :
    form z (μ 7 a v) = form (μ 7 v a) z := by
  let term (j : ℕ) : V :=
    (((-1 : ℂ) ^ (7 + (j : ℤ) + 1)) / (j.factorial : ℂ)) •
      (F.translation ^ j) (μ (7 + j) v a)
  obtain ⟨finite, skew⟩ := (SkewSymmetry.skew_symmetry F a v).1 7
  change Function.HasFiniteSupport term at finite
  change μ 7 a v = ∑ᶠ j, term j at skew
  rw [skew]
  change (form z).toAddMonoidHom (∑ᶠ j, term j) = _
  rw [(form z).toAddMonoidHom.map_finsum finite, finsum_eq_single _ 0]
  · have sign : (-1 : ℂ) ^ (8 : ℤ) = 1 := by norm_num
    simpa [term, sign] using symm.eq z (μ 7 v a)
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    change form z (term k.succ) = 0
    rw [symm.eq z]
    simp only [term, form.map_smul₂, pow_succ', Module.End.mul_apply, translation_pair,
      smul_zero]

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)

local notation "e" => Subtype.val (splitOfRange vir grades iP hi primaryRange)

include vir grades gradeOne primaryRange in
private theorem primary_highest (p : P) (r : ℤ) (hr : 0 < r) :
    μ (r + 1) ω (iP p) = 0 := by
  obtain ⟨x, hx, hval⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
  rw [← hval]
  exact (mem_primary_iff vir grades gradeOne x).mp hx r hr

include gradeOne in
/-- The odd-primary adjoint gives the minus sign. In skew symmetry, all positive
translation powers pair to zero with the dual primary, leaving the trace diagonal. -/
theorem casimirEight_pair_eq_neg_trace (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (μ j (iP p) x) y = -form x (μ (2 * 3 - 2 - j) (iP p) y))
    {v : V} (hv : v ∈ G.grade 8) :
    form (casimirEight F iP b hs) v = -LinearMap.trace ℂ P (projectedZeroMode e hv) := by
  have coords := (splitOfRange vir grades iP hi primaryRange).property
  have descendant_pair (r : ℤ) (hr : 0 < r) (x : V) (p : P) :
      form (μ (1 - r) ω x) (iP p) = 0 := by
    rw [virAdj, primary_highest vir grades gradeOne iP primaryRange p r hr, map_zero]
  have symm : s.IsSymm := ⟨fun x y => by rw [← pairing, ← pairing, grades.symmetric.eq]⟩
  have coordinate (p : P) (i : ι) : s p (s.dualBasis hs b i) = b.repr p i := by
    rw [← BilinForm.dualBasis_repr_apply hs, BilinForm.dualBasis_dualBasis hs symm]
  have project_pair (p q : P) :
      form (μ 7 v (iP p)) (iP q) = s (projectedZeroMode e hv p) q := by
    let x := G.modeBlock hv 3 3 (e (p, 0))
    let z := (e).symm x
    have hx : (x : V) = μ 7 v (iP p) := by
      change μ (8 + 3 - 3 - 1) v (e (p, 0)) = _
      rw [coords]
      simp
    have split : (x : V) = iP z.1 + z.2 • μ (-2) ω F.vacuum :=
      (congrArg Subtype.val ((e).apply_symm_apply x)).symm.trans (coords z)
    have vacuum_pair : form (μ (-2) ω F.vacuum) (iP q) = 0 := by
      simpa only [show (1 - 3 : ℤ) = -2 by decide] using
        descendant_pair 3 (by decide) F.vacuum q
    change form (μ 7 v (iP p)) (iP q) = s z.1 q
    rw [← hx, split, form.map_add₂, form.map_smul₂,
      vacuum_pair, smul_zero, add_zero, pairing]
  rw [casimirEight, BilinForm.sum_left, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjP, show (2 * 3 - 2 - (-3) : ℤ) = 7 by decide,
    skew_pair_seven grades.symmetric (fun x => by
      rw [translate]
      exact descendant_pair 1 (by decide) x _),
    project_pair, coordinate, Matrix.diag_apply, LinearMap.toMatrix_apply]

#print axioms casimirEight_pair_eq_neg_trace

end

end D5.S3.VertexAlgebra.StateField.C48CasimirTrace
