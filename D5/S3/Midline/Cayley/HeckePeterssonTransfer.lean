/- GID: D5/S3/Midline/Cayley/HeckePeterssonTransfer
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/HeckePeterssonTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform finite inverse-coset adjoints give faithful transfer of native Hecke evaluations in the original Petersson metrics. -/

-- Finite averaging adapted from lsernau/grh-lean at
-- 72fead102f663d5c7a407964a13dc0cf9d977207, grh-compact/src/New/Trace/GoodFormTransfer.lean.
-- Apache 2.0 license, notice and attribution: docs/reports/third-party/grh-lean/.
-- The inverse averages here apply to arbitrary simultaneous Hecke families.
import D5.S3.Zeros.GRH.New.Trace.GoodFormTransfer
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace Data

open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
attribute [-instance] instCommRing instSemiring instCommSemiring GradeZero.instRing OneMemClass.one
  AddSubgroupClass.sub

variable {P} (D : Data P)

private lemma exists_inverse_coset_family (g : trivialOn _ (Set.range D.chosen)) :
    ∃ b : D.heckeAlgebra, ∀ {s} (V : Space D.E D.RowIndex s)
      (x y : D.principalForms V),
      inner ℂ (V.formRep _ g.1 x.1) y.1 = inner ℂ x.1 (b.1 V y).1 := by
  have f {s V} (y : @D.principalForms _ s V) := by simpa using (y.2 ·)
  let r := g⁻¹
  let H := (D.chosenLevel.comap (MulAut.conj r.1⁻¹).toMonoidHom).subgroupOf D.chosenLevel
  have := H.fintypeOfIndexNeZero (IsLevel.isCompact.relIndex_ne_zero
    ((IsTopologicalGroup.continuous_conj _).1 _ isOpen_levelOf))
  let b : D.heckeAlgebra := (this.card : ℂ)⁻¹ • ⟨fun V ↦ .restrict _ fun y hy ↦ by
    simpa [f ⟨y, hy⟩] using sum_out_mul H (fun k ↦ V.formRep _ (k * r) y) (fun k _ h ↦ by
      simpa using congr(V.formRep _ (k * r) $(f ⟨y, hy⟩ _ h))),
    ∑ q : _ ⧸ H, .single ⟨q.out * r * q.out⁻¹,
      mem_trivialOn.2 fun w hw ↦ by simp [mem_trivialOn.1 r.2 w hw]⟩ 1,
    fun _ _ _ ↦ rfl⟩
  refine ⟨b, ?_⟩
  intro s V x y
  have hr : inner ℂ x.1 (V.formRep _ r y.1) = inner ℂ (V.formRep _ g.1 x.1) y.1 := by
    simpa [r] using (V.inner_formRep g.1 x.1 (V.formRep _ r y.1)).symm
  simp [b, inner_sum, inner_smul_right, f, fun s V ↦ (@f s V · · · ▸ V.inner_formRep _ _),
    hr]

/-- Every native Hecke family has one finitely supported companion which is its
Petersson adjoint simultaneously at every signature. -/
theorem exists_hecke_petersson_adjoint (p : D.heckeAlgebra) :
    ∃ q : D.heckeAlgebra, ∀ {s} (V : Space D.E D.RowIndex s)
      (x y : D.principalForms V),
      inner ℂ (p.1 V x) y = inner ℂ x (q.1 V y) := by
  obtain ⟨a, ha⟩ := p.2
  choose b hb using D.exists_inverse_coset_family
  refine ⟨∑ g ∈ a.support, star (a g) • b g, ?_⟩
  intro s V x y
  change inner ℂ (p.1 V x).1 y.1 =
    inner ℂ x.1 ((∑ g ∈ a.support, star (a g) • b g).1 V y).1
  rw [← ha s V x]
  simp [asAlgebraHom_eq_sum_support, inner_sum, sum_inner,
    inner_smul_left, inner_smul_right, hb]

variable {s s'} {V : Space D.E D.RowIndex s} {V' : Space D.E D.RowIndex s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h]
  [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h]
  (o : D.HasRigidLabels V) (o' : D.HasRigidLabels V')

/-- Trace equality of all common native families is faithful: vanishing at one
good-form evaluation is equivalent to vanishing at the other. -/
theorem heckeOnGood_eq_zero_iff (p : D.heckeAlgebra) :
    D.heckeOnGood V p = 0 ↔ D.heckeOnGood V' p = 0 := by
  obtain ⟨q, hq⟩ := D.exists_hecke_petersson_adjoint p
  have hadj {t} (W : Space D.E D.RowIndex t)
      [∀ v, (toHCParam t (D.paramW v)).HasGap D.h] :
      D.heckeOnGood W q = (D.heckeOnGood W p).adjoint := by
    have h : D.heckeOnGood W p = (D.heckeOnGood W q).adjoint :=
      (eq_adjoint_iff _ _).mpr fun x y ↦ hq W x.1 y.1
    simpa using (congrArg LinearMap.adjoint h).symm
  have hzero {t} (W : Space D.E D.RowIndex t)
      [∀ v, (toHCParam t (D.paramW v)).HasGap D.h] :
      trace ℂ _ (D.heckeOnGood W (q * p)) = 0 ↔ D.heckeOnGood W p = 0 := by
    let e := stdOrthonormalBasis ℂ (D.goodForms W)
    rw [map_mul, hadj, trace_eq_matrix_trace ℂ e.toBasis,
      toMatrix_mul, toMatrix_adjoint]
    rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
    exact (toMatrix e.toBasis e.toBasis).map_eq_zero_iff
  rw [← hzero V, ← hzero V', D.trace_heckeOnGood_eq o o']

end Data
