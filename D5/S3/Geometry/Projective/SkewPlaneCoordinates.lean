/- GID: D5/S3/Geometry/Projective/SkewPlaneCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/Projective/SkewPlaneCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementary planes admit graph coordinates with invertible differences. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Three chosen planes give the vertical, zero, and identity coordinates. -/

open Matrix

namespace SkewPlaneProjections

section GraphCoordinates

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)

def planeVector {ι : Type*} (M : ι → Mat) : Option ι → Vec → Vec × Vec
  | none, x => (0, x)
  | some i, x => (x, M i *ᵥ x)

def coordinateProjection {ι : Type*} (M : ι → Mat) (i j k : Option ι) (x y : Vec) : Prop :=
  ∃ v, planeVector M j y - planeVector M i x = planeVector M k v

end GraphCoordinates

section Normalization

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

noncomputable def commonComplementEquiv (p q s : Submodule ℂ E)
    (hpq : IsCompl p q) (hsq : IsCompl s q) : s ≃ₗ[ℂ] p := by
  let f := (p.projectionOnto q hpq).comp s.subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxq : (x : E) ∈ q := (Submodule.projectionOnto_apply_eq_zero_iff hpq).mp hx
    exact Subtype.ext (Submodule.disjoint_def.mp hsq.disjoint x x.2 hxq)
  · intro x
    refine ⟨s.projectionOnto q hsq x, ?_⟩
    change p.projectionOnto q hpq (s.projection q hsq x) = x
    have hq := Submodule.sub_projection_mem hsq (x : E)
    have hzero := (Submodule.projectionOnto_apply_eq_zero_iff hpq).mpr hq
    rw [map_sub, Submodule.projectionOnto_apply_left] at hzero
    exact (sub_eq_zero.mp hzero).symm

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)

theorem normalize_pairwise_complementary_planes {ι : Type*} (L : Option ι → Submodule ℂ E)
    (hL : ∀ i j, i ≠ j → IsCompl (L i) (L j))
    (z e : ι) (hze : z ≠ e) (hp : Module.finrank ℂ (L (some z)) = Fintype.card d)
    [FiniteDimensional ℂ E] :
    ∃ C : E ≃ₗ[ℂ] Vec × Vec, ∃ M : ι → Mat,
      M z = 0 ∧ M e = 1 ∧ (∀ i j, i ≠ j → IsUnit (M i - M j)) ∧
      ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x := by
  classical
  let p := L (some z)
  let q := L none
  let hpq : IsCompl p q := hL _ _ (by simp)
  let hq i : IsCompl (L (some i)) q := hL _ _ (by simp)
  let hpe : IsCompl (L (some e)) p := hL _ _ (by simpa using hze.symm)
  let ep : p ≃ₗ[ℂ] Vec :=
    LinearEquiv.ofFinrankEq p Vec (hp.trans (Module.finrank_fintype_fun_eq_card ℂ).symm)
  let A i := commonComplementEquiv p q (L (some i)) hpq (hq i)
  let B := commonComplementEquiv q p (L (some e)) hpq.symm hpe
  let eq : q ≃ₗ[ℂ] Vec := B.symm ≪≫ₗ A e ≪≫ₗ ep
  let C : E ≃ₗ[ℂ] Vec × Vec := (Submodule.prodEquivOfIsCompl p q hpq).symm ≪≫ₗ ep.prodCongr eq
  let m (i : ι) : Vec →ₗ[ℂ] Vec :=
    eq.toLinearMap.comp ((q.projectionOnto p hpq.symm).comp ((L (some i)).subtype.comp
      ((A i).symm.toLinearMap.comp ep.symm.toLinearMap)))
  let M (i : ι) := LinearMap.toMatrix' (m i)
  have hm i (x : Vec) : M i *ᵥ x = m i x := by
    exact congrArg (fun f : Vec →ₗ[ℂ] Vec => f x) (Matrix.toLin'_toMatrix' (m i))
  have hc (v : E) : C v = (ep (p.projectionOnto q hpq v), eq (q.projectionOnto p hpq.symm v)) := by
    apply Prod.ext
    · rfl
    · change eq (((Submodule.prodEquivOfIsCompl p q hpq).symm v).2) =
        eq (q.projectionOnto p hpq.symm v)
      apply congrArg eq
      rw [Submodule.projectionOnto]
      change _ = ((Submodule.prodEquivOfIsCompl q p hpq.symm).symm v).1
      rw [← Submodule.prodComm_trans_prodEquivOfIsCompl p q hpq]
      rfl
  have hchart i (x : Vec) : C ((A i).symm (ep.symm x) : E) = planeVector M (some i) x := by
    rw [hc, planeVector, hm]
    apply Prod.ext
    · change ep (A i ((A i).symm (ep.symm x))) = x
      simp
    · rfl
  have hmem i (v : E) : v ∈ L i ↔ ∃ x, C v = planeVector M i x := by
    cases i with
    | none =>
      constructor
      · intro hv
        exact ⟨eq (⟨v, hv⟩ : q), by rw [hc, planeVector,
          Submodule.projectionOnto_apply_of_mem_right hpq hv, map_zero,
          Submodule.projectionOnto_apply_of_mem_left hpq.symm hv]⟩
      · rintro ⟨x, hx⟩
        have h := congrArg Prod.fst hx
        rw [hc, planeVector] at h
        change ep (p.projectionOnto q hpq v) = 0 at h
        exact (Submodule.projectionOnto_apply_eq_zero_iff hpq).mp (ep.map_eq_zero_iff.mp h)
    | some i =>
      constructor
      · intro hv
        refine ⟨ep (A i ⟨v, hv⟩), ?_⟩
        simpa only [LinearEquiv.symm_apply_apply] using hchart i (ep (A i ⟨v, hv⟩))
      · rintro ⟨x, hx⟩
        rw [← hchart] at hx
        rw [C.injective hx]
        exact ((A i).symm (ep.symm x)).2
  refine ⟨C, M, ?_, ?_, ?_, hmem⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change M z *ᵥ x = (0 : Mat) *ᵥ x
    rw [hm, Matrix.zero_mulVec]
    change eq (q.projectionOnto p hpq.symm ((A z).symm (ep.symm x) : E)) = 0
    rw [Submodule.projectionOnto_apply_of_mem_right hpq.symm ((A z).symm (ep.symm x)).2, map_zero]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change M e *ᵥ x = (1 : Mat) *ᵥ x
    rw [hm, Matrix.one_mulVec]
    change ep (A e (B.symm (B ((A e).symm (ep.symm x))))) = x
    simp
  · intro i j hij
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective ((M i - M j).mulVecLin)
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change (M i - M j) *ᵥ x = 0 at hx
    rw [Matrix.sub_mulVec, sub_eq_zero] at hx
    let y : L (some i) := (A i).symm (ep.symm x)
    have hy : (y : E) ∈ L (some j) := (hmem (some j) y).mpr ⟨x, by
      rw [show C (y : E) = planeVector M (some i) x from hchart i x, planeVector, planeVector, hx]⟩
    have hy0 : (y : E) = 0 :=
      Submodule.disjoint_def.mp (hL _ _ (by simpa using hij)).disjoint y y.2 hy
    have h := congrArg (fun v => (C v).1) hy0
    rw [hchart, map_zero] at h
    exact h

end Normalization

section Transport

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)

theorem projectionAlong_eq_iff {p q : Submodule ℂ E} (hpq : IsCompl p q)
    (v w : E) (hw : w ∈ p) :
    p.projection q hpq v = w ↔ w - v ∈ q := by
  constructor
  · intro h
    rw [← h]
    simpa only [neg_sub] using q.neg_mem (Submodule.sub_projection_mem hpq v)
  · intro h
    have hz := (Submodule.projection_apply_eq_zero_iff hpq).mpr h
    rw [map_sub, Submodule.projection_apply_of_mem_left hpq hw] at hz
    exact (sub_eq_zero.mp hz).symm

omit [DecidableEq d] in
theorem chart_preserves_centerProjection {ι : Type*} (L : Option ι → Submodule ℂ E)
    (C : E ≃ₗ[ℂ] Vec × Vec) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x)
    {i j k : Option ι} (hjk : IsCompl (L j) (L k))
    {v w : E} {x y : Vec} (hv : C v = planeVector M i x)
    (hw : C w = planeVector M j y) :
    (L j).projection (L k) hjk v = w ↔ coordinateProjection M i j k x y := by
  rw [projectionAlong_eq_iff hjk v w ((hC j w).mpr ⟨y, hw⟩), hC k (w - v),
    map_sub, hv, hw]
  rfl

theorem disjoint_equal_rank_planes_are_complementary [FiniteDimensional ℂ E]
    {n : ℕ} {p q : Submodule ℂ E} (hE : Module.finrank ℂ E = 2 * n + 2)
    (hp : Module.finrank ℂ p = n + 1) (hq : Module.finrank ℂ q = n + 1) (hd : Disjoint p q) :
    IsCompl p q := by
  apply (Submodule.isCompl_iff_disjoint p q ?_).mpr hd
  rw [hE, hp, hq]
  omega

end Transport

end SkewPlaneProjections
